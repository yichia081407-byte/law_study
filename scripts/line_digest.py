"""司律讀書儀表板：每日 LINE 進度通報

由 GitHub Actions 每天執行兩次（台灣時間）：
  09:00  進度通報：一定會送。進度正常 🟢「進度通報」，落後 🔴「進度落後警報」
  13:00  中午檢核：只有落後（今日尚未開始、雙週專案落後、有過期任務）時才送 🔴 警報，正常就不打擾

流程：用服務帳號（僅 Firestore 讀取權限）讀 users/{FRIEND_UID} 的 dataJson
     → 依儀表板相同的規則計算 → 產生純文字 → LINE broadcast。不呼叫任何 AI API。

需要的環境變數（全部放在 GitHub repo 的 Secrets）：
  FIREBASE_SERVICE_ACCOUNT   服務帳號金鑰 JSON 的完整內容
  LINE_CHANNEL_ACCESS_TOKEN  LINE 官方帳號的長期 Channel access token
  FRIEND_UID                 朋友在 Firebase Authentication 的使用者 UID
選用：
  DIGEST_SLOT                09:00 或 13:00（排程會自動帶入；沒有時依台灣時間判斷）
  DIGEST_FORCE               true＝13:00 就算進度正常也送（手動測試用）
  LINE_MAX_FRIENDS           官方帳號好友數上限（預設 2），超過就停止推送

隱私：repo 若為公開，Actions 的 log 誰都看得到，所以本程式只印出狀態與字數，
絕不印出訊息內容或任何任務資料。本機預覽：
  python line_digest.py --sample 備份.json --dry-run --date 2026-12-04 --slot 13:00
"""
import argparse
import json
import math
import os
import sys
import urllib.error
import urllib.request
import uuid
from datetime import date, datetime, timedelta, timezone

TW = timezone(timedelta(hours=8))  # 台灣沒有日光節約時間，固定 UTC+8
WEEKDAYS = '一二三四五六日'
LINE_LIMIT = 5000
MAX_TODAY_LINES = 20

DEFAULT_SETTINGS = {
    'dailyCapacityLimit': 7,
    'weeklyCapacityLimit': 42,
    'phases': [],
    'sprints': [],
    'frozenDates': [],
}


# ---------------- 與儀表板一致的小工具 ----------------
def r1(x):
    """與網頁的 Math.round(x * 10) / 10 相同（.5 一律進位）"""
    return math.floor(float(x or 0) * 10 + 0.5) / 10


def fmt1(x):
    return f'{r1(x):.1f}'


def num(x):
    return f'{r1(x):g}'


def sum_est(tasks):
    return r1(sum(float(t.get('estHours') or 0) for t in tasks))


def pct(a, b):
    return min(100.0, a / b * 100) if b > 0 else 0.0


def ymd(d):
    return d.isoformat()


def parse_ymd(s):
    return date.fromisoformat(s)


def mmdd(s):
    d = parse_ymd(s)
    return f'{d.month:02d}/{d.day:02d}'


def iso_week(d):
    y, w, _ = d.isocalendar()
    return f'{y}-W{w:02d}'


def last_day_of(ym):
    y, m = map(int, ym.split('-'))
    return ymd(date(y + (m == 12), m % 12 + 1, 1) - timedelta(days=1))


def eff_days(start, end, frozen):
    """區間內（含頭尾）扣除凍結日後的有效天數"""
    if not start or not end or start > end:
        return 0
    d, e, n = parse_ymd(start), parse_ymd(end), 0
    while d <= e:
        if ymd(d) not in frozen:
            n += 1
        d += timedelta(days=1)
    return n


def cal_days(start, end):
    return (parse_ymd(end) - parse_ymd(start)).days + 1 if start and end and start <= end else 0


def counts_in_subject(t):
    return not t.get('isBuffer') and not t.get('adhoc')


def is_overdue(t, today):
    if t.get('status') == 'completed':
        return False
    ad = t.get('assignedDate')
    if ad and ad < today:
        return True
    if t.get('splitPending') and not ad:
        return True
    aw = t.get('assignedWeek')
    return t.get('status') == 'in_week' and not ad and bool(aw) and aw < iso_week(parse_ymd(today))


def current_phase(phases, today):
    m = today[:7]
    for p in phases:
        if p.get('startMonth', '') <= m <= p.get('endMonth', ''):
            return p
    later = [p for p in phases if p.get('startMonth', '') > m]
    return later[0] if later else (phases[-1] if phases else None)


def current_sprint(sprints, today):
    s = sorted(sprints, key=lambda x: x.get('startDate', ''))
    for x in s:
        if x['startDate'] <= today <= x['endDate']:
            return x
    later = [x for x in s if x['startDate'] > today]
    return later[0] if later else (s[-1] if s else None)


def normalize(raw):
    settings = {**DEFAULT_SETTINGS, **(raw.get('settings') or {})}
    for k in ('phases', 'sprints', 'frozenDates'):
        if not isinstance(settings.get(k), list):
            settings[k] = []
    tasks = [t for t in (raw.get('tasks') or []) if isinstance(t, dict)]
    for t in tasks:  # 舊資料：有日期沒週次時補上
        if t.get('assignedDate') and not t.get('assignedWeek'):
            t['assignedWeek'] = iso_week(parse_ymd(t['assignedDate']))
    return settings, tasks


# ---------------- 進度計算 ----------------
def sprint_stats(sp, tasks, frozen, T):
    st = [t for t in tasks if counts_in_subject(t) and t.get('sprintId') == sp['id']]
    tot = sum_est(st)
    dn = sum_est([t for t in st if t.get('status') == 'completed'])
    remain = r1(tot - dn)
    s0, s1 = sp['startDate'], sp['endDate']
    not_started, ended = T < s0, T > s1
    frm = s0 if not_started else T
    left = 0 if ended else eff_days(frm, s1, frozen)          # 剩餘有效天（含今天）
    frozen_left = 0 if ended else max(0, cal_days(frm, s1) - left)
    # 落後時數：到「昨天」為止應完成的份量 − 已完成（今天還在進行，不算入）
    total_eff = eff_days(s0, s1, frozen)
    yesterday = ymd(parse_ymd(T) - timedelta(days=1))
    passed = 0 if not_started else eff_days(s0, min(yesterday, s1), frozen)
    expected = tot * passed / total_eff if total_eff else 0
    behind = r1(expected - dn) if tot > 0 else 0
    return dict(tot=tot, dn=dn, remain=remain, left=left, frozen_left=frozen_left,
                not_started=not_started, ended=ended, behind=behind if behind >= 0.1 else 0)


def phase_stats(ph, tasks, frozen, T):
    pt = [t for t in tasks if counts_in_subject(t) and t.get('phaseId') == ph.get('id')]
    tot = sum_est(pt)
    dn = sum_est([t for t in pt if t.get('status') == 'completed'])
    start, deadline = f"{ph['startMonth']}-01", last_day_of(ph['endMonth'])
    past = T > deadline
    left = 0 if past else eff_days(start if T < start else T, deadline, frozen)
    return dict(tot=tot, dn=dn, deadline=deadline, left=left, past=past)


# ---------------- 訊息本體 ----------------
def build_message(raw, now, slot='09:00'):
    """回傳 (訊息文字, 狀態 'ON_TRACK' 或 'DELAY')"""
    T = ymd(now.date())
    settings, tasks = normalize(raw)
    frozen = set(settings['frozenDates'])

    todays = [t for t in tasks if t.get('assignedDate') == T]
    todays.sort(key=lambda t: t.get('status') == 'completed')
    today_tot = sum_est(todays)
    today_done = sum_est([t for t in todays if t.get('status') == 'completed'])

    overdue = [t for t in tasks if is_overdue(t, T)]
    sp = current_sprint(settings['sprints'], T)
    ss = sprint_stats(sp, tasks, frozen, T) if sp else None
    ph = current_phase(settings['phases'], T)
    ps = phase_stats(ph, tasks, frozen, T) if ph else None

    noon_not_started = slot == '13:00' and today_tot > 0 and today_done == 0 and T not in frozen
    delayed = bool(overdue) or bool(ss and ss['behind'] > 0) or noon_not_started
    status = 'DELAY' if delayed else 'ON_TRACK'

    stamp = f"{now.year}/{now.month:02d}/{now.day:02d} ({WEEKDAYS[now.weekday()]}) {slot}"
    out = [f"🔴 【進度落後警報｜{stamp}】" if delayed else f"🟢 【進度通報｜{stamp}】"]
    if slot == '13:00' and today_tot > 0:
        if today_done == 0:
            out.append('⚠️ 13:00 檢核：今日尚未開始推進')
        else:
            out.append(f"⚠️ 13:00 檢核：今日已完成 {fmt1(today_done)} / {fmt1(today_tot)} hr")
    if T in frozen:
        out.append('❄ 今天是凍結日（休整日），不計入進度天數')

    # 📌 今日任務
    out.append('')
    out.append(f"📌 今日任務（已完成 {fmt1(today_done)} / {fmt1(today_tot)} hr）")
    if todays:
        lines = [f"・[{'緩衝' if t.get('isBuffer') else t.get('subject') or '—'}] {t.get('title') or '（未命名）'} "
                 f"({num(t.get('estHours'))}h){' ✓' if t.get('status') == 'completed' else ''}" for t in todays]
        if len(lines) > MAX_TODAY_LINES:
            lines = lines[:MAX_TODAY_LINES] + [f"・…還有 {len(lines) - MAX_TODAY_LINES} 項"]
        out += lines
    else:
        out.append('・今天沒有排定任務')

    od_text = f"另有過期未排任務 {len(overdue)} 筆 ({fmt1(sum_est(overdue))} hr)" if overdue else ''

    # 📊 雙週小專案
    if sp:
        out.append('')
        out.append(f"📊 雙週小專案｜{sp.get('name')}")
        out.append(f"・專案完成度：{fmt1(pct(ss['dn'], ss['tot']))}%（{fmt1(ss['dn'])} / {fmt1(ss['tot'])} hr）")
        if ss['ended']:
            out.append(f"・專案死線：{mmdd(sp['endDate'])}（已過死線）")
        else:
            note = '，已扣凍結日' if ss['frozen_left'] else ''
            out.append(f"・專案死線：{mmdd(sp['endDate'])}（剩餘 {ss['left']} 個有效天{note}）")
        warn = []
        if ss['behind'] > 0:
            warn.append(f"雙週進度落後 {fmt1(ss['behind'])} hr")
        if od_text:
            warn.append(od_text)
        if warn:
            out.append(f"・落後警告：{' ／ '.join(warn)}")
        if ss['remain'] <= 0:
            out.append('・專案任務已全部完成 ✓')
        elif ss['left'] > 0:
            label = '重算每日最低應推進' if delayed else '每日最低應推進'
            out.append(f"・{label}：{fmt1(ss['remain'] / ss['left'])} hr/天")
    elif od_text:
        out.append('')
        out.append(f"⚠️ 落後警告：{od_text}")

    # 🗺️ 大區段
    if ph:
        out.append('')
        out.append(f"🗺️ 大區段進度｜{ph.get('name')}")
        out.append(f"・階段完成度：{fmt1(pct(ps['dn'], ps['tot']))}%（{fmt1(ps['dn'])} / {fmt1(ps['tot'])} hr）")
        if ps['past']:
            out.append(f"・階段死線：{mmdd(ps['deadline'])}（已過死線）")
        else:
            out.append(f"・階段死線：{mmdd(ps['deadline'])}（剩餘 {ps['left']} 個有效天，已扣凍結日）")

    text = '\n'.join(out).strip()
    if len(text) > LINE_LIMIT:  # LINE 文字訊息上限 5000 字
        text = text[:LINE_LIMIT - 20].rstrip() + '\n…（內容過長已截斷）'
    return text, status


# ---------------- 外部服務 ----------------
def load_user_data(uid):
    import firebase_admin
    from firebase_admin import credentials, firestore

    info = json.loads(os.environ['FIREBASE_SERVICE_ACCOUNT'])
    firebase_admin.initialize_app(credentials.Certificate(info))
    snap = firestore.client().collection('users').document(uid).get()
    if not snap.exists:
        raise RuntimeError('找不到這位使用者的雲端資料（請確認 FRIEND_UID 是否正確、朋友是否已登入雲端版）')
    data_json = (snap.to_dict() or {}).get('dataJson')
    if not data_json:
        raise RuntimeError('使用者文件沒有 dataJson 欄位')
    return json.loads(data_json)


def line_request(method, path, token, body=None, retry_key=None):
    req = urllib.request.Request(
        f'https://api.line.me{path}', method=method,
        data=json.dumps(body, ensure_ascii=False).encode('utf-8') if body is not None else None,
        headers={'Authorization': f'Bearer {token}', 'Content-Type': 'application/json'},
    )
    if retry_key:
        req.add_header('X-Line-Retry-Key', retry_key)
    with urllib.request.urlopen(req, timeout=30) as r:
        raw = r.read().decode('utf-8') or '{}'
        return r.status, json.loads(raw)


def check_friend_count(token, max_friends):
    """隱私保護：broadcast 會送給官方帳號的「所有」好友，好友數異常就不要送。
    LINE 的好友統計是前一天的資料，查不到時不阻擋。"""
    day = (datetime.now(TW) - timedelta(days=1)).strftime('%Y%m%d')
    try:
        _, s = line_request('GET', f'/v2/bot/insight/followers?date={day}', token)
    except Exception:
        print('（無法取得好友數統計，略過檢查）')
        return
    if s.get('status') != 'ready' or s.get('followers') is None:
        print('（好友數統計尚未產生，略過檢查）')
        return
    friends = int(s.get('followers') or 0) - int(s.get('blocks') or 0)
    print(f'官方帳號目前好友數：{friends}（上限 {max_friends}）')
    if friends > max_friends:
        raise RuntimeError(f'好友數 {friends} 超過設定的上限 {max_friends}，為避免讀書資料被其他人收到，已停止推送。'
                           '若確定沒問題，請到 repo 的 Variables 調高 LINE_MAX_FRIENDS。')


def broadcast(token, text):
    status, _ = line_request('POST', '/v2/bot/message/broadcast', token,
                             {'messages': [{'type': 'text', 'text': text}]}, retry_key=str(uuid.uuid4()))
    return status


def pick_slot(arg, now):
    s = (arg or os.environ.get('DIGEST_SLOT') or '').strip()
    if s in ('09:00', '13:00'):
        return s
    return '13:00' if now.hour >= 12 else '09:00'


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--sample', help='本機測試：改讀這個 JSON 檔（儀表板「匯出 JSON 備份」的檔案）')
    ap.add_argument('--dry-run', action='store_true', help='只印出訊息，不送 LINE（僅限本機測試使用）')
    ap.add_argument('--date', help='本機測試：假裝今天是 YYYY-MM-DD')
    ap.add_argument('--slot', help='09:00 或 13:00')
    args = ap.parse_args()

    now = datetime.now(TW)
    if args.date:
        now = datetime.fromisoformat(args.date).replace(hour=9, tzinfo=TW)
    slot = pick_slot(args.slot, now)
    force = os.environ.get('DIGEST_FORCE', '').lower() == 'true'

    if args.sample:
        with open(args.sample, encoding='utf-8') as f:
            raw = json.load(f)
    else:
        uid = os.environ.get('FRIEND_UID', '').strip()
        if not uid:
            raise RuntimeError('缺少 FRIEND_UID')
        raw = load_user_data(uid)
        print('已讀取雲端資料')

    text, status = build_message(raw, now, slot)
    print(f'時段 {slot}｜狀態 {status}')

    if slot == '13:00' and status == 'ON_TRACK' and not force:
        print('13:00 檢核：進度正常，今天中午不推送')
        return

    if args.dry_run:
        if os.environ.get('GITHUB_ACTIONS'):
            raise RuntimeError('為了保護隱私，GitHub Actions 上不允許 --dry-run 印出訊息內容')
        print(text)
        print(f'\n--- 共 {len(text)} 字 ---')
        return

    token = os.environ.get('LINE_CHANNEL_ACCESS_TOKEN', '').strip()
    if not token:
        raise RuntimeError('缺少 LINE_CHANNEL_ACCESS_TOKEN')
    check_friend_count(token, int(os.environ.get('LINE_MAX_FRIENDS') or 2))
    code = broadcast(token, text)
    print(f'✅ LINE 推送成功（HTTP {code}，訊息 {len(text)} 字）')


if __name__ == '__main__':
    try:
        main()
    except urllib.error.HTTPError as e:
        # 只印 LINE 回傳的錯誤說明，不印任何訊息內容
        try:
            msg = json.loads(e.read().decode('utf-8')).get('message', '')
        except Exception:
            msg = ''
        print(f'❌ LINE API 錯誤：HTTP {e.code} {msg}', file=sys.stderr)
        sys.exit(1)
    except Exception as e:
        print(f'❌ 執行失敗：{type(e).__name__}: {e}', file=sys.stderr)
        sys.exit(1)
