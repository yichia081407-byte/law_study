"""司律讀書儀表板：每日 LINE 讀書摘要

由 GitHub Actions 每天台灣時間 09:00 執行：
  1. 用服務帳號（僅 Firestore 讀取權限）讀取 users/{FRIEND_UID} 的 dataJson
  2. 依照儀表板的計算規則產生純文字摘要（不呼叫任何 AI API）
  3. 用 LINE Messaging API 的 broadcast 送給官方帳號的好友

需要的環境變數（全部放在 GitHub repo 的 Secrets）：
  FIREBASE_SERVICE_ACCOUNT   服務帳號金鑰 JSON 的完整內容
  LINE_CHANNEL_ACCESS_TOKEN  LINE 官方帳號的長期 Channel access token
  FRIEND_UID                 朋友在 Firebase Authentication 的使用者 UID
選用：
  DASHBOARD_URL              摘要最後附上的儀表板連結
  LINE_MAX_FRIENDS           官方帳號好友數上限（預設 2），超過就停止推送，避免資料被陌生人收到

隱私：repo 若為公開，Actions 的 log 誰都看得到，所以本程式只印出「成功／失敗」與字數，
絕不印出摘要內容或任何任務資料。本機測試請用：
  python line_digest.py --sample 備份.json --dry-run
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

DEFAULT_SETTINGS = {
    'targetExamName': '司律考試',
    'targetExamDate': None,
    'dailyCapacityLimit': 7,
    'weeklyCapacityLimit': 42,
    'phases': [],
    'sprints': [],
    'frozenDates': [],
}


# ---------------- 與儀表板一致的小工具 ----------------
def r1(x):
    """與網頁的 Math.round(x * 10) / 10 相同（.5 一律進位）"""
    return math.floor((float(x or 0)) * 10 + 0.5) / 10


def fmt1(x):
    return f'{r1(x):.1f}'


def num(x):
    """任務工時顯示成 3 / 2.5 這種樣子"""
    v = r1(x)
    return f'{v:g}'


def sum_est(tasks):
    return r1(sum(float(t.get('estHours') or 0) for t in tasks))


def pct(a, b):
    return min(100.0, a / b * 100) if b > 0 else 0.0


def ymd(d):
    return d.isoformat()


def parse_ymd(s):
    return date.fromisoformat(s)


def md(s):
    d = parse_ymd(s)
    return f'{d.month}/{d.day}'


def iso_week(d):
    y, w, _ = d.isocalendar()
    return f'{y}-W{w:02d}'


def last_day_of(ym):
    y, m = map(int, ym.split('-'))
    nxt = date(y + (m == 12), m % 12 + 1, 1)
    return ymd(nxt - timedelta(days=1))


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


def eff_elapsed_pct(start, end, frozen, today):
    total = eff_days(start, end, frozen)
    if not total or today < start:
        return 0.0
    if today > end:
        return 100.0
    return min(100.0, eff_days(start, today, frozen) / total * 100)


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


def label(t):
    return f"{'緩衝' if t.get('isBuffer') else t.get('subject') or '—'}｜{t.get('title') or '（未命名）'}"


def clip(lines, limit, more):
    if len(lines) <= limit:
        return lines
    return lines[:limit] + [more.format(len(lines) - limit)]


# ---------------- 摘要本體 ----------------
def build_digest(raw, now=None, dashboard_url=''):
    now = now or datetime.now(TW)
    T = ymd(now.date())
    settings, tasks = normalize(raw)
    frozen = set(settings['frozenDates'])
    out = []

    out.append(f"📚 司律讀書摘要｜{now.month}/{now.day}（{WEEKDAYS[now.weekday()]}）")
    exam = settings.get('targetExamDate')
    if exam:
        dd = (parse_ymd(exam) - now.date()).days
        out.append(f"🎯 {settings.get('targetExamName') or '考試'} " + (f"D-{dd}" if dd >= 0 else f"已過 {-dd} 天"))
    if T in frozen:
        out.append('❄ 今天是凍結日（休整日），好好休息，進度計算不會把今天算進去。')

    # 今日排定
    todays = [t for t in tasks if t.get('assignedDate') == T]
    todays.sort(key=lambda t: t.get('status') == 'completed')
    done_today = [t for t in todays if t.get('status') == 'completed']
    out.append('')
    if todays:
        out.append(f"【今日排定】{len(todays)} 項・共 {fmt1(sum_est(todays))} hr" + (f"（已完成 {fmt1(sum_est(done_today))} hr）" if done_today else ''))
        lines = [f"{'✓' if t.get('status') == 'completed' else '☐'} {label(t)} {num(t.get('estHours'))}h" for t in todays]
        out += clip(lines, 15, '…還有 {} 項')
    else:
        out.append('【今日排定】今天還沒有排定任務')

    # 逾期／待重排
    overdue = [t for t in tasks if is_overdue(t, T)]
    if overdue:
        out.append('')
        out.append(f"【⚠️ 逾期／待重排】{len(overdue)} 項・{fmt1(sum_est(overdue))} hr")
        lines = []
        for t in sorted(overdue, key=lambda t: t.get('assignedDate') or t.get('assignedWeek') or ''):
            if t.get('assignedDate'):
                why = f"原 {md(t['assignedDate'])}"
            elif t.get('splitPending'):
                why = '拆分待重排'
            else:
                why = f"{t['assignedWeek'][5:]} 週待排"
            lines.append(f"・{label(t)} {num(t.get('estHours'))}h（{why}）")
        out += clip(lines, 10, '…還有 {} 項，請到「當週排程」重新安排')

    behind = []

    # 本週進度
    today_d = now.date()
    monday = today_d - timedelta(days=today_d.weekday())
    w0, w6 = ymd(monday), ymd(monday + timedelta(days=6))
    wk = iso_week(today_d)
    week_all = [t for t in tasks if t.get('assignedWeek') == wk]
    w_tot, w_done = sum_est(week_all), sum_est([t for t in week_all if t.get('status') == 'completed'])
    w_rate, w_el = pct(w_done, w_tot), eff_elapsed_pct(w0, w6, frozen, T)
    frozen_in_week = sum(1 for i in range(7) if ymd(monday + timedelta(days=i)) in frozen)
    cap = r1(max(0.0, float(settings['weeklyCapacityLimit']) - frozen_in_week * float(settings['dailyCapacityLimit'])))
    out.append('')
    out.append(f"【本週進度】{wk[5:]}")
    if w_tot > 0:
        w_behind = w_rate + 0.01 < w_el
        out.append(f"已完成 {fmt1(w_done)} / {fmt1(w_tot)} hr（{round(w_rate)}%）")
        out.append(f"時間已過 {round(w_el)}%" + ('・進度落後' if w_behind else '・進度正常'))
        if w_behind:
            behind.append(f"本週落後 {round(w_el - w_rate)}%")
    else:
        out.append('本週還沒有排入任務')
    out.append(f"本週負載 {fmt1(w_tot)} / 安全容量 {fmt1(cap)} hr" + (f"（已扣除 {frozen_in_week} 個凍結日）" if frozen_in_week else '') + ('・超出容量' if w_tot > cap else ''))

    # 雙週專案
    sp = current_sprint(settings['sprints'], T)
    if sp:
        st = [t for t in tasks if counts_in_subject(t) and t.get('sprintId') == sp['id']]
        tot, dn = sum_est(st), sum_est([t for t in st if t.get('status') == 'completed'])
        remain, p = r1(tot - dn), pct(dn, tot)
        s0, s1 = sp['startDate'], sp['endDate']
        not_started, ended = T < s0, T > s1
        frm = s0 if not_started else T
        left = 0 if ended else eff_days(frm, s1, frozen)
        el = eff_elapsed_pct(s0, s1, frozen, T)
        out.append('')
        out.append(f"【雙週專案】{sp.get('name')}（{md(s0)}–{md(s1)}）")
        if tot == 0:
            out.append('還沒有指派任務')
        else:
            out.append(f"完成 {fmt1(dn)} / {fmt1(tot)} hr（{round(p)}%）・時間已過 {round(el)}%")
            if ended:
                out.append('已過死線' + (f"，尚有 {fmt1(remain)} hr 未完成" if remain > 0 else ''))
            elif remain <= 0:
                out.append('已全部完成 ✓')
            else:
                per = f"每日至少 {fmt1(remain / left)} hr" if left > 0 else '已沒有有效天數'
                out.append(f"{'尚未開始・' if not_started else ''}剩 {left} 有效天・{per}")
            if not not_started and p + 0.01 < el:
                behind.append(f"雙週專案落後 {round(el - p)}%")

    # 大階段
    ph = current_phase(settings['phases'], T)
    if ph:
        pt = [t for t in tasks if counts_in_subject(t) and t.get('phaseId') == ph.get('id')]
        tot, dn = sum_est(pt), sum_est([t for t in pt if t.get('status') == 'completed'])
        remain, p = r1(tot - dn), pct(dn, tot)
        start, deadline = f"{ph['startMonth']}-01", last_day_of(ph['endMonth'])
        not_started, past = T < start, T > deadline
        left = 0 if past else eff_days(start if not_started else T, deadline, frozen)
        el = eff_elapsed_pct(start, deadline, frozen, T)
        out.append('')
        out.append(f"【階段】{ph.get('name')}（死線 {md(deadline)}）")
        line = f"完成 {round(p)}%（{fmt1(dn)} / {fmt1(tot)} hr）"
        if past:
            line += '・已過死線'
        elif remain > 0 and left > 0:
            line += f"・剩 {left} 有效天・每日至少 {fmt1(remain / left)} hr"
        out.append(line)
        if not not_started and tot > 0 and p + 0.01 < el:
            behind.append(f"階段落後 {round(el - p)}%")

    if behind:
        out.append('')
        out.append('📉 落後提醒：' + '、'.join(behind))

    if dashboard_url:
        out.append('')
        out.append(f"👉 打開儀表板：{dashboard_url}")

    text = '\n'.join(out).strip()
    if len(text) > LINE_LIMIT:  # LINE 文字訊息上限 5000 字
        text = text[:LINE_LIMIT - 20].rstrip() + '\n…（內容過長已截斷）'
    return text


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


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--sample', help='本機測試：改讀這個 JSON 檔（儀表板「匯出 JSON 備份」的檔案）')
    ap.add_argument('--dry-run', action='store_true', help='只印出摘要，不送 LINE（僅限本機測試使用）')
    ap.add_argument('--date', help='本機測試：假裝今天是 YYYY-MM-DD')
    args = ap.parse_args()

    dashboard = os.environ.get('DASHBOARD_URL', 'https://yichia081407-byte.github.io/law_study/cloud.html')
    now = datetime.now(TW)
    if args.date:
        now = datetime.fromisoformat(args.date).replace(hour=9, tzinfo=TW)

    if args.sample:
        with open(args.sample, encoding='utf-8') as f:
            raw = json.load(f)
    else:
        uid = os.environ.get('FRIEND_UID', '').strip()
        if not uid:
            raise RuntimeError('缺少 FRIEND_UID')
        raw = load_user_data(uid)
        print('已讀取雲端資料')

    text = build_digest(raw, now, dashboard)

    if args.dry_run:
        if os.environ.get('GITHUB_ACTIONS'):
            raise RuntimeError('為了保護隱私，GitHub Actions 上不允許 --dry-run 印出摘要')
        print(text)
        print(f'\n--- 共 {len(text)} 字 ---')
        return

    token = os.environ.get('LINE_CHANNEL_ACCESS_TOKEN', '').strip()
    if not token:
        raise RuntimeError('缺少 LINE_CHANNEL_ACCESS_TOKEN')
    check_friend_count(token, int(os.environ.get('LINE_MAX_FRIENDS') or 2))
    status = broadcast(token, text)
    print(f'✅ LINE 推送成功（HTTP {status}，摘要 {len(text)} 字）')


if __name__ == '__main__':
    try:
        main()
    except urllib.error.HTTPError as e:
        # 只印 LINE 回傳的錯誤說明，不印任何摘要內容
        try:
            msg = json.loads(e.read().decode('utf-8')).get('message', '')
        except Exception:
            msg = ''
        print(f'❌ LINE API 錯誤：HTTP {e.code} {msg}', file=sys.stderr)
        sys.exit(1)
    except Exception as e:
        print(f'❌ 執行失敗：{type(e).__name__}: {e}', file=sys.stderr)
        sys.exit(1)
