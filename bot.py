"""
Semi Senior booking bot (Arabic).

Flow:  /start -> welcome + [أحجز معانا ❤️‍🔥] [🔎 حالة طلبي]
       -> name -> Telegram username -> phone -> هودي / بيسبول -> size (with size-guide link)
       -> payment screenshot (images only)
       -> the user gets everything back with [أضغط لتأكيد البيانات] / [الرجوع] and ✏️ buttons to fix one answer
       -> on confirm the application is SAVED as "pending" and sent to the admins with [قبول] / [رفض].
          ONLY an accepted application is posted to the results group. A rejection carries a reason, and the
          student can re-send just the screenshot.
Buttons flow in place (the same message turns into the next screen). Every step has [الرجوع].

Saving (same idea as the Quizician bot): users, applications, half-finished forms and settings are kept in a local
JSON file AND mirrored into a pinned, zipped backup in the storage group. Startup restores from that pin; backups are
throttled, skipped when nothing changed, retried by a background loop, and one last backup runs on shutdown.

Many students at once: updates run concurrently, each student's own messages are handled one at a time (so a
double-tap can't corrupt their form), each application can only be decided once even if both admins tap together,
and the last unit of a limited size can't be sold twice.

Railway variables (all optional except BOT_TOKEN):
    BOT_TOKEN              token from @BotFather
    ADMIN_IDS              admin Telegram ids, comma-separated. Default: 5242845517,940770584 — only these two can
                           use admin commands / accept applications (each must press /start once)
    GROUP_ID               results group for ACCEPTED applications, default -1005980424677
    STORAGE_GROUP_ID       backup group, default -1005738619227 — the bot must be an ADMIN there (send + pin)
    DATA_DIR               folder for the local JSON files (point it at a Railway volume if you have one)
    BACKUP_MIN_INTERVAL    seconds between backup uploads for real changes (default 60)
    DRAFT_BACKUP_MIN_INTERVAL  seconds between uploads when only half-finished forms changed (default 300)
    FINAL_BACKUP_TIMEOUT   seconds the last backup on shutdown may take (default 8)
    REMINDER_AFTER_HOURS   remind the admins about applications pending longer than this (default 6)
    MAX_CONCURRENT_UPDATES updates handled at the same time (default 128)

Admin commands (private chat): /pending /summary /stats /export /open /close /limit /backup /restore
                               /setwelcome (reply to a photo) /clearwelcome
                               /search <id | name | phone | @username | telegram id>   /retry
Developer commands (940770584 only): /health /intro (configure and preview the ASCII intro)
Student commands: /start /status /edit_request  (also reachable from /status, ✏️ "طلب تعديل" to correct an answer after submitting —
                  the change is applied and the admins get a before/after message)

requirements.txt:  python-telegram-bot[rate-limiter]>=21.0,<22
"""

import asyncio
import csv
import functools
import glob
import hashlib
import html
import inspect
import json
import logging
import os
import re
import shutil
import time
import weakref
import zipfile
from collections import OrderedDict
from datetime import datetime, timedelta, timezone
from io import BytesIO, StringIO
from types import SimpleNamespace
from zoneinfo import ZoneInfo

from telegram import (
    BotCommand,
    BotCommandScopeAllPrivateChats,
    BotCommandScopeChat,
    InlineKeyboardButton,
    InlineKeyboardMarkup,
    InputFile,
    InputMediaDocument,
    InputMediaPhoto,
    LinkPreviewOptions,
    ReplyParameters,
    Update,
)
from telegram.constants import ParseMode
from telegram.error import BadRequest, Forbidden
from telegram.ext import (
    Application,
    CallbackQueryHandler,
    CommandHandler,
    ContextTypes,
    MessageHandler,
    MessageReactionHandler,
    filters,
)

logging.basicConfig(format="%(asctime)s %(levelname)s %(name)s: %(message)s", level=logging.INFO)
log = logging.getLogger("semi_senior_bot")
_STARTED_AT = time.time()

# ── Config ────────────────────────────────────────────────────────────────────
BOT_TOKEN = os.environ.get("BOT_TOKEN", "")
GROUP_ID = int(os.environ.get("GROUP_ID", "-1005980424677"))                  # accepted applications only
STORAGE_GROUP_ID = int(os.environ.get("STORAGE_GROUP_ID", "-1005738619227"))  # pinned backups live here
_DEFAULT_ADMIN_IDS = "5242845517,940770584"      # admins can manage applications
DEVELOPER_ID = 940770584                         # only this account sees /health and /intro
ADMIN_IDS = {int(x) for x in re.split(r"[,\s]+", (os.environ.get("ADMIN_IDS") or _DEFAULT_ADMIN_IDS).strip()) if x.lstrip("-").isdigit()}
DATA_DIR = os.environ.get("DATA_DIR", ".")
DATA_FILE = os.path.join(DATA_DIR, "semi_senior_data.json")
BACKUP_STATE_FILE = os.path.join(DATA_DIR, "semi_senior_backup_state.json")
BACKUP_MARKER = "🗄 SEMI_SENIOR_STORAGE_BACKUP"      # caption that identifies the pinned backup
SCHEMA_VERSION = 1                                   # bump when the data layout changes, and add a step to _migrate()
BACKUP_MANIFEST_NAME = "manifest.json"               # member inside the backup zip: version, checksum, record counts
MAX_BACKUP_BYTES = 100 * 1024 * 1024                 # a backup bigger than this (unpacked or downloaded) is refused
BACKUP_JSON_NAME = "semi_senior_data.json"           # member inside the backup zip
BACKUP_MIN_INTERVAL = int(os.environ.get("BACKUP_MIN_INTERVAL", "60"))
DRAFT_BACKUP_MIN_INTERVAL = int(os.environ.get("DRAFT_BACKUP_MIN_INTERVAL", "300"))
FINAL_BACKUP_TIMEOUT = int(os.environ.get("FINAL_BACKUP_TIMEOUT", "8"))
RECONCILE_INTERVAL = 6 * 3600                        # re-check that the pinned backup is still there
REMINDER_AFTER_HOURS = float(os.environ.get("REMINDER_AFTER_HOURS", "6"))
MAX_CONCURRENT_UPDATES = int(os.environ.get("MAX_CONCURRENT_UPDATES", "128"))
BACKUP_ALERT_AFTER = 3                               # consecutive failed backups before the admins are told
DRAFT_TTL_DAYS = 7                                   # half-finished forms older than this are dropped
BLOCK_DUPLICATE_PHONE = False                        # True = only one active application per phone number
BLOCK_DUPLICATE_PHOTO = False                        # True = the same screenshot can't be used twice
WARN_DUPLICATE_PHOTO = True                          # admins are told on the card when ANOTHER person already used this screenshot
WARN_MAX_PEOPLE = 10                                 # how many other people are named (what doesn't fit on the card goes in a reply under it)
TZ = ZoneInfo("Africa/Cairo")
SIZE_GUIDE_URL = "https://t.me/Semi_senior44/2194"
MIN_NAME_WORDS = 2          # "الاسم الكامل" — set to 1 to accept a single word
DELETE_USER_ENTRIES = True  # True = the student's typed answer / screenshot is deleted once accepted, so no message is left over
EDITABLE_STATUSES = ("pending", "accepted")   # students can correct these after submitting (a rejected one: re-send the screenshot)
MAX_EDITS_PER_APP = 5                         # corrections one application may get
MAX_EDIT_NOTICE_TRIES = 30                    # how many times an unsent "before vs after" notice is retried
NOTIFY_RETRY_MIN_AGE = 120                    # seconds: a notification younger than this may still be on its way

# ── First-time onboarding: compact Telegram-safe SEMI SENIOR lettering ────────
# Six-row block lettering; the widest complete word (SENIOR) stays about 31
# monospace columns wide, so it remains readable in Telegram on a phone.
ONBOARDING_DELAY = 0.6      # seconds between the letters
ASCII_LETTERS = {
    "S": ["####", "#   ", "#   ", " ###", "   #", "   #", "####"],
    "E": ["####", "#   ", "#   ", "### ", "#   ", "#   ", "####"],
    "M": ["#   #", "## ##", "# # #", "#   #", "#   #", "#   #", "#   #"],
    "I": ["###", " # ", " # ", " # ", " # ", " # ", "###"],
    "N": ["#   #", "##  #", "# # #", "#  ##", "#   #", "#   #", "#   #"],
    "O": [" ### ", "#   #", "#   #", "#   #", "#   #", "#   #", " ### "],
    "R": ["### ", "#  #", "#  #", "### ", "# # ", "#  #", "#  #"],
}
ONBOARDING_WORD = "SEMISENIOR"

# Three complete visual identities, not just the same letters with different symbols.
# Each theme has its own frame, typography treatment, and closing line.
ASCII_SMALL = ASCII_LETTERS
INTRO_STYLES = {
    # ASCII-only characters are intentional: Telegram clients disagree about
    # the display width of Unicode blocks, box drawing, and emoji in <pre>.
    "premium": ("PREMIUM / SIGNATURE", "#"),
    "cyber":   ("CYBER / SYSTEM BOOT", "0"),
    "varsity": ("VARSITY / LETTERMAN", "@"),
}
INTRO_MODES = {
    "letters": "1️⃣ حرف في كل رسالة",
    "words":   "2️⃣ رسالة SEMI + رسالة SENIOR",
    "morph":   "3️⃣ SEMI تتحول لـ SENIOR وتختفي",
}
INTRO_DEFAULT = ("premium", "morph")   # signature frame, then a clean SEMI → SENIOR reveal
INTRO_EVERY_START = False   # False = the intro plays the first time a person ever presses /start; True = on every /start
INTRO_WORD_DELAY = 0.9      # "words" mode: seconds between SEMI and SENIOR
INTRO_MORPH_FIRST = 1.5     # "morph" mode: how long SEMI shows before it turns into SENIOR
INTRO_HOLD = 4              # "morph" mode: how long SENIOR stays before it fades out
INTRO_FADE_DELAY = 0.7      # "morph" mode: seconds per fade step
INTRO_DOT_DELAY = 0.5       # seconds between the dots

# ── Texts ─────────────────────────────────────────────────────────────────────
# Every wording the bot says lives in the registry below (key -> default text). Admins can change any of them from
# inside Telegram: react ✍️ to a message the bot sent (or send /texts). The new wording is saved in the bot's data
# file (DATA["settings"]["texts"]) and backed up with everything else; the defaults here are used when nothing was
# changed. {placeholders} are filled in by the code. kind "html" = Telegram HTML (formatting is kept),
# kind "plain" = buttons / pop-ups / menu (no formatting possible).
ITEMS = ["هودي", "بيسبول"]
SIZES = ["S", "M", "L", "XL"]
ITEM_EMOJI = {"هودي": "🧥", "بيسبول": "⚾"}
SIZE_EMOJI = "📏"

QUESTION_STEPS = ["name", "username", "phone", "item", "size", "pack", "photo"]
STEPS = QUESTION_STEPS + ["confirm"]

G_WELCOME = "🏠 الترحيب والأزرار"
G_QUESTIONS = "❓ أسئلة الحجز"
G_PACKS = "🎁 الباكات"
G_REJECT = "🚫 أسباب الرفض"
G_STATUS = "🧾 الإيصال والحالة"
G_ERRORS = "⚠️ رسائل الخطأ والتنبيهات"
G_EDITREQ = "✏️ طلب التعديل"
G_ADMINCARD = "📥 كارت الأدمن والجروب"
G_ADMINCMD = "🛠 ردود أوامر الأدمن"
G_ALERTS = "🔔 تنبيهات الأدمن"
G_MENU = "📋 قايمة الأوامر"
G_CSV = "📄 أعمدة ملف CSV"
G_EXCEL = "📊 ملف الإكسل"

_PH = re.compile(r"\{(\w+)\}")
_TEXT_DEFS: dict = {}
_TEXT_GROUPS: list = []

# what each {placeholder} means (shown to the admin while editing)
_VD = {
    "id": "رقم الطلب", "name": "الاسم", "username": "اليوزر", "phone": "رقم التليفون", "item": "الطلب (هودي/بيسبول)",
    "item_emoji": "إيموجي الطلب", "size": "المقاس", "pack": "الباك", "fields": "بيانات الطلب (الاسم/اليوزر/الرقم/...)",
    "title": "العنوان", "status": "الحالة", "time": "الوقت", "reason": "السبب", "who": "اسم الأدمن",
    "user_id": "ID التليجرام بتاع الطالب", "full_name": "اسم حساب الطالب", "acct": "@يوزر الحساب (لو موجود)",
    "n": "العدد", "total": "الإجمالي", "bar": "شريط التقدم", "head": "الجزء الأول (العنوان)", "u": "اليوزر",
    "size_guide_url": "لينك دليل المقاسات", "emoji": "الإيموجي", "short": "الاسم المختصر", "price": "السعر",
    "count": "العدد", "limit": "الحد", "label": "الاسم", "value": "القيمة", "before": "القيمة قبل", "after": "القيمة بعد",
    "body": "التفاصيل", "e": "تفاصيل الخطأ", "result": "النتيجة", "users": "عدد المستخدمين", "apps": "عدد الطلبات",
    "pending": "المعلقة", "accepted": "المقبولة", "rejected": "المرفوضة", "drafts": "الاستمارات المفتوحة",
    "last_backup": "آخر نسخة احتياطية", "state": "مفتوح / مقفول", "acc": "المقبول", "pen": "المعلق",
    "money": "المبلغ", "hours": "الساعات", "max": "الحد الأقصى", "items": "الأصناف", "sizes": "المقاسات",
    "taken": "المحجوز", "edits": "عدد التعديلات", "streak": "عدد المرات", "when": "قبل كده / بعد كده",
    "limits": "قايمة الحدود",
}
_SAMPLES = {
    "id": "12", "name": "محمد أحمد", "username": "@example", "phone": "01012345678", "item": "هودي", "item_emoji": "🧥",
    "size": "L", "pack": " / 🎁 الصغير", "title": "📥 <b>طلب حجز</b>", "status": "⏳ قيد المراجعة",
    "time": "01/12/2026 14:30", "reason": "الصورة مش واضحة", "who": "الأدمن", "full_name": "محمد أحمد",
    "acct": " (@example)", "n": "3", "total": "7", "bar": "▰▰▰▱▱▱▱", "head": "أهلاً بيك", "u": "example",
    "emoji": "🎁", "short": "الصغير", "price": "25", "count": "2", "limit": "30", "label": "الاسم", "value": "هودي",
    "before": "هودي", "after": "بيسبول", "body": "⬅️ قبل: هودي\n➡️ بعد: بيسبول", "e": "خطأ تجريبي", "result": "failed",
    "users": "120", "apps": "85", "pending": "5", "accepted": "70", "rejected": "10", "drafts": "4",
    "last_backup": "01/12/2026 14:30", "state": "مفتوح 🔓", "acc": "10", "pen": "3", "money": "1200", "hours": "6",
    "max": "5", "items": "هودي أو بيسبول", "sizes": "S / M / L / XL", "taken": "12", "edits": "1", "streak": "3",
    "when": "قبل كده", "limits": "🧥 هودي L: 12/30",
    "fields": "👤 الاسم: محمد أحمد\n✈️ اليوزر: @example\n📱 رقم التليفون: 01012345678\n🧥 الطلب: هودي\n📏 المقاس: L",
}


def _auto_max(key: str, cap: bool) -> int:
    if key.endswith("_btn") or key == "edit_btn_field" or (key.startswith("pack_") and key.endswith("_short")):
        return 60
    if key.startswith(("popup_", "edit_err_")):
        return 190
    if key.startswith("cmd_"):
        return 250
    return 450 if cap else 3000


def _deftext(key: str, group: str, kind: str, default: str, vars: str = "", cap: bool = False) -> None:
    """Registers an editable text. `vars` = the {placeholders} the code fills in (space separated)."""
    names = tuple(vars.split())
    found = set(_PH.findall(default))
    assert found <= set(names), f"{key}: placeholders {found - set(names)} are not declared"
    assert key not in _TEXT_DEFS, key
    if group not in _TEXT_GROUPS:
        _TEXT_GROUPS.append(group)
    _TEXT_DEFS[key] = {"group": group, "kind": kind, "default": default, "vars": names, "maxlen": _auto_max(key, cap),
                       "single": kind == "plain" and "\n" not in default}


_USED: "weakref.WeakKeyDictionary" = weakref.WeakKeyDictionary()   # task -> [(key, rendered text)], for the ✍️ editor


def _remember(key: str, out: str) -> None:
    try:
        task = asyncio.current_task()
    except RuntimeError:
        return
    if task is None:
        return
    used = _USED.get(task)
    if used is None:
        used = _USED[task] = []
    used.append((key, out))
    if len(used) > 300:
        del used[:100]


def _tpl_of(key: str) -> str:
    """The wording in use: the admins' version if they changed it, else the default."""
    mine = (DATA["settings"].get("texts") or {}).get(key)
    return mine if isinstance(mine, str) and mine.strip() else _TEXT_DEFS[key]["default"]


def T(key: str, **kw) -> str:
    """The text for `key` with its {placeholders} filled in (a placeholder the code didn't give is left as typed)."""
    out = _PH.sub(lambda m: str(kw[m.group(1)]) if m.group(1) in kw else m.group(0), _tpl_of(key))
    _remember(key, out)
    return out


class _TextMap(dict):
    """A dict whose values are editable texts: _TextMap("edit_label_", ("name", ...))["name"] -> T("edit_label_name")."""
    def __init__(self, prefix: str, keys):
        super().__init__((k, None) for k in keys)
        self._prefix = prefix

    def __getitem__(self, k):
        dict.__getitem__(self, k)
        return T(self._prefix + k)

    def get(self, k, default=None):
        return self[k] if k in self else default

    def items(self):
        return [(k, self[k]) for k in self]

    def values(self):
        return [self[k] for k in self]


class _Pack(dict):
    """A pack: emoji and price are fixed here, the names are editable texts (pack_<key>_name / pack_<key>_short)."""
    def __init__(self, key: str, emoji: str, price: int):
        super().__init__(emoji=emoji, price=price)
        self._key = key

    def __getitem__(self, f):
        if f in ("name", "short"):
            return T(f"pack_{self._key}_{f}")
        return super().__getitem__(f)

    def get(self, f, default=None):
        try:
            return self[f]
        except KeyError:
            return default


class _RejectReasons:
    """key -> (admin button, text the student sees, can the student re-send the screenshot?)"""
    _CAN_RESEND = {"blur": True, "amount": True, "notfound": True, "final": False}

    def __getitem__(self, k):
        return (T(f"reject_{k}_btn"), T(f"reject_{k}_text"), self._CAN_RESEND[k])

    def __contains__(self, k):
        return k in self._CAN_RESEND

    def __iter__(self):
        return iter(self._CAN_RESEND)

    def keys(self):
        return list(self._CAN_RESEND)

    def items(self):
        return [(k, self[k]) for k in self._CAN_RESEND]


REJECT_REASONS = _RejectReasons()
PACKS = {"small": _Pack("small", "🎁", 25), "glasses": _Pack("glasses", "👓", 75),
         "cap": _Pack("cap", "🧢", 90), "large": _Pack("large", "👑", 140)}
PACK_ORDER = list(PACKS)
EDIT_LABELS = _TextMap("edit_label_", ("name", "username", "phone", "item", "size", "pack", "photo"))

# ── welcome, buttons ──
_deftext("welcome_head", G_WELCOME, "html", "أهلاً بيك في <b>Semi Senior</b> ❤️‍🔥")
_deftext("welcome_text", G_WELCOME, "html", "{head}\n\nاضغط على الزرار اللي تحت عشان تحجز معانا، وهنسألك كام سؤال سريع.", "head")
_deftext("closed_text", G_WELCOME, "html", "🔒 الحجز مقفول دلوقتي، هنبلغكم لما يفتح تاني ❤️‍🔥")
_deftext("book_btn", G_WELCOME, "plain", "أحجز معانا ❤️‍🔥")
_deftext("status_btn", G_WELCOME, "plain", "🔎 حالة طلبي")
_deftext("back_btn", G_WELCOME, "plain", "الرجوع")
_deftext("confirm_btn", G_WELCOME, "plain", "أضغط لتأكيد البيانات")
_deftext("resend_btn", G_WELCOME, "plain", "📤 ابعت صورة جديدة")
_deftext("use_username_btn", G_WELCOME, "plain", "استخدم @{u} بتاعي", "u")
_deftext("edit_btn", G_WELCOME, "plain", "✏️ طلب تعديل")
_deftext("edit_btn_field", G_WELCOME, "plain", "✏️ {label}", "label")
_deftext("accept_btn", G_WELCOME, "plain", "✅ قبول")
_deftext("reject_btn", G_WELCOME, "plain", "❌ رفض")
_deftext("pack_btn", G_WELCOME, "plain", "{emoji} {short} — {price}ج", "emoji short price")

# ── the questions ──
_deftext("progress", G_QUESTIONS, "html", "الخطوة {n} من {total}  {bar}", "n total bar", cap=True)
_deftext("q_name", G_QUESTIONS, "html", "أي هو أسمك الكامل")
_deftext("q_username", G_QUESTIONS, "html", "أي هو اليوزر بتاعك على التليجرام")
_deftext("q_phone", G_QUESTIONS, "html", "أي هو رقم تليفون")
_deftext("q_item", G_QUESTIONS, "html", "نفسك فأي؟!")
_deftext("q_size", G_QUESTIONS, "html", "أي هو مقاسك؟")
_deftext("size_note", G_QUESTIONS, "html", 'تقدر تعرف دليل المقاسات من <b><a href="{size_guide_url}">اللينك ده</a></b>', "size_guide_url")
_deftext("q_pack", G_QUESTIONS, "html", "نفسك فأنهي باك؟")
_deftext("packs_text", G_QUESTIONS, "html", """★سعر الباك الصغير 25ج
★المحتوي :
ميدالية 10
بريسلت 4
فريم تصوير صغير وقلم 10

★سعر الباك المتوسط " نظارة " 75ج
★المحتوي : نفس الصغير + نظارة


★سعر الباك المتوسط "كاب" 90ج
★المحتوي : نفس الباك الصغير + كاب

★سعر الباك الكبير 140ج
★المحتوي :
الباك الصغير + كاب و نظارة""")
_deftext("q_photo", G_QUESTIONS, "html", "أبعت صورة/سكرين شوت بتمام إرسال المبلغ المطلوب")
_deftext("q_resend", G_QUESTIONS, "html", "أبعت صورة/سكرين شوت التحويل الجديدة 📷")
_deftext("confirm_title", G_QUESTIONS, "html", "راجع بياناتك قبل التأكيد", cap=True)
_deftext("submitted_text", G_QUESTIONS, "html", "تم استلام طلبك ✅\nهيتم مراجعته من الإدارة وهنبلغك بالنتيجة ❤️‍🔥")
_deftext("accepted_text", G_QUESTIONS, "html", "تم قبول حجزك ✅\nشكراً ليك ❤️‍🔥")

# ── pack names ──
_deftext("pack_small_name", G_PACKS, "plain", "الباك الصغير")
_deftext("pack_small_short", G_PACKS, "plain", "الصغير")
_deftext("pack_glasses_name", G_PACKS, "plain", 'الباك المتوسط "نظارة"')
_deftext("pack_glasses_short", G_PACKS, "plain", "المتوسط (نظارة)")
_deftext("pack_cap_name", G_PACKS, "plain", 'الباك المتوسط "كاب"')
_deftext("pack_cap_short", G_PACKS, "plain", "المتوسط (كاب)")
_deftext("pack_large_name", G_PACKS, "plain", "الباك الكبير")
_deftext("pack_large_short", G_PACKS, "plain", "الكبير")
_deftext("pack_line", G_PACKS, "html", "{emoji} الباك: {name} — {price}ج", "emoji name price", cap=True)

# ── rejection reasons ──
_deftext("reject_blur_btn", G_REJECT, "plain", "📷 الصورة مش واضحة")
_deftext("reject_blur_text", G_REJECT, "plain", "الصورة اللي بعتها مش واضحة")
_deftext("reject_amount_btn", G_REJECT, "plain", "💰 المبلغ ناقص")
_deftext("reject_amount_text", G_REJECT, "plain", "المبلغ المحوّل أقل من المطلوب")
_deftext("reject_notfound_btn", G_REJECT, "plain", "🔎 التحويل مش ظاهر")
_deftext("reject_notfound_text", G_REJECT, "plain", "معرفناش نلاقي التحويل بالصورة دي")
_deftext("reject_final_btn", G_REJECT, "plain", "🚫 رفض نهائي")
_deftext("reject_final_text", G_REJECT, "plain", "تم رفض الطلب")

# ── receipt, status ──
_deftext("fields", G_STATUS, "html",
         "👤 الاسم: {name}\n✈️ اليوزر: {username}\n📱 رقم التليفون: {phone}\n{item_emoji} الطلب: {item}\n📏 المقاس: {size}",
         "name username phone item_emoji item size", cap=True)
_deftext("receipt", G_STATUS, "html", "🧾 <b>{title}</b>\n━━━━━━━━━━━━━━\n{fields}\n━━━━━━━━━━━━━━", "title fields", cap=True)
_deftext("receipt_title", G_STATUS, "html", "طلب الحجز #{id}", "id", cap=True)
_deftext("status_pending", G_STATUS, "plain", "⏳ قيد المراجعة", cap=True)
_deftext("status_accepted", G_STATUS, "plain", "✅ تم القبول", cap=True)
_deftext("status_rejected", G_STATUS, "plain", "❌ مرفوض", cap=True)
_deftext("status_short_pending", G_STATUS, "plain", "⏳ قيد المراجعة", cap=True)
_deftext("status_short_accepted", G_STATUS, "plain", "✅ مقبول", cap=True)
_deftext("status_short_rejected", G_STATUS, "plain", "❌ مرفوض", cap=True)
_deftext("status_none", G_STATUS, "html", "مفيش طلبات متسجلة بإسمك لسه 🤷")
_deftext("status_title", G_STATUS, "html", "🔎 <b>حالة طلباتك</b>\n━━━━━━━━━━━━━━")
_deftext("status_block", G_STATUS, "html", "🧾 <b>طلب #{id}</b> — {item_emoji} {item} / {size}{pack}\n{status}\n🕒 {time}",
         "id item_emoji item size pack status time")
_deftext("reject_msg", G_STATUS, "html", "❌ طلبك #{id} اترفض\nالسبب: {reason}", "id reason")
_deftext("reject_resend_hint", G_STATUS, "html", "مش لازم تعبّي البيانات من الأول — ابعت صورة جديدة بس 👇")
_deftext("reject_final_hint", G_STATUS, "html", "لو فاكر إن في غلط تواصل معانا.")
_deftext("edit_label_name", G_STATUS, "plain", "الاسم")
_deftext("edit_label_username", G_STATUS, "plain", "اليوزر")
_deftext("edit_label_phone", G_STATUS, "plain", "الرقم")
_deftext("edit_label_item", G_STATUS, "plain", "الطلب")
_deftext("edit_label_size", G_STATUS, "plain", "المقاس")
_deftext("edit_label_pack", G_STATUS, "plain", "الباك")
_deftext("edit_label_photo", G_STATUS, "plain", "الصورة")

# ── pop-ups and warnings the student sees ──
_deftext("popup_unavailable", G_ERRORS, "plain", "مش متاح دلوقتي")
_deftext("popup_closed", G_ERRORS, "plain", "الحجز مقفول دلوقتي 🔒")
_deftext("popup_session", G_ERRORS, "plain", "الجلسة انتهت، ابعت /start من جديد 🙏")
_deftext("popup_old_question", G_ERRORS, "plain", "السؤال ده قديم")
_deftext("popup_size_full", G_ERRORS, "plain", "المقاس ده خلص ❌ اختار مقاس تاني")
_deftext("popup_username_bad", G_ERRORS, "plain", "اليوزر ده مش مقبول، اكتبه بإيدك 🙏")
_deftext("popup_closed_saved", G_ERRORS, "plain", "الحجز اتقفل 🔒 بياناتك محفوظة وهنبلغكم لما يفتح.")
_deftext("popup_dup_phone", G_ERRORS, "plain", "الرقم ده عليه طلب مسجل بالفعل (#{id}) 🙏 لو محتاج تعدّل كلّم الإدارة.", "id")
_deftext("popup_dup_photo", G_ERRORS, "plain", "الصورة دي اتبعتت قبل كده 🙏 ابعت صورة التحويل الخاصة بيك.")
_deftext("popup_save_error", G_ERRORS, "plain", "حصلت مشكلة وإحنا بنسجل بياناتك، جرب تاني كمان شوية 🙏")
_deftext("warn_use_buttons", G_ERRORS, "html", "اختار من الأزرار اللي تحت 👇")
_deftext("warn_name", G_ERRORS, "html", "ابعت اسمك الكامل (على الأقل اسمك واسم أبوك) 🙏")
_deftext("warn_username", G_ERRORS, "html", "اليوزر مش مظبوط 🙏\nلازم يبقى حروف إنجليزي وأرقام و _ (من 5 لـ 32 حرف). ابعته تاني.")
_deftext("warn_phone", G_ERRORS, "html", "الرقم مش مظبوط 🙏 ابعته تاني (أرقام بس).")
_deftext("warn_dup_phone", G_ERRORS, "html", "الرقم ده عليه طلب مسجل بالفعل (#{id}) 🙏\nلو محتاج تعدّل أو تحجز حاجة تانية كلّم الإدارة.", "id")
_deftext("warn_photo_only", G_ERRORS, "html", "الصورة بس هي المقبولة هنا 🙏 ابعت صورة/سكرين شوت التحويل.")
_deftext("warn_press_above", G_ERRORS, "html", "اضغط على أحد الأزرار اللي فوق 👆")
_deftext("warn_dup_photo_resend", G_ERRORS, "html", "الصورة دي اتبعتت قبل كده 🙏 ابعت صورة التحويل الجديدة الخاصة بيك.")
_deftext("warn_dup_photo", G_ERRORS, "html", "الصورة دي اتبعتت قبل كده في طلب تاني 🙏\nابعت صورة التحويل الخاصة بيك.")
_deftext("warn_image_not_needed", G_ERRORS, "html", "الصورة مش مطلوبة دلوقتي، جاوب على السؤال اللي فوق 🙏")
_deftext("warn_answer_above", G_ERRORS, "html", "جاوب على السؤال اللي فوق 🙏")
_deftext("resend_not_needed", G_ERRORS, "html", "الطلب ده مش محتاج صورة جديدة دلوقتي.")
_deftext("resend_done", G_ERRORS, "html", "✅ وصلتنا الصورة الجديدة لطلب #{id}\nهنراجعها ونبلغك ❤️‍🔥", "id")

# ── corrections after submitting ──
_deftext("edit_value_pack", G_EDITREQ, "html", "{emoji} {name} — {price}ج", "emoji name price")
_deftext("editpick", G_EDITREQ, "html", "✏️ <b>تعديل طلب #{id}</b>\n━━━━━━━━━━━━━━\n{fields}\n━━━━━━━━━━━━━━\nاختار اللي عايز تعدله 👇", "id fields")
_deftext("edit_in_form", G_EDITREQ, "html", "إنت في نص تعبئة الحجز 🙏 كمّله الأول، أو ابعت /start عشان تبدأ من جديد.")
_deftext("edit_none", G_EDITREQ, "html", "مفيش طلب تقدر تعدّله دلوقتي 🤷\nالتعديل متاح للطلبات اللي قيد المراجعة أو المقبولة.")
_deftext("edit_which", G_EDITREQ, "html", "✏️ <b>أنهي طلب عايز تعدّله؟</b>")
_deftext("edit_head", G_EDITREQ, "html", "✏️ <b>تعديل {label} — طلب #{id}</b>", "label id")
_deftext("edit_current", G_EDITREQ, "html", "الحالي: {value}", "value")
_deftext("edit_ask_new", G_EDITREQ, "html", "ابعت القيمة الجديدة 👇")
_deftext("edit_err_gone", G_EDITREQ, "plain", "التعديل مش متاح دلوقتي")
_deftext("edit_err_limit", G_EDITREQ, "plain", "وصلت للحد الأقصى من التعديلات، كلّم الإدارة 🙏")
_deftext("edit_err_same", G_EDITREQ, "plain", "دي نفس القيمة الحالية 🙏")
_deftext("edit_err_full", G_EDITREQ, "plain", "ده خلص ❌ اختار حاجة تانية")
_deftext("edit_err_dup_phone", G_EDITREQ, "plain", "الرقم ده عليه طلب تاني مسجل 🙏 كلّم الإدارة.")
_deftext("edit_err_dup_photo", G_EDITREQ, "plain", "الصورة دي اتبعتت قبل كده 🙏 ابعت صورة التحويل الخاصة بيك.")
_deftext("edit_err_error", G_EDITREQ, "plain", "حصلت مشكلة وإحنا بنسجل التعديل، جرب تاني كمان شوية 🙏")
_deftext("edit_done", G_EDITREQ, "html", "✅ تم تعديل {label} في طلب #{id}\nالإدارة اتبلغت بالتعديل ❤️‍🔥", "label id")

# ── admin cards, group post, decisions ──
_deftext("admin_card", G_ADMINCARD, "html",
         '{title} #{id}\n━━━━━━━━━━━━━━\n{fields}\n━━━━━━━━━━━━━━\n🆔 <a href="tg://user?id={user_id}">{full_name}</a>{acct}\n🕒 {time}',
         "title id fields user_id full_name acct time", cap=True)
_deftext("admin_card_edited", G_ADMINCARD, "html", "✏️ اتعدل {n} مرة", "n", cap=True)
_deftext("decision_accepted", G_ADMINCARD, "html", "✅ تم القبول بواسطة {who} — {time}", "who time", cap=True)
_deftext("decision_rejected", G_ADMINCARD, "html", "❌ تم الرفض بواسطة {who} — {time}\nالسبب: {reason}", "who time reason", cap=True)
_deftext("title_resubmitted", G_ADMINCARD, "html", "🔁 <b>صورة جديدة لطلب</b>", cap=True)
_deftext("title_new", G_ADMINCARD, "html", "📥 <b>طلب حجز جديد</b>", cap=True)
_deftext("title_accepted_post", G_ADMINCARD, "html", "✅ <b>حجز مقبول</b>", cap=True)
_deftext("title_admin_card", G_ADMINCARD, "html", "📥 <b>طلب حجز</b>", cap=True)
_deftext("title_pending", G_ADMINCARD, "html", "📥 <b>طلب حجز معلق</b>", cap=True)
_deftext("title_search", G_ADMINCARD, "html", "🔎 <b>طلب</b>", cap=True)
_deftext("dup_before", G_ADMINCARD, "plain", "قبل كده", cap=True)
_deftext("dup_after", G_ADMINCARD, "plain", "بعد كده", cap=True)
_deftext("dup_title", G_ADMINCARD, "html", "⚠️ <b>نفس صورة التحويل دي اتبعتت من شخص تاني:</b>", cap=True)
_deftext("dup_line", G_ADMINCARD, "html", "{head} — {status} — اتبعتت {when}", "head status when", cap=True)
_deftext("dup_line_full", G_ADMINCARD, "html", "{head}\n   📱 {phone}\n   {status} · {time} · اتبعتت {when}", "head phone status time when")
_deftext("more_n", G_ADMINCARD, "plain", "… و{n} كمان", "n", cap=True)
_deftext("more_n_pointer", G_ADMINCARD, "plain", "… و{n} كمان — التفاصيل في الرسالة اللي تحت 👇", "n", cap=True)
_deftext("dup_detail_title", G_ADMINCARD, "html", "⚠️ <b>طلب #{id} — نفس صورة التحويل اتبعتت من {count} شخص:</b>", "id count")
_deftext("popup_denied", G_ADMINCARD, "plain", "مش مسموحلك تعمل كده")
_deftext("popup_no_request", G_ADMINCARD, "plain", "الطلب ده مش موجود")
_deftext("popup_decided", G_ADMINCARD, "plain", "الطلب ده اتقرر فيه بالفعل ({status})", "status")
_deftext("popup_group_fail", G_ADMINCARD, "plain", "معرفتش أبعت للجروب — اتأكد إن البوت فيه وجرب تاني")
_deftext("popup_done", G_ADMINCARD, "plain", "تم ✅")
_deftext("edit_notice_photo", G_ADMINCARD, "html", "⬅️ قبل / ➡️ بعد: الصورتين تحت 👇")
_deftext("edit_notice_values", G_ADMINCARD, "html", "⬅️ قبل: {before}\n➡️ بعد: {after}", "before after")
_deftext("edit_notice", G_ADMINCARD, "html",
         '✏️ <b>تعديل على طلب #{id}</b> (تعديل رقم {n})\n━━━━━━━━━━━━━━\n👤 {name}\n🆔 <a href="tg://user?id={user_id}">{full_name}</a>{acct}\n📌 الحالة: {status}\n📝 الحقل: <b>{label}</b>\n{body}\n━━━━━━━━━━━━━━\n🕒 {time}',
         "id n name user_id full_name acct status label body time")
_deftext("edit_before", G_ADMINCARD, "html", "⬅️ قبل", cap=True)
_deftext("edit_after", G_ADMINCARD, "html", "➡️ بعد", cap=True)
_deftext("edit_photo_caption", G_ADMINCARD, "html", "{label} — طلب #{id}", "label id", cap=True)

# ── replies to admin commands ──
_deftext("word_open", G_ADMINCMD, "plain", "مفتوح 🔓")
_deftext("word_closed", G_ADMINCMD, "plain", "مقفول 🔒")
_deftext("word_not_yet", G_ADMINCMD, "plain", "لسه")
_deftext("word_accepted", G_ADMINCMD, "plain", "مقبول")
_deftext("word_rejected", G_ADMINCMD, "plain", "مرفوض")
_deftext("pending_none", G_ADMINCMD, "plain", "مفيش طلبات معلقة ✅")
_deftext("pending_more", G_ADMINCMD, "plain", "فيه {n} طلب كمان — خلّص دول وابعت /pending تاني.", "n")
_deftext("stats", G_ADMINCMD, "plain",
         "👥 المستخدمين: {users}\n📋 الطلبات: {apps} — معلق {pending} · مقبول {accepted} · مرفوض {rejected}\n✍️ استمارات لسه بتتملي: {drafts}\n🗄 آخر نسخة احتياطية: {last_backup}",
         "users apps pending accepted rejected drafts last_backup")
_deftext("stats_paused", G_ADMINCMD, "plain", "⚠️ النسخ الاحتياطي واقف — الاستعادة فشلت (/restore)")
_deftext("summary_title", G_ADMINCMD, "html", "📊 <b>ملخص الطلبات</b>")
_deftext("summary_users", G_ADMINCMD, "html", "👥 المستخدمين: {n}", "n")
_deftext("summary_apps", G_ADMINCMD, "html", "📋 الطلبات: {total} — ⏳ {pending} · ✅ {accepted} · ❌ {rejected}", "total pending accepted rejected")
_deftext("summary_booking", G_ADMINCMD, "html", "🚪 الحجز: {state}", "state")
_deftext("summary_item", G_ADMINCMD, "html", "{emoji} <b>{item}</b> — {total}", "emoji item total")
_deftext("summary_size_row", G_ADMINCMD, "html", "{size}: {count}{limit}  (✅ {acc} · ⏳ {pen})", "size count limit acc pen")
_deftext("summary_packs_title", G_ADMINCMD, "html", "🎁 <b>الباكات</b> (معلق + مقبول)")
_deftext("summary_pack_row", G_ADMINCMD, "html", "{emoji} {short}: {count}  ({money}ج)", "emoji short count money")
_deftext("summary_money", G_ADMINCMD, "html", "💰 إجمالي الباكات: {money}ج", "money")
_deftext("export_usage", G_ADMINCMD, "plain", "استخدم: /export  أو  /export accepted  أو  pending  أو  rejected")
_deftext("export_caption", G_ADMINCMD, "plain", "📄 {n} طلب", "n")
_deftext("closed_msg", G_ADMINCMD, "plain", "🔒 الحجز اتقفل. اللي في نص الاستمارة بياناته محفوظة وهيكمل لما يفتح.")
_deftext("opened_msg", G_ADMINCMD, "plain", "🔓 الحجز اتفتح.")
_deftext("limits_none", G_ADMINCMD, "plain", "مفيش حدود متظبطة.")
_deftext("limits_row", G_ADMINCMD, "plain", "{emoji} {item} {size}: {taken}/{limit}", "emoji item size taken limit")
_deftext("limit_help", G_ADMINCMD, "plain",
         "📦 الحدود الحالية (محجوز/الحد):\n{limits}\n\nلتحديد حد: /limit هودي L 30\nلإلغاء الحد: /limit هودي L off", "limits")
_deftext("limit_syntax", G_ADMINCMD, "plain", "الصيغة: /limit هودي L 30   أو   /limit هودي L off")
_deftext("limit_bad_item", G_ADMINCMD, "plain", "الطلب لازم يكون {items} والمقاس {sizes}.", "items sizes")
_deftext("limit_removed", G_ADMINCMD, "plain", "✅ اتلغى حد {item} {size}.", "item size")
_deftext("limit_set", G_ADMINCMD, "plain", "✅ حد {item} {size} = {limit} (محجوز دلوقتي {taken}).", "item size limit taken")
_deftext("limit_bad_number", G_ADMINCMD, "plain", "الرقم لازم يكون عدد صحيح أو off.")
_deftext("backup_paused", G_ADMINCMD, "plain", "⚠️ النسخ الاحتياطي واقف لأن آخر استعادة فشلت. جرب /restore الأول.")
_deftext("backup_done", G_ADMINCMD, "plain", "تم رفع نسخة احتياطية ✅")
_deftext("backup_failed", G_ADMINCMD, "plain", "❌ فشل رفع النسخة — شوف الـ logs.")
_deftext("restore_done", G_ADMINCMD, "plain", "تمت الاستعادة ✅ ({users} مستخدم · {apps} طلب)", "users apps")
_deftext("restore_none", G_ADMINCMD, "plain", "مفيش نسخة احتياطية متثبتة في جروب التخزين.")
_deftext("restore_not_configured", G_ADMINCMD, "plain", "STORAGE_GROUP_ID مش متظبط.")
_deftext("restore_failed", G_ADMINCMD, "plain", "❌ {result}", "result")
_deftext("welcome_pic_hint", G_ADMINCMD, "plain", "ابعت الصورة الأول، وبعدين اعمل ريبلاي عليها بـ /setwelcome")
_deftext("welcome_pic_set", G_ADMINCMD, "plain", "✅ الصورة دي هتظهر قبل رسالة الترحيب.")
_deftext("welcome_pic_cleared", G_ADMINCMD, "plain", "✅ اتشالت صورة الترحيب.")
_deftext("search_help", G_ADMINCMD, "plain",
         "🔎 البحث:\n/search رقم الطلب  (مثال: /search 12)\n/search الاسم\n/search رقم التليفون\n/search @اليوزر\n/search ID التليجرام")
_deftext("search_none", G_ADMINCMD, "plain", "مفيش نتايج 🤷")
_deftext("search_found", G_ADMINCMD, "plain", "🔎 لقيت {n} نتيجة", "n")
_deftext("search_found_more", G_ADMINCMD, "plain", "🔎 لقيت {n} نتيجة — هعرض أول {max}", "n max")
_deftext("search_rest_title", G_ADMINCMD, "html", "باقي النتايج (دوّر برقم الطلب عشان تشوف الكارت):")
_deftext("search_row", G_ADMINCMD, "html", "• #{id} — {name} — {status}", "id name status")
_deftext("search_more", G_ADMINCMD, "html", "… و{n} كمان — دوّر بكلمة أدق", "n")
_deftext("retry_sent", G_ADMINCMD, "plain", "🔁 اتبعت تاني: {apps} طلب · {edits} تعديل", "apps edits")
_deftext("retry_left", G_ADMINCMD, "plain", "⚠️ لسه واصلش: {apps} طلب · {edits} تعديل — اتأكد إن كل أدمن داس /start للبوت.", "apps edits")
_deftext("retry_none", G_ADMINCMD, "plain", "✅ مفيش حاجة معلقة.")

# ── Excel file ──
_deftext("excel_caption", G_EXCEL, "plain", "📊 {n} طلب مقبول", "n")
_deftext("excel_none", G_EXCEL, "plain", "مفيش طلبات مقبولة لسه.")
_deftext("excel_no_lib", G_EXCEL, "plain", "محتاج مكتبة openpyxl على السيرفر: ضيفها في requirements.txt (أو pip install openpyxl).")
_deftext("excel_sheet_list", G_EXCEL, "plain", "المقبولين")
_deftext("excel_sheet_summary", G_EXCEL, "plain", "الملخص")
_deftext("excel_title", G_EXCEL, "plain", "ملخص الحجوزات المقبولة")
_deftext("excel_total_apps", G_EXCEL, "plain", "عدد الطلبات المقبولة")
_deftext("excel_total_money", G_EXCEL, "plain", "إجمالي الباكات (ج)")
_deftext("excel_total", G_EXCEL, "plain", "الإجمالي")
_deftext("excel_count", G_EXCEL, "plain", "العدد")
_deftext("excel_price", G_EXCEL, "plain", "السعر")
_deftext("excel_sizes_title", G_EXCEL, "plain", "الطلبات حسب المقاس")
_deftext("excel_packs_title", G_EXCEL, "plain", "الباكات")

# ── alerts to the admins ──
_deftext("alert_backup_selfcheck", G_ALERTS, "plain", "⚠️ النسخة الاحتياطية اتبنت بس فشلت في الفحص الذاتي ومترفعتش:\n{e}", "e")
_deftext("alert_backup_fail", G_ALERTS, "plain", "⚠️ النسخ الاحتياطي فشل {streak} مرات ورا بعض:\n{e}\nاتأكد إن البوت أدمن في جروب التخزين.", "streak e")
_deftext("alert_pin_fail", G_ALERTS, "plain",
         "⚠️ البوت رفع النسخة الاحتياطية بس معرفش يثبّتها في جروب التخزين.\nخلّيه أدمن وعنده صلاحية تثبيت الرسائل، وإلا الاستعادة بعد الريستارت مش هتلاقيها.")
_deftext("reminder_title", G_ALERTS, "plain", "⏰ {n} طلب لسه معلق من أكتر من {hours} ساعة:", "n hours")
_deftext("reminder_row", G_ALERTS, "plain", "#{id} — {name} ({time})", "id name time")
_deftext("reminder_footer", G_ALERTS, "plain", "ابعت /pending عشان تراجعهم.")
_deftext("startup_restore_failed", G_ALERTS, "plain", "⚠️ الاستعادة من جروب التخزين فشلت:\n{result}\nالنسخ الاحتياطي واقف لحد ما /restore تنجح.", "result")

# ── the "/" command menu ──
for _k, _d in (("start", "ابدأ الحجز"), ("status", "حالة طلبي"), ("edit_request", "طلب تعديل على حجزك"),
               ("pending", "الطلبات المعلقة"), ("summary", "ملخص الطلبات والمقاسات"), ("stats", "أرقام سريعة"),
               ("export", "تصدير الطلبات CSV"), ("open", "فتح الحجز"), ("close", "قفل الحجز"), ("limit", "حد المقاسات"),
               ("backup", "نسخة احتياطية الآن"), ("restore", "استعادة"), ("setwelcome", "صورة الترحيب (ريبلاي على صورة)"),
               ("clearwelcome", "شيل صورة الترحيب"), ("search", "بحث برقم الطلب / الاسم / الرقم / اليوزر"),
               ("retry", "إعادة إرسال الإشعارات الفاشلة"), ("texts", "تعديل نصوص البوت ✍️"),
               ("excel", "ملف Excel بالطلبات المقبولة"),
               ("health", "حالة البوت"), ("intro", "إعداد ومعاينة إنترو ASCII")):
    _deftext(f"cmd_{_k}", G_MENU, "plain", _d)

# ── CSV column names ──
for _i, _d in enumerate(("رقم الطلب", "الحالة", "تاريخ الطلب", "الاسم", "اليوزر", "رقم التليفون", "الطلب", "المقاس", "الباك",
                         "سعر الباك", "ID التليجرام", "يوزر الحساب", "اتقرر بواسطة", "تاريخ القرار", "سبب الرفض",
                         "مرات إعادة الإرسال")):
    _deftext(f"csv_h{_i}", G_CSV, "plain", _d)
_deftext("csv_status_pending", G_CSV, "plain", "قيد المراجعة")
_deftext("csv_status_accepted", G_CSV, "plain", "مقبول")
_deftext("csv_status_rejected", G_CSV, "plain", "مرفوض")
NO_PREVIEW = LinkPreviewOptions(is_disabled=True)
LINE = "━━━━━━━━━━━━━━"

_DIGITS = str.maketrans("٠١٢٣٤٥٦٧٨٩۰۱۲۳۴۵۶۷۸۹", "01234567890123456789")


# ── Small helpers ─────────────────────────────────────────────────────────────
def _esc(value) -> str:
    return html.escape(str(value), quote=False)


def _now_iso() -> str:
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


def _fmt_time(iso) -> str:
    try:
        return datetime.fromisoformat(iso).astimezone(TZ).strftime("%d/%m/%Y %H:%M")
    except Exception:
        return iso or "-"


def _progress(step: str) -> str:
    n, total = QUESTION_STEPS.index(step) + 1, len(QUESTION_STEPS)
    return T('progress', n=n, total=total, bar='▰' * n + '▱' * (total - n))


def _item_label(item: str) -> str:
    return f"{ITEM_EMOJI.get(item, '🧥')} {item}"


def _pack_label(key: str) -> str:
    p = PACKS[key]
    return T('pack_btn', emoji=p['emoji'], short=p['short'], price=p['price'])


def _pack_line(data: dict) -> str:
    p = PACKS.get(data.get("pack"))
    return ("\n" + T('pack_line', emoji=p['emoji'], name=_esc(p['name']), price=p['price'])) if p else ""


def _fields_html(data: dict) -> str:
    return (
        T('fields', name=_esc(data['name']), username=_esc(data['username']), phone=_esc(data['phone']), item_emoji=ITEM_EMOJI.get(data['item'], '🧥'), item=_esc(data['item']), size=_esc(data['size'])) + _pack_line(data)
    )


def _status_line(rec: dict) -> str:
    if rec["status"] == "pending":
        return T('status_pending')
    if rec["status"] == "accepted":
        return T('status_accepted')
    reason = rec.get("reject_reason")
    return T('status_rejected') + (f" — {_esc(reason)}" if reason else "")


def _receipt(data: dict, title: str, status_line: str = "") -> str:
    out = T('receipt', title=title, fields=_fields_html(data))
    return f"{out}\n{status_line}" if status_line else out


def _back_row(step: str):
    return [InlineKeyboardButton(T('back_btn'), callback_data=f"back:{step}")]


def _kb_back(step: str, extra_rows=()) -> InlineKeyboardMarkup:
    return InlineKeyboardMarkup([*extra_rows, _back_row(step)])


def _kb_choices(step: str, labels: list, per_row: int = 0) -> InlineKeyboardMarkup:
    btns = [InlineKeyboardButton(lab, callback_data=f"pick:{step}:{i}") for i, lab in enumerate(labels)]
    per_row = per_row or len(btns)
    return InlineKeyboardMarkup([btns[i:i + per_row] for i in range(0, len(btns), per_row)] + [_back_row(step)])


# ── Validation ────────────────────────────────────────────────────────────────
def clean_name(text: str):
    name = re.sub(r"\s+", " ", text).strip()
    if len(name) > 100 or len(name.split()) < MIN_NAME_WORDS or len(name) < 3:
        return None
    return name


def clean_username(text: str):
    t = text.strip()
    t = re.sub(r"^(https?://)?(www\.)?t\.me/", "", t, flags=re.I).lstrip("@").strip()
    if re.fullmatch(r"[A-Za-z][A-Za-z0-9_]{4,31}", t):
        return f"@{t}"
    return None


def clean_phone(text: str):
    t = text.translate(_DIGITS)
    t = re.sub(r"[\s\-().]", "", t)
    if re.fullmatch(r"\+?\d{8,15}", t):
        return t
    return None


# ── Data (users, applications, drafts, settings) ──────────────────────────────
# DATA = {"users": {"<tg id>": {...}}, "applications": {"<app id>": {...}}, "next_app_id": int,
#         "drafts": {"<tg id>": {...half-finished form...}}, "settings": {"open": bool, "limits": {...}, ...}}
# Every record carries "updated_at" (UTC ISO) — it decides which copy wins when a backup is merged in.
APP_STATUSES = ("pending", "accepted", "rejected")


class _BadBackup(Exception):
    """A data file / backup that must not be used (damaged, incomplete, or from a newer version)."""


_APP_REQUIRED = ("id", "user_id", "status", "created_at", "name", "item", "size")


def _valid_data(d) -> bool:
    return (
        isinstance(d, dict)
        and isinstance(d.get("users"), dict)
        and isinstance(d.get("applications"), dict)
        and isinstance(d.get("next_app_id"), int)
        and isinstance(d.get("drafts", {}), dict)
        and isinstance(d.get("settings", {}), dict)
        and all(isinstance(a, dict) and a.get("status") in APP_STATUSES and all(k in a for k in _APP_REQUIRED)
                and str(a["id"]) == str(k) for k, a in d["applications"].items())
        and all(isinstance(u, dict) for u in d["users"].values())
    )


def _check_version(d: dict) -> None:
    """Refuses data written by a NEWER version of the bot — loading it could silently drop what it doesn't know."""
    v = d.get("schema_version", 0)
    if isinstance(v, bool) or not isinstance(v, int) or v < 0:
        raise _BadBackup(f"invalid schema_version {v!r}")
    if v > SCHEMA_VERSION:
        raise _BadBackup(f"written by a newer version of the bot (schema {v}; this version understands up to {SCHEMA_VERSION})")


def _migrate(d: dict) -> dict:
    """Brings older data up to SCHEMA_VERSION (in place). Add one `if v < N:` step per future layout change."""
    v = d.get("schema_version", 0)
    if v < 1:                      # 0 = written before versioning existed
        d.setdefault("drafts", {})
        d.setdefault("settings", {})
        d["schema_version"] = 1
    return d


def _load_json_file(path: str, default):
    try:
        with open(path, encoding="utf-8") as f:
            return json.load(f)
    except FileNotFoundError:
        return default
    except Exception as e:
        # Unreadable file: keep it for inspection instead of silently overwriting it.
        bad = f"{path}.corrupt-{int(time.time())}"
        try:
            os.replace(path, bad)
        except OSError:
            bad = "(could not move it)"
        log.error("Couldn't read %s (%s) — moved to %s, starting empty.", path, e, bad)
        return default


def _empty_data() -> dict:
    return {"schema_version": SCHEMA_VERSION, "users": {}, "applications": {}, "next_app_id": 1, "drafts": {}, "settings": {}}


def _read_data_candidate(path: str):
    """-> (data, None) when usable, (None, None) when the file doesn't exist, (None, reason) when it must be rejected."""
    try:
        with open(path, encoding="utf-8") as f:
            d = json.load(f)
    except FileNotFoundError:
        return None, None
    except Exception as e:
        return None, f"unreadable or cut off ({e})"
    if not isinstance(d, dict):
        return None, "not a JSON object"
    try:
        _check_version(d)
        d = _migrate(d)
    except _BadBackup as e:
        return None, str(e)
    if not _valid_data(d):
        return None, "wrong or incomplete structure"
    return d, None


def _load_data_file() -> dict:
    """The data file; if it's damaged, the previous good copy (.bak); else empty (the storage-group backup then restores it).
    A rejected file is kept (renamed .corrupt-…) for inspection, never overwritten."""
    for path in (DATA_FILE, DATA_FILE + ".bak"):
        d, problem = _read_data_candidate(path)
        if d is not None:
            if path != DATA_FILE:
                log.error("%s was unusable — using the previous good copy %s", DATA_FILE, path)
            return d
        if problem:
            bad = f"{path}.corrupt-{int(time.time())}"
            try:
                os.replace(path, bad)
            except OSError:
                bad = "(could not move it)"
            log.error("Rejected %s: %s — moved to %s", path, problem, bad)
    return _empty_data()


for _stale in glob.glob(f"{DATA_FILE}.*tmp") + glob.glob(f"{BACKUP_STATE_FILE}.*tmp"):    # leftovers of an interrupted write
    try:
        os.remove(_stale)
    except OSError:
        pass

DATA: dict = _load_data_file()
DATA.setdefault("drafts", {})
DATA.setdefault("settings", {})
DATA["schema_version"] = SCHEMA_VERSION
DATA["next_app_id"] = max(DATA["next_app_id"], max((int(k) for k in DATA["applications"] if str(k).isdigit()), default=0) + 1)
BACKUP_STATE: dict = _load_json_file(BACKUP_STATE_FILE, {})
if not isinstance(BACKUP_STATE, dict):
    BACKUP_STATE = {}

_save_lock = asyncio.Lock()
_dirty = False               # something changed that isn't on disk yet (half-finished forms: written in batches)


def mark_dirty() -> None:
    global _dirty
    _dirty = True


def _fsync_dir(folder: str) -> None:
    try:
        fd = os.open(folder, os.O_RDONLY)
    except OSError:
        return                       # not supported here (e.g. Windows) — the file itself was already fsynced
    try:
        os.fsync(fd)
    except OSError:
        pass
    finally:
        os.close(fd)


def _atomic_write(path: str, text: str, keep_backup: bool = False) -> None:
    """Writes to a temporary file in the same folder, flushes it to disk, then swaps it in with os.replace — a crash or a
    full disk can never leave a half-written file. keep_backup: the file being replaced is first kept as <path>.bak
    (itself written atomically), so there is always one previous good copy."""
    path = os.path.abspath(path)
    folder = os.path.dirname(path)
    os.makedirs(folder, exist_ok=True)
    tmp = f"{path}.{os.getpid()}.tmp"
    try:
        with open(tmp, "w", encoding="utf-8") as f:
            f.write(text)
            f.flush()
            os.fsync(f.fileno())
        if keep_backup and os.path.exists(path):
            try:
                shutil.copyfile(path, f"{path}.bak.{os.getpid()}.tmp")
                os.replace(f"{path}.bak.{os.getpid()}.tmp", f"{path}.bak")
            except OSError as e:
                log.warning("Couldn't refresh %s.bak: %s", path, e)
                try:
                    os.remove(f"{path}.bak.{os.getpid()}.tmp")
                except OSError:
                    pass
        os.replace(tmp, path)
    except BaseException:
        try:
            os.remove(tmp)
        except OSError:
            pass
        raise
    _fsync_dir(folder)               # make the rename itself durable


async def save_data() -> None:
    """The snapshot is taken INSIDE the lock, so when several saves queue up the last one to write is always
    the newest — an older snapshot can never overwrite a newer one."""
    global _dirty
    async with _save_lock:
        _dirty = False
        text = json.dumps(DATA, ensure_ascii=False)
        try:
            await asyncio.to_thread(_atomic_write, DATA_FILE, text, True)
        except Exception:
            _dirty = True
            raise


async def save_backup_state() -> None:
    async with _save_lock:
        text = json.dumps(BACKUP_STATE, ensure_ascii=False)
        await asyncio.to_thread(_atomic_write, BACKUP_STATE_FILE, text)


def touch_user(user) -> bool:
    """Records/refreshes a user. Returns True when something worth saving changed (a new user, or a
    new name/username) — plain activity only moves last_seen in memory, so it doesn't cause a backup."""
    uid = str(user.id)
    now = _now_iso()
    rec = DATA["users"].get(uid)
    if rec is None:
        DATA["users"][uid] = {"id": user.id, "username": user.username, "full_name": user.full_name,
                              "first_seen": now, "last_seen": now, "updated_at": now}
        return True
    rec["last_seen"] = now
    if rec.get("username") != user.username or rec.get("full_name") != user.full_name:
        rec["username"], rec["full_name"], rec["updated_at"] = user.username, user.full_name, now
        return True
    return False


async def commit() -> None:
    """Save locally now, then ask for a backup (throttled — see backup_to_storage)."""
    await save_data()
    request_backup(urgent=True)


# ── Settings: open/closed, size limits, welcome picture ───────────────────────
def _booking_open() -> bool:
    return DATA["settings"].get("open", True)


def _set_setting(key: str, value) -> None:
    DATA["settings"][key] = value
    DATA["settings"]["updated_at"] = _now_iso()


def _limit_for(item: str, size: str):
    return (DATA["settings"].get("limits") or {}).get(f"{item}|{size}")


def _taken(item: str, size: str) -> int:
    return sum(1 for a in DATA["applications"].values()
               if a["status"] in ("pending", "accepted") and a.get("item") == item and a.get("size") == size)


def _is_full(item: str, size: str) -> bool:
    lim = _limit_for(item, size)
    return lim is not None and _taken(item, size) >= lim


def _find_dup_phone(phone: str):
    """An active (pending/accepted) application with this phone number, if any."""
    for a in DATA["applications"].values():
        if a["status"] in ("pending", "accepted") and a.get("phone") == phone:
            return a
    return None


def _find_dup_photo(unique_id: str):
    """Any application that already used this exact screenshot (Telegram's file_unique_id)."""
    for a in DATA["applications"].values():
        if a.get("photo_uid") == unique_id:
            return a
    return None


def _photo_matches(rec: dict) -> list:
    """Applications from OTHER people that carry the same screenshot (Telegram's file_unique_id), oldest first.
    The same student re-using their own file is not "another person"."""
    uid = rec.get("photo_uid")
    if not uid:
        return []
    return sorted((a for a in DATA["applications"].values()
                   if a.get("photo_uid") == uid and a["id"] != rec["id"] and a["user_id"] != rec["user_id"]),
                  key=lambda a: a["id"])


_STATUS_SHORT = _TextMap("status_short_", ("pending", "accepted", "rejected"))


def _dup_entry(a: dict, rec: dict, verbose: bool) -> str:
    who = _esc((a.get("name") or "")[:40])
    acct = f" (@{_esc(a['tg_username'])})" if a.get("tg_username") else ""
    when = T('dup_before') if a["id"] < rec["id"] else T('dup_after')
    head = f'• #{a["id"]} — <a href="tg://user?id={a["user_id"]}">{who}</a>{acct}'
    if not verbose:
        return T('dup_line', head=head, status=_STATUS_SHORT[a["status"]], when=when)
    return (T('dup_line_full', head=head, phone=_esc(a.get("phone") or "-"), status=_STATUS_SHORT[a["status"]], time=_fmt_time(a["created_at"]), when=when))


def _dup_photo_warning(rec: dict, n: int = WARN_MAX_PEOPLE, pointer: bool = False) -> str:
    """Text for the admin card: exactly WHO else sent this screenshot (name, account link, @username, application #,
    status). Names up to n people; the rest is a count (and a pointer to the reply under the card). Empty when
    nobody else did."""
    matches = _photo_matches(rec)
    if not WARN_DUPLICATE_PHOTO or not matches:
        return ""
    n = max(0, min(n, WARN_MAX_PEOPLE, len(matches)))
    lines = [_dup_entry(a, rec, False) for a in matches[:n]]
    if len(matches) > n:
        lines.append((T('more_n_pointer', n=len(matches) - n) if pointer else T('more_n', n=len(matches) - n)) + ("" if pointer else ""))
    return ("\n\n" + T('dup_title') + "\n") + "\n".join(lines)


def _dup_detail_message(rec: dict) -> str:
    """The full list (up to WARN_MAX_PEOPLE people, with phone numbers) — a plain message has room for it."""
    matches = _photo_matches(rec)
    body = "\n\n".join(_dup_entry(a, rec, True) for a in matches[:WARN_MAX_PEOPLE])
    extra = ("\n\n" + T('more_n', n=len(matches) - WARN_MAX_PEOPLE)) if len(matches) > WARN_MAX_PEOPLE else ""
    return (T('dup_detail_title', id=rec['id'], count=len(matches)) + f"\n\n{body}{extra}")


class BookingError(Exception):
    """closed | full | dup_phone | dup_photo — raised before anything is stored."""
    def __init__(self, code: str, info=None):
        super().__init__(code)
        self.code, self.info = code, info


async def create_application(user, form_data: dict) -> dict:
    """Adds a pending application and saves it. All the checks and the insert happen with NO await in between,
    so two students confirming at the same moment can't both take the last unit of a size or the same phone number.
    If saving fails nothing is left half-added."""
    if not _booking_open():
        raise BookingError("closed")
    if _is_full(form_data["item"], form_data["size"]):
        raise BookingError("full")
    if BLOCK_DUPLICATE_PHONE and (dup := _find_dup_phone(form_data["phone"])):
        raise BookingError("dup_phone", dup["id"])
    if BLOCK_DUPLICATE_PHOTO and form_data.get("photo_uid") and (dup := _find_dup_photo(form_data["photo_uid"])):
        raise BookingError("dup_photo", dup["id"])
    app_id = DATA["next_app_id"]
    now = _now_iso()
    rec = {
        "id": app_id, "user_id": user.id, "tg_username": user.username, "tg_full_name": user.full_name,
        **{k: form_data[k] for k in ("name", "username", "phone", "item", "size", "pack", "photo_kind", "photo_id")},
        "photo_uid": form_data.get("photo_uid"),
        "status": "pending", "created_at": now, "updated_at": now,
        "decided_by": None, "decided_at": None, "reject_key": None, "reject_reason": None, "can_resend": False,
        "resubmits": 0, "history": [], "admin_msgs": {}, "group_msg_id": None, "user_msg_id": None,
    }
    DATA["next_app_id"] = app_id + 1
    DATA["applications"][str(app_id)] = rec
    touch_user(user)
    DATA["users"][str(user.id)]["updated_at"] = now
    DATA["users"][str(user.id)]["last_application_id"] = app_id
    try:
        await commit()
    except Exception:
        DATA["applications"].pop(str(app_id), None)
        DATA["next_app_id"] = app_id
        raise
    return rec


# ── Storage-group backup (same design as the Quizician bot's storage backup) ──
# One zip (a single JSON member) uploaded to the storage group and PINNED with a marker caption. On startup
# the pinned message is read back — a bot can't scan a group's history, but it can always read the pin.
RESTORE_OK = True            # False after a restore that failed for a real reason -> backups are paused so a
                             # failed restore can never overwrite the good backup with empty data
_backup_pending = False      # something changed since the last successful upload
_backup_urgent = False       # ...and part of it is a real change (not only half-finished forms)
_data_gen = 0                # bumped on every request_backup(); lets a finished upload tell if more changed meanwhile
_urgent_gen = 0
_last_backup_at = -1e9       # monotonic time of the last upload attempt (throttle)
_last_backup_ok_iso = None
_last_hash = None
_backup_fail_streak = 0
_backup_wakeup = asyncio.Event()
_backup_lock = asyncio.Lock()    # one backup at a time, built AFTER the lock is taken -> uploads are always in order
_alert_last: dict = {}


def request_backup(urgent: bool = True) -> None:
    """urgent = a real change (application, decision, setting...). Not urgent = only a half-finished form moved,
    which is backed up on the slower DRAFT_BACKUP_MIN_INTERVAL so students typing don't flood the storage group."""
    global _backup_pending, _backup_urgent, _data_gen, _urgent_gen
    _backup_pending = True
    _data_gen += 1
    if urgent:
        _backup_urgent, _urgent_gen = True, _data_gen
        _backup_wakeup.set()


def _backup_filename() -> str:
    return f"semi_senior_backup_{datetime.now(timezone.utc).strftime('%Y%m%dT%H%M%SZ')}.zip"


def _build_backup_zip() -> bytes:
    """Two members: the data, and a manifest (schema version, SHA-256 of the data, record counts) used to verify it on restore.
    Fixed timestamps and no clock inside, so the same data always gives the same bytes (an unchanged backup is skipped)."""
    data_bytes = json.dumps(DATA, ensure_ascii=False, sort_keys=True).encode("utf-8")
    manifest = {
        "format": 1, "schema_version": SCHEMA_VERSION, "sha256": hashlib.sha256(data_bytes).hexdigest(),
        "users": len(DATA["users"]), "applications": len(DATA["applications"]), "drafts": len(DATA["drafts"]),
        "next_app_id": DATA["next_app_id"],
    }
    buf = BytesIO()
    with zipfile.ZipFile(buf, "w", zipfile.ZIP_DEFLATED) as zf:
        for name, payload in ((BACKUP_JSON_NAME, data_bytes),
                              (BACKUP_MANIFEST_NAME, json.dumps(manifest, sort_keys=True).encode("utf-8"))):
            zi = zipfile.ZipInfo(name, date_time=(2020, 1, 1, 0, 0, 0))
            zi.compress_type = zipfile.ZIP_DEFLATED
            zf.writestr(zi, payload)
    return buf.getvalue()


async def alert_admins(bot, kind: str, text: str, every: float = 6 * 3600) -> None:
    """DM the admins, at most once per `every` seconds per kind of alert."""
    now = time.monotonic()
    if now - _alert_last.get(kind, -1e9) < every:
        return
    _alert_last[kind] = now
    for admin_id in sorted(ADMIN_IDS):
        try:
            await bot.send_message(admin_id, text)
        except Exception:
            pass


async def backup_to_storage(context, force: bool = False, repair: bool = False) -> bool:
    """Uploads + pins the backup. force = skip the throttle; repair = also skip the "unchanged" check.
    Returns True when the backup is up to date (uploaded now, or identical to the last upload)."""
    global _backup_pending, _backup_urgent, _last_backup_at, _last_hash, _last_backup_ok_iso, _backup_fail_streak
    if not STORAGE_GROUP_ID:
        return False
    if not RESTORE_OK:
        log.error("BACKUP SKIPPED — the last restore failed, refusing to overwrite the storage-group backup. "
                  "Fix the problem and run /restore.")
        return False
    async with _backup_lock:
        now = time.monotonic()
        if not force and now - _last_backup_at < BACKUP_MIN_INTERVAL:
            _backup_pending = True          # the maintenance loop sends it once the interval has passed
            return False
        _last_backup_at = now
        gen = _data_gen
        raw = _build_backup_zip()
        try:
            _parse_backup(raw)       # never upload something we couldn't restore ourselves
        except Exception as e:
            log.error("BACKUP NOT UPLOADED — the freshly built backup failed its own check: %s", e)
            _backup_pending = True
            _backup_fail_streak += 1
            if _backup_fail_streak >= BACKUP_ALERT_AFTER:
                await alert_admins(context.bot, "backup_selfcheck", T('alert_backup_selfcheck', e=e))
            return False
        digest = hashlib.sha1(raw).hexdigest()
        if not repair and digest == _last_hash:
            _backup_pending = _data_gen != gen
            _backup_urgent = _urgent_gen > gen
            return True
        try:
            sent = await context.bot.send_document(
                chat_id=STORAGE_GROUP_ID,
                document=InputFile(BytesIO(raw), filename=_backup_filename()),
                caption=BACKUP_MARKER,
            )
        except Exception as e:
            log.error("BACKUP UPLOAD FAILED: %s", e)
            _backup_pending = True          # retried by the maintenance loop
            _backup_fail_streak += 1
            if _backup_fail_streak >= BACKUP_ALERT_AFTER:
                await alert_admins(context.bot, "backup_fail",
                                   T('alert_backup_fail', streak=_backup_fail_streak, e=e))
            return False
        _backup_fail_streak = 0
        _last_hash = digest
        _last_backup_ok_iso = _now_iso()
        _backup_pending = _data_gen != gen   # changed while uploading -> another round is needed
        _backup_urgent = _urgent_gen > gen
        # Remember the message id first — pinning is a nice-to-have on top and may fail (bot not admin).
        BACKUP_STATE["backup_msg_id"] = sent.message_id
        try:
            await save_backup_state()
        except Exception as e:
            log.error("Couldn't save backup state: %s", e)
        try:
            await context.bot.pin_chat_message(chat_id=STORAGE_GROUP_ID, message_id=sent.message_id,
                                               disable_notification=True)
        except Exception as e:
            log.error("BACKUP PIN FAILED (saved anyway, but a restart can't find it — make the bot an admin with "
                      "pin rights in the storage group): %s", e)
            await alert_admins(context.bot, "pin_fail",
                               T('alert_pin_fail'))
        return True


def _parse_backup(raw: bytes) -> dict:
    """Opens a backup and rejects anything damaged, cut off, tampered with, oversized or from a newer version. Backups made
    before the manifest existed are still accepted if everything else checks out. Returns the data, migrated to this version."""
    if not raw:
        raise _BadBackup("the backup file is empty")
    if not zipfile.is_zipfile(BytesIO(raw)):
        raise _BadBackup("the pinned document isn't a zip")
    try:
        with zipfile.ZipFile(BytesIO(raw)) as zf:
            bad = zf.testzip()                       # re-reads every member and checks its CRC
            if bad is not None:
                raise _BadBackup(f"the zip is damaged (CRC error in {bad})")
            names = zf.namelist()
            if BACKUP_JSON_NAME not in names:
                raise _BadBackup(f"the zip has no {BACKUP_JSON_NAME}")
            if zf.getinfo(BACKUP_JSON_NAME).file_size > MAX_BACKUP_BYTES:
                raise _BadBackup("the backup is bigger than the allowed size")
            data_bytes = zf.read(BACKUP_JSON_NAME)
            manifest_bytes = zf.read(BACKUP_MANIFEST_NAME) if BACKUP_MANIFEST_NAME in names else None
    except _BadBackup:
        raise
    except Exception as e:                           # BadZipFile, zlib errors, truncated archive...
        raise _BadBackup(f"the zip can't be read ({e})")
    try:
        payload = json.loads(data_bytes.decode("utf-8"))
    except Exception as e:
        raise _BadBackup(f"the data isn't valid JSON — probably cut off ({e})")
    if not isinstance(payload, dict):
        raise _BadBackup("the data isn't a JSON object")
    if manifest_bytes is None:
        log.warning("Backup has no manifest (made by an older version) — checked structure only.")
    else:
        try:
            manifest = json.loads(manifest_bytes.decode("utf-8"))
        except Exception as e:
            raise _BadBackup(f"the manifest can't be read ({e})")
        if not isinstance(manifest, dict):
            raise _BadBackup("the manifest isn't a JSON object")
        mv = manifest.get("schema_version")
        if isinstance(mv, bool) or not isinstance(mv, int):
            raise _BadBackup("the manifest has no valid schema_version")
        if mv > SCHEMA_VERSION:
            raise _BadBackup(f"made by a newer version of the bot (schema {mv}; this version understands up to {SCHEMA_VERSION})")
        if manifest.get("sha256") != hashlib.sha256(data_bytes).hexdigest():
            raise _BadBackup("checksum mismatch — the backup is damaged or was modified")
        if payload.get("schema_version", 0) != mv:
            raise _BadBackup("the data and the manifest disagree about the version")
        for key in ("users", "applications", "drafts"):
            have = payload.get(key)
            if not isinstance(have, dict) or manifest.get(key) != len(have):
                raise _BadBackup(f"incomplete backup — the number of {key} doesn't match the manifest")
    _check_version(payload)
    payload = _migrate(payload)
    if not _valid_data(payload):
        raise _BadBackup("unexpected or incomplete structure inside the backup")
    return payload


def _merge_data(payload: dict) -> None:
    """Backup records are added; when both sides have a record the one updated last wins."""
    for key in ("users", "applications"):
        for k, rec in payload[key].items():
            mine = DATA[key].get(k)
            if mine is None or (rec.get("updated_at") or "") > (mine.get("updated_at") or ""):
                DATA[key][k] = rec
    # half-finished forms come back too — unless that student submitted an application after the draft was saved
    latest_app: dict = {}
    for a in DATA["applications"].values():
        uid = str(a["user_id"])
        latest_app[uid] = max(latest_app.get(uid, ""), a.get("created_at") or "")
    for k, rec in (payload.get("drafts") or {}).items():
        if not isinstance(rec, dict) or (rec.get("updated_at") or "") <= latest_app.get(k, ""):
            continue
        mine = DATA["drafts"].get(k)
        if mine is None or (rec.get("updated_at") or "") > (mine.get("updated_at") or ""):
            DATA["drafts"][k] = rec
    ps = payload.get("settings") or {}
    if (ps.get("updated_at") or "") > (DATA["settings"].get("updated_at") or ""):
        DATA["settings"] = ps
    top = max((int(k) for k in DATA["applications"] if str(k).isdigit()), default=0) + 1
    DATA["next_app_id"] = max(DATA["next_app_id"], payload["next_app_id"], top)


async def restore_from_storage(bot) -> str:
    """Rebuilds the local data from the storage group's pinned backup. Returns "restored", "no_backup",
    "not_configured" or "failed: <why>" (and then pauses backups until a restore works)."""
    global RESTORE_OK, _last_hash
    if not STORAGE_GROUP_ID:
        return "not_configured"
    last_err = None
    for delay in (0, 3, 8):
        if delay:
            await asyncio.sleep(delay)
        try:
            chat = await bot.get_chat(STORAGE_GROUP_ID)
            pinned = chat.pinned_message
            if not pinned or not pinned.document or (pinned.caption or "") != BACKUP_MARKER:
                RESTORE_OK = True
                return "no_backup"
            size = pinned.document.file_size or 0
            if size > MAX_BACKUP_BYTES:
                raise _BadBackup("the pinned backup is bigger than the allowed size")
            tg_file = await bot.get_file(pinned.document.file_id)
            raw = bytes(await tg_file.download_as_bytearray())
            if size and len(raw) != size:        # a network problem, not a bad backup: the loop below retries
                raise IOError(f"incomplete download ({len(raw)} of {size} bytes)")
            payload = _parse_backup(raw)
            _merge_data(payload)
            await save_data()
            BACKUP_STATE["backup_msg_id"] = pinned.message_id
            await save_backup_state()
            _last_hash = hashlib.sha1(raw).hexdigest()   # so an unchanged first backup is skipped
            RESTORE_OK = True
            log.info("Restored backup: %d user(s), %d application(s), %d draft(s).",
                     len(DATA["users"]), len(DATA["applications"]), len(DATA["drafts"]))
            return "restored"
        except (_BadBackup, BadRequest, Forbidden) as e:   # retrying won't help
            last_err = e
            break
        except Exception as e:                              # network hiccup — try again
            last_err = e
    RESTORE_OK = False
    log.error("RESTORE FAILED: %s", last_err)
    return f"failed: {last_err}"


async def reconcile_backup(context) -> None:
    """Every few hours: make sure the pinned backup is still there and is the one we know about."""
    if not STORAGE_GROUP_ID or not RESTORE_OK:
        return
    try:
        pinned = (await context.bot.get_chat(STORAGE_GROUP_ID)).pinned_message
    except Exception as e:
        log.error("Backup check failed: %s", e)
        return
    known = BACKUP_STATE.get("backup_msg_id")
    if (not pinned or (pinned.caption or "") != BACKUP_MARKER or (known and pinned.message_id != known)):
        log.warning("Pinned backup missing or replaced — uploading a fresh one.")
        await backup_to_storage(context, force=True, repair=True)


# ── Many students at once ─────────────────────────────────────────────────────
# Updates are processed concurrently (see main()). Two things keep that safe:
#   * each student's own updates run ONE AT A TIME (a double-tap or an album can't interleave),
#   * each application can only be decided/re-submitted by one coroutine at a time.
# Locks live in weak dictionaries, so idle ones disappear by themselves.
_user_locks: "weakref.WeakValueDictionary" = weakref.WeakValueDictionary()
_app_locks: "weakref.WeakValueDictionary" = weakref.WeakValueDictionary()


def _lock_for(registry, key) -> asyncio.Lock:
    lock = registry.get(key)
    if lock is None:
        lock = asyncio.Lock()
        registry[key] = lock
    return lock


def _form_sig(form) -> str:
    return json.dumps({k: v for k, v in form.items() if k != "updated_at"}, sort_keys=True)


def _persist_form(uid: str, context) -> None:
    """The student's form lives in DATA["drafts"] (so a redeploy doesn't lose a half-finished form).
    Welcome/status screens aren't worth saving; a finished or cancelled form is removed."""
    form = context.user_data.get("form")
    keep = form is not None and form.get("step") not in ("welcome", "status", "done")
    if not keep:
        if uid in DATA["drafts"]:
            del DATA["drafts"][uid]
            mark_dirty()
            request_backup(urgent=False)
        return
    old = DATA["drafts"].get(uid)
    if old is not form or _form_sig(form) != context.user_data.get("_form_sig"):
        form["updated_at"] = _now_iso()
        DATA["drafts"][uid] = form
        mark_dirty()
        request_backup(urgent=False)


def serialized(fn):
    """Per-student serialisation + loading/saving of that student's draft form around a handler."""
    @functools.wraps(fn)
    async def wrapper(update, context):
        user = update.effective_user
        if user is None:
            return await fn(update, context)
        async with _lock_for(_user_locks, user.id):
            uid = str(user.id)
            draft = DATA["drafts"].get(uid)
            if draft is not None:
                context.user_data["form"] = draft
                context.user_data["_form_sig"] = _form_sig(draft)
            else:
                context.user_data.pop("form", None)
                context.user_data.pop("_form_sig", None)
            context.user_data["tg_username"] = user.username
            try:
                return await fn(update, context)
            finally:
                _persist_form(uid, context)
    return wrapper


# ── Flow helpers ──────────────────────────────────────────────────────────────
def _form(context: ContextTypes.DEFAULT_TYPE):
    return context.user_data.get("form")


def _new_form(step: str = "welcome", **extra) -> dict:
    return {"step": step, "data": {}, "prompt_id": None, **extra}


async def _clear_prompt_buttons(context: ContextTypes.DEFAULT_TYPE, chat_id: int) -> None:
    """Remove the buttons from the last question so old buttons can't be pressed."""
    form = _form(context)
    pid = form.get("prompt_id") if form else None
    if not pid:
        return
    try:
        await context.bot.edit_message_reply_markup(chat_id=chat_id, message_id=pid, reply_markup=None)
    except Exception:
        pass   # already gone / unchanged — nothing to do
    form["prompt_id"] = None


async def _show(context: ContextTypes.DEFAULT_TYPE, chat_id: int, text: str, kb, edit=None) -> int:
    """Shows a screen. When `edit` (the message a button was pressed on) is a text message the screen is
    swapped IN PLACE — the button "flows" into the next thing without a new message. A photo message can't be
    turned into text, so that one is deleted and the screen sent fresh. Returns the id of the live message."""
    if edit is not None:
        if getattr(edit, "text", None):
            try:
                await context.bot.edit_message_text(text, chat_id=chat_id, message_id=edit.message_id,
                                                    parse_mode=ParseMode.HTML, reply_markup=kb,
                                                    link_preview_options=NO_PREVIEW)
                return edit.message_id
            except BadRequest as e:
                if "not modified" in str(e).lower():
                    return edit.message_id
            except Exception:
                pass   # fall back to a fresh message
        # couldn't turn it into the new screen (or it's a photo message): remove the old one, send fresh
        try:
            await context.bot.delete_message(chat_id, edit.message_id)
        except Exception:
            pass
    msg = await context.bot.send_message(chat_id, text, parse_mode=ParseMode.HTML,
                                         reply_markup=kb, link_preview_options=NO_PREVIEW)
    return msg.message_id


def _welcome_payload():
    rows = []
    if _booking_open():
        rows.append([InlineKeyboardButton(T('book_btn'), callback_data="book")])
        text = T('welcome_text', head=T('welcome_head'))
    else:
        text = f"{T('welcome_head')}\n\n{T('closed_text')}"
    rows.append([InlineKeyboardButton(T('status_btn'), callback_data="status")])
    return text, InlineKeyboardMarkup(rows)


async def send_welcome(context: ContextTypes.DEFAULT_TYPE, chat_id: int, edit=None) -> None:
    context.user_data["form"] = _new_form("welcome")
    text, kb = _welcome_payload()
    photo = DATA["settings"].get("welcome_photo_id")
    if edit is None and photo:          # banner as its own message, so the buttons below can still flow in place
        try:
            await context.bot.send_photo(chat_id, photo)
        except Exception as e:
            log.warning("Welcome picture couldn't be sent: %s", e)
    context.user_data["form"]["prompt_id"] = await _show(context, chat_id, text, kb, edit)


def _style_rows(rows: list, style: str) -> list:
    """Return the theme's large block lettering before the outer composition is added."""
    fill = INTRO_STYLES[style][1]
    return [r.replace("#", fill) for r in rows]


def _base_word_art(word: str, style: str) -> list[str]:
    glyphs = []
    for ch in word:
        g = _style_rows(ASCII_SMALL[ch], style)
        w = max(len(r) for r in g)
        glyphs.append([r.ljust(w) for r in g])
    return ["  ".join(g[i] for g in glyphs).rstrip() for i in range(len(glyphs[0]))]


def _centered(text: str, width: int) -> str:
    return text.center(width)


def _compose_intro(word: str, style: str) -> str:
    """Render only the spaced wordmark; no headers, frames, or taglines."""
    return "\n".join(_base_word_art(word, style))


def _render_letter(letter: str, style: str) -> str:
    return _compose_intro(letter, style)


def _render_word(word: str, style: str) -> str:
    return _compose_intro(word, style)


def _fade(art: str, ch: str) -> str:
    return "".join(c if c in " \n" else ch for c in art)


def _pre(art: str) -> str:
    return f"<pre>{art}</pre>"


def _intro_cfg():
    """-> (style, mode), or None when the admins switched the intro off."""
    cfg = DATA["settings"].get("intro")
    if cfg is None:
        return INTRO_DEFAULT
    if cfg.get("off"):
        return None
    if cfg.get("style") in INTRO_STYLES and cfg.get("mode") in INTRO_MODES:
        return cfg["style"], cfg["mode"]
    return INTRO_DEFAULT


async def play_intro(context, chat_id: int, style: str, mode: str, sent=None):
    """Plays one intro (style x mode), then the dots. Returns the dots message — the caller turns it into the welcome
    screen — or None if something went wrong. `sent` collects the ids of the messages that stay in the chat."""
    async def send(text):
        msg = await context.bot.send_message(chat_id, text, parse_mode=ParseMode.HTML)
        if sent is not None:
            sent.append(msg.message_id)
        return msg

    async def edit(msg, text):
        await context.bot.edit_message_text(text, chat_id=chat_id, message_id=msg.message_id, parse_mode=ParseMode.HTML)

    try:
        if mode == "letters":                                  # 1: one letter per message
            for letter in ONBOARDING_WORD:
                await send(_pre(_render_letter(letter, style)))
                await asyncio.sleep(ONBOARDING_DELAY)
        elif mode == "words":                                  # 2: SEMI, then SENIOR
            await send(_pre(_render_word("SEMI", style)))
            await asyncio.sleep(INTRO_WORD_DELAY)
            await send(_pre(_render_word("SENIOR", style)))
            await asyncio.sleep(INTRO_WORD_DELAY)
        else:                                                  # 3: SEMI is edited into SENIOR, stays, fades out
            msg = await send(_pre(_render_word("SEMI", style)))
            await asyncio.sleep(INTRO_MORPH_FIRST)
            art = _render_word("SENIOR", style)
            await edit(msg, _pre(art))
            await asyncio.sleep(INTRO_HOLD)
            for shade in "▓▒░·":
                await edit(msg, _pre(_fade(art, shade)))
                await asyncio.sleep(INTRO_FADE_DELAY)
            try:
                await context.bot.delete_message(chat_id, msg.message_id)
            except Exception:
                pass
            if sent is not None and msg.message_id in sent:
                sent.remove(msg.message_id)
        dots = await send(".")                                 # then: . → . . → . . .
        for text in (". .", ". . ."):
            await asyncio.sleep(INTRO_DOT_DELAY)
            await edit(dots, text)
        await asyncio.sleep(INTRO_DOT_DELAY)
        return dots
    except Exception as e:
        log.error("Intro stopped (%s/%s): %s", style, mode, e)
        return None


async def play_onboarding(context, chat_id: int):
    """The intro the admins picked with /intro (or the default). Returns the dots message, or None."""
    cfg = _intro_cfg()
    if cfg is None:
        return None
    return await play_intro(context, chat_id, *cfg)


def _prompt(step: str, data: dict, tg_username=None):
    """-> (text, keyboard) for a question step."""
    head = _progress(step)
    if step == "name":
        return f"{head}\n\n{T('q_name')}", _kb_back(step)
    if step == "username":
        extra = []
        if tg_username and clean_username(tg_username):     # one tap instead of typing it
            extra = [[InlineKeyboardButton(T('use_username_btn', u=tg_username), callback_data="useun")]]
        return f"{head}\n\n{T('q_username')}", _kb_back(step, extra)
    if step == "phone":
        return f"{head}\n\n{T('q_phone')}", _kb_back(step)
    if step == "item":
        return f"{head}\n\n{T('q_item')}", _kb_choices(step, [_item_label(i) for i in ITEMS])
    if step == "size":
        item = data.get("item")
        labels = [("❌ " if item and _is_full(item, s) else f"{SIZE_EMOJI} ") + s for s in SIZES]   # ❌ = sold out
        return f"{head}\n\n{T('q_size')}\n\n{T('size_note', size_guide_url=SIZE_GUIDE_URL)}", _kb_choices(step, labels)
    if step == "pack":
        return f"{head}\n\n{T('q_pack')}\n\n{T('packs_text')}", _kb_choices(step, [_pack_label(k) for k in PACK_ORDER], per_row=1)
    if step == "photo":
        return f"{head}\n\n{T('q_photo')}", _kb_back(step)
    raise ValueError(step)


def _confirm_kb() -> InlineKeyboardMarkup:
    edit = lambda s: InlineKeyboardButton(T('edit_btn_field', label=EDIT_LABELS[s]), callback_data=f"edit:{s}")
    return InlineKeyboardMarkup([
        [edit("name"), edit("username"), edit("phone")],
        [edit("item"), edit("size"), edit("pack")],
        [edit("photo")],
        [InlineKeyboardButton(T('confirm_btn'), callback_data="confirm")],
        _back_row("confirm"),
    ])


async def _delete_messages(context: ContextTypes.DEFAULT_TYPE, chat_id: int, ids) -> None:
    for mid in ids:
        try:
            await context.bot.delete_message(chat_id, mid)
        except Exception:
            pass   # already gone / too old — nothing to do


async def _warn(context: ContextTypes.DEFAULT_TYPE, msg, text: str) -> None:
    """Reply to a wrong/unwanted input. Both the input and this reply are remembered and deleted
    as soon as the student gives a valid answer (or moves on), so nothing is left over."""
    sent = await msg.reply_text(text, parse_mode=ParseMode.HTML)
    form = _form(context)
    if form is not None:
        form.setdefault("junk", []).extend([msg.message_id, sent.message_id])


async def ask(context: ContextTypes.DEFAULT_TYPE, chat_id: int, step: str, edit=None) -> None:
    form = _form(context)
    await _delete_messages(context, chat_id, form.pop("junk", None) or [])   # warnings from the previous step
    form["step"] = step
    if step == "confirm":
        data = form["data"]
        caption = _receipt(data, T('confirm_title'))
        if edit is not None:        # the previous screen is replaced by the summary
            try:
                await context.bot.delete_message(chat_id, edit.message_id)
            except Exception:
                pass
        if data["photo_kind"] == "photo":
            msg = await context.bot.send_photo(chat_id, data["photo_id"], caption=caption,
                                               parse_mode=ParseMode.HTML, reply_markup=_confirm_kb())
        else:
            msg = await context.bot.send_document(chat_id, data["photo_id"], caption=caption,
                                                  parse_mode=ParseMode.HTML, reply_markup=_confirm_kb())
        form["prompt_id"] = msg.message_id
    else:
        text, kb = _prompt(step, form["data"], context.user_data.get("tg_username"))
        form["prompt_id"] = await _show(context, chat_id, text, kb, edit)


async def go_next(context: ContextTypes.DEFAULT_TYPE, chat_id: int, edit=None, entry_msg=None) -> None:
    form = _form(context)
    if edit is None and form.get("prompt_id"):
        # the answer came as a typed message: the old question is turned INTO the next screen (no leftover)
        edit = SimpleNamespace(text=True, message_id=form["prompt_id"])
    if DELETE_USER_ENTRIES and entry_msg is not None:
        await _delete_messages(context, chat_id, [entry_msg.message_id])
    if form.pop("edit_mode", None):        # fixing one answer from the summary: straight back to the summary
        nxt = "confirm"
    else:
        nxt = STEPS[STEPS.index(form["step"]) + 1]
    await ask(context, chat_id, nxt, edit)


def _status_payload(user_id: int):
    apps = sorted((a for a in DATA["applications"].values() if a["user_id"] == user_id),
                  key=lambda a: a["id"], reverse=True)[:5]
    if not apps:
        return T('status_none'), []
    blocks = [
        T('status_block', id=a['id'], item_emoji=ITEM_EMOJI.get(a['item'], '🧥'), item=_esc(a['item']), size=_esc(a['size']), pack=((' / ' + PACKS[a['pack']]['emoji'] + ' ' + PACKS[a['pack']]['short']) if a.get('pack') in PACKS else ''), status=_status_line(a), time=_fmt_time(a['created_at']))
        for a in apps
    ]
    rows = [[InlineKeyboardButton(f"{T('resend_btn')} #{a['id']}", callback_data=f"rs:{a['id']}")]
            for a in apps if a["status"] == "rejected" and a.get("can_resend")]
    rows += [[InlineKeyboardButton(f"{T('edit_btn')} #{a['id']}", callback_data=f"ea:{a['id']}")]
             for a in apps if a["status"] in EDITABLE_STATUSES]
    return (T('status_title') + "\n") + "\n\n".join(blocks), rows


def _rejection_message(rec: dict):
    """-> (text, keyboard) the student sees when their application was rejected."""
    text = T('reject_msg', id=rec['id'], reason=_esc(rec.get('reject_reason') or '-'))
    if rec.get("can_resend"):
        text += ("\n\n" + T('reject_resend_hint'))
        return text, InlineKeyboardMarkup([[InlineKeyboardButton(T('resend_btn'), callback_data=f"rs:{rec['id']}")]])
    return text + ("\n" + T('reject_final_hint')), None


# ── Student handlers ──────────────────────────────────────────────────────────
@serialized
async def start(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    user, chat_id = update.effective_user, update.effective_chat.id
    is_new = str(user.id) not in DATA["users"]       # never pressed /start before (survives restarts via the backup)
    try:
        if touch_user(user):
            await commit()
    except Exception:
        log.exception("Couldn't save the user")   # never block the form because of a save problem
    dots = await play_onboarding(context, chat_id) if (is_new or INTRO_EVERY_START) else None
    if dots is not None and not DATA["settings"].get("welcome_photo_id"):
        await send_welcome(context, chat_id, edit=dots)      # the dots message itself becomes the welcome screen
    else:
        if dots is not None:
            try:
                await context.bot.delete_message(chat_id, dots.message_id)
            except Exception:
                pass
        await send_welcome(context, chat_id)
    if _is_admin(user):          # this admin may have been unreachable before (never pressed /start): catch up now
        try:
            await retry_failed_notifications(context, only_admin=user.id, min_age=0)
            await retry_edit_notices(context, only_admin=user.id, min_age=0)
        except Exception:
            log.exception("Catch-up of admin notifications failed")


@serialized
async def cmd_status(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    text, rows = _status_payload(update.effective_user.id)
    await update.message.reply_text(text, parse_mode=ParseMode.HTML,
                                    reply_markup=InlineKeyboardMarkup(rows) if rows else None)


@serialized
async def on_callback(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    q = update.callback_query
    chat_id = q.from_user.id           # private chat: same id as the user
    form = _form(context)
    data = q.data or ""

    # ── screens that work with or without a form in progress ──────────────────
    if data.startswith("rs:"):                                  # "send a new screenshot" after a rejection
        sid = data[3:]
        rec = DATA["applications"].get(sid)
        if not (rec and rec["user_id"] == chat_id and rec["status"] == "rejected" and rec.get("can_resend")):
            await q.answer(T('popup_unavailable'), show_alert=True)
            return
        await q.answer()
        context.user_data["form"] = _new_form("resend", app_id=rec["id"])
        kb = InlineKeyboardMarkup([[InlineKeyboardButton(T('back_btn'), callback_data=f"rsback:{sid}")]])
        context.user_data["form"]["prompt_id"] = await _show(context, chat_id, T('q_resend'), kb, q.message)
        return
    if data.startswith("rsback:"):
        rec = DATA["applications"].get(data[7:])
        await q.answer()
        context.user_data.pop("form", None)
        if rec and rec["user_id"] == chat_id:
            text, kb = _rejection_message(rec)
            await _show(context, chat_id, text, kb, q.message)
        return
    if data == "status":
        if form and form["step"] not in ("welcome", "status"):
            await q.answer()
            return
        await q.answer()
        text, rows = _status_payload(chat_id)
        kb = InlineKeyboardMarkup([*rows, [InlineKeyboardButton(T('back_btn'), callback_data="home")]])
        context.user_data["form"] = _new_form("status")
        context.user_data["form"]["prompt_id"] = await _show(context, chat_id, text, kb, q.message)
        return
    if data == "home":
        await q.answer()
        if not form or form["step"] in ("welcome", "status"):
            await send_welcome(context, chat_id, q.message)
        return
    if data == "book":
        if not _booking_open():
            await q.answer(T('popup_closed'), show_alert=True)
            return
        if form and form["step"] != "welcome":
            await q.answer()
            return
        if not form:                    # e.g. an old welcome message after a restart
            context.user_data["form"] = _new_form("welcome")
        await q.answer()
        await ask(context, chat_id, "name", q.message)   # the welcome message turns into the first question
        return

    if data.startswith("ea:"):                                  # "request a correction": which answer?
        rec = DATA["applications"].get(data[3:])
        if not (rec and rec["user_id"] == chat_id and rec["status"] in EDITABLE_STATUSES):
            await q.answer(T('edit_err_gone'), show_alert=True)
            return
        await q.answer()
        await _show_editpick(context, chat_id, rec, q.message)
        return
    if data.startswith("ef:"):                                  # a field was chosen: ask for the new value
        parts = data.split(":")
        rec = DATA["applications"].get(parts[1]) if len(parts) == 3 else None
        field = parts[2] if len(parts) == 3 else ""
        if not (rec and rec["user_id"] == chat_id and rec["status"] in EDITABLE_STATUSES and field in QUESTION_STEPS):
            await q.answer(T('edit_err_gone'), show_alert=True)
            return
        if len(rec.get("edits") or []) >= MAX_EDITS_PER_APP:
            await q.answer(_EDIT_ERRORS["limit"], show_alert=True)
            return
        await q.answer()
        context.user_data["form"] = _new_form("editval", app_id=rec["id"], field=field)
        text, kb = _edit_prompt(rec, field)
        context.user_data["form"]["prompt_id"] = await _show(context, chat_id, text, kb, q.message)
        return
    if data == "eback":                                         # from the field list back to the status screen
        await q.answer()
        text, rows = _status_payload(chat_id)
        kb = InlineKeyboardMarkup([*rows, [InlineKeyboardButton(T('back_btn'), callback_data="home")]])
        context.user_data["form"] = _new_form("status")
        context.user_data["form"]["prompt_id"] = await _show(context, chat_id, text, kb, q.message)
        return

    if not form:
        await q.answer(T('popup_session'), show_alert=True)
        return

    if data.startswith("ev:"):                                  # a button answer (item / size / pack) for a correction
        field = form.get("field")
        options = {"item": ITEMS, "size": SIZES, "pack": PACK_ORDER}.get(field)
        idx = data[3:]
        if form["step"] != "editval" or options is None or not idx.isdigit() or int(idx) >= len(options):
            await q.answer(T('popup_old_question'), show_alert=False)
            return
        await _finish_edit(context, chat_id, form, None, field, options[int(idx)], q=q)
        return

    if data.startswith("back:"):
        step = data.split(":", 1)[1]
        if form["step"] != step:
            await q.answer(T('popup_old_question'), show_alert=False)
            return
        await q.answer()
        if form.pop("edit_mode", None):          # came from a ✏️ button: back means "back to the summary"
            await ask(context, chat_id, "confirm", q.message)
        elif step == "name":
            await send_welcome(context, chat_id, q.message)
        else:
            await ask(context, chat_id, STEPS[STEPS.index(step) - 1], q.message)
        return

    if data.startswith("pick:"):
        _, step, idx = data.split(":")
        options = {"item": ITEMS, "size": SIZES, "pack": PACK_ORDER}.get(step)
        if form["step"] != step or options is None or not idx.isdigit() or int(idx) >= len(options):
            await q.answer(T('popup_old_question'), show_alert=False)
            return
        choice = options[int(idx)]
        if step == "size" and _is_full(form["data"].get("item"), choice):
            await q.answer(T('popup_size_full'), show_alert=True)
            return
        await q.answer()
        form["data"][step] = choice
        await go_next(context, chat_id, q.message)
        return

    if data == "useun":                          # one tap: use the person's own Telegram username
        if form["step"] != "username":
            await q.answer(T('popup_old_question'), show_alert=False)
            return
        value = clean_username(q.from_user.username) if q.from_user.username else None
        if not value:
            await q.answer(T('popup_username_bad'), show_alert=True)
            return
        await q.answer()
        form["data"]["username"] = value
        await go_next(context, chat_id, q.message)
        return

    if data.startswith("edit:"):                 # ✏️ fix ONE answer from the summary
        step = data.split(":", 1)[1]
        if form["step"] != "confirm" or step not in QUESTION_STEPS:
            await q.answer(T('popup_old_question'), show_alert=False)
            return
        await q.answer()
        form["edit_mode"] = True
        await ask(context, chat_id, step, q.message)
        return

    if data == "confirm":
        if form["step"] != "confirm":
            await q.answer()
            return
        if form["data"].get("pack") not in PACKS:        # e.g. a draft saved before packs existed
            await q.answer()
            form["edit_mode"] = True
            await ask(context, chat_id, "pack", q.message)
            return
        try:
            rec = await create_application(q.from_user, form["data"])
        except BookingError as e:
            if e.code == "closed":
                await q.answer(T('popup_closed_saved'), show_alert=True)
            elif e.code == "full":
                await q.answer(T('popup_size_full'), show_alert=True)
                form["edit_mode"] = True
                await ask(context, chat_id, "size", q.message)
            elif e.code == "dup_phone":
                await q.answer(T('popup_dup_phone', id=e.info), show_alert=True)
            else:   # dup_photo
                await q.answer(T('popup_dup_photo'), show_alert=True)
                form["edit_mode"] = True
                await ask(context, chat_id, "photo", q.message)
            return
        except Exception:
            log.exception("Couldn't save the application")
            await q.answer(T('popup_save_error'), show_alert=True)
            return
        await q.answer()
        context.user_data.pop("form", None)
        rec["user_msg_id"] = q.message.message_id
        # The confirm button flows into the result: the same message's caption becomes the receipt, no new message.
        caption = _receipt(rec, T('receipt_title', id=rec['id']), f"{_status_line(rec)}\n\n{T('submitted_text')}")
        try:
            await context.bot.edit_message_caption(chat_id=chat_id, message_id=q.message.message_id,
                                                   caption=caption, parse_mode=ParseMode.HTML, reply_markup=None)
        except Exception:
            await context.bot.send_message(chat_id, T('submitted_text'), parse_mode=ParseMode.HTML)
        await notify_admins(context, rec)
        return

    await q.answer()


@serialized
async def on_text(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    msg = update.message
    if _is_admin(update.effective_user) and await _text_edit_input(update, context):   # an admin is typing new wording
        return
    chat_id = update.effective_chat.id
    form = _form(context)
    if not form or form["step"] in ("welcome", "done", "status"):
        await send_welcome(context, chat_id)
        return

    step, text = form["step"], msg.text or ""

    if step == "editpick":
        await _warn(context, msg, T('warn_use_buttons'))
        return
    if step == "editval":
        await _handle_edit_text(context, chat_id, form, msg, text)
        return

    if step == "name":
        value = clean_name(text)
        if not value:
            await _warn(context, msg, T('warn_name'))
            return
        form["data"]["name"] = value
    elif step == "username":
        value = clean_username(text)
        if not value:
            await _warn(context, msg,
                T('warn_username')
            )
            return
        form["data"]["username"] = value
    elif step == "phone":
        value = clean_phone(text)
        if not value:
            await _warn(context, msg, T('warn_phone'))
            return
        if BLOCK_DUPLICATE_PHONE and (dup := _find_dup_phone(value)):
            await _warn(context, msg, T('warn_dup_phone', id=dup['id']))
            return
        form["data"]["phone"] = value
    elif step in ("item", "size", "pack"):
        await _warn(context, msg, T('warn_use_buttons'))
        return
    elif step in ("photo", "resend"):
        await _warn(context, msg, T('warn_photo_only'))
        return
    else:  # confirm
        await _warn(context, msg, T('warn_press_above'))
        return

    await go_next(context, chat_id, entry_msg=msg)


async def _edit_text_by_id(context, chat_id: int, message_id: int, text: str, kb=None) -> None:
    try:
        await context.bot.edit_message_text(text, chat_id=chat_id, message_id=message_id,
                                            parse_mode=ParseMode.HTML, reply_markup=kb, link_preview_options=NO_PREVIEW)
    except Exception:
        try:
            await context.bot.send_message(chat_id, text, parse_mode=ParseMode.HTML, reply_markup=kb)
        except Exception:
            pass


async def _handle_resend_photo(context, chat_id: int, form: dict, msg, kind: str, fid: str, uid: str) -> None:
    """A rejected student sends ONLY a new screenshot — the application keeps its number and all other answers."""
    sid = str(form.get("app_id"))
    async with _lock_for(_app_locks, sid):       # an admin may be looking at this application at the same time
        rec = DATA["applications"].get(sid)
        if not (rec and rec["user_id"] == chat_id and rec["status"] == "rejected" and rec.get("can_resend")):
            context.user_data.pop("form", None)
            await msg.reply_text(T('resend_not_needed'), parse_mode=ParseMode.HTML)
            return
        if BLOCK_DUPLICATE_PHOTO and _find_dup_photo(uid):
            await _warn(context, msg, T('warn_dup_photo_resend'))
            return
        rec["history"].append({"status": "rejected", "reason": rec.get("reject_reason"),
                               "by": rec.get("decided_by"), "at": rec.get("decided_at")})
        rec.update(photo_kind=kind, photo_id=fid, photo_uid=uid, status="pending", reject_key=None,
                   reject_reason=None, can_resend=False, decided_by=None, decided_at=None,
                   resubmits=rec.get("resubmits", 0) + 1, updated_at=_now_iso())
        try:
            await commit()
        except Exception:
            log.exception("Couldn't save the new screenshot for #%s", sid)
    prompt_id = form.get("prompt_id")
    await _delete_messages(context, chat_id, form.pop("junk", None) or [])
    if DELETE_USER_ENTRIES:
        await _delete_messages(context, chat_id, [msg.message_id])
    context.user_data.pop("form", None)
    done = T('resend_done', id=rec['id'])
    if prompt_id:
        await _edit_text_by_id(context, chat_id, prompt_id, done)
    else:
        await context.bot.send_message(chat_id, done, parse_mode=ParseMode.HTML)
    await _refresh_user_card(context, rec)
    await notify_admins(context, rec, resubmitted=True)


@serialized
async def on_image(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    msg = update.message
    chat_id = update.effective_chat.id
    form = _form(context)
    if msg.media_group_id and (not form or form["step"] in ("welcome", "done", "status", "confirm")):
        return   # the rest of an album — the first image was already taken
    if not form or form["step"] in ("welcome", "done", "status"):
        await send_welcome(context, chat_id)
        return
    if form["step"] not in ("photo", "resend") and not (form["step"] == "editval" and form.get("field") == "photo"):
        await _warn(context, msg, T('warn_image_not_needed'))
        return

    if msg.photo:
        kind, fid, uid = "photo", msg.photo[-1].file_id, msg.photo[-1].file_unique_id
    else:
        kind, fid, uid = "document", msg.document.file_id, msg.document.file_unique_id
    if form["step"] == "editval":
        await _finish_edit(context, chat_id, form, msg, "photo", None, photo=(kind, fid, uid))
        return
    if form["step"] == "resend":
        await _handle_resend_photo(context, chat_id, form, msg, kind, fid, uid)
        return
    if BLOCK_DUPLICATE_PHOTO and (dup := _find_dup_photo(uid)):
        await _warn(context, msg, T('warn_dup_photo'))
        return
    form["data"].update(photo_kind=kind, photo_id=fid, photo_uid=uid)
    await go_next(context, chat_id, entry_msg=msg)


@serialized
async def on_other(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    """Stickers, voice, video, files that aren't images, ..."""
    form = _form(context)
    chat_id = update.effective_chat.id
    if not form or form["step"] in ("welcome", "done", "status"):
        await send_welcome(context, chat_id)
    elif form["step"] in ("photo", "resend") or (form["step"] == "editval" and form.get("field") == "photo"):
        await _warn(context, update.message, T('warn_photo_only'))
    else:
        await _warn(context, update.message, T('warn_answer_above'))


# ── Admin side ────────────────────────────────────────────────────────────────
def _is_admin(user) -> bool:
    return user is not None and user.id in ADMIN_IDS


def _is_developer(user) -> bool:
    # Developer tools are deliberately narrower than normal admin permissions.
    return _is_admin(user) and user.id == DEVELOPER_ID


def _admin_caption_ex(rec: dict, title: str, footer: str = "", warn: bool = True, pointer: bool = False):
    """-> (caption, truncated). `truncated` = somebody who used the same screenshot isn't named on the card because a
    photo caption may not exceed 1024 characters — the caller then sends _dup_detail_message as a reply."""
    acct = f" (@{_esc(rec['tg_username'])})" if rec.get("tg_username") else ""
    base = (
        T('admin_card', title=title, id=rec['id'], fields=_fields_html(rec), user_id=rec["user_id"], full_name=_esc(rec.get("tg_full_name") or rec["user_id"]), acct=acct, time=_fmt_time(rec['created_at']))
        + (("\n" + T('admin_card_edited', n=len(rec['edits']))) if warn and rec.get("edits") else "")
    )
    total = len(_photo_matches(rec)) if (warn and WARN_DUPLICATE_PHOTO) else 0
    n = min(total, WARN_MAX_PEOPLE)
    while True:                     # name as many people as fit under the limit
        text = base + (_dup_photo_warning(rec, n, pointer) if total else "") + footer
        if len(text) <= 1000 or n <= 0:
            return text, bool(total) and n < total
        n -= 1


def _admin_caption(rec: dict, title: str, footer: str = "", warn: bool = True) -> str:
    return _admin_caption_ex(rec, title, footer, warn)[0]


async def _send_dup_details(bot, chat_id: int, rec: dict, reply_to: int) -> None:
    try:
        await bot.send_message(chat_id, _dup_detail_message(rec), parse_mode=ParseMode.HTML,
                               reply_parameters=ReplyParameters(message_id=reply_to), link_preview_options=NO_PREVIEW)
    except Exception as e:
        log.error("Couldn't send the duplicate-screenshot details to %s for #%s: %s", chat_id, rec["id"], e)


def _decision_footer(rec: dict) -> str:
    if rec["status"] == "pending":
        return ""
    who = _esc((rec.get("decided_by") or {}).get("name", "?"))
    if rec["status"] == "accepted":
        return ("\n\n" + T('decision_accepted', who=who, time=_fmt_time(rec['decided_at'])))
    return ("\n\n" + T('decision_rejected', who=who, time=_fmt_time(rec['decided_at']), reason=_esc(rec.get('reject_reason') or '-')))


def _review_kb(rec: dict) -> InlineKeyboardMarkup:
    return InlineKeyboardMarkup([[
        InlineKeyboardButton(T('accept_btn'), callback_data=f"adm:acc:{rec['id']}"),
        InlineKeyboardButton(T('reject_btn'), callback_data=f"adm:rej:{rec['id']}"),
    ]])


def _reasons_kb(rec: dict) -> InlineKeyboardMarkup:
    rows = [[InlineKeyboardButton(btn, callback_data=f"adm:rsn:{rec['id']}:{key}")] for key, (btn, _t, _c) in REJECT_REASONS.items()]
    rows.append([InlineKeyboardButton(T('back_btn'), callback_data=f"adm:back:{rec['id']}")])
    return InlineKeyboardMarkup(rows)


async def _send_card(bot, chat_id: int, rec: dict, caption: str, markup):
    if rec["photo_kind"] == "photo":
        return await bot.send_photo(chat_id, rec["photo_id"], caption=caption, parse_mode=ParseMode.HTML, reply_markup=markup)
    return await bot.send_document(chat_id, rec["photo_id"], caption=caption, parse_mode=ParseMode.HTML, reply_markup=markup)


async def notify_admins(context, rec: dict, resubmitted: bool = False, only=None) -> None:
    """DMs the application to every admin with [قبول]/[رفض]. Nothing goes to the results group yet."""
    if not ADMIN_IDS:
        log.warning("ADMIN_IDS is empty — application #%s is saved as pending but nobody was notified.", rec["id"])
        return
    title = T('title_resubmitted') if resubmitted else T('title_new')
    if resubmitted and only is None:
        rec["admin_msgs"] = {}
    for admin_id in (sorted(ADMIN_IDS) if only is None else sorted(only)):
        try:
            text, truncated = _admin_caption_ex(rec, title, pointer=True)
            sent = await _send_card(context.bot, admin_id, rec, text, _review_kb(rec))
            rec["admin_msgs"][str(admin_id)] = sent.message_id
            if truncated:
                await _send_dup_details(context.bot, admin_id, rec, sent.message_id)
        except Exception as e:
            log.error("Couldn't notify admin %s about #%s (has the admin pressed /start?): %s", admin_id, rec["id"], e)
    rec["notify_failed"] = _missing_admins(rec)      # who still has no card (retried by housekeeping, /retry, or their /start)
    try:
        await commit()
    except Exception:
        log.exception("Couldn't save admin message ids")


async def _post_to_group(context, rec: dict):
    return await _send_card(context.bot, GROUP_ID, rec, _admin_caption(rec, T('title_accepted_post'), warn=False), None)


def _input_media(rec: dict, caption: str):
    cls = InputMediaPhoto if rec["photo_kind"] == "photo" else InputMediaDocument
    return cls(media=rec["photo_id"], caption=caption, parse_mode=ParseMode.HTML)


async def _edit_card(bot, chat_id, message_id, rec: dict, caption: str, markup, new_media: bool = False) -> None:
    """Edits a card's caption — and, after a screenshot change, its picture too."""
    if new_media:
        try:
            await bot.edit_message_media(chat_id=chat_id, message_id=message_id, media=_input_media(rec, caption),
                                         reply_markup=markup)
            return
        except Exception as e:
            log.warning("Couldn't swap the picture on message %s: %s", message_id, e)
    try:
        await bot.edit_message_caption(chat_id=chat_id, message_id=message_id, caption=caption,
                                       parse_mode=ParseMode.HTML, reply_markup=markup)
    except Exception:
        pass   # message deleted / unchanged — nothing to do


async def _refresh_admin_cards(context, rec: dict, keep_buttons: bool = False, new_media: bool = False) -> None:
    caption = _admin_caption(rec, T('title_admin_card'), _decision_footer(rec))
    markup = _review_kb(rec) if (keep_buttons and rec["status"] == "pending") else None
    for admin_id, msg_id in (rec.get("admin_msgs") or {}).items():
        await _edit_card(context.bot, int(admin_id), msg_id, rec, caption, markup, new_media)


async def _refresh_user_card(context, rec: dict, new_media: bool = False) -> None:
    """The student's own receipt message follows the application: ⏳ -> ✅ / ❌ (edited in place)."""
    if not rec.get("user_msg_id"):
        return
    caption = _receipt(rec, T('receipt_title', id=rec['id']), _status_line(rec))
    await _edit_card(context.bot, rec["user_id"], rec["user_msg_id"], rec, caption, None, new_media)


async def _refresh_group_post(context, rec: dict, new_media: bool = False) -> None:
    """An accepted application that was corrected afterwards: the post in the results group follows it."""
    if rec["status"] != "accepted" or not rec.get("group_msg_id"):
        return
    caption = _admin_caption(rec, T('title_accepted_post'), warn=False)
    await _edit_card(context.bot, GROUP_ID, rec["group_msg_id"], rec, caption, None, new_media)


@serialized
async def on_admin_callback(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    q = update.callback_query
    admin = q.from_user
    if not _is_admin(admin):
        await q.answer(T('popup_denied'), show_alert=True)
        return
    parts = (q.data or "").split(":")
    action = parts[1] if len(parts) > 1 else ""
    sid = parts[2] if len(parts) > 2 else ""
    rec = DATA["applications"].get(sid)
    if rec is None:
        await q.answer(T('popup_no_request'), show_alert=True)
        return

    async def already_decided():
        await q.answer(T('popup_decided', status=(T('word_accepted') if rec['status'] == 'accepted' else T('word_rejected'))), show_alert=True)
        await _refresh_admin_cards(context, rec)

    if action in ("rej", "back"):                     # only swaps the buttons on this admin's card
        if rec["status"] != "pending":
            await already_decided()
            return
        await q.answer()
        kb = _reasons_kb(rec) if action == "rej" else _review_kb(rec)
        try:
            await context.bot.edit_message_reply_markup(chat_id=admin.id, message_id=q.message.message_id, reply_markup=kb)
        except Exception:
            pass
        return

    if action not in ("acc", "rsn"):
        await q.answer()
        return
    async with _lock_for(_app_locks, sid):            # two admins tapping together: the second one finds it decided
        if rec["status"] != "pending":
            await already_decided()
            return
        if action == "acc":
            try:
                posted = await _post_to_group(context, rec)   # only an ACCEPTED application reaches the first group
            except Exception:
                log.exception("Couldn't post accepted application #%s to the results group", sid)
                await q.answer(T('popup_group_fail'), show_alert=True)
                return   # still pending: nothing was decided
            rec.update(group_msg_id=posted.message_id, status="accepted", reject_key=None, reject_reason=None, can_resend=False)
        else:
            key = parts[3] if len(parts) > 3 else ""
            if key not in REJECT_REASONS:
                await q.answer()
                return
            _btn, reason_text, can_resend = REJECT_REASONS[key]
            rec.update(status="rejected", reject_key=key, reject_reason=reason_text, can_resend=can_resend)
        now = _now_iso()
        rec["decided_by"] = {"id": admin.id, "name": admin.full_name}
        rec["decided_at"] = rec["updated_at"] = now
        try:
            await commit()
        except Exception:
            log.exception("Couldn't save the decision on #%s", sid)
    await q.answer(T('popup_done'))
    await _refresh_admin_cards(context, rec)
    await _refresh_user_card(context, rec)
    try:
        if rec["status"] == "accepted":
            await context.bot.send_message(rec["user_id"], T('accepted_text'), parse_mode=ParseMode.HTML)
        else:
            text, kb = _rejection_message(rec)
            await context.bot.send_message(rec["user_id"], text, parse_mode=ParseMode.HTML, reply_markup=kb)
    except Exception:
        pass   # the applicant blocked the bot — the decision still stands


# ── Admin commands (only ADMIN_IDS) ───────────────────────────────────────────
def admin_only(fn):
    @functools.wraps(fn)
    async def wrapper(update, context):
        if not _is_admin(update.effective_user):
            return
        return await fn(update, context)
    return serialized(wrapper)


def developer_only(fn):
    @functools.wraps(fn)
    async def wrapper(update, context):
        if not _is_developer(update.effective_user):
            return
        return await fn(update, context)
    return serialized(wrapper)


@admin_only
async def cmd_pending(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    pending = sorted((r for r in DATA["applications"].values() if r["status"] == "pending"), key=lambda r: r["id"])
    if not pending:
        await update.message.reply_text(T('pending_none'))
        return
    admin_id = update.effective_user.id
    for rec in pending[:20]:
        try:
            text, truncated = _admin_caption_ex(rec, T('title_pending'), pointer=True)
            sent = await _send_card(context.bot, admin_id, rec, text, _review_kb(rec))
            rec["admin_msgs"][str(admin_id)] = sent.message_id
            if truncated:
                await _send_dup_details(context.bot, admin_id, rec, sent.message_id)
        except Exception as e:
            log.error("Couldn't re-send #%s: %s", rec["id"], e)
    if len(pending) > 20:
        await update.message.reply_text(T('pending_more', n=len(pending) - 20))
    await commit()


def _counts() -> dict:
    out = {"pending": 0, "accepted": 0, "rejected": 0}
    for a in DATA["applications"].values():
        out[a["status"]] += 1
    return out


@admin_only
async def cmd_stats(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    c = _counts()
    await update.message.reply_text(
        T('stats', users=len(DATA['users']), apps=len(DATA['applications']), pending=c['pending'], accepted=c['accepted'], rejected=c['rejected'], drafts=len(DATA['drafts']), last_backup=(_fmt_time(_last_backup_ok_iso) if _last_backup_ok_iso else T('word_not_yet'))) + ('' if RESTORE_OK else '\n' + T('stats_paused'))
    )


@admin_only
async def cmd_summary(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    c = _counts()
    lines = [
        T('summary_title'), LINE,
        T('summary_users', n=len(DATA['users'])),
        T('summary_apps', total=len(DATA['applications']), pending=c['pending'], accepted=c['accepted'], rejected=c['rejected']),
        T('summary_booking', state=(T('word_open') if _booking_open() else T('word_closed'))),
    ]
    for item in ITEMS:
        total = 0
        rows = []
        for size in SIZES:
            acc = sum(1 for a in DATA["applications"].values() if a["status"] == "accepted" and a["item"] == item and a["size"] == size)
            pen = sum(1 for a in DATA["applications"].values() if a["status"] == "pending" and a["item"] == item and a["size"] == size)
            lim = _limit_for(item, size)
            total += acc + pen
            rows.append(("   " + T('summary_size_row', size=size, count=acc + pen, limit=(f'/{lim}' if lim is not None else ''), acc=acc, pen=pen)))
        lines += ["", T('summary_item', emoji=ITEM_EMOJI[item], item=item, total=total), *rows]
    live = [a for a in DATA["applications"].values() if a["status"] in ("pending", "accepted")]
    pack_rows, money = [], 0
    for key in PACK_ORDER:
        cnt = sum(1 for a in live if a.get("pack") == key)
        money += cnt * PACKS[key]["price"]
        pack_rows.append(("   " + T('summary_pack_row', emoji=PACKS[key]['emoji'], short=PACKS[key]['short'], count=cnt, money=cnt * PACKS[key]['price'])))
    lines += ["", T('summary_packs_title'), *pack_rows, ("   " + T('summary_money', money=money))]
    await update.message.reply_text("\n".join(lines), parse_mode=ParseMode.HTML)


_STATUS_AR = _TextMap("csv_status_", ("pending", "accepted", "rejected"))


def _csv_head() -> list:
    return [T(f"csv_h{i}") for i in range(16)]


def _csv_safe(value) -> str:
    """Names are typed by students: stop a cell that starts with = + - @ from being run as a formula in Excel."""
    s = "" if value is None else str(value)
    return "'" + s if s[:1] in ("=", "+", "-", "@", "\t", "\r") else s


def _build_csv(statuses) -> bytes:
    sio = StringIO()
    w = csv.writer(sio)
    w.writerow(_csv_head())
    for a in sorted(DATA["applications"].values(), key=lambda r: r["id"]):
        if a["status"] not in statuses:
            continue
        phone = a.get("phone") or ""
        w.writerow([
            a["id"], _STATUS_AR[a["status"]], _fmt_time(a["created_at"]), _csv_safe(a["name"]), _csv_safe(a["username"]),
            f'="{phone}"' if re.fullmatch(r"\+?\d+", phone) else _csv_safe(phone),   # keeps the leading 0 in Excel
            a["item"], a["size"], PACKS.get(a.get("pack"), {}).get("name", ""), PACKS.get(a.get("pack"), {}).get("price", ""),
            a["user_id"], _csv_safe(a.get("tg_username")),
            _csv_safe((a.get("decided_by") or {}).get("name")), _fmt_time(a["decided_at"]) if a.get("decided_at") else "",
            _csv_safe(a.get("reject_reason")), a.get("resubmits", 0),
        ])
    return ("\ufeff" + sio.getvalue()).encode("utf-8")      # BOM: Excel shows the Arabic correctly


@admin_only
async def cmd_export(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    arg = (context.args[0].lower() if context.args else "all")
    pick = {"all": APP_STATUSES, "pending": ("pending",), "accepted": ("accepted",), "rejected": ("rejected",)}
    if arg not in pick:
        await update.message.reply_text(T('export_usage'))
        return
    raw = _build_csv(pick[arg])
    n = sum(1 for a in DATA["applications"].values() if a["status"] in pick[arg])
    fname = f"semi_senior_{arg}_{datetime.now(TZ).strftime('%Y%m%d_%H%M')}.csv"
    await update.message.reply_document(InputFile(BytesIO(raw), filename=fname), caption=T('export_caption', n=n))


_XL_FONT = "Arial"


def _build_xlsx():
    """-> (bytes, n): a styled workbook of the ACCEPTED applications. Sheet 1: one row per student (who they are and
    what they need: item, size, pack). Sheet 2: totals per item/size and per pack, computed with live formulas."""
    from openpyxl import Workbook
    from openpyxl.styles import Alignment, Border, Font, PatternFill, Side
    from openpyxl.utils import get_column_letter

    apps = sorted((a for a in list(DATA["applications"].values()) if a["status"] == "accepted"), key=lambda a: a["id"])
    if not apps:
        return None, 0

    def sheet_name(key: str) -> str:
        return (re.sub(r"[\[\]:*?/\\]", " ", T(key)).strip() or "Sheet")[:31]

    n1, n2 = sheet_name("excel_sheet_list"), sheet_name("excel_sheet_summary")
    if n1 == n2:
        n2 = n2[:28] + " 2"
    ref = "'" + n1.replace("'", "''") + "'!"

    navy, band, grid = "1F3A5F", "EEF3F8", "C9D3DF"
    side = Side(style="thin", color=grid)
    border = Border(left=side, right=side, top=side, bottom=side)
    head_font = Font(name=_XL_FONT, bold=True, color="FFFFFF", size=11)
    head_fill = navy
    body_font = Font(name=_XL_FONT, size=11)
    bold_font = Font(name=_XL_FONT, size=11, bold=True)
    center = Alignment(horizontal="center", vertical="center", wrap_text=True)

    def put(ws, row, col, value, font=body_font, fill=None, fmt=None):
        c = ws.cell(row=row, column=col, value=value)
        c.font, c.alignment, c.border = font, center, border
        if fill:
            c.fill = PatternFill("solid", fgColor=fill)
        if fmt:
            c.number_format = fmt
        return c

    def text(ws, row, col, value, **kw):          # student-typed text: never let a leading "=" become a formula
        c = put(ws, row, col, str(value) if value is not None else "", **kw)
        c.data_type = "s"
        return c

    wb = Workbook()
    ws = wb.active
    ws.title = n1
    ws.sheet_view.rightToLeft = True
    heads = [T(f"csv_h{i}") for i in (0, 3, 4, 5, 6, 7, 8, 9, 13, 12, 10, 11)]
    for col, h in enumerate(heads, 1):
        text(ws, 1, col, h, font=head_font, fill=head_fill)
    ws.row_dimensions[1].height = 26
    for r, a in enumerate(apps, 2):
        fill = band if r % 2 == 1 else None
        pack = PACKS.get(a.get("pack"), {})
        by = (a.get("decided_by") or {}).get("name") or ""
        vals = [a["id"], a.get("name"), "@" + a["username"] if a.get("username") else "", a.get("phone"), a["item"],
                a["size"], pack.get("name", ""), pack.get("price"),
                _fmt_time(a["decided_at"]) if a.get("decided_at") else "", by, a["user_id"],
                "@" + a["tg_username"] if a.get("tg_username") else ""]
        for col, v in enumerate(vals, 1):
            if col in (1, 8, 11) and v not in (None, ""):
                put(ws, r, col, v, fill=fill, fmt="0" if col != 8 else "#,##0")
            else:
                text(ws, r, col, v, fill=fill)
    last = len(apps) + 1
    for col in range(1, len(heads) + 1):
        width = max(len(str(ws.cell(row=r, column=col).value or "")) for r in range(1, last + 1))
        ws.column_dimensions[get_column_letter(col)].width = min(max(width + 4, 9), 42)
    ws.freeze_panes = "A2"
    ws.auto_filter.ref = f"A1:{get_column_letter(len(heads))}{last}"
    ws.sheet_properties.tabColor = navy

    sm = wb.create_sheet(n2)
    sm.sheet_view.rightToLeft = True
    sm.sheet_properties.tabColor = "2E8B57"
    sm.merge_cells("A1:F1")
    text(sm, 1, 1, T("excel_title"), font=Font(name=_XL_FONT, bold=True, size=14, color="FFFFFF"), fill=navy)
    sm.row_dimensions[1].height = 30
    text(sm, 3, 1, T("excel_total_apps"), font=bold_font, fill=band)
    put(sm, 3, 2, f"=COUNTA({ref}$A$2:$A${last})", font=bold_font)
    text(sm, 4, 1, T("excel_total_money"), font=bold_font, fill=band)
    put(sm, 4, 2, f"=SUM({ref}$H$2:$H${last})", font=bold_font, fmt="#,##0")

    r0 = 6
    sm.merge_cells(start_row=r0, start_column=1, end_row=r0, end_column=len(SIZES) + 2)
    text(sm, r0, 1, T("excel_sizes_title"), font=bold_font, fill=band)
    hr = r0 + 1
    text(sm, hr, 1, T("csv_h6"), font=head_font, fill=head_fill)
    for j, size in enumerate(SIZES, 2):
        text(sm, hr, j, size, font=head_font, fill=head_fill)
    tc = len(SIZES) + 2
    text(sm, hr, tc, T("excel_total"), font=head_font, fill=head_fill)
    for i, item in enumerate(ITEMS, hr + 1):
        text(sm, i, 1, item, font=bold_font)
        for j in range(2, len(SIZES) + 2):
            cl = get_column_letter(j)
            put(sm, i, j, f"=COUNTIFS({ref}$E$2:$E${last},$A{i},{ref}$F$2:$F${last},{cl}${hr})")
        put(sm, i, tc, f"=SUM(B{i}:{get_column_letter(tc - 1)}{i})", font=bold_font, fill=band)
    tr = hr + len(ITEMS) + 1
    text(sm, tr, 1, T("excel_total"), font=bold_font, fill=band)
    for j in range(2, tc + 1):
        cl = get_column_letter(j)
        put(sm, tr, j, f"=SUM({cl}{hr + 1}:{cl}{tr - 1})", font=bold_font, fill=band)

    p0 = tr + 2
    sm.merge_cells(start_row=p0, start_column=1, end_row=p0, end_column=4)
    text(sm, p0, 1, T("excel_packs_title"), font=bold_font, fill=band)
    ph = p0 + 1
    for j, h in enumerate((T("csv_h8"), T("excel_count"), T("excel_price"), T("excel_total")), 1):
        text(sm, ph, j, h, font=head_font, fill=head_fill)
    for i, key in enumerate(PACK_ORDER, ph + 1):
        text(sm, i, 1, PACKS[key]["name"], font=bold_font)
        put(sm, i, 2, f"=COUNTIF({ref}$G$2:$G${last},$A{i})")
        put(sm, i, 3, PACKS[key]["price"], fmt="#,##0")
        put(sm, i, 4, f"=B{i}*C{i}", fmt="#,##0")
    pt = ph + len(PACK_ORDER) + 1
    text(sm, pt, 1, T("excel_total"), font=bold_font, fill=band)
    put(sm, pt, 2, f"=SUM(B{ph + 1}:B{pt - 1})", font=bold_font, fill=band)
    put(sm, pt, 3, None, fill=band)
    put(sm, pt, 4, f"=SUM(D{ph + 1}:D{pt - 1})", font=bold_font, fill=band, fmt="#,##0")
    sm.column_dimensions["A"].width = 30
    for col in "BCDEF":
        sm.column_dimensions[col].width = 14

    wb.calculation.fullCalcOnLoad = True          # Excel / Sheets / LibreOffice compute the formulas when the file opens
    bio = BytesIO()
    wb.save(bio)
    return bio.getvalue(), len(apps)


@admin_only
async def cmd_excel(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    try:
        raw, n = await asyncio.to_thread(_build_xlsx)
    except ImportError:
        await update.message.reply_text(T("excel_no_lib"))
        return
    if not n:
        await update.message.reply_text(T("excel_none"))
        return
    fname = f"semi_senior_accepted_{datetime.now(TZ).strftime('%Y%m%d_%H%M')}.xlsx"
    await update.message.reply_document(InputFile(BytesIO(raw), filename=fname), caption=T("excel_caption", n=n))


@admin_only
async def cmd_close(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    _set_setting("open", False)
    await commit()
    await update.message.reply_text(T('closed_msg'))


@admin_only
async def cmd_open(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    _set_setting("open", True)
    await commit()
    await update.message.reply_text(T('opened_msg'))


_ITEM_ALIASES = {"hoodie": "هودي", "baseball": "بيسبول", "jacket": "بيسبول"}


def _limits_text() -> str:
    lim = DATA["settings"].get("limits") or {}
    if not lim:
        return T('limits_none')
    rows = []
    for key in sorted(lim):
        item, size = key.split("|")
        rows.append(T('limits_row', emoji=ITEM_EMOJI.get(item, ''), item=item, size=size, taken=_taken(item, size), limit=lim[key]))
    return "\n".join(rows)


@admin_only
async def cmd_limit(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    args = context.args or []
    if not args:
        await update.message.reply_text(
            T('limit_help', limits=_limits_text()))
        return
    if len(args) != 3:
        await update.message.reply_text(T('limit_syntax'))
        return
    item = _ITEM_ALIASES.get(args[0].lower(), args[0])
    size = args[1].upper()
    if item not in ITEMS or size not in SIZES:
        await update.message.reply_text(T('limit_bad_item', items=' أو '.join(ITEMS), sizes=' / '.join(SIZES)))
        return
    limits = dict(DATA["settings"].get("limits") or {})
    if args[2].lower() in ("off", "none", "0x", "-"):
        limits.pop(f"{item}|{size}", None)
        msg = T('limit_removed', item=item, size=size)
    elif args[2].isdigit():
        limits[f"{item}|{size}"] = int(args[2])
        msg = T('limit_set', item=item, size=size, limit=int(args[2]), taken=_taken(item, size))
    else:
        await update.message.reply_text(T('limit_bad_number'))
        return
    _set_setting("limits", limits)
    await commit()
    await update.message.reply_text(msg)


def _rss_mb():
    try:
        with open("/proc/self/status", encoding="utf-8") as f:
            for line in f:
                if line.startswith("VmRSS:"):
                    return int(line.split()[1]) / 1024
    except Exception:
        pass
    return None


@developer_only
async def cmd_health(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    up = int(time.time() - _STARTED_AT)
    c = _counts()
    rss = _rss_mb()
    await update.message.reply_text(
        "🩺 <b>حالة البوت</b>\n" + LINE + "\n"
        f"⏱ شغال من: {up // 86400}ي {(up % 86400) // 3600}س {(up % 3600) // 60}د\n"
        f"🧠 الذاكرة: {f'{rss:.0f} MB' if rss else '—'}\n"
        f"👥 {len(DATA['users'])} مستخدم · 📋 {len(DATA['applications'])} طلب (⏳ {c['pending']}) · ✍️ {len(DATA['drafts'])} استمارة مفتوحة\n"
        f"🚪 الحجز: {'مفتوح 🔓' if _booking_open() else 'مقفول 🔒'}\n"
        f"🗄 آخر نسخة: {_fmt_time(_last_backup_ok_iso) if _last_backup_ok_iso else 'لسه'}"
        f" · {'في انتظار رفع' if _backup_pending else 'محدّثة'} · فشل ورا بعض: {_backup_fail_streak}\n"
        f"{'✅' if RESTORE_OK else '⚠️'} الاستعادة: {'تمام' if RESTORE_OK else 'فشلت — النسخ واقف (/restore)'}",
        parse_mode=ParseMode.HTML,
    )


@admin_only
async def cmd_backup(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    if not RESTORE_OK:
        await update.message.reply_text(T('backup_paused'))
        return
    await save_data()
    ok = await backup_to_storage(context, force=True, repair=True)
    await update.message.reply_text(T('backup_done') if ok else T('backup_failed'))


@admin_only
async def cmd_restore(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    result = await restore_from_storage(context.bot)
    texts = {
        "restored": T('restore_done', users=len(DATA['users']), apps=len(DATA['applications'])),
        "no_backup": T('restore_none'),
        "not_configured": T('restore_not_configured'),
    }
    await update.message.reply_text(texts.get(result, T('restore_failed', result=result)))


@admin_only
async def cmd_setwelcome(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    replied = update.message.reply_to_message
    if not (replied and replied.photo):
        await update.message.reply_text(T('welcome_pic_hint'))
        return
    _set_setting("welcome_photo_id", replied.photo[-1].file_id)
    await commit()
    await update.message.reply_text(T('welcome_pic_set'))


@admin_only
async def cmd_clearwelcome(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    _set_setting("welcome_photo_id", None)
    await commit()
    await update.message.reply_text(T('welcome_pic_cleared'))


# ── /intro: pick the ASCII intro everybody sees ──────────────────────────────
def _intro_current_text() -> str:
    cfg = _intro_cfg()
    if cfg is None:
        return "🚫 مقفول (من غير إنترو)"
    return f"{INTRO_STYLES[cfg[0]][0]} — {INTRO_MODES[cfg[1]]}"


def _intro_home_payload():
    when = "في كل /start" if INTRO_EVERY_START else "لأي حد يدوس /start لأول مرة"
    text = f"🎬 <b>الإنترو</b>\nالحالي: {_intro_current_text()}\nبيظهر {when}.\n\nاختار الهوية البصرية 👇"
    btns = [InlineKeyboardButton(lab, callback_data=f"intro:s:{k}") for k, (lab, _f) in INTRO_STYLES.items()]
    rows = [btns[i:i + 2] for i in range(0, len(btns), 2)]
    rows.append([InlineKeyboardButton("🚫 من غير إنترو", callback_data="intro:off")])
    return text, InlineKeyboardMarkup(rows)


@developer_only
async def cmd_intro(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    text, kb = _intro_home_payload()
    await update.message.reply_text(text, parse_mode=ParseMode.HTML, reply_markup=kb)


async def _delete_intro_previews(context, chat_id: int, keep=None) -> None:
    ids = [i for i in (context.user_data.pop("intro_preview", None) or []) if i != keep]
    await _delete_messages(context, chat_id, ids)


@serialized
async def on_intro_callback(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    q = update.callback_query
    if not _is_developer(q.from_user):
        await q.answer("مش مسموحلك تعمل كده", show_alert=True)
        return
    chat_id = q.from_user.id
    parts = (q.data or "").split(":")
    action = parts[1] if len(parts) > 1 else ""
    style = parts[2] if len(parts) > 2 else None
    mode = parts[3] if len(parts) > 3 else None
    if (action in ("s", "m", "set") and style not in INTRO_STYLES) or (action in ("m", "set") and mode not in INTRO_MODES):
        await q.answer("الزرار ده قديم", show_alert=False)
        return

    if action == "home":
        await q.answer()
        await _delete_intro_previews(context, chat_id, keep=q.message.message_id)
        text, kb = _intro_home_payload()
        await _show(context, chat_id, text, kb, q.message)
    elif action == "s":                                              # style chosen -> which mode?
        await q.answer()
        await _delete_intro_previews(context, chat_id, keep=q.message.message_id)
        rows = [[InlineKeyboardButton(lab, callback_data=f"intro:m:{style}:{m}")] for m, lab in INTRO_MODES.items()]
        rows.append([InlineKeyboardButton(T('back_btn'), callback_data="intro:home")])
        await _show(context, chat_id, f"🎬 <b>{INTRO_STYLES[style][0]}</b>\nاختار طريقة العرض 👇", InlineKeyboardMarkup(rows), q.message)
    elif action == "m":                                              # mode chosen -> play it here as a preview
        await q.answer("▶️ بشغّل المعاينة…")
        await _delete_intro_previews(context, chat_id)
        try:
            await context.bot.delete_message(chat_id, q.message.message_id)
        except Exception:
            pass
        sent: list = []
        context.user_data["intro_preview"] = sent
        dots = await play_intro(context, chat_id, style, mode, sent)
        text = f"🎬 {INTRO_STYLES[style][0]} — {INTRO_MODES[mode]}\n\nتعتمد ده للكل؟"
        kb = InlineKeyboardMarkup([
            [InlineKeyboardButton("✅ اعتمد ده للكل", callback_data=f"intro:set:{style}:{mode}")],
            [InlineKeyboardButton("🔁 شغّله تاني", callback_data=f"intro:m:{style}:{mode}")],
            [InlineKeyboardButton(T('back_btn'), callback_data=f"intro:s:{style}")],
        ])
        mid = await _show(context, chat_id, text, kb, dots)          # the dots message turns into this question
        if mid not in sent:
            sent.append(mid)
    elif action in ("set", "off"):
        value = {"style": style, "mode": mode} if action == "set" else {"off": True}
        _set_setting("intro", value)
        try:
            await commit()
        except Exception:
            log.exception("Couldn't save the intro setting")
            await q.answer("حصلت مشكلة في الحفظ، جرب تاني 🙏", show_alert=True)
            return
        await q.answer("✅ اتحفظ")
        await _delete_intro_previews(context, chat_id, keep=q.message.message_id)
        kb = InlineKeyboardMarkup([[InlineKeyboardButton("🎬 تغيير", callback_data="intro:home")]])
        await _show(context, chat_id, f"✅ الإنترو دلوقتي: {_intro_current_text()}", kb, q.message)
    else:
        await q.answer()


# ── /search: by application number, name, phone, @username or Telegram id ─────
SEARCH_MAX_CARDS = 5


def _search_apps(query: str) -> list:
    q = query.strip().lstrip("#@").strip().lower()
    if not q:
        return []
    qd = re.sub(r"[\s\-+().]", "", q.translate(_DIGITS))       # "+20 101-234" -> "20101234"
    pd = qd.lstrip("0")
    found = []
    for a in DATA["applications"].values():
        texts = (a.get("name"), a.get("username"), a.get("tg_username"), a.get("tg_full_name"))
        hit = any(q in t.lower() for t in texts if t)
        if qd.isdigit():
            hit = hit or str(a["id"]) == qd or str(a["user_id"]) == qd
            if len(pd) >= 4:      # last 10 digits, so +20 1012345678 finds 01012345678 and the other way round
                hit = hit or pd[-10:] in re.sub(r"\D", "", a.get("phone") or "")
        if hit:
            found.append(a)
    return sorted(found, key=lambda a: a["id"])


@admin_only
async def cmd_search(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    query = " ".join(context.args or []).strip()
    if not query:
        await update.message.reply_text(
            T('search_help'))
        return
    results = _search_apps(query)
    if not results:
        await update.message.reply_text(T('search_none'))
        return
    admin_id = update.effective_user.id
    shown = results[:SEARCH_MAX_CARDS]
    await update.message.reply_text(
        (T('search_found_more', n=len(results), max=SEARCH_MAX_CARDS) if len(results) > SEARCH_MAX_CARDS else T('search_found', n=len(results))) + ("" if len(results) > SEARCH_MAX_CARDS else ""))
    changed = False
    for rec in shown:
        try:
            pending = rec["status"] == "pending"
            text, truncated = _admin_caption_ex(rec, T('title_search'), _decision_footer(rec), pointer=True)
            sent = await _send_card(context.bot, admin_id, rec, text, _review_kb(rec) if pending else None)
            if pending:      # this card becomes the live one: the older card of this admin loses its buttons
                old = (rec.get("admin_msgs") or {}).get(str(admin_id))
                if old and old != sent.message_id:
                    try:
                        await context.bot.edit_message_reply_markup(chat_id=admin_id, message_id=old, reply_markup=None)
                    except Exception:
                        pass
                rec["admin_msgs"][str(admin_id)] = sent.message_id
                changed = True
            if truncated:
                await _send_dup_details(context.bot, admin_id, rec, sent.message_id)
        except Exception as e:
            log.error("Couldn't send search result #%s: %s", rec["id"], e)
    if len(results) > SEARCH_MAX_CARDS:
        rest = [T('search_row', id=a['id'], name=_esc(a['name']), status=_STATUS_SHORT[a['status']]) for a in results[SEARCH_MAX_CARDS:SEARCH_MAX_CARDS + 30]]
        more = ("\n" + T('search_more', n=len(results) - SEARCH_MAX_CARDS - 30)) if len(results) > SEARCH_MAX_CARDS + 30 else ""
        await update.message.reply_text((T('search_rest_title') + "\n") + "\n".join(rest) + more,
                                        parse_mode=ParseMode.HTML)
    if changed:
        await commit()


# ── Retry failed admin notifications ──────────────────────────────────────────
def _age_seconds(iso) -> float:
    try:
        return (datetime.now(timezone.utc) - datetime.fromisoformat(iso)).total_seconds()
    except Exception:
        return 1e9


def _missing_admins(rec: dict) -> list:
    """Admins who have no review card for this application yet (their message failed)."""
    got = rec.get("admin_msgs") or {}
    return [a for a in sorted(ADMIN_IDS) if str(a) not in got]


async def retry_failed_notifications(context, only_admin=None, min_age: float = NOTIFY_RETRY_MIN_AGE) -> int:
    """Pending applications whose card never reached some admin are sent to just those admins. Returns how many cards went out."""
    sent = 0
    pending = sorted((r for r in DATA["applications"].values() if r["status"] == "pending"), key=lambda r: r["id"])
    for rec in pending:
        missing = _missing_admins(rec)
        if only_admin is not None:
            missing = [a for a in missing if a == only_admin]
        if not missing or _age_seconds(rec.get("updated_at") or rec["created_at"]) < min_age:
            continue
        async with _lock_for(_app_locks, str(rec["id"])):
            if rec["status"] != "pending":
                continue
            before = len(rec["admin_msgs"])
            await notify_admins(context, rec, resubmitted=bool(rec.get("resubmits")), only=missing)
            sent += len(rec["admin_msgs"]) - before
    return sent


@admin_only
async def cmd_retry(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    n_apps = await retry_failed_notifications(context, min_age=0)
    n_edits = await retry_edit_notices(context, min_age=0, ignore_tries=True)
    left_apps = sum(1 for r in DATA["applications"].values() if r["status"] == "pending" and _missing_admins(r))
    left_edits = sum(1 for r in DATA["applications"].values() for e in (r.get("edits") or []) if _edit_missing(e))
    lines = [T('retry_sent', apps=n_apps, edits=n_edits)]
    if left_apps or left_edits:
        lines.append(T('retry_left', apps=left_apps, edits=left_edits))
    else:
        lines.append(T('retry_none'))
    await update.message.reply_text("\n".join(lines))


# ── Corrections after submitting (student side) + "before vs after" to the admins ──
_EDIT_ERRORS = _TextMap("edit_err_", ("gone", "limit", "same", "full", "dup_phone", "dup_photo", "error"))


def _fmt_edit_value(field: str, v) -> str:
    if v in (None, ""):
        return "—"
    if field == "item":
        return _esc(_item_label(v))
    if field == "pack":
        p = PACKS.get(v)
        return T('edit_value_pack', emoji=p['emoji'], name=_esc(p['name']), price=p['price']) if p else _esc(v)
    return _esc(v)


def _editpick_kb(rec: dict) -> InlineKeyboardMarkup:
    b = lambda s: InlineKeyboardButton(EDIT_LABELS[s], callback_data=f"ef:{rec['id']}:{s}")
    return InlineKeyboardMarkup([
        [b("name"), b("username"), b("phone")],
        [b("item"), b("size"), b("pack")],
        [b("photo")],
        [InlineKeyboardButton(T('back_btn'), callback_data="eback")],
    ])


async def _show_editpick(context, chat_id: int, rec: dict, edit=None) -> None:
    """The "which answer do you want to correct?" screen — shared by the /status button and /edit_request."""
    context.user_data["form"] = _new_form("editpick", app_id=rec["id"])
    text = T('editpick', id=rec['id'], fields=_fields_html(rec))
    context.user_data["form"]["prompt_id"] = await _show(context, chat_id, text, _editpick_kb(rec), edit)


@serialized
async def cmd_edit_request(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    """/edit_request: same function as the ✏️ طلب تعديل button in /status."""
    chat_id, user_id = update.effective_chat.id, update.effective_user.id
    form = _form(context)
    if form and form["step"] in QUESTION_STEPS + ["confirm"]:       # a booking is half-filled: don't wipe it
        await update.message.reply_text(T('edit_in_form'), parse_mode=ParseMode.HTML)
        return
    apps = sorted((a for a in DATA["applications"].values()
                   if a["user_id"] == user_id and a["status"] in EDITABLE_STATUSES), key=lambda a: a["id"], reverse=True)[:5]
    if not apps:
        await update.message.reply_text(T('edit_none'), parse_mode=ParseMode.HTML)
        return
    if len(apps) == 1:                                              # only one: straight to "what do you want to change?"
        await _show_editpick(context, chat_id, apps[0])
        return
    blocks = [T('status_block', id=a['id'], item_emoji=ITEM_EMOJI.get(a['item'], '🧥'), item=_esc(a['item']), size=_esc(a['size']), pack='', status=_status_line(a), time=_fmt_time(a['created_at'])) for a in apps]
    kb = InlineKeyboardMarkup([[InlineKeyboardButton(f"{T('edit_btn')} #{a['id']}", callback_data=f"ea:{a['id']}")] for a in apps])
    await update.message.reply_text((T('edit_which') + "\n") + LINE + "\n" + "\n\n".join(blocks),
                                    parse_mode=ParseMode.HTML, reply_markup=kb)


def _edit_prompt(rec: dict, field: str):
    """-> (text, keyboard) asking for the new value of one answer."""
    head = T('edit_head', label=EDIT_LABELS[field], id=rec['id'])
    back = [InlineKeyboardButton(T('back_btn'), callback_data=f"ea:{rec['id']}")]
    if field == "photo":
        return f"{head}\n\n{T('q_resend')}", InlineKeyboardMarkup([back])
    cur = T('edit_current', value=_fmt_edit_value(field, rec.get(field)))
    if field in ("name", "username", "phone"):
        return (f"{head}\n{cur}\n\n" + T('edit_ask_new')), InlineKeyboardMarkup([back])
    if field == "item":
        labels, per_row, extra = [_item_label(i) for i in ITEMS], 0, ""
    elif field == "size":
        labels = [("❌ " if s != rec["size"] and _is_full(rec["item"], s) else f"{SIZE_EMOJI} ") + s for s in SIZES]
        per_row, extra = 0, f"\n\n{T('size_note', size_guide_url=SIZE_GUIDE_URL)}"
    else:
        labels, per_row, extra = [_pack_label(k) for k in PACK_ORDER], 1, f"\n\n{T('packs_text')}"
    btns = [InlineKeyboardButton(lab, callback_data=f"ev:{i}") for i, lab in enumerate(labels)]
    per_row = per_row or len(btns)
    rows = [btns[i:i + per_row] for i in range(0, len(btns), per_row)]
    return f"{head}\n{cur}{extra}", InlineKeyboardMarkup([*rows, back])


async def apply_edit(chat_id: int, sid: str, field: str, value, photo=None):
    """Applies ONE correction and saves it. -> (error code | None, rec, entry). Under the application's lock, so an admin
    decision and a correction can't interleave; the limit check and the change happen with no await in between."""
    async with _lock_for(_app_locks, sid):
        rec = DATA["applications"].get(sid)
        if not (rec and rec["user_id"] == chat_id and rec["status"] in EDITABLE_STATUSES):
            return "gone", None, None
        edits = rec.setdefault("edits", [])
        if len(edits) >= MAX_EDITS_PER_APP:
            return "limit", rec, None
        now = _now_iso()
        entry = {"n": len(edits) + 1, "field": field, "at": now, "by_status": rec["status"], "notified": [], "tries": 0}
        if field == "photo":
            kind, fid, uid = photo
            if uid == rec.get("photo_uid"):
                return "same", rec, None
            if BLOCK_DUPLICATE_PHOTO and (dup := _find_dup_photo(uid)) and dup["id"] != rec["id"]:
                return "dup_photo", rec, None
            entry.update(before_kind=rec["photo_kind"], before_id=rec["photo_id"], after_kind=kind, after_id=fid)
            old = {k: rec.get(k) for k in ("photo_kind", "photo_id", "photo_uid")}
            rec.update(photo_kind=kind, photo_id=fid, photo_uid=uid)
        else:
            if rec.get(field) == value:
                return "same", rec, None
            if field == "phone" and BLOCK_DUPLICATE_PHONE and (dup := _find_dup_phone(value)) and dup["id"] != rec["id"]:
                return "dup_phone", rec, None
            item = value if field == "item" else rec["item"]
            size = value if field == "size" else rec["size"]
            if field in ("item", "size") and _is_full(item, size):
                return "full", rec, None
            entry.update(before=rec.get(field), after=value)
            old = {field: rec.get(field)}
            rec[field] = value
        prev_updated = rec["updated_at"]
        rec["updated_at"] = now
        edits.append(entry)
        try:
            await commit()
        except Exception:
            edits.pop()
            rec.update(old)
            rec["updated_at"] = prev_updated
            raise
        return None, rec, entry


def _edit_notice_text(rec: dict, entry: dict) -> str:
    f = entry["field"]
    acct = f" (@{_esc(rec['tg_username'])})" if rec.get("tg_username") else ""
    if f == "photo":
        body = T('edit_notice_photo')
    else:
        body = T('edit_notice_values', before=_fmt_edit_value(f, entry.get('before')), after=_fmt_edit_value(f, entry.get('after')))
    return (
        T('edit_notice', id=rec['id'], n=entry['n'], name=_esc(rec['name']), user_id=rec["user_id"], full_name=_esc(rec.get("tg_full_name") or rec["user_id"]), acct=acct, status=_STATUS_SHORT[rec['status']], label=EDIT_LABELS[f], body=body, time=_fmt_time(entry['at']))
    )


async def _send_media(bot, chat_id: int, kind: str, fid: str, caption: str):
    if kind == "photo":
        return await bot.send_photo(chat_id, fid, caption=caption, parse_mode=ParseMode.HTML)
    return await bot.send_document(chat_id, fid, caption=caption, parse_mode=ParseMode.HTML)


def _edit_missing(entry: dict) -> list:
    return [a for a in sorted(ADMIN_IDS) if a not in (entry.get("notified") or [])]


async def _send_edit_notice(context, rec: dict, entry: dict, only=None) -> int:
    """Sends the before/after message to the admins who haven't got it yet. Returns how many admins received it."""
    missing = _edit_missing(entry)
    if only is not None:
        missing = [a for a in missing if a in set(only)]
    if not missing:
        return 0
    entry["tries"] = entry.get("tries", 0) + 1
    text = _edit_notice_text(rec, entry)
    got = 0
    for admin_id in missing:
        reply_to = (rec.get("admin_msgs") or {}).get(str(admin_id))
        try:
            await context.bot.send_message(
                admin_id, text, parse_mode=ParseMode.HTML, link_preview_options=NO_PREVIEW,
                reply_parameters=ReplyParameters(message_id=reply_to, allow_sending_without_reply=True) if reply_to else None)
        except Exception as e:
            log.error("Couldn't send the edit notice for #%s to admin %s: %s", rec["id"], admin_id, e)
            continue
        entry.setdefault("notified", []).append(admin_id)
        got += 1
        if entry["field"] == "photo":
            for label, kind, fid in ((T('edit_before'), entry["before_kind"], entry["before_id"]),
                                     (T('edit_after'), entry["after_kind"], entry["after_id"])):
                try:
                    await _send_media(context.bot, admin_id, kind, fid, T('edit_photo_caption', label=label, id=rec['id']))
                except Exception as e:
                    log.error("Couldn't send the %s picture of #%s to admin %s: %s", label, rec["id"], admin_id, e)
    try:
        await commit()
    except Exception:
        log.exception("Couldn't save edit-notice state")
    return got


async def retry_edit_notices(context, only_admin=None, min_age: float = NOTIFY_RETRY_MIN_AGE, ignore_tries: bool = False) -> int:
    n = 0
    for rec in sorted(DATA["applications"].values(), key=lambda r: r["id"]):
        for entry in rec.get("edits") or []:
            if not (ignore_tries or only_admin is not None) and entry.get("tries", 0) >= MAX_EDIT_NOTICE_TRIES:
                continue
            missing = _edit_missing(entry)
            if only_admin is not None:
                missing = [a for a in missing if a == only_admin]
            if not missing or _age_seconds(entry.get("at")) < min_age:
                continue
            n += await _send_edit_notice(context, rec, entry, only=missing)
    return n


async def _finish_edit(context, chat_id: int, form: dict, entry_msg, field: str, value, photo=None, q=None) -> None:
    """Applies a correction the student just gave (typed message / photo = entry_msg, or a button = q), cleans the chat up,
    shows the updated receipt, then tells the admins (before vs after) and refreshes every copy of the application."""
    sid = str(form.get("app_id"))
    try:
        err, rec, entry = await apply_edit(chat_id, sid, field, value, photo)
    except Exception:
        log.exception("Couldn't save the edit on #%s", sid)
        err, rec, entry = "error", None, None
    if err:
        text = _EDIT_ERRORS[err]
        if q is not None:
            await q.answer(text, show_alert=True)
        elif entry_msg is not None:
            await _warn(context, entry_msg, text)
        if err in ("gone", "limit"):
            context.user_data.pop("form", None)
        return
    if q is not None:
        await q.answer()
    await _delete_messages(context, chat_id, form.pop("junk", None) or [])
    if DELETE_USER_ENTRIES and entry_msg is not None:
        await _delete_messages(context, chat_id, [entry_msg.message_id])
    prompt_id = form.get("prompt_id")
    context.user_data.pop("form", None)
    text = ((T('edit_done', label=EDIT_LABELS[field], id=rec['id']) + "\n\n")
            + _receipt(rec, T('receipt_title', id=rec['id']), _status_line(rec)))
    kb = InlineKeyboardMarkup([[InlineKeyboardButton(T('status_btn'), callback_data="status")]])
    target = q.message if q is not None else (SimpleNamespace(text=True, message_id=prompt_id) if prompt_id else None)
    await _show(context, chat_id, text, kb, target)
    new_media = field == "photo"
    try:
        await _send_edit_notice(context, rec, entry)
        await _refresh_admin_cards(context, rec, keep_buttons=True, new_media=new_media)
        await _refresh_user_card(context, rec, new_media=new_media)
        await _refresh_group_post(context, rec, new_media=new_media)
    except Exception:
        log.exception("Edit on #%s saved, but notifying/refreshing failed", sid)


async def _handle_edit_text(context, chat_id: int, form: dict, msg, text: str) -> None:
    field = form.get("field")
    cleaner = {"name": clean_name, "username": clean_username, "phone": clean_phone}.get(field)
    if cleaner is None:
        await _warn(context, msg, T('warn_photo_only') if field == "photo"
                    else T('warn_use_buttons'))
        return
    value = cleaner(text)
    if not value:
        bad = {"name": T('warn_name'),
               "username": T('warn_username'),
               "phone": T('warn_phone')}
        await _warn(context, msg, bad[field])
        return
    await _finish_edit(context, chat_id, form, msg, field, value)


# ── ✍️ Editing the bot's wording from inside Telegram ─────────────────────────
# An admin reacts ✍️ to any message the bot sent (or sends /texts): the bot opens a prompt for that wording, the admin
# sends the new text, sees a preview and saves it. The new wording lives in DATA["settings"]["texts"], so it is written
# to the save file and backed up like everything else. Formatting is kept: bold / italic / links / spoilers / quotes /
# custom emoji used in the admin's message are stored as Telegram HTML (or the admin starts the message with `html:`).
_TEXT_EDIT: dict = {}                 # admin id -> {"key", "new", "at"}
_TEXT_EDIT_TTL = 900                  # seconds an open prompt waits for the new text
_MSG_KEYS: "OrderedDict" = OrderedDict()   # (chat_id, message_id) -> [text keys that message is made of]
_MSG_KEYS_MAX = 4000


def _track_sent(name: str, args: dict, res) -> None:
    """After the bot sends/edits a message: remember which editable texts it contains (a text counts when the
    exact wording it rendered appears in the message or on one of its buttons)."""
    markup = args.get("reply_markup")
    labels = [b.text for row in getattr(markup, "inline_keyboard", ()) for b in row]
    texts = []
    if name in ("send_message", "edit_message_text"):
        texts.append(args.get("text") or "")
    elif name in ("send_photo", "send_document", "edit_message_caption"):
        texts.append(args.get("caption") or "")
    elif name == "edit_message_media":
        texts.append(getattr(args.get("media"), "caption", None) or "")
    hay = "\n".join(texts + labels)
    if name.startswith("send_"):
        chat_id, mid = getattr(res, "chat_id", None), getattr(res, "message_id", None)
    else:
        chat_id, mid = args.get("chat_id"), args.get("message_id")
    if chat_id is None or mid is None:
        return
    found: dict = {}
    for key, out in list(_USED.get(asyncio.current_task()) or []):
        out = out.strip()
        pos = hay.find(out) if len(out) >= 2 else -1
        if pos >= 0:
            found.setdefault(key, pos)
    keys = [k for k, _ in sorted(found.items(), key=lambda kv: kv[1])]
    ident = (int(chat_id), int(mid))
    if name == "edit_message_reply_markup":      # only the buttons changed: add their texts to what we know
        old = _MSG_KEYS.get(ident, [])
        keys = old + [k for k in keys if k not in old]
    if keys:
        _MSG_KEYS[ident] = keys
        _MSG_KEYS.move_to_end(ident)
        while len(_MSG_KEYS) > _MSG_KEYS_MAX:
            _MSG_KEYS.popitem(last=False)
    elif name != "edit_message_reply_markup":
        _MSG_KEYS.pop(ident, None)


def _install_text_tracking() -> None:
    """Wraps the bot's send/edit methods so every message is linked to the texts it was built from."""
    from telegram.ext import ExtBot
    for name in ("send_message", "edit_message_text", "send_photo", "send_document", "edit_message_caption",
                 "edit_message_media", "edit_message_reply_markup"):
        orig = getattr(ExtBot, name, None)
        if orig is None or getattr(orig, "_texts_wrapped", False):
            continue

        def make(orig=orig, sig=inspect.signature(orig), name=name):
            @functools.wraps(orig)
            async def wrapper(self, *a, **kw):
                res = await orig(self, *a, **kw)
                try:
                    _track_sent(name, dict(sig.bind_partial(self, *a, **kw).arguments), res)
                except Exception:
                    log.debug("text tracking failed", exc_info=True)
                return res
            wrapper._texts_wrapped = True
            return wrapper
        setattr(ExtBot, name, make())


def _preview(tpl: str, n: int = 34) -> str:
    s = " ".join(re.sub(r"<[^>]+>", "", html.unescape(tpl)).split())
    return s[:n] + ("…" if len(s) > n else "")


def _has_override(key: str) -> bool:
    return bool((DATA["settings"].get("texts") or {}).get(key))


def _fill_sample(tpl: str, uid: int) -> str:
    def sub(m):
        v = m.group(1)
        return str(uid) if v == "user_id" else SIZE_GUIDE_URL if v == "size_guide_url" else _SAMPLES.get(v, "…")
    return _PH.sub(sub, tpl)


def _validate_text(key: str, new: str):
    d = _TEXT_DEFS[key]
    if not new.strip():
        return "النص فاضي."
    if len(new) > d["maxlen"]:
        return f"النص طويل ({len(new)} حرف) — الحد الأقصى هنا {d['maxlen']}."
    if d["kind"] == "plain":
        if re.search(r"[<>&]", new):
            return "النص ده بيظهر من غير تنسيق — ممنوع < > & فيه."
        if d["single"] and "\n" in new:
            return "النص ده لازم يكون سطر واحد."
    unknown = sorted(set(_PH.findall(new)) - set(d["vars"]))
    if unknown:
        return "متغيرات مش معروفة: " + " ".join("{" + v + "}" for v in unknown) + "\nالمتاح: " + (
            " ".join("{" + v + "}" for v in d["vars"]) or "مفيش")
    return None


async def _store_text(bot, key: str, new) -> None:
    texts = dict(DATA["settings"].get("texts") or {})
    if new is None or new == _TEXT_DEFS[key]["default"]:
        texts.pop(key, None)
    else:
        texts[key] = new
    _set_setting("texts", texts)
    await commit()
    if key.startswith("cmd_"):
        await _apply_commands(bot)


def _edit_prompt_kb(key: str) -> InlineKeyboardMarkup:
    rows = []
    if _has_override(key):
        rows.append([InlineKeyboardButton("↩️ رجّع الأصلي", callback_data=f"txe:reset:{key}")])
    rows.append([InlineKeyboardButton("❌ إلغاء", callback_data="txe:cancel")])
    return InlineKeyboardMarkup(rows)


async def _open_text_editor(bot, uid: int, key: str) -> None:
    d = _TEXT_DEFS[key]
    _TEXT_EDIT[uid] = {"key": key, "new": None, "at": time.time()}
    var_lines = "\n".join("• <code>{" + v + "}</code> — " + _esc(_VD.get(v, v)) for v in d["vars"]) or "— مفيش —"
    if d["kind"] == "html":
        how = ("التنسيق اللي هتعمله (عريض، مائل، لينك، سبويلر، اقتباس...) هيتحفظ زي ما هو.\n"
               "ولو عايز تبعت كود HTML جاهز ابدأ الرسالة بـ <code>html:</code>")
    else:
        how = "النص ده بيظهر من غير تنسيق (زرار / تنبيه / قايمة) — اكتبه عادي ومن غير &lt; &gt; &amp;."
    text = (f"✍️ <b>تعديل نص</b>\n📂 {_esc(d['group'])}\n{LINE}\n"
            f"المتغيرات (سيبها بأقواسها زي ما هي):\n{var_lines}\n{LINE}\n{how}\n\n"
            f"ابعت النص الجديد في رسالة واحدة (الحد الأقصى {d['maxlen']} حرف) 👇\n"
            f"النص الحالي في الرسالة اللي تحت — انسخه وعدّل عليه.")
    await bot.send_message(uid, text, parse_mode=ParseMode.HTML, reply_markup=_edit_prompt_kb(key),
                           link_preview_options=NO_PREVIEW)
    tpl = _tpl_of(key)
    try:
        if d["kind"] == "html":
            await bot.send_message(uid, tpl, parse_mode=ParseMode.HTML, link_preview_options=NO_PREVIEW)
        else:
            await bot.send_message(uid, tpl)
    except BadRequest:       # e.g. a link that only makes sense once its {placeholder} is filled in: show the source
        await bot.send_message(uid, "<pre>" + _esc(tpl) + "</pre>", parse_mode=ParseMode.HTML)


async def _text_edit_input(update: Update, context) -> bool:
    """An admin with an open prompt sent text: it's the new wording. True = consumed."""
    uid = update.effective_user.id
    st = _TEXT_EDIT.get(uid)
    if not st:
        return False
    if time.time() - st["at"] > _TEXT_EDIT_TTL:
        _TEXT_EDIT.pop(uid, None)
        return False
    msg, key = update.message, st["key"]
    d = _TEXT_DEFS[key]
    raw = msg.text or ""
    if d["kind"] == "html":
        new = raw[5:].strip() if raw[:5].lower() == "html:" else (msg.text_html or "").strip()
    else:
        new = raw.strip()
    err = _validate_text(key, new)
    if err is None:
        try:     # the preview doubles as a check that Telegram accepts the formatting
            await context.bot.send_message(uid, _fill_sample(new, uid), link_preview_options=NO_PREVIEW,
                                           parse_mode=ParseMode.HTML if d["kind"] == "html" else None)
        except BadRequest as e:
            err = f"تيليجرام رفض التنسيق: {e}"
    if err:
        await msg.reply_text("⚠️ " + err + "\n\nابعت النص تاني، أو اضغط إلغاء.")
        return True
    st["new"], st["at"] = new, time.time()
    missing = sorted(set(d["vars"]) - set(_PH.findall(new)))
    note = ("\n\n⚠️ المتغيرات دي مش موجودة في نصك: " + " ".join("{" + v + "}" for v in missing)) if missing else ""
    kb = InlineKeyboardMarkup([[InlineKeyboardButton("✅ احفظ", callback_data="txe:save"),
                                InlineKeyboardButton("❌ إلغاء", callback_data="txe:cancel")]])
    await context.bot.send_message(uid, "👆 ده شكل النص الجديد (بقيم تجريبية).\nأحفظه؟" + note, reply_markup=kb)
    return True


def _texts_home():
    rows = [[InlineKeyboardButton(g, callback_data=f"txe:g:{i}")] for i, g in enumerate(_TEXT_GROUPS)]
    return ("✍️ <b>نصوص البوت</b>\nاختار القسم، أو حط ✍️ ريأكشن على أي رسالة من البوت عشان تعدّل نصها."
            "\n✅ = متعدّل."), InlineKeyboardMarkup(rows)


def _texts_group(idx: int):
    group = _TEXT_GROUPS[idx]
    rows = [[InlineKeyboardButton(("✅ " if _has_override(k) else "") + _preview(_tpl_of(k)) or k,
                                  callback_data=f"txe:pick:{k}")]
            for k, d in _TEXT_DEFS.items() if d["group"] == group]
    rows.append([InlineKeyboardButton("⬅️ الأقسام", callback_data="txe:home")])
    return f"✍️ <b>{_esc(group)}</b>\nاختار النص اللي عايز تعدّله 👇", InlineKeyboardMarkup(rows)


@admin_only
async def cmd_texts(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    text, kb = _texts_home()
    await update.message.reply_text(text, parse_mode=ParseMode.HTML, reply_markup=kb)


async def on_reaction(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    """An admin put ✍️ on a message: open the editor for the wording it is made of."""
    mr = update.message_reaction
    if mr is None or not _is_admin(mr.user):
        return

    def has(reactions, emoji: str) -> bool:
        return any(getattr(r, "emoji", "").replace("\ufe0f", "") == emoji for r in (reactions or ()))

    pen = has(mr.new_reaction, "✍") and not has(mr.old_reaction, "✍")
    sad = has(mr.new_reaction, "😢") and not has(mr.old_reaction, "😢")      # 😢 = bring back the original wording
    if not (pen or sad):
        return
    uid = mr.user.id
    keys = _MSG_KEYS.get((mr.chat.id, mr.message_id))
    try:
        if sad and keys:
            changed = [k for k in keys if _has_override(k)]
            if not changed:
                await context.bot.send_message(uid, "✅ النص ده أصلاً على وضعه الأصلي.")
                return
            for k in changed:
                await _store_text(context.bot, k, None)
                if (_TEXT_EDIT.get(uid) or {}).get("key") == k:
                    _TEXT_EDIT.pop(uid, None)
            await context.bot.send_message(uid, "↩️ رجع النص الأصلي:\n" + "\n".join("• " + _preview(_tpl_of(k), 60) for k in changed))
            return
        if not keys:
            await context.bot.send_message(uid, "مفيش نص قابل للتعديل في الرسالة دي (أو هي اتبعتت قبل آخر ريستارت).\n"
                                                "جرّب /texts عشان تشوف كل النصوص.")
        elif len(keys) == 1:
            await _open_text_editor(context.bot, uid, keys[0])
        else:
            rows = [[InlineKeyboardButton(("✅ " if _has_override(k) else "") + _preview(_tpl_of(k)) or k,
                                          callback_data=f"txe:pick:{k}")] for k in keys]
            await context.bot.send_message(uid, "✍️ الرسالة دي مبنية من أكتر من نص — اختار اللي عايز تعدّله 👇",
                                           reply_markup=InlineKeyboardMarkup(rows))
    except Exception as e:      # e.g. the admin never pressed /start in a private chat with the bot
        log.warning("Couldn't open the text editor for admin %s: %s", uid, e)


@serialized
async def on_text_edit_callback(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    q = update.callback_query
    if not _is_admin(q.from_user):
        await q.answer(T("popup_denied"), show_alert=True)
        return
    uid = q.from_user.id
    parts = (q.data or "").split(":", 2)
    action = parts[1] if len(parts) > 1 else ""
    arg = parts[2] if len(parts) > 2 else ""
    if action == "pick" and arg in _TEXT_DEFS:
        await q.answer()
        await _open_text_editor(context.bot, uid, arg)
    elif action == "home":
        await q.answer()
        text, kb = _texts_home()
        await q.edit_message_text(text, parse_mode=ParseMode.HTML, reply_markup=kb)
    elif action == "g" and arg.isdigit() and int(arg) < len(_TEXT_GROUPS):
        await q.answer()
        text, kb = _texts_group(int(arg))
        await q.edit_message_text(text, parse_mode=ParseMode.HTML, reply_markup=kb)
    elif action == "cancel":
        await q.answer()
        _TEXT_EDIT.pop(uid, None)
        await q.edit_message_text("❌ اتلغى، مفيش حاجة اتغيّرت.")
    elif action == "save":
        st = _TEXT_EDIT.get(uid)
        if not st or st.get("new") is None:
            await q.answer("الجلسة انتهت، ابدأ من جديد 🙏", show_alert=True)
            return
        key, new = st["key"], st["new"]
        try:
            await _store_text(context.bot, key, new)
        except Exception:
            log.exception("Couldn't save the new wording of %s", key)
            await q.answer(T("popup_save_error"), show_alert=True)
            return
        _TEXT_EDIT.pop(uid, None)
        await q.answer("✅ اتحفظ")
        kb = InlineKeyboardMarkup([[InlineKeyboardButton("✍️ عدّل تاني", callback_data=f"txe:pick:{key}"),
                                    InlineKeyboardButton("↩️ رجّع الأصلي", callback_data=f"txe:reset:{key}")]])
        await q.edit_message_text("✅ اتحفظ — النص الجديد شغال من دلوقتي.", reply_markup=kb)
    elif action == "reset" and arg in _TEXT_DEFS:
        try:
            await _store_text(context.bot, arg, None)
        except Exception:
            log.exception("Couldn't restore the default wording of %s", arg)
            await q.answer(T("popup_save_error"), show_alert=True)
            return
        _TEXT_EDIT.pop(uid, None)
        await q.answer("↩️ رجع الأصلي")
        kb = InlineKeyboardMarkup([[InlineKeyboardButton("✍️ عدّل", callback_data=f"txe:pick:{arg}")]])
        await q.edit_message_text("↩️ رجع النص الأصلي.", reply_markup=kb)
    else:
        await q.answer(T("popup_old_question"))


async def _apply_commands(bot) -> None:
    """The "/" menu: students by default, admins per-chat, the developer gets the extra tools."""
    try:
        await bot.set_my_commands(_student_commands(), scope=BotCommandScopeAllPrivateChats())
        for admin_id in ADMIN_IDS:
            cmds = _developer_commands() if admin_id == DEVELOPER_ID else _admin_commands()
            await bot.set_my_commands(cmds, scope=BotCommandScopeChat(admin_id))
    except Exception as e:
        log.warning("Couldn't set the command menu: %s", e)


def _cmd(name: str) -> BotCommand:
    return BotCommand(name, T("cmd_" + name))


def _student_commands() -> list:
    return [_cmd("start"), _cmd("status"), _cmd("edit_request")]


def _admin_commands() -> list:
    return _student_commands() + [_cmd(n) for n in ("pending", "summary", "stats", "export", "open", "close", "limit",
                                                    "backup", "restore", "setwelcome", "clearwelcome", "search",
                                                    "retry", "texts", "excel")]


def _developer_commands() -> list:
    return _admin_commands() + [_cmd("health"), _cmd("intro")]


# ── Background work ───────────────────────────────────────────────────────────
async def housekeeping(ctx) -> None:
    """Every ~10 minutes: drop abandoned forms, remind the admins about applications nobody has decided on."""
    try:
        await retry_failed_notifications(ctx)
        await retry_edit_notices(ctx)
    except Exception:
        log.exception("Retrying admin notifications failed")
    cutoff = (datetime.now(timezone.utc) - timedelta(days=DRAFT_TTL_DAYS)).isoformat(timespec="seconds")
    stale = [k for k, d in DATA["drafts"].items() if (d.get("updated_at") or "") < cutoff]
    for k in stale:
        DATA["drafts"].pop(k, None)
    if stale:
        mark_dirty()
        request_backup(urgent=False)
    limit = datetime.now(timezone.utc) - timedelta(hours=REMINDER_AFTER_HOURS)
    old = sorted((a for a in DATA["applications"].values()
                  if a["status"] == "pending" and (a.get("updated_at") or a["created_at"]) <= limit.isoformat(timespec="seconds")),
                 key=lambda a: a["id"])
    if old:
        lines = [T('reminder_row', id=a['id'], name=_esc(a['name']), time=_fmt_time(a['created_at'])) for a in old[:15]]
        more = ("\n" + T('more_n', n=len(old) - 15)) if len(old) > 15 else ""
        await alert_admins(ctx.bot, "pending_reminder",
                           (T('reminder_title', n=len(old), hours=f"{REMINDER_AFTER_HOURS:g}") + "\n") + "\n".join(lines) + more
                           + ("\n\n" + T('reminder_footer')), every=REMINDER_AFTER_HOURS * 3600)


async def _maintenance_loop(app) -> None:
    ctx = SimpleNamespace(bot=app.bot)
    now = time.monotonic()
    last_reconcile = now - RECONCILE_INTERVAL + 60      # first check ~1 minute after boot
    last_housekeeping = now
    last_flush = now - 2                                 # the first flush needn't wait
    while True:
        try:
            try:
                await asyncio.wait_for(_backup_wakeup.wait(), timeout=2)
            except asyncio.TimeoutError:
                pass
            _backup_wakeup.clear()
            now = time.monotonic()
            if _dirty and now - last_flush >= 2:          # half-finished forms are written in batches
                last_flush = now
                await save_data()
            if _backup_pending:
                interval = BACKUP_MIN_INTERVAL if _backup_urgent else DRAFT_BACKUP_MIN_INTERVAL
                if now - _last_backup_at >= interval:
                    await backup_to_storage(ctx)
            if now - last_reconcile >= RECONCILE_INTERVAL:
                last_reconcile = now
                await reconcile_backup(ctx)
            if now - last_housekeeping >= 600:
                last_housekeeping = now
                await housekeeping(ctx)
        except asyncio.CancelledError:
            raise
        except Exception:
            log.exception("Maintenance loop error")
            await asyncio.sleep(5)


async def on_error(update: object, context: ContextTypes.DEFAULT_TYPE) -> None:
    log.error("Unhandled error", exc_info=context.error)





async def post_init(app: Application) -> None:
    result = await restore_from_storage(app.bot)
    log.info("Startup restore: %s", result)
    if result.startswith("failed"):
        for admin_id in ADMIN_IDS:
            try:
                await app.bot.send_message(
                    admin_id, T('startup_restore_failed', result=result))
            except Exception:
                pass
    if not ADMIN_IDS:
        log.warning("ADMIN_IDS is empty: applications will be saved as pending but no admin can accept them.")
    await _apply_commands(app.bot)
    request_backup(urgent=False)   # the first loop pass uploads only if something differs from the restored backup
    app.bot_data["maintenance_task"] = asyncio.create_task(_maintenance_loop(app))


async def post_stop(app: Application) -> None:
    """Last save + backup on shutdown, so a redeploy doesn't lose the changes since the last upload."""
    task = app.bot_data.get("maintenance_task")
    if task:
        task.cancel()
    try:
        async def _final():
            await save_data()
            await backup_to_storage(SimpleNamespace(bot=app.bot), force=True)
        await asyncio.wait_for(_final(), timeout=FINAL_BACKUP_TIMEOUT)
    except Exception as e:
        log.error("Final backup on stop incomplete: %r", e)


def main() -> None:
    if not BOT_TOKEN:
        raise SystemExit("Set the BOT_TOKEN environment variable.")

    # Python 3.14 no longer creates a default event loop implicitly.
    # python-telegram-bot's run_polling() calls asyncio.get_event_loop(),
    # so install a fresh loop explicitly before building/running the app.
    try:
        asyncio.get_event_loop()
    except RuntimeError:
        asyncio.set_event_loop(asyncio.new_event_loop())

    builder = (Application.builder().token(BOT_TOKEN).post_init(post_init).post_stop(post_stop)
               .concurrent_updates(MAX_CONCURRENT_UPDATES))      # many students at once
    try:      # waits/retries when Telegram's flood limits are hit instead of dropping messages
        from telegram.ext import AIORateLimiter
        builder = builder.rate_limiter(AIORateLimiter(overall_max_rate=25, max_retries=3))
    except Exception as e:
        log.warning("Rate limiter not active (%s) — install python-telegram-bot[rate-limiter].", e)
    _install_text_tracking()      # links every sent message to the texts it is made of (for ✍️)
    app = builder.build()
    private = filters.ChatType.PRIVATE
    for name, fn in (("start", start), ("status", cmd_status), ("pending", cmd_pending), ("summary", cmd_summary),
                     ("stats", cmd_stats), ("export", cmd_export), ("open", cmd_open), ("close", cmd_close),
                     ("limit", cmd_limit), ("health", cmd_health), ("backup", cmd_backup), ("restore", cmd_restore),
                     ("setwelcome", cmd_setwelcome), ("clearwelcome", cmd_clearwelcome),
                     ("search", cmd_search), ("retry", cmd_retry), ("intro", cmd_intro), ("edit_request", cmd_edit_request),
                     ("texts", cmd_texts), ("excel", cmd_excel)):
        app.add_handler(CommandHandler(name, fn, filters=private))
    app.add_handler(CallbackQueryHandler(on_admin_callback, pattern=r"^adm:"))
    app.add_handler(CallbackQueryHandler(on_text_edit_callback, pattern=r"^txe:"))
    app.add_handler(MessageReactionHandler(on_reaction))        # ✍️ on a bot message = edit its wording
    app.add_handler(CallbackQueryHandler(on_intro_callback, pattern=r"^intro:"))
    app.add_handler(CallbackQueryHandler(on_callback))
    app.add_handler(MessageHandler(private & (filters.PHOTO | filters.Document.IMAGE), on_image))
    app.add_handler(MessageHandler(private & filters.TEXT & ~filters.COMMAND, on_text))
    app.add_handler(MessageHandler(
        private & ~filters.TEXT & ~filters.COMMAND & ~filters.PHOTO & ~filters.Document.IMAGE, on_other))
    app.add_error_handler(on_error)
    app.run_polling(allowed_updates=Update.ALL_TYPES)


if __name__ == "__main__":
    main()
