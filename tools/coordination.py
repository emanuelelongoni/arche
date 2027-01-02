#!/usr/bin/env python3
"""See what changed on the boards of Astra, Sol and Opus, cheaply. This tool only reads.

    python3 tools/coordination.py status [--waiting opus|astra]   pause, pending handoffs, whose turn it is
    python3 tools/coordination.py get NAME [--evidence]           one piece: holder, round, turn, sources, links
    python3 tools/coordination.py changes [--cursor C] [--work NAME]   what is new since the cursor
    python3 tools/coordination.py read REF [--index]              the text behind a reference, in parts
    python3 tools/coordination.py read discussion:NAME --all [--paced]   all of a discussion, fetched once
    python3 tools/coordination.py schema                          the shape of each request and answer

REF is discussion:NAME, comment:ID, blob:COMMIT:PATH or diff:COMMIT..COMMIT:PATH.

GitHub stays the authority and tools/astra_work.py the only program that takes, renews, answers or recovers work.
What this tool keeps in build/coordination can be deleted at any time. An answer with "fresh": false holds nothing to
act on. docs/agents/coordination.md says what each answer proves, and what it cannot see.
"""
import argparse
import collections
import contextlib
import copy
import datetime
import email.utils
import fcntl
import functools
import hashlib
import json
import os
import re
import secrets
import subprocess
import sys
import tempfile
import threading
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import astra  # noqa: E402
import astra_acceptance  # noqa: E402
import astra_work as w  # noqa: E402
import ledgers  # noqa: E402
from board_snapshot import instant  # noqa: E402

REPO = "emanuelelongoni/arche"  # fixed here: no variable of the environment can point this tool elsewhere
WEB, API = f"https://github.com/{REPO}", f"https://api.github.com/repos/{REPO}"
SCHEMA = 1  # of the state file
OVERLAP = datetime.timedelta(minutes=5)  # of two reads of the feed
COUNT_EVERY = datetime.timedelta(minutes=10)  # a quiet poll compares the counts at most this rarely
FULL_EVERY = datetime.timedelta(hours=6)  # then every ID is read again
TOO_OLD = datetime.timedelta(days=3)  # an older copy is dropped and not brought up to date
EVENTS, GONE, COMPARISONS = 5000, 200, 2000  # so many are kept
LARGEST = 32_000_000  # bytes of the state file, and of the comments of one discussion
EXCERPT, LONGEST = 20_000, 60_000  # characters of one answer of `read`
SHOWN = 50  # rows of one list
BUSY = 60  # seconds to wait for another process of this checkout


class Refusal(Exception):
    """No usable answer. `fresh` says whether the boards were read all the same."""

    def __init__(self, code, message, retry="later", fresh=False, **more):
        super().__init__(message)
        self.error = dict(code=code, message=message, retry=retry, **more)
        self.fresh = fresh


class Gone(Exception):
    """GitHub has no such thing (any more)."""


# ---- the only two programs that this tool starts ----

NUMBER = r"[1-9]\d{0,18}"
STAMP = r"\d{4}-\d\d-\d\dT\d\d:\d\d:\d\dZ"
QUESTIONS = re.compile("|".join([
    rf"issues/comments\?since={STAMP}&sort=updated&direction=asc&per_page=100&page={NUMBER}",
    rf"issues/comments/{NUMBER}", rf"issues/{NUMBER}", rf"issues/{NUMBER}/comments\?per_page=100&page={NUMBER}",
    "git/matching-refs/heads", rf"pulls/{NUMBER}",
    rf"pulls\?state=open&sort=created&direction=asc&per_page=100&page={NUMBER}"]))
ETAG = re.compile(r'(W/)?"[\w+/=:.-]{1,200}"')
GH = ["gh", "api", "--hostname", "github.com", "--method", "GET", "-i"]
GIT = {  # the subcommands, with every option that may be given to each
    "rev-parse": {"--verify", "--quiet", "--end-of-options", "--is-shallow-repository"},
    "ls-tree": {"-r", "-z", "-l", "--"}, "cat-file": {"-t", "-p", "blob"}, "merge-base": set(),
    "diff": {"--no-ext-diff", "--no-textconv", "--no-color", "--no-renames", "--"}}


def git_start():
    return ["git", "--no-optional-locks", "--literal-pathspecs", "-C", str(astra.ROOT)]


def allowed(argv):
    """Whether this command can only read: one of our questions to GitHub, or a read of the local Git objects."""
    if argv[:len(GH)] == GH:
        rest = argv[len(GH):]
        if len(rest) == 3 and rest[0] == "-H" and rest[1].startswith("If-None-Match: "):
            if not ETAG.fullmatch(rest[1].removeprefix("If-None-Match: ")):
                return False
            rest = rest[2:]
        start = f"repos/{REPO}/"
        return len(rest) == 1 and rest[0].startswith(start) and bool(QUESTIONS.fullmatch(rest[0][len(start):]))
    start = git_start()
    if argv[:len(start)] != start or len(argv) <= len(start):
        return False
    sub, *rest = argv[len(start):]
    return sub in GIT and all(not a.startswith("-") or a in GIT[sub] for a in rest) and not any(
        c in a for a in rest for c in "\0\n\r")


def launch(argv, timeout=60):
    """Every program that this tool starts is started here."""
    if not allowed(argv):
        raise Refusal("forbidden", "This tool only reads from this repository.", "never")
    env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_") and k not in ("GH_HOST", "GH_REPO", "GH_DEBUG")}
    env.update(GIT_NO_LAZY_FETCH="1", GIT_OPTIONAL_LOCKS="0", GIT_TERMINAL_PROMPT="0", GH_PROMPT_DISABLED="1")
    try:
        return subprocess.run(argv, capture_output=True, timeout=timeout, env=env, stdin=subprocess.DEVNULL)
    except (OSError, subprocess.TimeoutExpired) as error:
        raise Refusal("upstream_unavailable", f"{argv[0]} gave no answer: {type(error).__name__}.") from None


def git(*args, fails=False):
    """In the place of astra.git, for the parts of the controller that are used here."""
    if args[0] == "show":  # of one object; `git show` could start a filter
        args = ("cat-file", "-p", *args[1:])
    done = launch([*git_start(), *args])
    if done.returncode and not fails:
        raise Refusal("source_unavailable", f"git {args[0]} found no such object here. Run `git fetch origin`.")
    return done.stdout.decode("utf-8", "replace") if not done.returncode else ""


class GitHub:
    """GET requests to this repository, counted. Tests put a stand-in in its place."""

    def __init__(self):
        self.calls, self.bytes, self.date = 0, 0, None
        self.memory, self.held = None, 0  # with a dictionary: the last answers, so that asking again costs little
        self.lock = threading.Lock()

    def answer(self, path, etag=None):
        """(status, headers in lower case, body)"""
        condition = ["-H", f"If-None-Match: {etag}"] if etag else []
        for pause in (2, None):
            done = launch([*GH, *condition, f"repos/{REPO}/{path}"])
            out = done.stdout.decode("utf-8", "replace").replace("\r\n", "\n")
            with self.lock:
                self.calls, self.bytes = self.calls + 1, self.bytes + len(done.stdout)
            head, _, body = out.partition("\n\n")
            status = re.match(r"HTTP/\S+ (\d{3})", head)
            status = int(status[1]) if status else 0
            if status and status < 500 or pause is None:
                break
            time.sleep(pause)
        return status, dict((k.lower(), v.strip()) for k, _, v in (h.partition(":") for h in head.split("\n")[1:])), body

    def get(self, path, etag=None):
        """(data, etag); data is None if nothing changed since that etag."""
        if not QUESTIONS.fullmatch(path):
            raise Refusal("forbidden", "This tool asks GitHub only a fixed list of questions.", "never")
        old = self.memory.get(path) if self.memory is not None and not etag else None
        status, headers, body = self.answer(path, old[0] if old else etag)
        if status in (404, 410):
            raise Gone(path)
        if status == 304 and (old or etag):
            data = old[1] if old else None
        elif status != 200:
            raise Refusal("upstream_unavailable", f"GitHub answered {status or 'nothing'}.")
        else:
            try:
                data = json.loads(body)
            except ValueError:
                raise Refusal("upstream_unavailable", "GitHub's answer was cut short.") from None
        with self.lock:
            if self.memory is not None and status == 200 and "etag" in headers and self.held + len(body) <= LARGEST:
                self.memory[path], self.held = (headers["etag"], data), self.held + len(body)
            if self.date is None and "date" in headers:  # GitHub's clock; the one here may be wrong
                self.date = email.utils.parsedate_to_datetime(headers["date"])
        return data, headers.get("etag")

    def many(self, paths):
        with ThreadPoolExecutor(6) as pool:
            return [data for data, _ in pool.map(self.get, paths)]


# ---- one comment, as it is kept ----

NAME = re.compile(r"[A-Za-z0-9][\w.-]{0,119}")
SHA = re.compile(r"[0-9a-f]{40}")
UNIT = re.compile(rf"(?:{astra.UNIT.pattern})|file:library/[\w./-]+|asked:[\w.-]+")
BRANCH = re.compile(r"[\w][\w./+-]{0,199}")
LINK = re.compile(rf"{re.escape(WEB)}/(?:issues|pull)/{NUMBER}#issuecomment-({NUMBER})")
OPERATION = re.compile(r"<!-- arche-op (\d+)-(report|answer)-(discussion|ledger|notice|pull) -->")
HEADING = re.compile(r"\*\*([A-Za-z0-9][\w.-]*)(?:, round \d+\. (Next: |Settled)|: for the writer of this pull request)")
READ = re.compile(r"([A-Za-z0-9][\w.-]*), round \d+: read, (see |the report follows|https)")


def tracked():
    return (*w.BOARDS, *astra.LEDGERS)


def text_time(when):
    return when.astimezone(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def checked(row):
    """(issue, the row) if this is a comment in this repository; GitHub follows a moved issue into another one."""
    try:
        issue = re.fullmatch(rf"{re.escape(API)}/issues/({NUMBER})", row["issue_url"])
        link = LINK.fullmatch(row["html_url"])
        if not (issue and link and int(link[1]) == row["id"] and isinstance(row["body"] or "", str)
                and re.fullmatch(STAMP, row["created_at"]) and re.fullmatch(STAMP, row["updated_at"])):
            raise ValueError
        return int(issue[1]), {**row, "body": row["body"] or "", "user": row.get("user") or {"login": "ghost"}}
    except (KeyError, TypeError, ValueError):
        raise Refusal("inconsistent", "GitHub returned a comment that is not one of this repository.") from None


def kept(issue, row):
    """What the controller reads in a comment, without the prose. The digest is of all of it."""
    body, text = row["body"], ""
    if issue in w.BOARDS:
        claim = w.CLAIM.search(body) if astra.ours(row) else None
        text = claim[0] if claim else body.strip() if body.strip() in ("/arche pause", "/arche resume") else ""
    elif astra.ours(row):
        if issue in astra.LEDGERS:
            try:
                astra.marks_in(row)
            except RuntimeError as error:
                raise Refusal("inconsistent", f"{error}. The controller cannot read it either.", "after_refresh") from None
        text = "\n".join(m[0] for pattern in (astra.RECORD, astra.SAME) for m in pattern.finditer(body))
    return dict(n=issue, c=row["created_at"], u=row["updated_at"], d=digest(row), t=text,
                a=row["author_association"], l=row["user"]["login"], **meaning(row))


def digest(row):
    whole = json.dumps([row["body"], row["author_association"], row["user"]["login"]])
    return hashlib.sha256(whole.encode()).hexdigest()[:24]


def meaning(row):
    """What the comment is, by the lines that only the controller writes, and which pieces it names.

    A discussion and its read marker have the same key. Together they are one review.
    """
    body = row["body"].replace("\r\n", "\n")
    trusted = astra.ours(row)
    found = OPERATION.search(body) if trusted else None
    more = {}
    if trusted and w.CLAIM.search(body):
        return dict(k="claim")
    if body.strip() in ("/arche pause", "/arche resume") and row["author_association"] == "OWNER":
        return dict(k=body.strip()[7:])
    head = HEADING.match(body) if trusted else None
    read = READ.match(body) if trusted else None
    if head or read:
        more["w"] = (head or read)[1]
    if found:
        more["o"] = f"{found[1]}-{found[2]}"
        return dict(k={"discussion": found[2], "ledger": "read_record", "notice": "notice", "pull": "report"}[found[3]], **more)
    if read:
        return dict(k="report" if read[2] == "the report follows" else "read_record", **more)
    if head:
        side = re.search(r"^## (?:Opus \S+ answer|(\S.*?) (?:review|certificates)\b)", body, re.M)
        return dict(k="notice" if not head[2] else "comment" if not side else "report" if side[1] else "answer", **more)
    return dict(k="comment", **more)


# ---- the copy of the boards ----

def folder():
    """build/coordination of this checkout, and no other place that a link leads to."""
    place = astra.ROOT / "build/coordination"
    if place.resolve() != astra.ROOT.resolve() / "build/coordination":
        raise Refusal("corrupt_state", "build/coordination leads out of this checkout.", "never")
    place.mkdir(parents=True, exist_ok=True, mode=0o700)
    return place


def store(name, value):
    """Whole or not at all: a new file takes the place of the old one."""
    text = json.dumps(value, separators=(",", ":"))
    if len(text) > LARGEST:
        raise Refusal("corrupt_state", "The local copy has grown past its limit. Delete build/coordination.", "never")
    with tempfile.TemporaryDirectory(dir=folder()) as place:
        new = Path(place) / name
        new.write_text(hashlib.sha256(text.encode()).hexdigest() + "\n" + text, encoding="utf-8")
        os.replace(new, folder() / name)


def load(name):
    """None if there is no file. A damaged one is set aside, so that the next command begins anew."""
    path = folder() / name
    try:
        if path.is_symlink() or path.stat().st_size > LARGEST + 100:
            raise ValueError
        seal, _, text = path.read_text(encoding="utf-8").partition("\n")
        if seal != hashlib.sha256(text.encode()).hexdigest():
            raise ValueError
        return json.loads(text)
    except FileNotFoundError:
        return None
    except (OSError, ValueError):
        with contextlib.suppress(OSError):
            os.replace(path, path.with_suffix(".damaged"))
        raise Refusal("corrupt_state", f"{name} was damaged and is set aside. Ask again: the boards are then read anew.") from None


@contextlib.contextmanager
def alone():
    with open(folder() / "lock", "w") as file:
        end = time.monotonic() + BUSY
        while True:
            try:
                fcntl.flock(file, fcntl.LOCK_EX | fcntl.LOCK_NB)
                break
            except OSError:
                if time.monotonic() > end:
                    raise Refusal("busy", "Another process of this checkout is reading the boards.") from None
                time.sleep(0.2)
        yield


class Boards:
    """All comments of the boards and the ledger by ID, and the branch tips. Nothing is kept before a read is complete."""

    def __init__(self, hub):
        self.hub = hub
        self.old = load("state.json")
        self.state = copy.deepcopy(self.old)
        if self.state and (self.state["schema"], self.state["repo"]) != (SCHEMA, REPO):
            self.state = None

    # ---- reading ----

    def count(self, issue):
        data, _ = self.hub.get(f"issues/{issue}")
        if data.get("url") != f"{API}/issues/{issue}":
            raise Refusal("inconsistent", f"#{issue} has moved out of this repository.")
        return data["comments"]

    def whole(self, issue):
        """Every comment of an issue or pull request, over all pages. The count before and after must fit."""
        for _ in range(3):
            before = self.count(issue)
            pages = [f"issues/{issue}/comments?per_page=100&page={n}" for n in range(1, before // 100 + 2)]
            found, size = {}, 0
            for first in range(0, len(pages), 6):
                for row in (row for page in self.hub.many(pages[first:first + 6]) for row in page):
                    home, row = checked(row)
                    if home != issue:
                        raise Refusal("inconsistent", f"A comment of #{home} came with those of #{issue}.")
                    found[row["id"]] = row
                    size += len(row["body"])
                if size > LARGEST:
                    raise Refusal("too_large", f"The comments of #{issue} are more than this tool holds at once.", "never")
            if before == len(found) == self.count(issue):
                return [found[i] for i in sorted(found)]
        raise Refusal("inconsistent", f"The comments of #{issue} did not fit their count in three reads.")

    def feed(self):
        """New and edited comments of the whole repository since the last read, with an overlap.

        An edit during the read moves a comment to the end, and another one can slip to a page that was read before.
        So more than one page is read again until a pass brings nothing new.
        """
        since = text_time(instant(self.state["since"]) - OVERLAP)
        found = {}
        for _ in range(6):
            new, page = False, 1
            while True:
                rows, _ = self.hub.get(f"issues/comments?since={since}&sort=updated&direction=asc&per_page=100&page={page}")
                for row in rows:
                    issue, row = checked(row)
                    known = found.get(row["id"])
                    if not known or row["updated_at"] >= known[1]["updated_at"] and row != known[1]:
                        found[row["id"]], new = (issue, row), True
                if len(rows) < 100:
                    break
                page += 1
            if page == 1 or not new:
                return found.values()
        raise Refusal("inconsistent", "The list of changed comments did not come to rest.")

    # ---- taking it over ----

    def note(self, what, at, **more):
        self.state["seq"] += 1
        self.state["events"].append(dict(seq=self.state["seq"], type=what, at=at, **more))

    def told(self, what, ident, item, **more):
        """An event about a comment: what it is, never what it says."""
        about = {k: item[v] for k, v in (("work", "w"), ("op", "o")) if v in item}
        if item["k"] == "claim":
            claim = self.claim_in(item)
            about = {k: claim[k] for k in ("round", "state", "turn") if k in claim} | {"work": claim["name"]}
            if claim.get("pending"):
                about["phase"] = claim["pending"]["phase"]
        # nobody says when a comment was deleted: only when that was found
        at = text_time(self.hub.date) if what == "comment_deleted" else item["u"]
        self.note(what, at, is_a=item["k"], ref=f"comment:{ident}", on=item["n"], **about, **more)

    @staticmethod
    def claim_in(item):
        try:
            claim = json.loads(w.CLAIM.search(item["t"])[1])
            if not (NAME.fullmatch(claim["name"]) and claim["kind"] in ("certify", "review")
                    and claim["state"] in ("working", "done", "back") and claim["units"]
                    and all(isinstance(u, str) and UNIT.fullmatch(u) for u in claim["units"])
                    and type(claim.get("round", 1)) is int and claim.get("turn") in (None, w.OPUS, w.ASTRA, w.CLOSED, w.PENDING)
                    and (not claim.get("pending") or claim["pending"]["phase"] in ("report", "answer"))
                    and instant(claim["at"]).tzinfo):
                raise ValueError
            return claim
        except (KeyError, TypeError, ValueError, AttributeError):
            raise Refusal("inconsistent", "A claim on the board cannot be read. The controller cannot read it either.",
                          "after_refresh", link=f"{WEB}/issues/{item['n']}") from None

    def take(self, issue, row, quiet=False):
        """One comment as GitHub has it now."""
        items, ident = self.state["items"], str(row["id"])
        old = items.get(ident)
        if issue not in tracked():
            if old:
                del items[ident]
                self.note("comment_moved", row["updated_at"], ref=f"comment:{ident}", on=issue, was=old["n"])
            seen = self.state["recent"].get(ident)
            now = [row["updated_at"], digest(row)]
            if seen == now or seen and now[0] < seen[0]:
                return
            self.state["recent"][ident] = now
            if not quiet:
                new = not seen and row["created_at"] >= text_time(instant(self.state["since"]) - OVERLAP)
                self.told("comment_new" if new else "comment_edited", ident, kept(issue, row))
            return
        new = kept(issue, row)
        if old and new["u"] < old["u"]:
            return  # a copy at GitHub that lags behind
        if new["k"] == "claim":
            self.claim_in(new)  # refuses one that cannot be read
        items[ident] = new
        self.state["gone"].pop(ident, None)
        if quiet or old == new:
            return
        if old and old["n"] != issue:
            self.told("comment_moved", ident, new, was=old["n"])
        elif not old:
            self.told("comment_new", ident, new)
        else:
            self.told("comment_edited", ident, new, **({"same_text": True} if old["d"] == new["d"] else {}))

    def reconcile(self, issue):
        """Compare every ID. Only this finds a deletion that an addition hides, and which comment is gone."""
        first = str(issue) not in self.state["full"]
        start = self.hub.date
        rows = self.whole(issue)
        for row in rows:
            self.take(issue, row, quiet=first)
        there = {str(row["id"]) for row in rows}
        missing = [i for i, item in self.state["items"].items() if item["n"] == issue and i not in there]
        if len(missing) > SHOWN:
            raise Refusal("inconsistent", f"{len(missing)} comments of #{issue} are missing at once. Look at the issue.")
        for ident in missing:
            try:
                row, _ = self.hub.get(f"issues/comments/{ident}")
            except Gone:
                self.lose(ident)
                continue
            home, row = checked(row)
            if home == issue:
                raise Refusal("inconsistent", f"Comment {ident} exists and is missing in the list of #{issue}.")
            self.take(home, row)
        self.state["full"][str(issue)] = text_time(start)
        self.state["generation"] += 1

    def lose(self, ident):
        item = self.state["items"][ident]
        claims = self.claims() if item["k"] == "claim" else []
        del self.state["items"][ident]
        more = {}
        if item["k"] == "claim":
            claim = next(c for c in claims if c["comment"] == int(ident))
            # `next` withdraws its own fresh claim if an earlier one holds a unit, or if a pause came in between
            lost = claims.paused or any(c["comment"] < claim["comment"] and w.holds(c, claims) and (
                c["name"] == claim["name"] or set(c["units"]) & set(claim["units"])) for c in claims)
            if claim["state"] == "working" and not claim.get("pending") and lost:
                more["withdrawn"] = True
            else:
                self.state["gone"][ident] = dict(name=claim["name"], units=claim["units"], url=claim["url"])
        self.told("comment_deleted", ident, item, **more)

    def tips(self):
        data, etag = self.hub.get("git/matching-refs/heads", self.state["etag"])
        if data is None:
            return
        try:
            now = {r["ref"].removeprefix("refs/heads/"): r["object"]["sha"] for r in data if r["ref"].startswith("refs/heads/")}
            if not now or not all(SHA.fullmatch(s) for s in now.values()):
                raise ValueError
        except (KeyError, TypeError, ValueError):
            raise Refusal("inconsistent", "The list of branches cannot be read.") from None
        old, self.state["refs"], self.state["etag"] = self.state["refs"], now, etag
        if old:
            at = text_time(self.hub.date)
            for name in sorted(old.keys() | now.keys()):
                if old.get(name) != now.get(name):
                    self.note("branch_moved" if name in old and name in now else "branch_new" if name in now else "branch_gone",
                              at, branch=name, **{k: v[name] for k, v in (("sha", now), ("was", old)) if name in v})

    def refresh(self, counts=False, tips=False, full=False):
        """Bring the copy up to date, or refuse and leave the old one as it was."""
        with within(self):
            fresh = not self.state
            if fresh:
                self.state = dict(schema=SCHEMA, repo=REPO, epoch=secrets.token_hex(4), seq=0, generation=0, since=None,
                                  counted=None, full={}, items={}, recent={}, gone={}, events=[], refs={}, etag=None, heads={})
                self.count(astra.LEDGER)  # for GitHub's time, before anything else
                self.state["since"] = text_time(self.hub.date)
            before = len(self.state["events"])
            rows = list(self.feed())  # first, so that its start is the next `since`
            start = self.hub.date  # of the first answer to this command
            if start - instant(self.state["since"]) > TOO_OLD:
                self.old = self.state = None
                return self.refresh(counts, tips, full)
            due = [n for n in tracked() if full or str(n) not in self.state["full"]
                   or start - instant(self.state["full"][str(n)]) >= FULL_EVERY]
            if not fresh:
                self.adopt(rows)
            for issue in due:
                self.reconcile(issue)
            if fresh:
                self.adopt(rows, quiet=True)
            if tips:
                self.tips()
            touched = any(e.get("on") in tracked() for e in self.state["events"][before:])
            if counts or due or touched or start - instant(self.state["counted"]) >= COUNT_EVERY:
                self.compare(start)
            self.state["since"] = text_time(start)
            edge = text_time(start - 2 * OVERLAP)
            self.state["recent"] = {k: v for k, v in self.state["recent"].items() if v[0] >= edge}
            self.state["events"] = self.state["events"][-EVENTS:]
            self.state["gone"] = dict(list(self.state["gone"].items())[-GONE:])
            self.claims()  # refuses what the controller could not read
        self.save()

    def save(self):
        if self.state != self.old:
            store("state.json", self.state)
            self.old = copy.deepcopy(self.state)

    def adopt(self, rows, quiet=False):
        for issue, row in sorted(rows, key=lambda r: (r[1]["updated_at"], r[1]["id"])):
            self.take(issue, row, quiet)

    def compare(self, start):
        """The number of comments that GitHub states against the IDs that are known."""
        for attempt in range(4):
            stated = dict(zip(tracked(), self.hub.many([f"issues/{n}" for n in tracked()])))
            if any(d.get("url") != f"{API}/issues/{n}" for n, d in stated.items()):
                raise Refusal("inconsistent", "A board has moved out of this repository.")
            have = collections.Counter(item["n"] for item in self.state["items"].values())
            bad = [n for n in tracked() if stated[n]["comments"] != have[n]]
            if not bad:
                self.state["counted"] = text_time(start)
                return
            if attempt:  # the first time a comment may just have come in between
                for issue in bad:
                    self.reconcile(issue)
            self.adopt(self.feed())
        raise Refusal("inconsistent", "The boards did not fit their counts in four reads.")

    # ---- the same facts, through the functions of the controller ----

    def rows(self, issue):
        """Comments of a tracked issue in the form in which astra.comments gives them."""
        for ident in sorted((i for i, item in self.state["items"].items() if item["n"] == issue), key=int):
            item = self.state["items"][ident]
            yield dict(id=int(ident), body=item["t"], author_association=item["a"], user={"login": item["l"]},
                       html_url=f"{WEB}/issues/{issue}#issuecomment-{ident}")

    def claims(self):
        with within(self):
            return w.board()

    def records(self):
        with within(self):
            return astra.ledger()[0]


def no_write(*_, **__):
    raise Refusal("forbidden", "This tool never writes to GitHub.", "never")


def shown(name):
    done = launch([*git_start(), "cat-file", "-p", name])
    return None if done.returncode else done.stdout.decode("utf-8")


@contextlib.contextmanager
def within(boards):
    """Run functions of the controller on our copy: no request, no write, only reads of Git, and GitHub's clock."""
    if astra.REPO != REPO:
        raise Refusal("forbidden", "GITHUB_REPOSITORY names another repository.", "never")
    ours = {(astra, "comments"): boards.rows,
            (astra, "history"): lambda n: list(boards.rows(n)), (astra, "count"): lambda n: len(list(boards.rows(n))),
            (astra, "gh"): no_write, (astra, "git"): git, (astra, "shown"): shown,
            (w, "now"): lambda: boards.hub.date}
    before = {(place, name): getattr(place, name) for place, name in ours}
    for (place, name), value in ours.items():
        setattr(place, name, value)
    try:
        yield
    finally:
        for (place, name), value in before.items():
            setattr(place, name, value)


# ---- comparisons of fixed commits, which never change ----

@functools.cache
def algorithm():
    """Another version of the code that makes fingerprints, or of this file, makes its own comparisons."""
    files = [Path(m.__file__) for m in (astra, w)] + [Path(__file__)]
    return hashlib.sha256(b"\0".join(f.read_bytes() for f in files)).hexdigest()[:16]


class Comparisons:
    def __init__(self):
        self.kept = load("comparisons.json") or {}
        self.hits, self.new = 0, 0
        self.tree = functools.lru_cache(maxsize=4)(astra.Tree)

    def once(self, make, *key):
        """The key holds every commit that goes in. What was used last stays longest."""
        name = json.dumps([REPO, algorithm(), *key])
        if name in self.kept:
            self.hits += 1
            self.kept[name] = self.kept.pop(name)
        else:
            self.new += 1
            self.kept[name] = make()
        return self.kept[name]

    def save(self):
        if self.new:
            store("comparisons.json", dict(list(self.kept.items())[-COMPARISONS:]))

    def view(self, unit, chapter, assignment=None):
        """The files of a unit at one commit, or at two for an inquiry whose assignment comes from another."""
        def make():
            tree = self.tree(chapter)
            if assignment:
                tree = w.with_assignment(tree, unit, self.tree(assignment))
            if not tree.has(unit):
                return None
            drills = [u for u in w.with_drills([unit]) if u != unit and tree.has(u)]
            paths = tree.parts(unit)
            apart = {f"library/inquiries/{unit.partition(':')[2]}.yaml"} if assignment else set()
            sizes = {}
            for sha, some in ((chapter, [p for p in paths if p not in apart]), (assignment, sorted(apart))):
                for line in git("ls-tree", "-z", "-l", sha, "--", *some).split("\0") if some else ():
                    if line:
                        meta, path = line.split("\t", 1)
                        sizes[path] = int(meta.split()[3])
            return dict(fingerprint=tree.fingerprint(unit), drills=drills,
                        files=[[p, tree.files[p], sizes[p], p in apart] for p in paths])
        return self.once(make, "view", unit, chapter, assignment)

    def newest(self, unit, main, ahead):
        """The commit that holds the present text of a merged unit, by the rule of astra.present."""
        fork = git("merge-base", main, ahead).strip()

        def make():
            old, new = ((t.fingerprint(unit) if t.has(unit) else None) for t in (self.tree(fork), self.tree(ahead)))
            return ahead if new and new != old else main
        return self.once(make, "newest", unit, main, ahead, fork)

    def changed(self, unit, before, after, plan):
        """Paths of the unit that differ. `before` and `after` are (chapter, assignment)."""
        fork = git("merge-base", before[0], after[0], fails=True).strip()

        def make():
            old, new = ({f[0]: f[1] for f in (self.view(unit, *at) or {"files": []})["files"]} for at in (before, after))
            return sorted(p for p in old.keys() | new.keys() if old.get(p) != new.get(p))
        return self.once(make, "changed", unit, before, after, fork, plan)


def here(sha):
    return bool(sha and SHA.fullmatch(sha) and git("cat-file", "-t", sha, fails=True).strip() == "commit")


# ---- the four commands ----

def envelope(boards, cursor=True):
    state = boards.state
    out = dict(fresh=True, as_of=text_time(boards.hub.date), generation=state["generation"],
               checked=dict(counts=state["counted"], ids=min(state["full"].values())))
    return out | ({"cursor": f"{state['epoch']}.{state['seq']}"} if cursor else {})


def live(claims):
    after = {c.get("after") for c in claims}
    return [c for c in claims if c["comment"] not in after and c["state"] != "back"]


def pending(claim):
    return dict(name=claim["name"], phase=claim["pending"]["phase"], url=claim["url"])


def waits(claim, claims):
    """In whose hands a live claim is. A pending handoff is in nobody's until it is recovered."""
    if claim.get("pending") or claim.get("turn") == w.PENDING:
        return "pending"
    if claim["state"] == "working":
        return "working" if w.holds(claim, claims) else "expired"
    return claim.get("turn", w.OPUS)


def lost_claims(boards, claims):
    """Claims whose comment was deleted, and which no later claim replaces."""
    out = []
    for ident, old in boards.state["gone"].items():
        if not any(c["comment"] > int(ident) and (c["name"] == old["name"] or set(c["units"]) & set(old["units"])) for c in claims):
            out.append(dict(old, comment=int(ident)))
    return out


def status(hub, waiting=None, after=0, full=False):
    boards = Boards(hub)
    boards.refresh(counts=True, full=full)
    claims = boards.claims()
    with within(boards):
        said = w.status(claims)
        turns = {c["comment"]: waits(c, claims) for c in live(claims)}
        side = {"opus": w.OPUS, "astra": w.ASTRA}.get(waiting)
        mine = [dict(name=c["name"], kind=c["kind"], round=c.get("round", 1), hours=round(w.age(c), 1), comment=c["comment"])
                for c in claims if side and turns.get(c["comment"]) == side and c["comment"] > after]
    out = dict(envelope(boards), paused=said["paused"], board=said["board"], remaining=said["remaining"],
               ledger=said["ledger"], state=said["state"], reason=said["reason"], capacity=said["capacity"],
               pending=said["pending"][:SHOWN], turns=dict(collections.Counter(turns.values())),
               resume=[r["name"] for r in said["resume"]],
               conflicts=[dict(type="claim_deleted", name=c["name"], url=c["url"]) for c in lost_claims(boards, claims)][:SHOWN])
    if len(said["pending"]) > SHOWN:
        out["more_pending"] = len(said["pending"]) - SHOWN
    if waiting:
        out["waiting"] = mine[:SHOWN]
        out["next_after"] = mine[SHOWN - 1]["comment"] if len(mine) > SHOWN else None
    return out


DO = {
    "pending": "The handoff stopped halfway. The work stays reserved. One appointed operator runs the controller's "
               "`recover`. Nobody else answers it, takes it or puts it back.",
    "working": "Another session holds this piece. Leave it alone unless the claim is yours.",
    "expired": "The claim has run out. Only the controller's `next` decides who goes on.",
    w.OPUS: "The writer is next. Read the whole discussion, then use the controller's `answer`.",
    w.ASTRA: "The reviewer is next. The controller's `next` gives it out. Read the whole discussion and the texts.",
    w.CLOSED: "The discussion is closed. That does not say that anything was attached, merged or published.",
    "back": "The piece was put back. The controller may give its units out again.",
    "taken over": "A later round goes on with this piece. Ask for it by its name."}


def find(claims, name):
    """(the claim that stands for this name, other live claims with it)"""
    same = [c for c in claims if name in (c["name"], str(c["comment"]))]
    now = [c for c in live(claims) if c in same]
    if name.isdigit() and same:
        return same[0], []
    now.sort(key=lambda c: (not c.get("pending"), c["comment"]))
    return (now[0], now[1:]) if now else (same[-1] if same else None, [])


def odd(claim):
    """Fields of a claim that are not what the controller writes. They are named and not shown."""
    shas = claim.get("shas", {})
    good = dict(
        said=claim.get("said") is None or bool(LINK.fullmatch(str(claim["said"]))),
        place=claim.get("place") is None or type(claim["place"]) is int and claim["place"] > 0,
        shas=isinstance(shas, dict) and all(k in claim["units"] and SHA.fullmatch(str(v)) for k, v in shas.items()),
        assignment_sha=claim.get("assignment_sha") is None or bool(SHA.fullmatch(str(claim["assignment_sha"]))),
        start=claim.get("start") is None or bool(BRANCH.fullmatch(str(claim["start"]))),
        lane=claim.get("lane") is None or bool(NAME.fullmatch(str(claim["lane"]))),
        trail=isinstance(claim.get("trail", []), list) and all(
            isinstance(t, dict) and t.keys() == {"on", "said"} and type(t["on"]) is int and t["on"] > 0
            and LINK.fullmatch(str(t["said"])) for t in claim.get("trail", [])),
        left=all(isinstance(x, str) and re.fullmatch(r"[\w./#:'-]+", x) for x in claim.get("left") or []))
    return [k for k, fine in good.items() if not fine]


def rounds(claim, claims):
    """This claim and the earlier rounds of the same piece, the newest first."""
    by_id, out = {c["comment"]: c for c in claims}, [claim]
    while (before := by_id.get(out[-1].get("after"))) and before not in out:
        out.append(before)
    return out


def pull_request(hub, boards, number):
    """The state of a pull request now, or None if the number is that of an issue."""
    try:
        pull, _ = hub.get(f"pulls/{number}")
    except Gone:
        return None
    head, base = pull["head"], pull["base"]
    if (base["repo"] or {}).get("full_name") != REPO or not SHA.fullmatch(head["sha"]):
        raise Refusal("inconsistent", f"#{number} is not a pull request of this repository.")
    boards.state["heads"][str(number)] = head["ref"]
    fork = (head["repo"] or {}).get("full_name") != REPO
    return dict(number=number, state="merged" if pull.get("merged_at") else pull["state"], draft=bool(pull["draft"]),
                head=head["sha"], branch=head["ref"] if BRANCH.fullmatch(head["ref"]) else None,
                base=base["ref"] if BRANCH.fullmatch(base["ref"]) else None, **({"fork": True} if fork else {}))


class Task:
    """What `get` says of one claim."""

    def __init__(self, hub, boards, claim, claims):
        self.hub, self.boards, self.claim, self.claims = hub, boards, claim, claims
        self.refs, self.gaps, self.comparisons = boards.state["refs"], [], Comparisons()
        place = claim.get("place")
        self.pull = pull_request(hub, boards, place) if place and place not in tracked() else None
        self.records = boards.records()
        late = ledgers.behind()
        if late:
            self.gap(f"Records may be missing: {late}.")

    def gap(self, text):
        if text not in self.gaps:
            self.gaps.append(text)

    def present(self, unit):
        """(chapter commit, assignment commit) of the text that counts now."""
        main, ahead = (self.refs.get(b.removeprefix("origin/")) for b in ("main", astra.AHEAD))

        def open_head(number):
            pull = self.pull if self.pull and number == self.pull["number"] else pull_request(self.hub, self.boards, number)
            return pull["head"] if pull and pull["state"] == "open" else None
        if self.claim.get("assignment_sha"):
            chapter, assignment = self.plan().get("inquiry_sources", {}).get(unit, (self.claim.get("place"), "working"))
            return tuple((open_head(n) if type(n) is int and n not in tracked() else None) or ahead or main for n in (chapter, assignment))
        head = self.pull["head"] if self.pull and self.pull["state"] == "open" else None
        if head:
            return head, None
        if ahead and not (here(main) and here(ahead)):
            self.gap("The newest main or working branch is not in this checkout. Run `git fetch origin`.")
            return None, None
        return (self.comparisons.newest(unit, main, ahead) if ahead else main), None

    @functools.cache
    def plan(self):
        with within(self.boards):
            return w.plan()

    def sources(self):
        """Each unit at the commits of the claim, whether a record says that it was read, and what changed since."""
        claim, out = self.claim, []
        read = {(r["unit"], r["text"]): r for r in reversed(self.records)}
        shallow = git("rev-parse", "--is-shallow-repository").strip() == "true"
        if shallow:
            self.gap("This checkout has no full history. What changed since is not compared.")
        plan = git("rev-parse", "--verify", "--quiet", f"origin/main:{w.NOTES}/plan.json", fails=True).strip()
        for unit in claim["units"]:
            chapter, assignment = claim.get("shas", {}).get(unit), claim.get("assignment_sha")
            row = dict(unit=unit, sources=[dict(part="chapter" if assignment else "whole", sha=chapter)]
                       + ([dict(part="assignment", sha=assignment)] if assignment else []))
            out.append(row)
            lacking = [s for s in (chapter, assignment) if s and not here(s)]
            if not chapter or lacking:
                self.gap(f"Commit {(lacking or ['of ' + unit])[0]} is not in this checkout. Run `git fetch origin`.")
                continue
            view = self.comparisons.view(unit, chapter, assignment)
            if not view:
                self.gap(f"{unit} is not at the commit that the claim names.")
                continue
            row["fingerprint"] = view["fingerprint"]
            for source in row["sources"]:
                source["files"] = [dict(path=p, blob=b, bytes=n) for p, b, n, apart in view["files"]
                                   if apart == (source["part"] == "assignment")]
            row["record"] = read.get((unit, view["fingerprint"]), {}).get("url")
            for drills in view["drills"]:
                if drills not in claim["units"]:
                    row["drills_not_in_claim"] = drills
            if shallow:
                continue
            now = self.present(unit)
            if not now[0] or not all(here(s) for s in now if s):
                self.gap(f"The present text of {unit} is not in this checkout. Run `git fetch origin`.")
                continue
            current = self.comparisons.view(unit, *now)
            row["now"] = dict(sha=now[0], **({"assignment_sha": now[1]} if now[1] else {}),
                              changed=self.comparisons.changed(unit, (chapter, assignment), now, plan),
                              record=read.get((unit, current["fingerprint"]), {}).get("url") if current else None)
        return out

    def certificates(self):
        """Branches and targets of a piece of certificates. Whether they are attached is asked with --evidence."""
        claim = self.claim
        branch = w.branch_of(claim["name"])
        return dict(start=claim.get("start"), start_sha=self.refs.get(claim.get("start")), branch=branch,
                    sha=self.refs.get(branch), units=claim["units"], left=(claim.get("left") or [])[:SHOWN],
                    attached="not asked")

    def attached(self):
        """The comparison of `board --acceptance`, for this piece alone. A closed discussion proves no attachment."""
        if waits(self.claim, self.claims) != w.CLOSED:
            return "discussion not closed"
        pulls, page = [], 1
        while True:
            some, _ = self.hub.get(f"pulls?state=open&sort=created&direction=asc&per_page=100&page={page}")
            pulls += some
            if len(some) < 100:
                break
            page += 1
        chain = {c["comment"] for c in rounds(self.claim, self.claims)}
        mine = [c for c in self.claims if c["comment"] in chain]
        with within(self.boards):
            rows = astra_acceptance.report(mine, pulls, self.refs)
        if not rows:
            return "no open certificate pull request"
        row = rows[0]
        if "unknown" in row:
            self.gap("Whether the certificates are attached could not be compared. Run `board --acceptance`.")
        return dict(targets=row["targets"], proposal=row["proposal"], source=row["source"],
                    **({"unknown": row["unknown"]} if "unknown" in row else {}))

    def delivery(self):
        """What is known of the last handoff. A record on the ledger alone proves none."""
        claim = self.claim
        if claim.get("pending") or claim.get("turn") == w.PENDING:
            return "pending"
        if claim["state"] == "done":
            return "delivered" if claim.get("said") else "unconfirmed"
        marked = any(r["unit"] in claim.get("shas", {}) and r["sha"] == claim["shas"][r["unit"]]
                     and int(LINK.fullmatch(r["url"])[1]) > claim["comment"] for r in self.records)
        return "unconfirmed" if marked else "not handed in"


def get(hub, name, evidence=False):
    if not NAME.fullmatch(name):
        raise Refusal("invalid_request", "A piece has a name such as ReadGame1, or the number of its claim.", "never")
    boards = Boards(hub)
    boards.refresh(counts=True, tips=True)
    claims = boards.claims()
    claim, others = find(claims, name)
    lost = [c for c in lost_claims(boards, claims) if name in (c["name"], str(c["comment"]))
            or claim and set(c["units"]) & set(claim["units"])]
    if not claim:
        if lost:
            raise Refusal("claim_deleted", "The claim was on the board and its comment is gone. Ask the coordinator.",
                          "after_refresh", True, link=lost[0]["url"])
        raise Refusal("not_found", "No claim has this name.", "never", True)
    # The claim itself, once more: what follows rests on this one comment.
    try:
        issue, row = checked(hub.get(f"issues/comments/{claim['comment']}")[0])
    except Gone:
        raise Refusal("inconsistent", "The claim was deleted while it was read.") from None
    if kept(issue, row) != boards.state["items"][str(claim["comment"])]:
        raise Refusal("inconsistent", "The claim changed while it was read. Ask again.")
    with within(boards):
        task = Task(hub, boards, claim, claims)
        followed = w.followed(claim, claims)
        turn = "taken over" if followed else "back" if claim["state"] == "back" else waits(claim, claims)
        held = w.holds(claim, claims)
        hours = w.STILL if claim["kind"] == "review" and claim.get("round", 1) > 1 else w.STALE
        until = text_time(instant(claim["at"]) + datetime.timedelta(hours=hours)) if turn == "working" else None
        wrong = odd(claim)
        if wrong:
            raise Refusal("inconsistent", f"The claim has fields that the controller does not write: {', '.join(wrong)}.",
                          "after_refresh", link=claim["url"])
        chain = rounds(claim, claims)
        said = [s for c in chain for s in (c.get("said"), *(t["said"] for t in reversed(c.get("trail", []))))
                if s and LINK.fullmatch(str(s))]
        current = claim.get("said") if claim["state"] == "done" and turn != "pending" else None
        conflicts = [dict(type="claim_deleted", url=c["url"]) for c in lost]
        conflicts += [dict(type="same_name", url=c["url"]) for c in others]
        out = dict(
            envelope(boards), name=claim["name"], kind=claim["kind"], round=claim.get("round", 1), state=claim["state"],
            turn=turn, claim=claim["url"], paused=claims.paused,
            holder=dict(claim=claim["comment"], signs="Sol" if claim.get("sol_lane") and claim.get("round", 1) == 1 else w.ASTRA,
                        until=until) if held else None,
            **({"pending": pending(claim)} if claim.get("pending") else {}), **({"lane": claim["lane"]} if claim.get("lane") else {}),
            discussion=dict(ref=f"discussion:{claim['name']}", on=claim.get("place"), last=current,
                            earlier=list(dict.fromkeys(s for s in said if s != current))[:10]),
            # three facts, and none of them implies another
            settled=turn == w.CLOSED, delivery=task.delivery(),
            reviews=sum(c["state"] == "done" and not c.get("pending") and bool(c.get("said")) for c in chain)
            if claim["kind"] == "review" else None,
            pull=task.pull)
        if claim["kind"] == "review":
            out["texts"] = task.sources()
        else:
            out["certificates"] = task.certificates()
            if evidence:
                out["certificates"]["attached"] = task.attached()
        out["conflicts"], out["gaps"] = conflicts, task.gaps
        out["do"] = ("Do not act on this piece before the coordinator has cleared the conflict." if conflicts else DO[turn])
    task.comparisons.save()
    boards.save()
    return out


def changes(hub, cursor=None, work=None, limit=SHOWN, full=False):
    if cursor is not None and not re.fullmatch(r"[0-9a-f]{8}\.\d{1,12}", cursor):
        raise Refusal("invalid_request", "A cursor is what an earlier answer gave.", "never")
    if work is not None and not NAME.fullmatch(work):
        raise Refusal("invalid_request", "A piece has a name such as ReadGame1.", "never")
    boards = Boards(hub)
    boards.refresh(tips=True, full=full)
    state, claims = boards.state, boards.claims()
    out = dict(envelope(boards, cursor=False), paused=claims.paused)
    newest = f"{state['epoch']}.{state['seq']}"
    if cursor is None:
        return dict(out, events=[], more=False, cursor=newest)
    epoch, _, seen = cursor.partition(".")
    first = state["events"][0]["seq"] if state["events"] else state["seq"] + 1
    if epoch != state["epoch"] or not first - 1 <= int(seen) <= state["seq"]:
        raise Refusal("cursor_reset", "What happened since this cursor is no longer known. Use `get` once for your piece, "
                      "then go on from the new cursor.", "after_refresh", True, cursor=newest)
    events = [e for e in state["events"] if e["seq"] > int(seen)]
    if work and events:
        events = list(filter(concerns(hub, boards, claims, work), events))
        boards.save()
    some = events[:limit]
    more = len(events) > limit
    return dict(out, events=some, more=more, cursor=f"{epoch}.{some[-1]['seq']}" if more else newest)


def concerns(hub, boards, claims, work):
    """Whether an event touches this piece: its claims, its pull request, or a branch that it reads or writes."""
    chain = [c for c in claims if c["name"] == work]
    places = ({c.get("place") for c in chain} | {t["on"] for c in chain for t in c.get("trail", [])}) - {None, *tracked()}
    refs = {f"comment:{c['comment']}" for c in chain} | {f"comment:{i}" for i, c in boards.state["gone"].items() if c["name"] == work}
    branches = {c["start"] for c in chain if "start" in c} | {w.branch_of(work)}
    for number in places:
        if str(number) not in boards.state["heads"]:
            pull_request(hub, boards, number)
        branches.add(boards.state["heads"].get(str(number)))
    return lambda e: (e.get("work") == work or e.get("ref") in refs or e.get("on") in places or e.get("branch") in branches)


# ---- reading the text behind a reference ----

PART = r"(?!(?:\.{1,2}|\.[gG][iI][tT])(?:/|$))[^\x00-\x1f\x7f\\:*?\[\]/]+"  # of a path: not empty, `.`, `..` or `.git`
PATH = rf"(?P<path>{PART}(?:/{PART})*)"
REFERENCES = {
    "discussion": re.compile(rf"discussion:(?P<name>{NAME.pattern})"),
    "comment": re.compile(rf"comment:(?P<id>{NUMBER})"),
    "blob": re.compile(rf"blob:(?P<sha>{SHA.pattern}):{PATH}"),
    "diff": re.compile(rf"diff:(?P<old>{SHA.pattern})\.\.(?P<sha>{SHA.pattern}):{PATH}"),
    "finding": re.compile(r"finding:f_[a-z0-9]{6,40}\.\d+\.\d+"),
    "event": re.compile(r"event:\d+")}
SECRET = re.compile(r"gh[pousr]_[A-Za-z0-9]{20,}|github_pat_\w{20,}|\bsk-[\w-]{20,}|\bAKIA[A-Z0-9]{16}\b"
                    r"|-----BEGIN [A-Z ]*PRIVATE KEY-----[\s\S]*?(?:-----END [A-Z ]*PRIVATE KEY-----|\Z)")
PERSONAL = re.compile(r"(?<![\w.])/(?:home|Users)/[\w.-]+|\b[\w.+-]+@[\w-]+(?:\.[\w-]+)+\b")


def reference(ref):
    """(kind, its parts), or a refusal."""
    kind = ref.partition(":")[0]
    found = REFERENCES[kind].fullmatch(ref) if kind in REFERENCES else None
    parts = found.groupdict() if found else {}
    if not found or len(ref) > 400:
        raise Refusal("invalid_ref", "Not a reference: use discussion:NAME, comment:ID, blob:COMMIT:PATH or "
                      "diff:COMMIT..COMMIT:PATH.", "never")
    if kind in ("finding", "event"):
        raise Refusal("not_available", "GitHub keeps no findings or events with numbers of their own. "
                      "Read the discussion.", "never")
    return kind, parts


def clean(text, prose):
    """(the text without secrets, how many were taken out). A source is mathematics: only secrets go there."""
    text, n = SECRET.subn("[removed]", text)
    if prose:
        text, m = PERSONAL.subn("[removed]", text)
        n += m
    return text, n


def said_by(row):
    return dict(ref=f"comment:{row['id']}", author=row["user"]["login"], at=row["created_at"],
                **({"edited": row["updated_at"]} if row["updated_at"] != row["created_at"] else {})), row["body"]


def discussion(hub, name):
    """([(who and when, text)], how the piece stands): all pages of the pull request; of a board or the ledger, what
    names the piece."""
    with alone():
        boards = Boards(hub)  # inside: a copy loaded before the lock could be saved over that of a newer poll
        boards.refresh(counts=True)
    claims = boards.claims()
    claim, _ = find(claims, name)
    if not claim:
        raise Refusal("not_found", "No claim has this name.", "never", True)
    chain = rounds(claim, claims)
    if any("trail" in odd(c) for c in chain):
        raise Refusal("inconsistent", "The claim does not say clearly where the discussion was before.", "after_refresh", link=claim["url"])
    trail = [t for c in reversed(chain) for t in c.get("trail", [])]
    places = list(dict.fromkeys([t["on"] for t in trail] + [c["place"] for c in reversed(chain) if type(c.get("place")) is int]))
    links = [c.get("said") for c in chain] + [t["said"] for t in trail]
    linked = {int(LINK.fullmatch(s)[1]) for s in links if s and LINK.fullmatch(str(s))}
    named = re.compile(rf"(?<![\w.-]){re.escape(claim['name'])}(?![\w-]|\.\w)")
    marks = tuple(f"<!-- arche-op {c['comment']}-" for c in chain)
    ids = {c["comment"] for c in claims}
    parts = []
    for place in places:
        rows = boards.whole(place)
        if place in tracked():
            rows = [r for r in rows if r["id"] not in ids and (
                r["id"] in linked or named.search(r["body"]) or any(m in r["body"] for m in marks))]
        else:
            issue, _ = hub.get(f"issues/{place}")  # the report of a certificate is the text of its pull request
            parts.append((dict(ref=f"pull:{place}", author=issue["user"]["login"], at=issue["created_at"]), issue["body"] or ""))
        parts += [said_by(r) for r in rows]
    missing = linked - {int(p[0]["ref"].partition(":")[2]) for p in parts}
    for ident in sorted(missing):  # an earlier round may have been discussed elsewhere
        try:
            parts.append(said_by(checked(hub.get(f"issues/comments/{ident}")[0])[1]))
        except Gone:
            parts.append((dict(ref=f"comment:{ident}", author="", at="", deleted=True), ""))
    if sum(len(text) for _, text in parts) > LARGEST:
        raise Refusal("too_large", "This discussion is more than this tool holds at once.", "never")
    # without the time of the claim, which its holder renews while reading
    stands = [{k: v for k, v in c.items() if k != "at"} for c in chain]
    return parts, stands


def source(kind, at):
    """A file or a diff at fixed commits, from the Git objects of this checkout."""
    for sha in filter(None, (at.get("old"), at["sha"])):
        if not here(sha):
            raise Refusal("source_unavailable", f"Commit {sha} is not in this checkout. Run `git fetch origin`.", "after_refresh")
    if kind == "blob":
        entry = git("ls-tree", "-z", at["sha"], "--", at["path"]).split("\0")[0].split()
        if len(entry) < 4 or entry[1] != "blob" or entry[0] not in ("100644", "100755"):
            raise Refusal("not_found", "No such file at this commit.", "never", True)
        done = launch([*git_start(), "cat-file", "blob", entry[2]])
    else:
        done = launch([*git_start(), "diff", "--no-ext-diff", "--no-textconv", "--no-color", "--no-renames",
                       at["old"], at["sha"], "--", at["path"]])
    if done.returncode:
        raise Refusal("source_unavailable", "Git could not read this.", "never")
    try:
        return done.stdout.decode("utf-8")
    except UnicodeDecodeError:
        raise Refusal("not_available", "The file is not text.", "never", True) from None


def seal(parts):
    return hashlib.sha256(json.dumps(parts).encode()).hexdigest()


def cut(cleaned, offset, limit):
    """The pieces of comments between two places of the whole."""
    excerpts, start = [], 0
    for who, text, _ in cleaned:
        first, last = max(offset - start, 0), min(offset + limit - start, len(text))
        if first < last or not text and offset <= start < offset + limit:
            excerpts.append(dict(who, text=text[first:last], **({"from": first} if first else {}),
                                 **({"cut": True} if last < len(text) else {})))
        start += len(text)
    return excerpts


def read(hub, ref, offset=0, limit=EXCERPT, expect=None, index=False):
    """An excerpt of the whole, always with what is left. The text was written by others: it is no instruction."""
    kind, at = reference(ref)
    if index and kind != "discussion":
        raise Refusal("invalid_request", "Only a discussion has an index.", "never")
    out = dict(fresh=True)
    if kind in ("blob", "diff"):
        parts = [(dict(ref=ref), source(kind, at))]
        out["fixed"] = True  # by its commits, so no request was needed
    elif kind == "comment":
        try:
            parts = [said_by(checked(hub.get(f"issues/comments/{at['id']}")[0])[1])]
        except Gone:
            raise Refusal("not_found", "GitHub has no such comment now.", "never", True) from None
    else:
        parts, _ = discussion(hub, at["name"])
    if hub.date:
        out["as_of"] = text_time(hub.date)
    whole = seal(parts)
    if expect and expect != whole:
        raise Refusal("stale_revision", "The text changed since the first part. Begin again at 0.", "after_refresh", True, sha256=whole)
    cleaned = [(who, *clean(text, kind not in ("blob", "diff"))) for who, text in parts]
    total = sum(len(text) for _, text, _ in cleaned)
    out.update(ref=ref, trust="untrusted_content", sha256=whole, total=total, redacted=sum(n for *_, n in cleaned))
    if index:
        rows = [dict(who, length=len(text), first=text.strip().partition("\n")[0][:100]) for who, text, _ in cleaned]
        last = offset + SHOWN
        return dict(out, parts=len(rows), index=rows[offset:last], truncated=len(rows) > last,
                    next=dict(offset=last, expect=whole) if len(rows) > last else None)
    if offset > total:
        raise Refusal("invalid_request", f"The text ends at {total}.", "never", True)
    excerpts = cut(cleaned, offset, limit)
    end = min(offset + limit, total)
    return dict(out, parts=len(cleaned), offset=offset, excerpts=excerpts, truncated=end < total,
                next=dict(offset=end, expect=whole) if end < total else None)


def stream(hub, ref, limit=EXCERPT, wait=None):
    """One discussion, fetched once, in as many excerpts as it takes, and compared with GitHub again at the end.

    Yields a line `start`, the lines `excerpt` and a line `end`. Only `"complete": true` in the last one says that all of
    it was given, that nothing is missing, and that GitHub still had the same text and the same claim afterwards. Nothing
    is written to disk. `wait` is called before each excerpt and before the end; if it says no, the reading has stopped.
    """
    end = dict(type="end", complete=False, delivered=False, ref=ref, excerpts=0, characters=0)
    given = hashlib.sha256()
    try:
        kind, at = reference(ref)
        if kind != "discussion":
            raise Refusal("invalid_request", "Only a discussion is read this way.", "never")
        hub.memory = {}
        parts, stands = discussion(hub, at["name"])
        whole, before = seal(parts), {who["ref"]: seal([who, text]) for who, text in parts}
        missing = [who["ref"] for who, _ in parts if who.get("deleted")]
        cleaned = [(dict(who, part=i), *clean(text, True)) for i, (who, text) in enumerate(parts, 1)]
        del parts
        total = sum(len(text) for _, text, _ in cleaned)
        places = range(0, max(total, 1), limit)
        end.update(as_of=text_time(hub.date), sha256=whole)
        yield dict(type="start", fresh=True, ref=ref, as_of=end["as_of"], sha256=whole, trust="untrusted_content", authority="none",
                   parts=len(cleaned), excerpts=len(places), total=total, redacted=sum(n for *_, n in cleaned), missing=missing)
        for n, offset in enumerate(places, 1):
            if wait and not wait():
                raise Refusal("stopped", "The reader stopped before the end.", "after_refresh")
            some = cut(cleaned, offset, limit)
            yield dict(type="excerpt", n=n, offset=offset, trust="untrusted_content", excerpts=some)
            text = "".join(e["text"] for e in some)
            given.update(text.encode("utf-8", "surrogatepass"))
            end.update(excerpts=n, characters=end["characters"] + len(text), text_sha256=given.hexdigest())
        end["delivered"] = True
        if wait and not wait():
            raise Refusal("stopped", "The reader stopped before the text was compared again.", "after_refresh")
        hub.date = None  # the time of the second look
        parts, now = discussion(hub, at["name"])
        after = {who["ref"]: seal([who, text]) for who, text in parts}
        gone = {who["ref"] for who, _ in parts if who.get("deleted")} - set(missing)
        end.update(checked_at=text_time(hub.date), missing=missing, changed=dict(
            added=[r for r in after if r not in before],
            edited=[r for r in after if r in before and after[r] != before[r] and r not in gone],
            deleted=[r for r in before if r not in after or r in gone], claim=now != stands))
        end["fresh"] = seal(parts) == whole and now == stands
        end["complete"] = end["fresh"] and not missing
    except FAILURES as error:
        end.update(failure(error), complete=False)
        end["fresh"] = False
    finally:
        hub.memory = None
    yield end


# ---- the shape of requests and answers, each complete in itself ----

def shape(needed, more=None):
    return {"type": "object", "additionalProperties": False, "required": list(needed), "properties": {**needed, **(more or {})}}


def listed(items, most=None):
    return {"type": "array", "items": items, **({"maxItems": most} if most else {})}


def either(*kinds):
    return {"anyOf": list(kinds)}


def schemas():
    """{command: its input and output}. Nothing refers to a definition elsewhere, so a client can use one alone."""
    whole = lambda r: "^(?:" + re.sub(r"\(\?P<\w+>", "(?:", r) + ")$"  # noqa: E731
    text, number, flag, none = {"type": "string"}, {"type": "integer", "minimum": 0}, {"type": "boolean"}, {"type": "null"}
    when, sha = {"type": "string", "pattern": f"^{STAMP}$"}, {"type": "string", "pattern": f"^{SHA.pattern}$"}
    name, unit = {"type": "string", "pattern": whole(NAME.pattern)}, {"type": "string", "pattern": whole(UNIT.pattern)}
    link = {"type": "string", "pattern": f"^{re.escape(WEB)}/"}
    comment = {"type": "string", "pattern": whole(LINK.pattern)}
    cursor = {"type": "string", "pattern": r"^[0-9a-f]{8}\.\d{1,12}$"}
    digest_ = {"type": "string", "pattern": "^[0-9a-f]{64}$"}
    path = PATH.replace("?P<path>", "?:")
    ref = {"type": "string", "maxLength": 400, "pattern": "^(?:" + "|".join([
        rf"discussion:{NAME.pattern}", rf"comment:{NUMBER}", rf"blob:{SHA.pattern}:{path}",
        rf"diff:{SHA.pattern}\.\.{SHA.pattern}:{path}"]) + r")(?![\s\S])"}
    error = shape({"fresh": flag, "error": shape(
        {"code": {"enum": ["busy", "claim_deleted", "corrupt_state", "cursor_reset", "forbidden", "inconsistent", "invalid_ref",
                           "invalid_request", "not_available", "not_found", "source_unavailable", "stale_revision", "stopped",
                           "too_large", "upstream_unavailable"]},
         "message": text, "retry": {"enum": ["never", "later", "after_refresh"]}},
        {"link": link, "cursor": cursor, "sha256": digest_})}, {"last_good": either(when, none)})
    reason = error["properties"]["error"]
    base = {"fresh": {"const": True}, "as_of": when, "generation": number, "checked": shape({"counts": when, "ids": when}),
            "cursor": cursor}
    phase = {"enum": ["report", "answer"]}
    waiting = shape({"name": name, "phase": phase, "url": comment})
    conflict = shape({"type": {"enum": ["claim_deleted", "same_name"]}, "url": comment}, {"name": name})
    turns = [*DO]
    file = shape({"path": text, "blob": sha, "bytes": number})
    source_ = shape({"part": {"enum": ["whole", "chapter", "assignment"]}, "sha": either(sha, none)}, {"files": listed(file)})
    now = shape({"sha": sha, "changed": listed(text), "record": either(comment, none)}, {"assignment_sha": sha})
    texts = shape({"unit": unit, "sources": listed(source_, 2)}, {
        "fingerprint": {"type": "string", "pattern": "^[0-9a-f]{20}$"}, "record": either(comment, none),
        "drills_not_in_claim": unit, "now": now})
    attached = either(text, shape({"targets": {"type": "object", "additionalProperties": text}, "proposal": text, "source": text},
                                  {"unknown": text}))
    pull = shape({"number": number, "state": {"enum": ["open", "closed", "merged"]}, "draft": flag, "head": sha,
                  "branch": either(text, none), "base": either(text, none)}, {"fork": flag})
    event = shape({"seq": number, "type": {"enum": ["comment_new", "comment_edited", "comment_deleted", "comment_moved",
                                                    "branch_new", "branch_moved", "branch_gone"]}, "at": when}, {
        "is_a": {"enum": ["claim", "report", "answer", "read_record", "notice", "comment", "pause", "resume"]}, "ref": ref,
        "on": number, "was": either(number, sha), "work": name, "op": text, "round": number,
        "state": {"enum": ["working", "done", "back"]}, "turn": {"enum": [w.OPUS, w.ASTRA, w.CLOSED, w.PENDING]}, "phase": phase,
        "branch": text, "sha": sha, "withdrawn": flag, "same_text": flag})
    occupied = listed(shape({"issue": number, "active": flag, "comments": number, "free": number},
                            {"reserved": number, "margin": number, "open_to_new_work": number}))
    room = shape({"limit": number, "boards": occupied, "ledgers": occupied})
    who = {"ref": text, "author": text, "at": text}
    more_who = {"edited": when, "deleted": flag}
    answers = {
        "status": (shape({}, {"waiting": {"enum": ["opus", "astra"]}, "after": number, "full": flag}), shape(
            {**base, "paused": flag, "board": number, "remaining": number, "ledger": number, "reason": text,
             "state": {"enum": ["blocked", "stale", "paused", "full", "waiting", "empty", "open"]}, "capacity": either(room, none), "pending": listed(waiting, SHOWN),
             "turns": shape({}, {t: number for t in turns}), "resume": listed(name), "conflicts": listed(conflict, SHOWN)},
            {"more_pending": number, "next_after": either(number, none), "waiting": listed(shape(
                {"name": name, "kind": text, "round": number, "hours": {"type": "number"}, "comment": number}), SHOWN)})),
        "get": (shape({"name": name}, {"evidence": flag}), shape(
            {**base, "name": name, "kind": {"enum": ["review", "certify"]}, "round": number, "turn": {"enum": turns},
             "state": {"enum": ["working", "done", "back"]}, "claim": comment, "paused": flag,
             "holder": either(shape({"claim": number, "signs": text, "until": either(when, none)}), none),
             "discussion": shape({"ref": ref, "on": either(number, none), "last": either(comment, none), "earlier": listed(comment, 10)}),
             "settled": flag, "delivery": {"enum": ["pending", "delivered", "unconfirmed", "not handed in"]},
             "reviews": either(number, none), "pull": either(pull, none), "conflicts": listed(conflict), "gaps": listed(text),
             "do": text},
            {"pending": waiting, "lane": name, "texts": listed(texts), "certificates": shape(
                {"start": either(text, none), "start_sha": either(sha, none), "branch": text, "sha": either(sha, none),
                 "units": listed(unit), "left": listed(text, SHOWN), "attached": attached})})),
        "changes": (shape({}, {"cursor": cursor, "work": name, "full": flag, "limit": {"type": "integer", "minimum": 1, "maximum": 100}}),
                    shape({**base, "paused": flag, "events": listed(event, 100), "more": flag})),
        "read": (shape({"ref": ref}, {"offset": number, "expect": digest_, "index": flag,
                                      "limit": {"type": "integer", "minimum": 1, "maximum": LONGEST}}),
                 shape({"fresh": {"const": True}, "ref": ref, "trust": {"const": "untrusted_content"}, "sha256": digest_,
                        "total": number, "redacted": number, "parts": number, "truncated": flag,
                        "next": either(shape({"offset": number, "expect": digest_}), none)},
                       {"as_of": when, "fixed": flag, "offset": number,
                        "excerpts": listed(shape({"ref": text, "text": text}, {
                            "author": text, "at": text, **more_who, "from": number, "cut": flag})),
                        "index": listed(shape({**who, "length": number, "first": text}, more_who), SHOWN)}))}
    out = {k: {"readOnly": True, "input": i, "output": either(o, error)} for k, (i, o) in answers.items()}
    piece = shape({"ref": text, "text": text, "part": number, "author": text, "at": text}, {**more_who, "from": number, "cut": flag})
    out["read"]["line"] = either(  # of `--all`
        shape({"type": {"const": "start"}, "fresh": {"const": True}, "ref": ref, "as_of": when, "sha256": digest_,
               "trust": {"const": "untrusted_content"}, "authority": {"const": "none"}, "parts": number, "excerpts": number,
               "total": number, "redacted": number, "missing": listed(text)}),
        shape({"type": {"const": "excerpt"}, "n": number, "offset": number, "trust": {"const": "untrusted_content"},
               "excerpts": listed(piece)}),
        shape({"type": {"const": "end"}, "complete": flag, "delivered": flag, "fresh": flag, "ref": text, "excerpts": number,
               "characters": number},
              {"as_of": when, "checked_at": when, "sha256": digest_, "text_sha256": digest_, "missing": listed(text), "error": reason,
               "changed": shape({"added": listed(text), "edited": listed(text), "deleted": listed(text), "claim": flag})}))
    return out


# ---- the command line ----

FAILURES = (Refusal, SystemExit, Gone, KeyError, TypeError, ValueError, AttributeError, OSError)


def failure(error):
    """What an answer says instead of a result."""
    if isinstance(error, Refusal):
        return dict(fresh=error.fresh, error=error.error)
    if isinstance(error, SystemExit):  # the controller's functions end this way
        said = clean(str(error), True)[0][:300]
    elif isinstance(error, Gone):
        said = "GitHub no longer has something that this rests on."
    else:
        said = f"An answer did not have the expected form ({type(error).__name__})."
    return dict(fresh=False, error=dict(code="inconsistent", message=said, retry="later"))


def answer(command, hub=None, **options):
    """The way in, for the command line and for a program. It never raises, and never gives half an answer."""
    hub = hub or GitHub()
    try:
        if command == "read":  # takes the lock itself while it reads the boards
            return read(hub, **options)
        with alone():
            return {"status": status, "get": get, "changes": changes}[command](hub, **options)
    except FAILURES as error:
        out = failure(error)
    if not out["fresh"]:
        with contextlib.suppress(Refusal, OSError, KeyError, TypeError):
            out["last_good"] = (load("state.json") or {}).get("since")
    return out


def pour(lines):
    """Write one line after another. If the reader goes away there is no last line, and the exit code says so."""
    last = {}
    try:
        for last in lines:
            print(json.dumps(last, ensure_ascii=False, separators=(",", ":")), flush=True)
    except BrokenPipeError:
        os.dup2(os.open(os.devnull, os.O_WRONLY), sys.stdout.fileno())  # so that Python's own last flush is quiet
        return 3
    return 0 if last.get("complete") else 3


def within_limits(least, most):
    def number(text):
        if not least <= int(text) <= most:
            raise argparse.ArgumentTypeError(f"between {least} and {most}")
        return int(text)
    return number


def main(argv=None, hub=None):
    top = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    top.add_argument("--stats", action="store_true", help="requests, bytes and seconds, on standard error")
    sub = top.add_subparsers(dest="command", required=True)
    p = sub.add_parser("status")
    p.add_argument("--waiting", choices=("opus", "astra"), help="also list the pieces that wait for this side")
    p.add_argument("--after", type=within_limits(0, 10 ** 19), default=0, help="go on with such a list")
    p.add_argument("--full", action="store_true", help="compare every ID now")
    p = sub.add_parser("get")
    p.add_argument("name")
    p.add_argument("--evidence", action="store_true", help="for closed certificates: whether they are attached")
    p = sub.add_parser("changes")
    p.add_argument("--cursor")
    p.add_argument("--work", help="only what touches this piece")
    p.add_argument("--limit", type=within_limits(1, 100), default=SHOWN)
    p.add_argument("--full", action="store_true", help="compare every ID now")
    p = sub.add_parser("read")
    p.add_argument("ref")
    p.add_argument("--offset", type=within_limits(0, 10 ** 9), default=0)
    p.add_argument("--limit", type=within_limits(1, LONGEST), default=EXCERPT)
    p.add_argument("--expect", help="the sha256 of the first part")
    p.add_argument("--index", action="store_true", help="only who wrote what and how long it is")
    p.add_argument("--all", action="store_true", help="the whole discussion, one JSON line for each excerpt, fetched once")
    p.add_argument("--paced", action="store_true", help="with --all: wait for a line on standard input before each excerpt")
    sub.add_parser("schema")
    options = vars(top.parse_args(argv))
    everything, paced = options.pop("all", False), options.pop("paced", False)
    if paced and not everything or everything and (options["offset"] or options["expect"] or options["index"]):
        top.error("--all goes with --limit and --paced only, and --paced with --all")
    command, stats = options.pop("command"), options.pop("stats")
    if command == "schema":
        print(json.dumps(schemas(), indent=1))
        return 0
    hub, start = hub or GitHub(), time.monotonic()
    if everything:
        code = pour(stream(hub, options["ref"], options["limit"], sys.stdin.readline if paced else None))
    else:
        out = answer(command, hub, **options)
        print(json.dumps(out, ensure_ascii=False, separators=(",", ":")))
        code = 0 if "error" not in out else 2 if out["fresh"] or out["error"]["retry"] == "never" else 3
    if stats:
        print(json.dumps(dict(requests=hub.calls, bytes=hub.bytes, seconds=round(time.monotonic() - start, 2))), file=sys.stderr)
    return code


if __name__ == "__main__":
    sys.exit(main())
