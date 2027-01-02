#!/usr/bin/env python3
"""The issues that hold the evidence of mathematical reviews: how full they are, and what may still be written.

    python3 tools/ledgers.py status                 how full the claim boards and the ledgers are, and what stops work
    python3 tools/ledgers.py export                 every record of every ledger, as JSON for programs that only read
    python3 tools/ledgers.py check [--successor N]  what has to be settled before or after a change of the ledger

This program only reads. LEDGERS and LEDGER in tools/astra.py name the issues. All of them are read, in the order of their
comments; new evidence goes to LEDGER alone. docs/agents/ledgers.md says how a successor is opened, and how to go back.
"""
import argparse
import collections
import datetime
import json
import os
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import astra  # noqa: E402

LIMIT = 2500  # comments that GitHub takes on one issue
MARGIN = 40  # the last places, for deliveries alone: no new assignment and no automatic record (`same`, `want`, `mark`, the API)
FORMAT = 1  # of `export`; a reader has to refuse a number that it does not know


class Stop(SystemExit):
    """Nothing was written. `state` is the word that `status` uses for the same thing."""

    def __init__(self, state, reason):
        super().__init__(f"astra: {state}: {reason}")
        self.state, self.reason = state, reason


# ---- which issues, and whether this checkout still has the right ones ----

def configured(text):
    """(all ledgers, the active one) as a version of tools/astra.py has them. Before LEDGERS there was one."""
    active = re.search(r"^LEDGER = (\d+)\b", text, re.M)
    every = re.search(r"^LEDGERS = \(([\d, ]+)\)", text, re.M)
    if not active:
        return None
    return tuple(int(n) for n in re.findall(r"\d+", every[1])) if every else (int(active[1]),), int(active[1])


def mistake():
    """What is wrong with the configuration itself, or None."""
    import astra_work
    every, active = astra.LEDGERS, astra.LEDGER
    if active not in every:
        return f"the active ledger #{active} is not among those that are read, {every}"
    if len(set(every)) != len(every) or set(every) & set(astra_work.BOARDS):
        return "an issue stands twice among the ledgers and the claim boards"
    return None


def behind():
    """How this checkout differs from the newest origin/main that it knows, or None. Another configuration would send
    evidence to the wrong issue, or miss some."""
    if not astra.git("rev-parse", "--verify", "--quiet", "origin/main^{commit}", fails=True).strip():
        return "this checkout has no origin/main to compare its ledgers with"
    text = astra.git("show", "origin/main:tools/astra.py", fails=True)
    there = configured(text)
    if text and there != (tuple(astra.LEDGERS), astra.LEDGER):
        return f"origin/main has the ledgers {there}, this checkout {(tuple(astra.LEDGERS), astra.LEDGER)}. Bring it to origin/main"
    return None


def follow_main():
    """Before the first write of a delivery: the configuration is sound, and that of the newest main."""
    wrong = mistake()
    if wrong:
        raise Stop("blocked", wrong)
    if not astra.git("remote", fails=True).strip():
        return  # not a clone, so there is no main to follow
    astra.git("fetch", "-q", "origin", "+refs/heads/main:refs/remotes/origin/main")
    late = behind()
    if late:
        raise Stop("stale", late)


# ---- how full they are ----

def costs(claim):
    """(comments on a ledger, comments on a claim board) that this piece may still need, its own claim not counted.

    A report on a merged text takes a ledger twice, for the discussion and for the record, and its answer once. In a pull
    request only the record goes to a ledger. Certificates never use a ledger. A report of certificates without a pull
    request goes to the claim board, and so does the claim of each later round.
    """
    turn, waiting = claim.get("turn"), claim.get("pending")
    if claim["state"] == "back" or claim["state"] == "done" and turn == "closed":
        return 0, 0
    answer_only = waiting["phase"] == "answer" if waiting else claim["state"] == "done" and turn != astra_name()
    if claim["kind"] == "review":
        merged = claim.get("place", astra.LEDGER) in astra.LEDGERS
        return merged if answer_only else 1 + 2 * merged, 1
    return 0, 2 if answer_only else 3


def astra_name():
    import astra_work  # tools/sol_work.py changes astra.NAME; the turn on the board keeps the first one
    return astra_work.ASTRA


def reserved(claims, without=None):
    """(ledger, claim board): what the pieces that somebody has begun may still need. `without` is one that is replaced."""
    after = {c.get("after") for c in claims}
    some = [costs(c) for c in claims if c["comment"] not in after and c["comment"] != without]
    return sum(c[0] for c in some), sum(c[1] for c in some)


def occupancy(issues, active, held):
    """One row for each issue: every comment counts, whoever wrote it and whatever it says."""
    rows = []
    for n in issues:
        used = astra.count(n)
        rows.append({"issue": n, "active": n == active, "comments": used, "free": max(0, LIMIT - used),
                     **({"reserved": held, "margin": MARGIN, "open_to_new_work": max(0, LIMIT - used - held - MARGIN)}
                        if n == active else {})})
    return rows


def capacity(claims, boards, board):
    ledger, claimed = reserved(claims)
    return {"limit": LIMIT, "boards": occupancy(boards, board, claimed), "ledgers": occupancy(astra.LEDGERS, astra.LEDGER, ledger)}


def situation(claims, boards, board, taken=None, left=None, read=True):
    """(state, reason, capacity). `left` is the number of pieces that could be given out, None if nobody asked.
    Without `read` the caller has just read the records, or rests on none.

    blocked: evidence cannot be read or the configuration is wrong. stale: this checkout has other ledgers than main.
    paused: by the owner. full: no new assignment fits; deliveries go on while a place is free. waiting: nothing to take,
    but others hold work or owe an answer. empty: nothing to take and nobody holds anything. open: none of these.
    """
    try:
        room = capacity(claims, boards, board)
        if read:
            astra.ledger()
    except RuntimeError as error:
        return "blocked", str(error), None
    wrong, late = mistake(), behind()
    if wrong:
        return "blocked", wrong, room
    if late:
        return "stale", late, room
    if getattr(claims, "paused", False):
        return "paused", "the owner paused new assignments", room
    need = costs(taken) if taken else (3, 3)
    for rows, held, more in ((room["ledgers"], need[0], 0), (room["boards"], need[1], 1)):
        row = next(r for r in rows if r["active"])
        short = held + more - row["open_to_new_work"]
        if held + more and short > 0:
            return "full", (f"#{row['issue']} has {row['free']} of {LIMIT} places free, {row['reserved']} of them for work in "
                            f"progress and {MARGIN} as a margin; {short} are missing for a new assignment. "
                            "Hand in what you hold. The owner opens a successor: docs/agents/ledgers.md"), room
    after = {c.get("after") for c in claims}
    begun = sum(c["comment"] not in after and c["state"] != "back" and c.get("turn") != "closed" for c in claims)
    if left == 0:
        return ("waiting", f"{begun} pieces are with others", room) if begun else ("empty", "nothing is left and nobody holds work", room)
    return "open", "", room


def admit(claim, claims, boards, board):
    """Before a claim is posted: room for all that this piece may write, beside what the others may still write."""
    others = [c for c in claims if c["comment"] != claim.get("after")]
    seen = type("Claims", (list,), {"paused": getattr(claims, "paused", False)})(others)
    state, reason, _ = situation(seen, boards, board, taken={**claim, "state": "working", "turn": None, "pending": None}, read=False)
    if state in ("blocked", "stale", "full"):
        ask = " Certificates need no ledger: `next certify` goes on." if state == "full" and claim["kind"] == "review" else ""
        raise Stop(state, f"{reason}. Nothing was claimed.{ask}")


def fits_beside_work(needs):
    """The same for a writer that reserved nothing: `same`, `want`, `mark` and the API leave what others were promised."""
    import astra_work
    fits(needs, MARGIN + reserved(astra_work.board())[0])


def fits(needs, spare=0):
    """Before a delivery begins: each destination takes all its comments, or nothing is begun."""
    for issue, some in needs.items():
        used = astra.count(issue)
        if some and used + some + spare > LIMIT:
            raise Stop("full", f"#{issue} has {max(0, LIMIT - used)} places free. This needs {some}" + (f", and {spare} are kept for work in progress" if spare else "") + ".  Nothing was written: "
                       "keep what you have, and hand it in once the owner has opened a successor (docs/agents/ledgers.md)")


# ---- for programs that only read ----

def export():
    """Every record that counts, with its issue and comment, in the order of the comments. Text of reports is left out."""
    if os.environ.get("ARCHE_GITHUB_STALE"):
        raise Stop("stale", "unset ARCHE_GITHUB_STALE: an export never holds old answers")
    rows, records, late = [], [], mistake() or behind()
    as_of = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    for n in astra.LEDGERS:
        some = astra.history(n)
        rows.append({"issue": n, "active": n == astra.LEDGER, "comments": len(some), "complete": True})
        for c in some:
            for kind, found in astra.marks_in(c):
                at = {"kind": kind, "ledger": n, "comment": c["id"], "url": c["html_url"],
                      "created_at": c.get("created_at"), "updated_at": c.get("updated_at")}
                if kind == "wanted":
                    records.append({**at, "units": found})
                else:
                    keep = ("unit", "text", "sha", "assignment_sha", "by", "way") if kind == "read" else ("unit", "text", "was", "sha", "why")
                    records.append({**at, **{k: found[k] for k in keep if k in found}})
    records.sort(key=lambda r: r["comment"])
    return {"format": "arche-review-ledger", "version": FORMAT, "repository": astra.REPO, "as_of": as_of,
            "complete": not late, **({"reason": late} if late else {}),
            "ledgers": rows, "records": records}


# ---- before and after a change ----

def check(successor=None, since=None):
    """What stands in the way: [(whether it is fine, what was looked at)]. Reads GitHub, changes nothing."""
    import astra_work as w
    claims, out = w.board(), []

    def said(fine, text):
        out.append((bool(fine), text))
    after = {c.get("after") for c in claims}
    live = [c for c in claims if c["comment"] not in after]
    said(not mistake(), mistake() or f"ledgers {astra.LEDGERS}, new evidence to #{astra.LEDGER}, claim boards {w.BOARDS}")
    said(not behind(), behind() or "this checkout has the ledgers of origin/main")
    for n in dict.fromkeys((*astra.LEDGERS, *([successor] if successor else []))):
        try:
            some, issue = astra.history(n), astra.gh(f"issues/{n}")
        except RuntimeError as error:
            said(False, str(error))
            continue
        said(issue.get("state", "open") == "open" and not issue.get("locked") and "pull_request" not in issue,
             f"#{n}: {len(some)} comments read whole; an open issue that is not locked")
        if n == successor and n not in astra.LEDGERS:
            said(n not in w.BOARDS and len(some) <= 1, f"#{n} is new: no claim board, and at most one comment, the introduction")
    if successor and successor not in astra.LEDGERS:
        said(claims.paused, "new assignments are paused")
        working = [c["name"] for c in live if c["state"] == "working" and w.holds(c, claims)]
        said(not working, f"no session holds a piece: {', '.join(working[:9]) or 'none'}")
    waits = [c["name"] for c in live if c.get("pending")]
    said(not waits, f"no handoff stopped halfway: {', '.join(waits[:9]) or 'none'}")
    if astra.LEDGER != astra.LEDGERS[0]:  # not after going back to an earlier one
        # Without a comment that marks the switch, a record from a time when an earlier ledger was active again looks the same.
        stray = strays(since)
        said(not (stray and since), f"evidence on an earlier ledger after {f'comment {since}' if since else 'the active one began'}: "
             + (", ".join(stray[:9]) or "none") + ("" if since or not stray else ". It counts. With --since this is a test"))
    return out


def strays(since=None):
    """Records and handoffs that somebody wrote to an inactive ledger after the switch. They still count."""
    start = since or min((c["id"] for c in astra.history(astra.LEDGER) if astra.ours(c) and (astra.marks_in(c) or "<!-- arche-op " in c["body"])), default=None)
    return [c["html_url"] for n in astra.LEDGERS if n != astra.LEDGER for c in astra.history(n)
            if start and c["id"] > start and astra.ours(c) and (astra.marks_in(c) or "<!-- arche-op " in c["body"])]


def main(argv=None):
    top = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = top.add_subparsers(dest="command", required=True)
    sub.add_parser("status")
    sub.add_parser("export")
    p = sub.add_parser("check")
    p.add_argument("--successor", type=int, help="the new issue, before it stands in the configuration")
    p.add_argument("--since", type=int, help="after the switch: the ID of a comment written at that time; nothing later may stand on an earlier ledger")
    args = top.parse_args(argv)
    if args.command == "export":
        print(json.dumps(export(), ensure_ascii=False))
        return 0
    if args.command == "check":
        rows = check(args.successor, args.since)
        print("\n".join(f"{'ok  ' if fine else 'STOP'}  {text}" for fine, text in rows))
        return 0 if all(fine for fine, _ in rows) else 1
    import astra_work as w
    claims = w.board()
    state, reason, room = situation(claims, w.BOARDS, w.BOARD)
    after = {c.get("after") for c in claims}
    turns = collections.Counter(c["state"] if c["state"] != "done" else c.get("turn") for c in claims if c["comment"] not in after)
    print(json.dumps({"state": state, "reason": reason, "capacity": room, "claims": dict(turns)}, indent=1))
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except RuntimeError as error:
        sys.exit(f"astra: {error}")
