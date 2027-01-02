#!/usr/bin/env python3
"""Batches for GPT-6.3 Astra in Codex: Lean certificates and reviews, in sessions that work side by side.

    python3 tools/astra_work.py next [certify|review] [--wait]  take the next piece of work, and say what it is
    python3 tools/astra_work.py next --lane LANE [--wait]      the same for a session that reads only one list of the plan
    python3 tools/astra_work.py renew NAME                     renew a live review in this checkout
    python3 tools/astra_work.py save NAME [-m MESSAGE]         push the certificates so far, and keep the claim
    python3 tools/astra_work.py finish NAME --report FILE      check the certificates, push them, open the pull request
    python3 tools/astra_work.py post NAME --report FILE        hand in a review
    python3 tools/astra_work.py answer NAME --report FILE      the writer's answer to either (Opus 5.6)
    python3 tools/astra_work.py board                          who has what, and what is still to do
    python3 tools/astra_work.py recover NAME                   resume a pending handoff after interruption
    python3 tools/astra_work.py back NAME                      put a piece back: its result was not accepted, or it was dropped

Nothing keeps a list of the work by hand. To certify are the atoms without a `lean:` block, and the drills and claims of
pages with `status: open`; to review is the queue of tools/astra.py. The newest text counts: open pull requests that are
not drafts, then branch AHEAD, then main. docs/agents/astra-batch/plan.json holds the few pieces that no program can
find, the pull requests to pass over, and under `lanes` the lists of texts kept for the sessions that use that lane.

A claim is a comment on one of the issues in BOARDS. New claims go to the last issue. The earliest comment that names
a piece holds it. A claim that was not renewed for STALE hours (a session ended, or hit its usage limit) no longer
counts, and the next session goes on from its branch.
What was tried in vain is not given out again. Nothing here merges anything.

A piece that was handed in goes back and forth until it is settled: `turn` in its claim says who is next, OPUS or ASTRA,
and "closed" ends it. The words are comments on the pull request; each begins with a line that names the next one. When
it is Astra's turn, `next` gives the piece out again, under the same name, before any new work.
"""
import argparse
import copy
import datetime
import hashlib
import itertools
import json
import os
import platform
import re
import shutil
import subprocess
import sys
import time
from collections import defaultdict
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import astra  # noqa: E402
import ledgers  # noqa: E402

# Append a new issue when the current one fills. Earlier claims can still change turns in place.
BOARDS = (1686, 3191)
BOARD = BOARDS[-1]
STALE = 3  # hours
SOON = "astra-first"  # the label of a pull request that goes before the others
STILL = 0.75  # hours, for a later round of a review, which takes minutes
WEEK = 7 * 24  # hours: over this time certificates and reviews get an equal number of pieces
CERTIFY, REVIEW = 8, 6  # at most so many proofs, or atoms to review, in one piece
CLAIM = re.compile(r"<!-- astra-claim (\{.*\}) -->")
FOLDER = "lean/Arche/Lessons/Astra"
NOTES = "docs/agents/astra-batch"
DESK_LANE = "desk-276"
SHARED_LANES = (DESK_LANE, "overnight-474")
PROVED = ["proof", "witness", "solution"]  # in this order, first where the statement has no certificate at all; an example of a new pull request comes last
OPUS, ASTRA, CLOSED = "Opus 5.6", astra.NAME, "closed"
WAITS = 9  # times five minutes, with `next --wait`
SETTLE = 4  # seconds until every session sees a new comment


# ---- the board ----

def now():
    return datetime.datetime.now(datetime.timezone.utc)


class Claims(list):
    paused = False
    comment_count = 0


def board():
    """All claims, oldest first. Comment IDs link successive rounds across issues."""
    out = Claims()
    control = -1
    for issue in BOARDS:
        for c in astra.comments(issue):
            if issue == BOARD:
                out.comment_count += 1
            command = c["body"].strip()
            if (c.get("author_association") == "OWNER" and c["id"] > control
                    and command in ("/arche pause", "/arche resume")):
                control = c["id"]
                out.paused = command == "/arche pause"
            found = CLAIM.search(c["body"]) if astra.ours(c) else None
            if found:
                out.append({**json.loads(found[1]), "comment": c["id"], "url": c["html_url"]})
    out.sort(key=lambda claim: claim["comment"])
    return out


def age(claim):
    return (now() - datetime.datetime.fromisoformat(claim["at"])).total_seconds() / 3600


def followed(claim, claims):
    return any(c.get("after") == claim["comment"] for c in claims)


def holds(claim, claims):
    """Whether this claim keeps others from its units."""
    if followed(claim, claims):
        return False
    if claim["state"] == "done":
        # a settled review counts by its record, so a text that changes later comes back
        return claim["kind"] != "review" or claim.get("turn", OPUS) != CLOSED
    later = claim["kind"] == "review" and claim.get("round", 1) > 1
    return claim["state"] == "working" and age(claim) < (STILL if later else STALE)


def held_for_review(claim):
    """Units a live claim keeps from a reviewer. A settled certificate still needs an independent reading."""
    if claim["kind"] == "certify" and claim["state"] == "done" and claim.get("turn") == CLOSED:
        return ()
    return claim["units"]


def written(claim, text):
    kept = {k: v for k, v in claim.items() if k not in ("comment", "url")}
    hidden = json.dumps(kept).replace("<", "\\u003c").replace(">", "\\u003e")
    return f"{astra.quiet(text).replace('<!--', '&lt;!--')}\n\n<!-- astra-claim {hidden} -->"


def update(claim, text=None):
    text = text or f"**{claim['name']}**: {astra.NAME} is at work on\n\n" + "\n".join(f"- `{u}`" for u in claim["units"])
    astra.gh(f"issues/comments/{claim['comment']}", {"body": written(claim, text)}, "PATCH")


def certificate_history(c):
    # A first attempt put back before delivery can still go through the ordinary queue.
    return c["kind"] == "certify" and (c["state"] != "back" or any(
        key in c for key in ("place", "said", "left", "turn", "pending", "rejected")))


def certificate_conflict(claim, claims):
    """Check the prefix before this claim, so posting a successor cannot hide its predecessor."""
    units = set(claim["units"])
    lane = claim.get("sol_lane") if claim.get("round", 1) == 1 else None
    if "rejected" in claim and "after" not in claim:
        old = claim["rejected"]
        trail = [c for c in claims if c["kind"] == "certify" and
                 (c["name"] == old["name"] or not units.isdisjoint(c["units"]))]
        if history_digest(trail) != old["history"]:
            return True
    if "after" in claim:
        prior = next((c for c in claims if c["comment"] == claim["after"]), None)
        if not prior or followed(prior, claims) or prior.get("pending"):
            return True
        if prior["state"] == "done" and prior.get("turn") == ASTRA:
            expected = again(prior, round=prior.get("round", 1) + 1)
        elif prior["state"] == "working" and not holds(prior, claims):
            expected = again(prior)
        else:
            return True
        if expected != {k: v for k, v in claim.items() if k not in ("state", "at", "comment", "url")}:
            return True
    branch = branch_of(claim["name"])
    for other in claims:
        if other["kind"] != "certify":
            if (other["name"] == claim["name"] or not units.isdisjoint(other["units"])) and holds(other, claims):
                return True
            continue
        same = branch_of(other["name"]) == branch
        overlap = not units.isdisjoint(other["units"])
        if same and other["state"] == "back":
            return True  # a continuation must not revive another owner's returned branch
        if "after" not in claim:
            if same or (lane and overlap and certificate_history(other)):
                return True
            if overlap and other["state"] == "working" and not followed(other, claims):
                return True  # expired work also requires an explicit continuation
        if lane and other.get("sol_lane") == lane and other.get("round", 1) == 1 and (
                other["state"] == "working" and holds(other, claims)):
            return True
        if other["comment"] == claim.get("after"):
            continue
        if (same or overlap) and (other.get("pending") or holds(other, claims) and
                                  (same or not units.isdisjoint(taken([other])[0]))):
            return True
    return False


def take(claim):
    """Post the claim. True if no earlier claim holds one of its units or its name."""
    if claim["kind"] == "certify":
        before = board()
        if getattr(before, "paused", False):
            sys.exit("New assignments paused by the owner.")
        if certificate_conflict(claim, before):
            return False
    text = f"**{claim['name']}**: {astra.NAME} is at work on\n\n" + "\n".join(f"- `{u}`" for u in claim["units"])
    posted = astra.gh(f"issues/{BOARD}/comments", {"body": written(claim, text)})
    claim.update(comment=posted["id"], url=posted["html_url"])
    time.sleep(SETTLE)
    claims = board()
    if getattr(claims, "paused", False):
        astra.gh(f"issues/comments/{claim['comment']}", method="DELETE")
        sys.exit("Paused during claim. No new work taken.")
    if claim["kind"] == "certify":
        if claim not in claims:
            sys.exit("astra: cannot confirm the posted certificate claim. Reconcile before retrying.")
        earlier = [c for c in claims if c["comment"] < claim["comment"]]
        if certificate_conflict(claim, earlier):
            astra.gh(f"issues/comments/{claim['comment']}", method="DELETE")
            return False
        return True
    units = set(claim["units"])
    for other in claims:
        if other["comment"] >= claim["comment"] or not holds(other, claims):
            continue
        busy = held_for_review(other)
        if other["name"] == claim["name"] or not units.isdisjoint(busy):
            astra.gh(f"issues/comments/{claim['comment']}", method="DELETE")
            print(f"Conflict with {other['name']} on {sorted(units.intersection(busy)) or 'piece name'} "
                  f"at {other.get('url', other['comment'])}")
            return False
    return True


# ---- what there is to do ----

def refresh():
    """All branches with their history, also in a checkout that was made with one branch or without history."""
    if astra.git("rev-parse", "--is-shallow-repository").strip() == "true":
        astra.git("fetch", "-q", "--unshallow", "origin")
    astra.git("fetch", "-q", "--prune", "origin", "+refs/heads/*:refs/remotes/origin/*")


def plan():
    """The plan on main, whatever this checkout holds."""
    return json.loads(astra.git("show", f"origin/main:{NOTES}/plan.json"))


def pulls_open():
    """All open pull requests, oldest first. GitHub gives a hundred at a time."""
    page = 1
    while True:
        some = astra.gh(f"pulls?state=open&sort=created&direction=asc&per_page=100&page={page}")
        yield from some
        if len(some) < 100:
            return
        page += 1


def waiting(skip):
    """Open pull requests of this repository that are finished but not merged, oldest first."""
    return [p for p in pulls_open() if not p["draft"] and p["number"] not in skip
            and (p["head"]["repo"] or {}).get("full_name") == astra.REPO and not p["head"]["ref"].startswith("codex/")]


class Library:
    """The newest text: open pull requests, then the integration branch, then main."""

    def __init__(self, skip=(), last=(), kept=(), soon=(), here=(), enough=(), ours=(), passes=()):
        self.here = tuple(here)  # kinds of atoms, and "claims", that sessions here certify, so that Astra leaves them
        self.enough = tuple(enough)  # folders of Lean files: what is certified there needs no review by Astra
        self.ours = {f"atom:{name}" for name in ours}  # single proofs that sessions here certify
        self.last = last  # pull requests whose certificates let those of the others go first
        self.passes = tuple(passes)  # beginnings of the units that Astra reads only after the three passes by Opus
        self.kept = tuple(kept)  # beginnings of the names of texts that the owner judges, before and after their merge
        self.main = astra.Tree("origin/main")
        ahead = astra.git("rev-parse", "--verify", "--quiet", astra.AHEAD, fails=True).strip()
        self.base = astra.Tree(ahead) if ahead else self.main
        self.pulls = []  # (number, branch, tree, changed units)
        self.bases = {}  # number: the branch into which it goes
        self.changed = {}  # branch: the paths that its pull request changes
        open_ones = waiting(skip)
        for pull in open_ones:
            tree = astra.Tree(f"origin/{pull['head']['ref']}")
            self.bases[pull["number"]] = f"origin/{pull['base']['ref']}"
            self.changed[pull["head"]["ref"]] = set(astra.git(
                "diff", "--name-only", f"origin/{pull['base']['ref']}...{tree.sha}").splitlines())
            self.pulls.append((pull["number"], pull["head"]["ref"], tree,
                               astra.changed_units(tree, f"origin/{pull['base']['ref']}")))
        # those that the plan wants soon come before the others, in the order of the plan; then those with the label
        marked = {p["number"] for p in open_ones if any(label["name"] == SOON for label in p.get("labels", []))}
        self.pulls.sort(key=lambda p: soon.index(p[0]) if p[0] in soon else len(soon) + (p[0] not in marked))

    def offers(self, unit):
        """Whether Astra may get this unit: not if it is one of the texts that the owner judges without Astra."""
        return not about(unit).removeprefix("x.").startswith(self.kept)

    def waits(self, unit, *trees):
        """Whether this text still lacks one of the three passes by Opus (the owner, 1 January 2027).

        The record belongs to the reading and covers its drills. Without trees, look wherever the text stands now.
        """
        if not self.passes or not unit.startswith(self.passes):
            return False
        trees = trees or [self.base, self.main, *(t for _, _, t, _ in self.pulls)]
        return not any(passed(t, about(unit)) for t in trees)

    def settled(self, unit, tree):
        """Whether the certificate of this atom is enough: the owner wants no review where sessions here certified it."""
        if not self.enough or not unit.startswith("atom:"):
            return False
        path = re.search(r"^lean:\n(?:  .*\n)*?  path: *(\S+)", tree.read(tree.atoms[unit[5:]]) + "\n", re.M)
        return bool(path and path[1].strip("'\"").startswith(self.enough))


def field(name, text):
    found = re.search(rf"^{name}: *(\S+)", text, re.M)
    return found and found[1].strip("'\"")


def target_of(text):
    return field("proves", text) or field("refutes", text) or field("solves", text)


def open_files(tree, among=None):
    """Files of drills, pages and readings that hold a claim whose certificate is still open."""
    return [p for p in tree.files if (among is None or p in among) and p.endswith(".yaml") and (
        p.startswith(("library/drills/", "library/pages/", "library/guides/")) or p.endswith("/mathematics.yaml"))
        and entries(tree.read(p), "open")]


def uncertified(library, busy, dealt, everything=False):
    """(tier, tree, branch, unit, lesson, statement, weight) for each proof without a certificate that nobody has.

    What sessions here certify is left out, unless `everything` is asked for.
    A file of drills or claims with open certificates is one unit, and a piece of its own. `dealt` holds, for
    files that were a piece before, the entries that are done or were left with a reason.
    """
    out, seen = [], set(busy)
    base_branch = astra.AHEAD.removeprefix("origin/") if library.base is not library.main else "main"
    pulls = sorted(library.pulls, key=lambda p: p[0] in library.last)
    here = () if everything else library.here
    places = [(i, tree, branch, [u[5:] for u in units if u.startswith("atom:")], PROVED + ["example"])
              for i, (_, branch, tree, units) in enumerate(pulls)]
    places.append((len(places), library.base, base_branch, sorted(library.base.atoms), PROVED))
    users = defaultdict(int)
    sure = set()  # statements that have a certificate, their own or that of a proof
    for name in library.base.atoms:
        text = library.base.read(library.base.atoms[name])
        if re.search(r"^lean:", text, re.M):
            sure |= {name, target_of(text) or name}
        for need in set(re.findall(r"^- atom: (\S+)", text, re.M)):
            if not name.startswith(need + "."):
                users[need] += 1
    base = library.base
    for place, tree, branch, names, kinds in places:
        for path in open_files(tree, library.changed.get(branch)) if "claims" not in here else ():
            if f"file:{path}" not in seen and library.offers(f"file:{path}") and pending(library, tree, path, dealt):
                seen.add(f"file:{path}")
                out.append(((place, False, -1), tree, branch, f"file:{path}", ("Claims", path), path, 0))
        for name in names:
            text = tree.read(tree.atoms[name])
            kind = field("kind", text)
            if kind not in kinds or kind in here or (not everything and f"atom:{name}" in library.ours) or f"atom:{name}" in seen or not library.offers(f"atom:{name}") or re.search(r"^lean:", text, re.M) or (
                    name in base.atoms and re.search(r"^lean:", base.read(base.atoms[name]), re.M)):
                continue
            seen.add(f"atom:{name}")
            target = target_of(text) or name
            lesson = re.search(r"^source:\n  path: (\S+)", text, re.M)
            out.append(((place, target in sure, kinds.index(kind)), tree, branch, f"atom:{name}",
                        (field("cluster", text), Path(lesson[1]).stem.replace("README", "") if lesson else ""), target, users[target]))
    return out


def passed(tree, text):
    """Whether library/quality/<text>.yaml records a lift and after it a spark.

    tools/quality.py keeps these records and has the same rule (ready_for_astra). The draft need not be on record, since
    older readings have none, and there is no lift without a text. The rule stands here too because Astra's text is read from a git ref.
    """
    import yaml

    path = f"library/quality/{text}.yaml"
    if path not in tree.files:
        return False
    names = [entry.get("pass") for entry in (yaml.safe_load(tree.read(path)) or {}).get("passes") or []][::-1]
    return {"lift", "spark"} <= set(names) and names.index("spark") < names.index("lift")


def about(unit):
    """The ID that a unit is about, for a file that of its page, reading or drills."""
    name = unit.split(":", 1)[1]
    if unit.startswith("file:"):
        path = Path(name)
        name = path.parent.name if path.name == "mathematics.yaml" else path.name.removesuffix(".yaml").removesuffix(".mathematics")
    return name


def camel(text):
    return "".join(w[:1].upper() + w[1:] for w in re.split(r"[^A-Za-z0-9]+", text) if w and not w.isdigit())


def fresh_name(stem, claims, folders=()):
    taken = {c["name"] for c in claims if c["state"] != "back" or c["kind"] == "certify"} | set(folders)
    n = 1
    while f"{stem}{n}" in taken:
        n += 1
    return f"{stem}{n}"


def pending(library, tree, path, dealt):
    """The open entries of a file that are new work: neither dealt with, nor certified in the base branch, perhaps
    through a copy of the pull request."""
    base = library.base
    done = set(entries(base.read(path), "certified")) if path in base.files else set()
    gone = dealt.get(f"file:{path}", ())
    return [i for i in entries(tree.read(path), "open") if i not in done and f"{path}#{i}" not in gone]


def answered_for(claim):
    """The entries that a closed piece certified or left with a reason; None if its branch is gone."""
    listed = astra.shown(f"origin/{branch_of(claim['name'])}:{FOLDER}/{claim['name']}/certificates.txt")
    return {line.split("|")[0].strip() for line in listed.splitlines()} | set(claim.get("left", [])) if listed else None


def taken(claims):
    """(units that nobody else gets, {file: entries dealt with} for closed files, where a later entry is new work)."""
    busy, dealt = set(), {}
    for c in claims:
        if not holds(c, claims):
            continue
        closed = c["state"] == "done" and c.get("turn") == CLOSED and c["units"][0].startswith("file:")
        answered = answered_for(c) if closed else None
        if answered is None:
            busy |= set(c["units"])
        else:
            dealt.setdefault(c["units"][0], set()).update(answered)
    return busy, dealt


def to_certify(library, claims, *, rows=None, limit=CERTIFY):
    busy, dealt = taken(claims)
    if rows is None:
        busy.update(u for c in claims if c["state"] == "back" and certificate_history(c)
                    for u in c["units"] if u.startswith("file:"))
    todo = uncertified(library, busy, dealt) if rows is None else rows
    if not todo:
        return None
    tier = min(t[0] for t in todo)
    todo = [t for t in todo if t[0] == tier]
    first = min(todo, key=lambda t: (-t[6], t[5], t[3]))
    some = sorted((t for t in todo if t[4] == first[4]), key=lambda t: (-t[6], t[5], t[3]))[:limit]
    folders = {p.split("/")[4] for tree in (library.base, first[1]) for p in tree.files
               if p.startswith(f"{FOLDER}/") and p.count("/") > 4}
    stem = camel(" ".join(first[4])) if first[0][2] >= 0 else camel("claims " + about(first[3]))
    piece = {"name": fresh_name(stem, claims, folders), "kind": "certify",
             "units": [t[3] for t in some], "start": first[2]}
    if first[3].startswith("file:"):
        path = first[3][5:]
        some = pending(library, first[1], path, dealt)
        if some != entries(first[1].read(path), "open"):
            piece["only"] = some
    return piece


def unread(tree, units, records):
    """(units whose mathematics changed, units that keep the mathematics of a text that nobody read either).

    The owner: Astra reviews a change if and only if the mathematics changed. So a text that keeps the mathematics of one
    that was read counts as read, and `records` say so. A text that was never read needs its first reading. Atoms that
    keep their mathematics stay out, because there are over 30,000 and they are read only if someone asks.
    """
    read, _, same = records
    done, same = ({(r["unit"], r["text"]) for r in some} for some in (read, same))
    left = [u for u in units if (u, tree.fingerprint(u)) not in done]
    kept = [u for u in left if (u, tree.fingerprint(u)) in same]
    return [u for u in left if u not in set(kept)], [u for u in kept if not u.startswith("atom:")]


def with_drills(units):
    """A reading or page brings its drills, also where a list names it alone."""
    return [v for u in units for v in (u, "drills:" + u.split(":", 1)[1]) if v == u or u.startswith(("reading:", "page:"))]


def with_assignment(tree, unit, source):
    """The chapter and its interactive files come from tree. Its assignment comes from source.

    Keep both commits and the actual file blobs. Do not write a merge or change the shared Tree.
    """
    kind, name = unit.split(":", 1)
    path = f"library/inquiries/{name}.yaml"
    if kind != "inquiry" or f"library/inquiries/{name}/text.md" not in tree.files or path not in source.files:
        raise ValueError(f"{unit} needs both a chapter and an assignment")
    view = copy.copy(tree)
    view.files = tree.files | {path: source.files[path]}
    view.asking = tree.asking | {name: sorted(set(tree.asking[name]) | {path})}
    view.assignment_sha = source.sha
    return view


def review_tree(claim, unit):
    tree = astra.Tree(claim["shas"][unit])
    if claim.get("assignment_sha"):
        return with_assignment(tree, unit, astra.Tree(claim["assignment_sha"]))
    return tree


def desk_pairs(library, sources, done, busy):
    """Pick only complete inquiries. A merged source is now on the working branch."""
    pulls = {n: tree for n, _, tree, _ in library.pulls}
    for unit, (chapter, assignment) in sources.items():
        if unit in busy or not library.offers(unit):
            continue
        tree = pulls.get(chapter, library.base)
        source = pulls.get(assignment, library.base)
        name = unit.partition(":")[2]
        if f"library/inquiries/{name}/text.md" not in tree.files or f"library/inquiries/{name}.yaml" not in source.files:
            continue
        view = with_assignment(tree, unit, source)
        if (unit, view.fingerprint(unit)) not in done:
            yield unit, view


def review_queue(library, claims, records, only=None, without=(), *, inquiry_sources=None):
    """The available texts. With `only`, keep its unread units in the given order.

    There "pull:<number>" stands for all texts that this open pull request changes.
    """
    busy = {u for c in claims if holds(c, claims) for u in held_for_review(c)} | set(without)
    read, wanted, _ = records
    changed, kept = [], []  # (unit, tree), the most important first
    for _, _, tree, units in library.pulls:
        units = sorted(units, key=lambda u: astra.ORDER.index(u.split(":")[0]))
        new, old = unread(tree, units, records)
        changed += [(u, tree) for u in new]
        kept += [(u, tree) for u in old]
    todo = changed + kept
    replaced = {u for _, _, _, units in library.pulls for u in units}  # an open pull request has a newer text of these
    rest = [r for r in astra.queue(*astra.present("origin/main", astra.AHEAD), read, wanted) if r[0] not in replaced]
    todo += [(u, t) for u, t, _ in rest if t.sha == library.base.sha] + [(u, t) for u, t, _ in rest if t.sha != library.base.sha]
    first = {}
    for u, t in todo:
        first.setdefault(u, t)
    todo = {u: t for u, t in first.items() if u not in busy and library.offers(u) and not library.settled(u, t)
            and not library.waits(u, t)}
    if inquiry_sources is not None:
        # Keep a reading together with its exercises, even for an older claim covering one part.
        only = [u for u in only if busy.isdisjoint(with_drills([u]))]
        for unit in inquiry_sources:
            todo.pop(unit, None)  # a partial version must never stand in for the whole inquiry
        done = {(r["unit"], r["text"]) for r in read}
        todo.update(desk_pairs(library, inquiry_sources, done, busy))
    if only is not None:
        texts = {f"pull:{number}": list(dict.fromkeys(u for u, t in changed + kept if t is tree))
                 for number, _, tree, _ in library.pulls}
        only = [v for u in only for v in (texts.get(u, []) if u.startswith("pull:") else [u])]
        todo = {u: todo[u] for u in with_drills(only) if u in todo}
    return todo


def to_review(library, claims, records, only=None, without=(), *, inquiry_sources=None):
    todo = review_queue(library, claims, records, only, without, inquiry_sources=inquiry_sources)
    if not todo:
        return None
    unit, tree = next(iter(todo.items()))
    kind, name = unit.split(":", 1)
    some = [unit]
    if kind in ("reading", "page") and f"drills:{name}" in todo:
        some.append(f"drills:{name}")
    if kind == "atom":
        cluster = tree.atoms[name].split("/")[2]
        some = [u for u, t in todo.items() if u.startswith("atom:") and t.sha == tree.sha
                and t.atoms[u[5:]].split("/")[2] == cluster][:REVIEW]
        name = cluster
    return {"name": fresh_name(f"Read{camel(name)}", claims), "kind": "review", "units": some,
            "shas": {u: todo[u].sha for u in some},
            **({"assignment_sha": tree.assignment_sha} if hasattr(tree, "assignment_sha") else {}),
            "place": next((n for n, _, t, mine in library.pulls if unit in mine and t.sha == todo[unit].sha), astra.LEDGER)}


def again(claim, **more):
    """The same piece for another session, or for another round."""
    return {**{k: v for k, v in claim.items() if k not in ("comment", "url", "state", "at", "left")},
            "after": claim["comment"], **more}


def by_hand(asked, claims):
    busy = {c["name"] for c in claims if holds(c, claims)}
    for a in asked:
        if a["name"] not in busy:
            return {"name": a["name"], "kind": "certify", "units": [f"asked:{a['name']}"], "start": a["start"],
                    "asked": a}
    return None


def paired_sources(todo, lane):
    # An empty mapping keeps drills paired without substituting Desk chapter revisions.
    if lane in SHARED_LANES:
        return todo.get("inquiry_sources", {}) if lane == DESK_LANE else {}


def choose(kind, claims, library, todo, records, lane=None):
    """The next piece: answers, then the texts that the plan names first, what a session left behind, what was asked for
    by hand, and new work.

    New work is of the kind that was given out less often lately. A session with a lane gets the texts of that list and the
    answers to its reports. An unattended single-reader lane can pass answers on after STALE hours.
    Each shared lane recovers its own unanswered work.
    """
    lanes = todo.get("lanes", {})

    def ours(claim):
        theirs = claim.get("lane") if claim.get("lane") in lanes else None
        # Multiple dedicated readers can recover one another's work. Keep their replies in that pool.
        if theirs in SHARED_LANES:
            return lane == theirs
        return theirs == lane or (lane is None and age(claim) >= STALE)

    mine = [c for c in claims if kind in (None, c["kind"]) and not followed(c, claims) and ours(c)
            and not (c["kind"] == "review" and any(library.waits(u) for u in c["units"]))]
    for c in mine:
        if c["state"] == "done" and c.get("turn") == ASTRA:
            return again(c, round=c.get("round", 1) + 1)
    kept = {u for units in lanes.values() for u in with_drills(units)}
    if not lane:
        urgent = to_review(library, claims, records, todo.get("first", []), kept) if kind != "certify" else None
        if urgent:
            return urgent
    for c in mine:
        if c["state"] == "working" and not holds(c, claims) and (c["kind"] == "certify" or c.get("round", 1) > 1):
            return again(c)
    if lane:
        pairs = paired_sources(todo, lane)
        found = to_review(library, claims, records, lanes[lane], inquiry_sources=pairs)
        return found and {**found, "lane": lane}
    asked = by_hand(todo["asked"], claims) if kind != "review" else None
    if asked:
        return asked
    lately = [c["kind"] for c in claims if c["state"] != "back" and age(c) < WEEK]
    order = [kind] if kind else sorted(["certify", "review"], key=lately.count)
    for k in order:
        found = to_certify(library, claims) if k == "certify" else to_review(library, claims, records, without=kept)
        if found:
            return found
    return None


# ---- the worktree for certificates ----

def desk(name):
    return astra.ROOT / f"build/astra/{name}.json"


def work():
    return astra.ROOT / "build/work"


def branch_of(name):
    return "codex/cert-" + re.sub(r"(?<!^)(?=[A-Z])", "-", name).lower()


def run(*args, cwd=None):
    args = [str(a) for a in args]
    r = astra.patient(lambda: subprocess.run(args, cwd=cwd or work(), capture_output=True, text=True),
                      lambda r: args[:2] == ["git", "push"] and "[rejected]" not in r.stderr)
    if r.returncode:
        sys.exit(f"astra: {' '.join(args[:3])}: {(r.stdout + r.stderr).strip()[-3000:]}")
    return r.stdout


def packages():
    """Give the worktree its own copy of Mathlib, from a checkout that has built the same version."""
    lean = work() / "lean"
    if (lean / ".lake/packages/mathlib/.lake/build").exists():
        return "ready"
    want = (lean / "lake-manifest.json").read_bytes()
    for line in run("git", "worktree", "list", "--porcelain").splitlines():
        other = Path(line.removeprefix("worktree ")) / "lean"
        if line.startswith("worktree ") and other != lean and (other / ".lake/packages/mathlib/.lake/build").exists() \
                and (other / "lake-manifest.json").read_bytes() == want:
            shutil.rmtree(lean / ".lake", ignore_errors=True)
            run("cp", "-cR" if platform.system() == "Darwin" else "-a", other / ".lake", lean / ".lake")
            return "copied from another checkout"
    if platform.system() == "Linux":  # a machine in the cloud
        print("Lean and Mathlib are being installed; the first time this takes about ten minutes", flush=True)
        done = subprocess.run(["bash", str(astra.ROOT / "tools/cloud_lean.sh")], cwd=work(), capture_output=True, text=True)
        if not done.returncode:
            return "installed"
        return f"MISSING, tools/cloud_lean.sh failed: {(done.stdout + done.stderr).strip()[-600:]}"
    return "MISSING: run `lake exe cache get` in build/work/lean (it can take twenty minutes)"


def certificate_identity(claim, library, claims):
    """Allocate a fresh destination, or verify a continuation against the fetched refs."""
    from astra_acceptance import remote_heads

    heads = remote_heads()
    start = claim["start"]
    if "rejected" in claim and "after" not in claim:
        old = claim["rejected"]
        if heads.get(start) != old["source_sha"] or heads.get(branch_of(old["name"])) != old["head"]:
            sys.exit("astra: source or declined proposal branch missing or changed.")
    if "after" in claim:
        branch = branch_of(claim["name"])
        local = astra.git("rev-parse", "--verify", "--quiet", f"origin/{branch}", fails=True).strip()
        if local != heads.get(branch, ""):
            sys.exit("astra: certificate branch changed during selection.")
        if claim.get("place") and claim["place"] not in BOARDS:
            pr = astra.gh(f"pulls/{claim['place']}")
            if (pr["state"] != "open" or pr["head"]["ref"] != branch or not local
                    or pr["head"]["sha"] != local or pr["base"]["ref"] != start):
                sys.exit("astra: cannot resume this certificate PR. Check its state and branches.")
        return
    if not heads.get(start) or astra.git("rev-parse", "--verify", f"origin/{start}").strip() != heads[start]:
        sys.exit("astra: source branch missing or changed. Refresh before claiming.")
    used = {branch_of(c["name"]) for c in claims}
    # A branch deleted since refresh may still be visible to prepare.
    used.update(astra.git("for-each-ref", "--format=%(refname:strip=3)", "refs/remotes/origin").splitlines())
    folders = {p.split("/")[4] for tree in (library.main, library.base, *(t for _, _, t, _ in library.pulls))
               for p in tree.files if p.startswith(f"{FOLDER}/") and p.count("/") > 4}
    name = claim["name"]
    for _ in range(100):
        branch = branch_of(name)
        if branch not in used and branch not in heads and name not in folders:
            pulls = astra.gh(f"pulls?state=all&head={astra.REPO.split('/')[0]}:{branch}&per_page=100")
            if not isinstance(pulls, list) or any(p["head"]["ref"] != branch for p in pulls):
                sys.exit("astra: cannot establish certificate PR history.")
            if not pulls:
                claim["name"] = name
                return
        if "asked" in claim:
            sys.exit(f"astra: manual certificate name {name} already used.")
        stem, number = re.fullmatch(r"(.*?)([0-9]+)", name).groups()
        name = stem + str(int(number) + 1)
    sys.exit("astra: no unused certificate destination found. Inspect branch and PR history.")


def history_digest(trail):
    return hashlib.sha256(json.dumps(trail, sort_keys=True).encode()).hexdigest()


def returned_file(library, claims, args):
    """An explicit rejection, never an inference from a missing branch or an empty left list."""
    import yaml
    from astra_acceptance import links

    old = next((c for c in claims if c["comment"] == args.comment), None)
    if (not old or old["kind"] != "certify" or old["state"] != "back" or followed(old, claims)
            or not old.get("place") or old["place"] in BOARDS or not old.get("said")
            or len(old["units"]) != 1 or not old["units"][0].startswith("file:")):
        sys.exit("astra: expected the last returned file delivery with its PR discussion.")
    unit, = old["units"]
    path, start, pr = unit[5:], old["start"], old["place"]
    trail = [c for c in claims if c["kind"] == "certify" and (c["name"] == old["name"] or unit in c["units"])]
    previous = None
    for c in trail:
        if (c["state"] != "back" or c.get("pending") or c.get("after") != previous
                or any(c.get(k) != old[k] for k in ("name", "units", "start", "place"))):
            sys.exit("astra: conflicting certificate history. Reconcile ownership first.")
        previous = c["comment"]
    sources = [tree for n, branch, tree, _ in library.pulls if n == args.source and branch == start]
    if (len(sources) != 1 or sources[0].sha != args.source_sha or not library.offers(unit)
            or path not in library.changed[start] or path not in sources[0].files):
        sys.exit("astra: source PR, file or revision unavailable or changed.")
    tree = sources[0]
    source = astra.gh(f"pulls/{args.source}")
    if (source["state"] != "open" or source["draft"] or source["head"]["ref"] != start
            or source["head"]["repo"]["full_name"] != astra.REPO or source["head"]["sha"] != tree.sha):
        sys.exit("astra: source PR changed. Recheck the revision.")
    proposal = astra.gh(f"pulls/{pr}")
    branch = branch_of(old["name"])
    if (proposal["state"] != "closed" or proposal["merged"] is not False
            or proposal["head"]["repo"]["full_name"] != astra.REPO or proposal["head"]["ref"] != branch
            or proposal["head"]["sha"] != args.head or proposal["base"]["ref"] != start
            or not re.fullmatch(r"[a-f0-9]{40}", args.head)):
        sys.exit("astra: expected the unchanged head of a closed, unmerged certificate PR.")
    note = astra.gh(f"issues/comments/{args.rejection}")
    discussion = f"https://github.com/{astra.REPO}/pull/{pr}#issuecomment-"
    url = discussion + str(args.rejection)
    said = old["said"].removeprefix(discussion)
    if (note["html_url"] != url or not astra.ours(note) or not said.isdecimal()
            or not old["comment"] < int(said) < args.rejection):
        sys.exit("astra: rejection must belong to the certificate discussion.")
    manifest = astra.shown(f"{args.head}:{FOLDER}/{old['name']}/certificates.txt")
    rows = [line.split("|", 3) for line in (manifest or "").splitlines() if line.strip()]
    if any(len(row) != 4 or not all(field.strip() for field in row) for row in rows):
        sys.exit("astra: malformed proposal manifest.")
    targets = [row[0].strip() for row in rows]
    try:
        data = yaml.safe_load(tree.read(path))
    except yaml.YAMLError:
        sys.exit("astra: unreadable source file.")
    ids = pending(library, tree, path, taken(claims)[1])
    if not ids or any(not i or targets.count(f"{path}#{i}") != 1 or f"`{path}#{i}`" not in note["body"]
                      or [link.get("status") for link in links(data, i)] != ["open"]
                      or i not in old.get("only", ids) for i in ids):
        sys.exit("astra: current open IDs do not match the rejection and proposal. Check the evidence.")
    evidence = dict(history=history_digest(trail), comment=old["comment"], name=old["name"], place=pr, said=old["said"],
                    rejection=url, head=args.head, source=args.source, source_sha=tree.sha)
    return dict(name=fresh_name(camel("claims " + about(unit)), claims), kind="certify", start=start,
                units=[unit], only=ids, rejected=evidence)


def prepare(claim):
    if not astra.git("rev-parse", "--verify", "--quiet", f"origin/{claim['start']}", fails=True):
        if "after" not in claim:
            sys.exit("astra: source branch unavailable. Reconcile before starting.")
        claim["start"] = astra.AHEAD.removeprefix("origin/")  # the pull request has been merged and its branch deleted
    if not work().exists():
        run("git", "worktree", "add", "--detach", work(), f"origin/{claim['start']}", cwd=astra.ROOT)
    if run("git", "status", "--porcelain").strip():
        sys.exit("astra: build/work holds changes that were not saved. Save them, or remove them, then ask again.")
    mine = f"origin/{branch_of(claim['name'])}"
    old = subprocess.run(["git", "rev-parse", "--verify", "--quiet", mine], cwd=work(), capture_output=True)
    begun = not old.returncode
    if begun and "after" not in claim:
        sys.exit(f"astra: unexpected existing branch {mine}. Stop and reconcile ownership.")
    run("git", "checkout", "-q", "--detach", mine if begun else f"origin/{claim['start']}")
    if begun and claim.get("round", 1) > 1:  # the text may have changed since; what Astra wrote stands
        run("git", "-c", f"user.name={astra.NAME}", "-c", "user.email=noreply@openai.com",
            "merge", "-q", "--no-edit", "-X", "ours", f"origin/{claim['start']}")
    return packages(), begun


def held(name):
    """The claim that this session took, if nobody has taken it over since."""
    if not desk(name).exists():
        sys.exit(f"astra: this checkout has not taken {name}; ask for work with `next`")
    claim = json.loads(desk(name).read_text())
    claims = board()
    if followed(claim, claims) or not any(c["comment"] == claim["comment"] and c["state"] == "working" for c in claims):
        sys.exit(f"astra: {name} is no longer yours: another session went on with it, or it is finished. Take other work.")
    return next(c for c in claims if c["comment"] == claim["comment"])


def save(claim, message):
    folder = f"{FOLDER}/{claim['name']}/"
    changed = [line[3:].strip('"') for line in run("git", "status", "--porcelain", "-uall").splitlines()]
    other = [p for p in changed if not p.startswith(folder)]
    if other:
        sys.exit(f"astra: only files in {folder} belong to this piece; undo {', '.join(other[:9])}")
    if changed:
        run("git", "add", folder)
        # never the name and address of the account that runs the session: this repository is public
        run("git", "-c", f"user.name={astra.NAME}", "-c", "user.email=noreply@openai.com", "commit", "-qm", f"{claim['name']}: {message} ({astra.NAME})")
    run("git", "push", "-q", "origin", f"HEAD:refs/heads/{branch_of(claim['name'])}")
    claim["at"] = now().isoformat(timespec="seconds")


# ---- the commands ----

def notes(claim, library):
    """Files with the writers' hints that name a unit of this piece or its pull request."""
    words = {about(u) for u in claim["units"]}
    words |= {str(n) for n, branch, tree, _ in library.pulls
              if branch == claim.get("start") or tree.sha in claim.get("shas", {}).values()}
    out = []
    for path in astra.git("ls-tree", "-r", "--name-only", "origin/main", "--", NOTES).splitlines():
        text = astra.git("show", f"origin/main:{path}") if path.endswith(".md") else ""
        if any(re.search(rf"(?<![\w.-]){re.escape(w)}(?![\w-]|\.\w)", text) for w in words):
            out.append(path)
    return out


def may_push():
    """What GitHub says when this session tries to push, without pushing anything; empty if it may."""
    r = astra.patient(lambda: subprocess.run(
        ["git", "-C", str(astra.ROOT), "push", "-q", "--dry-run", "origin", "HEAD:refs/heads/codex/cert-try"],
        capture_output=True, text=True), lambda r: True)
    return r.stderr.strip()[-600:] if r.returncode else ""


def note_same(library, read, _, same):
    """Record which texts of open pull requests keep the mathematics of their earlier ones; how many there were."""
    count = 0
    for number, _, tree, units in library.pulls:
        found = astra.unchanged(tree, library.bases[number], units, read, same)
        if found:
            try:
                astra.note_same(number, tree, found)
            except ledgers.Stop as full:
                if full.state != "full":
                    raise
                print(full)  # certificates go on; `admit` gives out no review
                return count
        count += len(found)
    return count


def next_piece(kind, wait, lane=None, *, selector=None):
    if os.environ.get("ARCHE_GITHUB_STALE"):
        sys.exit("astra: unset ARCHE_GITHUB_STALE before taking work")
    refresh()
    todo = plan()
    if lane and lane not in todo.get("lanes", {}):
        sys.exit(f"astra: the plan has no lane {lane}; it has {', '.join(todo.get('lanes', {})) or 'none'}")
    kind = "review" if lane else kind  # a lane is a list of texts to read
    refused = may_push() if kind != "review" else ""
    if refused:  # certificates could not be handed in, reviews can
        print(f"GitHub does not let this session push, so it gets reviews only. Tell the owner, with these words:\n{refused}\n")
        if kind == "certify":
            return 1
        kind = "review"
    if work().exists() and run("git", "status", "--porcelain").strip():
        sys.exit("astra: build/work holds changes that were not saved. Save them, or remove them, then ask again.")
    library = Library(todo["skip"], todo.get("certificates_last", []), todo.get("judged_by_owner", []), todo.get("pulls_first", []),
                      todo.get("certified_here", []), todo.get("certificate_is_enough", []), todo.get("proofs_here", []),
                      todo.get("after_passes", []))

    def pick():
        claims = board()  # before the records: a review that is settled in between is found in one of the two
        if getattr(claims, "paused", False):
            sys.exit("New assignments paused by the owner. Finish or checkpoint existing work.")
        if lane in SHARED_LANES:
            for c in local_claims(claims):
                if c.get("lane") == lane:
                    sys.exit(f"astra: this checkout still holds {c['name']}. Resume it before taking another.")
        if selector:
            claim = selector(library, claims)
        else:
            records = astra.ledger()
            if lane not in SHARED_LANES and note_same(library, *records):
                records = astra.ledger()
            claim = choose(kind, claims, library, todo, records, lane)
        if claim and claim["kind"] == "certify":
            certificate_identity(claim, library, claims)
        if claim:
            ledgers.admit(claim, claims, BOARDS, BOARD)
        return claim

    for _ in range(6):
        claim = pick()
        for _ in range(WAITS if wait else 0):  # an answer may still come
            if claim:
                break
            time.sleep(300)
            claim = pick()
        if not claim:
            claims = board()
            state, reason, _ = ledgers.situation(claims, BOARDS, BOARD, left=0, read=False)
            print(f"State: {state}{reason and ', ' + reason}")
            open_ones = [c["name"] for c in claims if c.get("turn") == OPUS]
            print("Nothing is left to take now." + (f" {len(open_ones)} pieces wait for an answer of {OPUS}." if open_ones else ""))
            return 0
        claim.update(state="working", at=now().isoformat(timespec="seconds"))
        if take(claim):
            break
    else:
        sys.exit("astra: other sessions were faster six times; ask again")
    desk(claim["name"]).parent.mkdir(parents=True, exist_ok=True)
    desk(claim["name"]).write_text(json.dumps(claim))
    print(f"{claim['name']}: {claim['kind']}\n")
    if "rejected" in claim:
        old = claim["rejected"]
        print(f"Returned {old['name']} at {old['head']}. Read {old['said']} and {old['rejection']}.\n"
              f"Source #{old['source']} at {old['source_sha']}. Use only the new folder and branch.")
    if claim.get("round", 1) > 1:
        print(f"Round {claim['round']}. The answer to your report: {claim['said']}\n"
              f"Read the whole discussion there: gh api --paginate 'repos/{astra.REPO}/issues/{claim['place']}/comments?per_page=100'\n")
        if claim.get("trail"):
            print("It began elsewhere. Read these places too: " + ", ".join(f"#{t['on']} ({t['said']})" for t in claim["trail"])
                  + f"\nAll of it at once: python3 tools/coordination.py read discussion:{claim['name']} --all\n")
    if claim["kind"] == "review":
        last = {r["unit"]: r["sha"] for r in astra.records()[0]}
        for unit in claim["units"]:
            tree = review_tree(claim, unit)
            paths = tree.parts(unit)
            if claim.get("assignment_sha"):
                assignment = f"library/inquiries/{unit.partition(':')[2]}.yaml"
                paths.remove(assignment)
                print(f"  assignment at {tree.assignment_sha}\n  {assignment}")
            print(f"{unit}\n  commit {tree.sha}\n  " + "\n  ".join(paths))
            if unit in last and astra.git("cat-file", "-t", last[unit], fails=True).strip() == "commit":
                print(f"  read before at {last[unit]}: begin with what changed since, git diff {last[unit][:12]} {tree.sha[:12]} -- <file>")
            print("  rests on:\n    " + "\n    ".join(tree.context(unit)))
    else:
        mathlib, begun = prepare(claim)
        folder = f"{FOLDER}/{claim['name']}"
        print(f"worktree      build/work, at {'the work of an earlier session' if begun else claim['start']}\n"
              f"Mathlib       {mathlib}\n"
              f"write only in {folder}/\n"
              f"namespace     Arche.Lessons.Astra.{claim['name']}.<File>\n"
              f"list          {folder}/certificates.txt\n")
        if "asked" in claim:
            print(f"{claim['asked']['task']}\n")
        elif claim["units"][0].startswith("file:"):
            which = f"these entries of {claim['units'][0][5:]}: {', '.join(claim['only'])}" if "only" in claim \
                else f"every entry of {claim['units'][0][5:]} with `status: open`"
            print(f"Certify {which}.\n"
                  "First field of each line of the list: <this file>#<id of the entry>.")
        else:
            print("\n".join(u[5:] for u in claim["units"]))
    for path in notes(claim, library):
        print(f"\nnotes of the writer: git show origin/main:{path}")
    return 0


def entries(text, status):
    """IDs of the entries whose own certificate has this status; `id:` comes first in each entry."""
    out, last = [], None
    for line in text.splitlines():
        found = re.match(r" *- id: *(\S+)", line)
        last = found[1].strip("'\"") if found else last
        if re.fullmatch(rf" *(status: {status}|lean: *\{{(.*, *)?status: {status} *[,}}].*)", line) and last not in out:
            out.append(last)
    return out


# Claude Code's access to GitHub puts this at the very end of a comment that it posts or edits. If the text holds it
# already, it is moved there, behind our hidden marks.
ATTRIBUTION = "\n\n---\n_Generated by [Claude Code](https://claude.ai/code)_"


def report(path, start):
    """The report without one attribution at its end, so that the text which is hashed never holds a part that moves."""
    text = Path(path).read_text(encoding="utf-8").strip().removesuffix(ATTRIBUTION).rstrip()
    if "Generated by [Claude Code]" in text:
        sys.exit("astra: the Claude Code attribution may stand only once, exactly as posted, at the end of the report")
    if not text.startswith(start):
        sys.exit(f"astra: the report must begin with '{start}'")
    if len(text) > 55_000:
        sys.exit("astra: the report is too long for a comment on GitHub; keep it under 55,000 characters")
    return text


def writers(claim):
    """The open pull request whose writer has to hear of this piece; None if its text is merged and nobody changes it.

    A pull request may have been merged or closed since the piece was given out, so this looks at those open now.
    """
    open_ones = waiting(())
    if claim["kind"] == "certify":
        return next((p["number"] for p in open_ones if p["head"]["ref"] == claim.get("start")), None)
    if any(p["number"] == claim.get("place") for p in open_ones):
        return claim["place"]
    for p in open_ones:
        tree = astra.Tree(f"origin/{p['head']['ref']}")
        if set(claim["units"]) & set(astra.changed_units(tree, f"origin/{p['base']['ref']}")):
            return p["number"]
    return None


PENDING = "handoff pending"


def current(expected):
    """Check the actual issue comment immediately before a side effect. What stands before and after its record."""
    c = astra.gh(f"issues/comments/{expected['comment']}")
    if c["body"].count("<!-- astra-claim ") > 1:
        sys.exit("astra: the claim comment holds more than one record. Reconcile it before proceeding.")
    match = CLAIM.search(c["body"]) if astra.ours(c) else None
    if not match or json.loads(match[1]) != {k: v for k, v in expected.items() if k not in ("comment", "url")}:
        sys.exit("astra: claim changed during handoff. Check board --status before retrying.")
    return c["body"][:match.start()].rstrip(), c["body"][match.end():]


def pending_line(claim):
    return f"**{claim['name']}**: {PENDING}. Resume with `recover {claim['name']}`."


def pending_report(claim):
    """The report in a pending claim, proved by its digest. Anything else in the comment stops the handoff.

    Until 30 December 2026 an answer could be stored with its attribution, which then moved behind the record. That exact
    suffix goes back to where it was, if the digest then agrees.
    """
    op = claim["pending"]
    before, after = current(claim)
    head, _, raw = before.partition("\n\n")
    raw = raw.strip()

    def proved(text):
        return hashlib.sha256(text.encode()).hexdigest() == op["digest"]

    if head == pending_line(claim) and after in ("", ATTRIBUTION) and not (after and raw.endswith(ATTRIBUTION)):
        if proved(raw):
            return raw
        if after and op["phase"] == "answer" and proved(raw + ATTRIBUTION):
            return raw + ATTRIBUTION
    sys.exit("astra: pending report changed. Reconcile the original claim before proceeding.")


def arrived(body, sent):
    """Whether GitHub holds exactly what was sent, with at most one attribution, at the end or where it was sent."""
    body, sent = (body or "").replace("\r\n", "\n").strip(), sent.strip()
    return body in (sent, sent.replace(ATTRIBUTION, "", 1) + ATTRIBUTION)


def heading(claim, turn):
    return f"**{claim['name']}, round {claim.get('round', 1)}. " + (
        "Settled.**" if turn == CLOSED else f"Next: {turn}.**")


def family(issue):
    """(the issues among which a continued discussion may lie, the one of them that takes new comments)"""
    for some, active in ((astra.LEDGERS, astra.LEDGER), (BOARDS, BOARD)):
        if issue in some:
            return some, active
    return (issue,), issue


def leave(claim):
    """The claim keeps where its last word stands, so that all of the discussion can still be found from a new place."""
    said, trail = claim.get("said"), claim.get("trail", [])
    if said and all(t["said"] != said for t in trail):
        on = re.search(r"/(?:issues|pull)/(\d+)#", said)  # `place` can have moved on without a trail before 30 December 2026
        claim["trail"] = [*trail, {"on": int(on[1]) if on else claim["place"], "said": said}]


def move(claim, place):
    """Let the discussion go on elsewhere."""
    if claim.get("said") and claim.get("place") not in (None, place) and "from" not in claim["pending"]:
        leave(claim)
        claim["pending"]["from"] = claim["said"]
    claim["place"] = place


def start_handoff(before, claim, turn, text, *, marks=(), certificate=None):
    """The existing claim holds the complete recoverable intent until the last PATCH.

    It names the destination of every step before that step is tried: `place` for the discussion, `pending.ledger` for the
    records, and in the certificate the pull request that gets a notice.
    """
    ledgers.follow_main()
    place = claim.get("place", astra.LEDGER if claim["kind"] == "review" else BOARD)
    if claim["kind"] == "review" and place not in astra.LEDGERS:
        place = writers(claim) or astra.LEDGER
    place = family(place)[1]
    body = astra.quiet(text).replace("<!--", "&lt;!--").replace("\r\n", "\n").strip()
    phase = "answer" if before["state"] == "done" else "report"
    pending = dict(turn=turn, phase=phase, marks=list(marks), certificate=certificate,
                   digest=hashlib.sha256(body.encode()).hexdigest())
    if claim["kind"] == "review":
        pending["ledger"] = astra.LEDGER
    claim.update(state="done", turn=PENDING, pending=pending, at=now().isoformat(timespec="seconds"))
    move(claim, place)
    needs = defaultdict(int, {} if certificate and certificate["open"] else {place: 1})
    needs[astra.LEDGER] += bool(marks)
    if certificate and certificate["home"]:
        needs[certificate["home"]] += 1
    ledgers.fits(needs)
    visible = f"{pending_line(claim)}\n\n{body}"
    if len(written(claim, visible)) > 65000:
        sys.exit("astra: shorten the report to fit its recovery record")
    if phase == "report" and not holds(before, [before]):
        sys.exit("astra: claim expired before handoff")
    current(before)
    update(claim, visible)
    deliver(claim, retry=False)


def deliver(claim, *, retry):
    """Recover from the durable claim, including when a POST succeeded but its reply was lost."""
    op = claim["pending"]
    raw = pending_report(claim)
    if op.get("ledger", astra.LEDGERS[0]) not in astra.LEDGERS:
        raise ledgers.Stop("blocked", f"{claim['name']} was to be delivered to #{op['ledger']}, which is not among the ledgers "
                           f"{astra.LEDGERS}. An issue that was active once has to stay listed: docs/agents/ledgers.md")
    stored = raw
    key = f"{claim['comment']}-{op['phase']}"
    final = dict(claim, turn=op["turn"])
    del final["pending"]
    head = heading(final, final["turn"])

    def pin(step, issue):
        """Name the new destination in the claim before anything is written there."""
        pending_report(claim)
        if step == "discussion":
            move(claim, issue)
            final.update({k: claim[k] for k in ("place", "trail") if k in claim})
        if issue in astra.LEDGERS:
            op["ledger"] = issue
        update(claim, f"{pending_line(claim)}\n\n{stored}")

    def once(issue, step, text, *marks):
        """The comment of this step: the one that is there, on whichever issue it was tried, or a new one."""
        marker = f"<!-- arche-op {key}-{step} -->"

        def whole(link):
            follows = f"This goes on from {link}\n\n" if link else ""
            return "\n".join([text(follows).replace("<!--", "&lt;!--"), *marks, marker])
        # Look also at the first try: another writer may have delivered under this claim.
        some, active = family(issue)
        rows = {n: astra.history(n) for n in some}
        matches = [c for n in some for c in rows[n] if astra.ours(c) and marker in c["body"]]
        # Tried before a switch, it has no link to the place from which it moved since, or an earlier one.
        links = {None, op.get("from"), *(t["said"] for t in claim.get("trail", []))}
        for c in matches:
            if not any(arrived(c["body"], whole(link)) for link in links):
                sys.exit(f"astra: conflicting {step} for {key} at {c['html_url']}. Reconcile before continuing.")
        if matches:
            if len(matches) > 1:
                print(f"Duplicate {step} for {key}. Using the earliest copy.")
            found = min(matches, key=lambda c: c["id"])
            if step == "discussion":
                final["place"] = next(n for n in some if found in rows[n])
            return found["html_url"]
        if len(rows[active]) >= ledgers.LIMIT:
            raise ledgers.Stop("full", f"#{active} takes no more comments. {claim['name']} stays pending with its report. "
                               "Recover it once the owner has opened a successor: docs/agents/ledgers.md")
        if issue != active:
            pin(step, active)
            return once(active, step, text, *marks)  # look again: another recovery may have ended before this edit
        pending_report(claim)
        follows = f"This goes on from {op['from']}\n\n" if op.get("from") else ""
        return astra.comment(active, text(follows), *marks, marker)

    cert = op["certificate"]
    if cert and cert["open"]:
        branch = branch_of(claim["name"])
        marker = f"<!-- arche-op {key}-pull -->"
        body = raw + "\n\n" + marker
        existing = []
        if retry:
            # Include closed PRs. Never open a replacement after an ambiguous acknowledgement.
            path = f"pulls?state=all&head={astra.REPO.split('/')[0]}:{branch}&per_page=100"
            for page in itertools.count(1):
                pulls = astra.gh(f"{path}&page={page}")
                existing.extend(p for p in pulls if p["head"]["ref"] == branch)
                if len(pulls) < 100:
                    break
        if existing:
            if len(existing) != 1 or not arrived(existing[0].get("body"), body) or (
                    existing[0]["base"]["ref"] != claim["start"] or existing[0]["head"]["sha"] != cert["sha"]):
                sys.exit("astra: reconcile the existing certificate pull request before retrying")
            pull = existing[0]
        else:
            pending_report(claim)
            if retry and astra.git("ls-remote", "origin", f"refs/heads/{branch}").split()[:1] != [cert["sha"]]:
                sys.exit("astra: certificate branch moved before recovery")
            pull = astra.gh("pulls", {"title": cert["title"], "base": claim["start"], "head": branch, "body": body})
        leave(final)
        final["place"] = pull["number"]
        raw = f"{cert['count']} certificates wait for their check. The report is at the top."

    final["said"] = once(final["place"], "discussion", lambda follows: f"{head}\n\n{follows}{raw}\n")
    if op["marks"]:
        # Before 30 December 2026 the claim did not name the ledger: there was only the first one.
        once(op.get("ledger", astra.LEDGERS[0]), "ledger", lambda _: f"{claim['name']}, round {claim.get('round', 1)}: read, {final['said']}",
             *op["marks"])
    if cert and cert["home"]:
        where = f"#{final['place']}" if cert["count"] else final["said"]
        once(cert["home"], "notice", lambda _: f"**{claim['name']}: for the writer of this pull request.** "
             f"{cert['count']} certificates of {cert['author']} wait to be accepted, {len(claim['left'])} left out: "
             f"{where}. What to do: \"How a finished batch is accepted\" in docs/agents/astra-reviews.md on main.\n")
    pending_report(claim)
    update(final, f"{head} {final['said']}")
    current(final)
    print(f"handed in: {final['said']}")


def recover(name):
    ledgers.follow_main()
    claims = board()
    pending = [c for c in claims if c["name"] == name and c.get("pending") and not followed(c, claims)]
    if len(pending) != 1:
        sys.exit(f"astra: expected one pending handoff for {name}. Check board --status and the discussion.")
    deliver(pending[0], retry=True)


def answer(name, path, close, sha, assignment_sha=None):
    """The writer's side. The same comment on the board changes its turn."""
    claims = board()
    claim = next((c for c in claims if c["name"] == name and c["state"] == "done" and not followed(c, claims)), None)
    if not claim or claim.get("turn", OPUS) != OPUS:
        sys.exit(f"astra: {name} does not wait for an answer")
    before = json.loads(json.dumps(claim))
    text = report(path, f"## {OPUS} answer")
    if assignment_sha:
        if not claim.get("assignment_sha"):
            sys.exit("astra: only a two-source inquiry has a separate assignment")
        source = astra.Tree(assignment_sha)
        unit, = claim["units"]
        if f"library/inquiries/{unit.partition(':')[2]}.yaml" not in source.files:
            sys.exit(f"astra: no assignment for {unit} at {source.sha}")
        claim["assignment_sha"] = source.sha
    if sha and claim["kind"] == "review":  # the text that Astra is to read now, and that counts as read once Astra has
        tree = astra.Tree(sha)
        if claim.get("assignment_sha"):
            unit, = claim["units"]
            slug = unit.partition(":")[2]
            if f"library/inquiries/{slug}/text.md" in tree.files:
                claim["shas"][unit] = tree.sha
            elif not assignment_sha and f"library/inquiries/{slug}.yaml" in tree.files:
                claim["assignment_sha"] = tree.sha
            else:
                sys.exit(f"astra: {unit} has neither chapter nor assignment at {tree.sha}")
        else:
            if claim.get("lane") in SHARED_LANES and not all(tree.has(u) for u in claim["units"]):
                sys.exit("astra: the corrected revision needs every unit of the shared review")
            claim["shas"] = {u: tree.sha for u in claim["units"] if tree.has(u)}
            claim["units"] = list(claim["shas"])
    start_handoff(before, claim, CLOSED if close else ASTRA, text)


def finish(claim, path, settled):
    before = claim.copy()
    text = report(path, f"## {astra.NAME} certificates")
    listed = work() / FOLDER / claim["name"] / "certificates.txt"
    rows = listed.read_text(encoding="utf-8").splitlines() if listed.exists() else []
    have = {line.split("|")[0].strip() for line in rows if line.strip()}
    asked = [u[5:] for u in claim["units"] if u.startswith("atom:")]
    for path in (u[5:] for u in claim["units"] if u.startswith("file:")):
        asked += [f"{path}#{i}" for i in claim.get("only") or entries((work() / path).read_text(encoding="utf-8"), "open")]
    left = [a for a in asked if a not in have]
    silent = [a for a in left if a.split("#")[-1] not in text]
    if silent:
        sys.exit(f"astra: no certificate and no reason in the report for {', '.join(silent)}")
    if have:
        print(run(sys.executable, astra.ROOT / "tools/lean_accept.py", "--tree", work(), listed).strip())
        save(claim, f"{len(have)} certificates")
    claim["left"] = left
    text += f"\n\n{len(have)} certificates, {len(left)} left."
    opening = bool(have) and ("place" not in claim or claim["place"] in BOARDS)
    cert = dict(home=writers(claim), author=astra.NAME, count=len(have), open=opening,
                sha=run("git", "rev-parse", "HEAD").strip() if opening else None,
                title=f"{claim['name']}: {len(have)} certificates ({astra.NAME})")
    start_handoff(before, claim, CLOSED if settled else OPUS, text, certificate=cert)


def post(claim, path, settled):
    text = report(path, f"## {astra.NAME} review")
    if claim.get("assignment_sha"):
        unit, = claim["units"]
        text += f"\n\nChapter at `{claim['shas'][unit]}` and assignment at `{claim['assignment_sha']}`."
    extra = {"assignment_sha": claim["assignment_sha"]} if claim.get("assignment_sha") else {}
    marks = [astra.record(u, review_tree(claim, u), by=astra.NAME, way="codex", **extra) for u in claim["units"]]
    start_handoff(claim.copy(), claim, CLOSED if settled else OPUS, text, marks=marks)


def local_claims(claims):
    for c in claims:
        if c["state"] == "working" and holds(c, claims) and re.fullmatch(r"[a-zA-Z0-9_-]+", c["name"]):
            path = desk(c["name"])
            if path.exists() and json.loads(path.read_text()).get("comment") == c["comment"]:
                yield c


def status(claims):
    state, reason, room = ledgers.situation(claims, BOARDS, BOARD)
    return {"state": state, "reason": reason, "capacity": room, "board": BOARD, "ledger": astra.LEDGER, "remaining": max(0, ledgers.LIMIT - claims.comment_count),
            "paused": claims.paused,
            "pending": [dict(name=c["name"], url=c["url"], phase=c["pending"]["phase"])
                        for c in claims if c.get("pending")],
            "resume": [{k: c[k] for k in ("name", "round", "url", "said", "start", "shas", "assignment_sha") if k in c}
                       for c in local_claims(claims)]}


def explain(unit, lane, claims, library, todo, records):
    """Reuse the real dispatcher and its review queue, without take() or note_same()."""
    lanes = todo.get("lanes", {})
    if lane and lane not in lanes:
        sys.exit(f"Unknown lane {lane}")
    owners = [name for name, units in lanes.items() if unit in with_drills(units)]
    related = {unit}
    if lane in SHARED_LANES:
        for title in lanes[lane]:
            pair = with_drills([title])
            if unit in pair:
                related.update(pair)
    held = [c for c in claims if holds(c, claims) and not related.isdisjoint(held_for_review(c))]
    kept = {u for units in lanes.values() for u in with_drills(units)}
    queue = review_queue(library, claims, records, lanes.get(lane), () if lane else kept,
                         inquiry_sources=paired_sources(todo, lane))
    selected = choose("review", claims, library, todo, records, lane)
    reason = "outside current review queue"
    if getattr(claims, "paused", False):
        reason = "paused"
        selected = None
    elif held:
        reason = "claimed" if held[0]["state"] == "working" else "awaiting reply"
    elif unit in queue:
        reason = "eligible"
    elif (owners and lane not in owners) or (lane and lane not in owners):
        reason = "reserved or outside lane"
    elif not library.offers(unit):
        reason = "owner review"
    elif library.waits(unit):
        reason = "before the three passes"
    else:
        trees = [tree for _, _, tree, units in library.pulls if unit in units]
        if unit in todo.get("inquiry_sources", {}) and lane == DESK_LANE:
            pairs = desk_pairs(library, {unit: todo["inquiry_sources"][unit]}, set(), set())
            trees = [tree for _, tree in pairs]
        elif not trees:
            current, sources = astra.present("origin/main", astra.AHEAD)
            trees = [current[unit]] if unit in current else [tree for tree in sources if tree.has(unit)]
        if trees and any(r["unit"] == unit and r["text"] == trees[0].fingerprint(unit) for r in records[0]):
            reason = "reviewed at current revision"
    return dict(unit=unit, lane=lane, reason=reason, reserved=owners, eligible_components=len(queue),
                holders=[dict(name=c["name"], turn=c.get("turn"), url=c["url"]) for c in held],
                next_review=selected and selected["name"])


def show_board(unit=None, lane=None):
    if not unit:
        refresh()
    claims, records = board(), astra.ledger()
    read, wanted, _ = records
    todo = plan()
    library = Library(todo["skip"], kept=todo.get("judged_by_owner", []), soon=todo.get("pulls_first", []),
                      here=todo.get("certified_here", []), enough=todo.get("certificate_is_enough", []), ours=todo.get("proofs_here", []),
                      passes=todo.get("after_passes", []))
    if unit:
        print(json.dumps({**status(claims), **explain(unit, lane, claims, library, todo, records)}, indent=2))
        return
    print(json.dumps(status(claims)))
    for c in claims:
        state = c["state"]
        if state == "working":
            state = "taken over" if followed(c, claims) else "working" if holds(c, claims) else "left behind"
        if state == "done":
            state = "handed back" if followed(c, claims) else c.get("turn", OPUS)
        print(f"{state:15}{c['kind']:9}{c['name']:34}round {c.get('round', 1)}, {len(c['units'])} units, "
              f"{len(c.get('left', []))} left  {c.get('said', c['url'])}")
    late = [c for c in claims if c["state"] == "done" and c.get("turn", OPUS) == OPUS and not followed(c, claims)]
    if late:
        print(f"wait for {OPUS}, the longest first:")
        homes = {branch: number for number, branch, _, _ in library.pulls}
        for c in sorted(late, key=lambda c: c["at"]):
            home = homes.get(c.get("start")) if c["kind"] == "certify" else c["place"] if c["place"] not in astra.LEDGERS else None
            print(f"  {age(c):5.1f} hours  {f'for #{home}' if home else 'merged text':12}  {c['name']}  {c.get('said', c['url'])}")
    counts, proofs = defaultdict(int), defaultdict(int)
    for (place, _, kind), *_ in uncertified(library, *taken(claims), everything=True):
        waits = place < len(library.pulls)
        proofs[place] += waits and kind >= 0
        counts["in pull requests" if waits else "files of claims" if kind < 0 else f"of kind {PROVED[kind]}"] += 1
    print("to certify: " + ", ".join(f"{n} {k}" for k, n in counts.items()))
    if library.here:
        print(f"of these, certified here and not by Astra: {', '.join(library.here)}")
    if library.ours:
        print(f"and {len(library.ours)} proofs that the plan names under proofs_here")
    lines, total = [], 0
    for place, (number, branch, tree, units) in enumerate(library.pulls):
        new, old = ([u for u in some if not library.settled(u, tree)] for some in unread(tree, units, records))
        total += len(new) + len(old)
        claimed = sum(len(entries(tree.read(p), "open")) for p in open_files(tree, library.changed[branch]))
        talks = sum(c["state"] != "back" and c.get("turn") != CLOSED and not followed(c, claims)
                    and (c["state"] == "done" or holds(c, claims))
                    and (c["place"] == number if c["kind"] == "review" else c.get("start") == branch) for c in claims)
        left = [f"{n} {what}" for n, what in ((len(new), "texts to read"), (len(old), "with the mathematics of a text not read yet"),
                                              (claimed, "open claims"), (proofs[place], "proofs without certificate"),
                                              (talks, "pieces not settled")) if n]
        lines.append(f"  #{number}: {', '.join(left) or 'nothing left'}")
    merged = [r for r in astra.queue(*astra.present("origin/main", astra.AHEAD), read, wanted)
              if library.offers(r[0]) and not library.settled(r[0], r[1]) and not library.waits(r[0], r[1])]
    print(f"to review: {len(merged)} units, "
          f"and {total} that pull requests change")
    for lane, units in todo.get("lanes", {}).items():
        if lane in SHARED_LANES:
            queue = review_queue(library, claims, records, units, inquiry_sources=paired_sources(todo, lane))
            available = sum(any(v in queue for v in with_drills([u])) for u in units)
            print(f"lane {lane}: {available} of its {len(units)} titles available for new reviews")
            continue
        mine = {r[0] for r in merged}
        for _, _, tree, changed in library.pulls:
            mine -= set(changed)
            mine |= set().union(*unread(tree, changed, records))
        print(f"lane {lane}: {sum(u in mine for u in units)} of its {len(units)} texts to read")
    print("what each open pull request waits for:", *lines, sep="\n")


def main(argv=None):
    top = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = top.add_subparsers(dest="command", required=True)
    p = sub.add_parser("next")
    p.add_argument("kind", nargs="?", choices=("certify", "review"))
    p.add_argument("--wait", action="store_true", help="if nothing is left, look again for 45 minutes")
    p.add_argument("--lane", help="only the texts that the plan keeps under this name")
    p = sub.add_parser("reclaim", help="Astra only: reclaim a rejected file certificate on a fresh branch")
    p.add_argument("comment", type=int, help="last returned board comment ID")
    p.add_argument("--source", type=int, required=True, help="open source PR")
    p.add_argument("--source-sha", required=True)
    p.add_argument("--head", required=True, help="rejected certificate PR SHA")
    p.add_argument("--rejection", type=int, required=True, help="writer comment identifying rejected file IDs")
    p = sub.add_parser("board")
    group = p.add_mutually_exclusive_group()
    group.add_argument("--explain", metavar="UNIT", help="explain review eligibility without a claim")
    group.add_argument("--status", action="store_true", help="show current board, pause state and capacity")
    p.add_argument("--lane")
    group.add_argument("--acceptance", action="store_true", help="compare settled open certificate PRs with source attachments")
    for name in ("save", "finish", "post", "answer", "back", "renew", "recover"):
        p = sub.add_parser(name)
        p.add_argument("name")
        if name == "save":
            p.add_argument("-m", "--message", default="work so far")
        if name in ("finish", "post", "answer"):
            p.add_argument("--report", required=True)
        if name in ("finish", "post"):
            p.add_argument("--settled", action="store_true", help="no point is open on either side")
        if name == "answer":
            p.add_argument("--close", action="store_true", help="nothing is left for Astra to check")
            p.add_argument("--sha", help="the pushed commit with the corrected text")
            p.add_argument("--assignment-sha", help="the separate corrected assignment of a two-source inquiry")
    args = top.parse_args(argv)
    if args.command != "board" and os.environ.get("ARCHE_GITHUB_STALE"):
        top.error("unset ARCHE_GITHUB_STALE before changing shared state")
    os.environ["PATH"] = f"{Path.home() / '.elan/bin'}{os.pathsep}{os.environ['PATH']}"
    if args.command == "reclaim":
        return next_piece("certify", False, selector=lambda lib, claims: returned_file(lib, claims, args))
    if args.command == "next":
        return next_piece(args.kind, args.wait, args.lane)
    if args.command == "board":
        if args.lane and not args.explain:
            top.error("--lane requires --explain")
        if args.status:
            print(json.dumps(status(board())))
            return 0
        if args.acceptance:
            import astra_acceptance
            return astra_acceptance.show(board(), list(pulls_open()), astra_acceptance.remote_heads())
        show_board(args.explain, args.lane)
        return 0
    if args.command == "recover":
        recover(args.name)
        return 0
    if args.command == "back":
        claims = board()
        if any(c["name"] == args.name and c.get("pending") for c in claims):
            sys.exit("astra: recover pending handoff first")
        for claim in claims:
            if claim["name"] == args.name and claim["state"] != "back":
                current(claim)
                claim["state"] = "back"
                update(claim, f"**{claim['name']}**: put back.")
        return 0
    if args.command == "answer":
        refresh()
        answer(args.name, args.report, args.close, args.sha, args.assignment_sha)
        return 0
    claim = held(args.name)
    if args.command == "post" and claim.get("lane") in SHARED_LANES and not holds(claim, [claim]):
        sys.exit("astra: this shared review has expired. Check the board before resuming.")
    if args.command == "renew":
        if claim["kind"] != "review" or not holds(claim, [claim]):
            sys.exit("astra: only a live review can be renewed")
        current(claim)
        claim["at"] = now().isoformat(timespec="seconds")
        update(claim)
        desk(args.name).write_text(json.dumps(claim))
        return 0
    if (claim["kind"] == "review") != (args.command == "post"):
        sys.exit(f"astra: {args.name} is a {claim['kind']} piece; see `--help`")
    if args.command == "save":
        before = claim.copy()
        save(claim, args.message)
        current(before)
        update(claim)
    elif args.command == "finish":
        finish(claim, args.report, args.settled)
    else:
        post(claim, args.report, args.settled)
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except RuntimeError as error:  # GitHub said no
        sys.exit(f"astra: {error}")
