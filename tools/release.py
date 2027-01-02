#!/usr/bin/env python3
"""From draft to published: which route each text takes to the site, and the log of what went online.

    python3 tools/release.py draw --name NAME --n 7 TEXTS.txt    draw by lot what the owner reads of a batch
    python3 tools/release.py prepare --target REF --yes FILE     make the commit of a release, with the approved texts only
    python3 tools/release.py target --work REF                   the working branch with what only the site has, to prepare from
    python3 tools/release.py groups --target REF                 what a release could bring besides texts, in groups, as JSON
    python3 tools/release.py log --release SHA --yes FILE        write a release into the log, after `online` has moved
    python3 tools/release.py show TEXT                           every publication of one text, with the command for its changes
    python3 tools/release.py check                               whether the log is whole and agrees with `online`

docs/releases/README.md says how a text gets online. The data stand beside it: routes.yaml, batches.yaml, read/ (what the
session that read a text for the house style found) and log.jsonl. The log is public and only ever grows: it never quotes
the owner, and only the session that moves `online` writes it.
"""
import argparse
import datetime
import hashlib
import json
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import astra  # noqa: E402

HOME = Path("docs/releases")
ROUTES = ("yours", "lot", "automatic")
WAYS = {"read": "read by the owner", "listed": "approved by the owner from the list", "batch": "passed with its batch, not read by the owner",
        "automatic": "passed by rule, not read by the owner", "linked": "no word changed, only a link to a reading in this release", "unrecorded": "before the log was kept"}
LINE = re.compile(r"^- .*\(`([a-z]+:[\w.-]+)` as of `([0-9a-f-]+)`\): (read|listed|batch|automatic)(?:; route (yours|lot|automatic))?(?:; (.*))?$", re.M)


def load(name, root=Path(".")):
    import yaml
    path = root / HOME / name
    return yaml.safe_load(path.read_text(encoding="utf-8")) if path.exists() else None


# ---- the route of a text ----

def share_changed(changes, text):
    """How much of a text is new or gone, from 0 to 1, counted in words. `changes` are those of tools/desk/collect.py."""
    count = lambda sign: sum(len(words.split()) for part in changes for how, words in part if how == sign)  # noqa: E731
    return min(1, max(count("+"), count("-")) / (len(text.split()) or 1))


def note(unit, root=Path(".")):
    """What the session that read this text for the house style wrote down, or None."""
    return load(f"read/{unit.replace(':', '~')}.yaml", root)


def route(unit, rules, batches=(), notes=None, changed=None):
    """(route, reason, batch or None). `changed` is the share of words that differ from the online text, None if it is new."""
    kind = unit.split(":")[0]
    if notes and notes.get("route") == "yours":
        return "yours", notes["why"], None
    rule = rules["kinds"][kind]
    if rule["route"] != "yours" and changed is not None and changed <= rules["small"]:
        return "automatic", "A small correction to what is online.", None
    batch = next((b for b in batches or () if unit in b["texts"]), None)
    if rule["route"] == "lot" and batch:
        return "lot", f"Batch “{batch['name']}”.", batch["name"]
    return rule["route"], rule["why"], None


def draw(name, texts, n, seed, group=lambda unit: unit):
    """The texts that the owner reads of a batch: by lot, from as many groups as there are. Anyone can draw them again."""
    lot = sorted(texts, key=lambda u: hashlib.sha256(f"{seed} {name} {u}".encode()).hexdigest())
    out, seen = [], set()
    while len(out) < min(n, len(lot)):
        for unit in lot:
            if unit not in out and group(unit) not in seen and len(out) < n:
                out.append(unit)
                seen.add(group(unit))
        seen = set()
    return out


# ---- the log ----

def entries(root=Path(".")):
    path = root / HOME / "log.jsonl"
    return [json.loads(line) for line in path.read_text(encoding="utf-8").splitlines()] if path.exists() else []


def state(log):
    """{text: its version online}, as the log has it. Raises ValueError where the log contradicts itself."""
    now, at, last = {}, "", None
    for i, e in enumerate(log, 1):
        if "at" in e:
            if e["at"] < at:
                raise ValueError(f"line {i}: a release before the one above it")
            at, last = e["at"], e["release"]
            continue
        if e["release"] != last:
            raise ValueError(f"line {i}: {e['text']} belongs to a release that does not stand above it")
        if e["before"] != now.get(e["text"]):
            raise ValueError(f"line {i}: {e['text']} was {now.get(e['text'])} before, not {e['before']}")
        if e["approved"] not in WAYS or e["route"] not in (*ROUTES, "unrecorded"):
            raise ValueError(f"line {i}: unknown approval or route")
        if e["version"]:
            now[e["text"]] = e["version"]
        else:
            now.pop(e["text"], None)
    return now


def versions(tree):
    return {u: tree.fingerprint(u) for u in tree.units()}


def changes(before, after):
    """(text, version before, version after) for each text that differs. None stands for: not online."""
    return [(u, before.get(u), after.get(u)) for u in sorted({*before, *after}) if before.get(u) != after.get(u)]


def atoms(old, new):
    a, b = {n: old.files[p] for n, p in old.atoms.items()} if old else {}, {n: new.files[p] for n, p in new.atoms.items()}
    return {"new": len(b.keys() - a.keys()), "changed": sum(a[n] != b[n] for n in a.keys() & b.keys()), "withdrawn": len(a.keys() - b.keys())}


def lean(tree, unit):
    own = "\n".join(tree.read(p) for p in tree.parts(unit) if p.endswith(".yaml"))
    return {"certified": len(re.findall(r"^\s+status: certified\b", own, re.M)), "open": len(re.findall(r"^\s+status: open\b", own, re.M))}


def approvals(text):
    """{text: (marks, how, route, reason)} from what the desk copies when the owner says yes to a release."""
    out = {}
    for unit, mark, how, way, why in LINE.findall(text):
        kind, name = unit.split(":")
        beside = {"design": f"inquiry:{name}"}.get(kind, f"drills:{name}")
        for i, one in enumerate(mark.split("-")):
            out[beside if i else unit] = (one, how, way, why)
    return out


def only_linked(old, new, unit):
    """Whether a design says what it said, and only names more of its readings as written."""
    import yaml
    from release_tree import without_links
    if not unit.startswith("design:"):
        return False
    was, now = (yaml.safe_load(t.read(p)) for t in (old, new) for p in t.parts(unit))
    return without_links(was) == without_links(now, {r["id"] for r in was.get("readings") or []})


def group_lines(old, new, yes, by_hand=()):
    """(groups of a release for its line in the log, what stands in its way). /next and the plan leave out what is not there,
    so their mark is not that of the approved group; without a yes they only name what came. `by_hand`: files repaired in the release."""
    import release_tree as tree
    before, after = tree.listing(old.sha), tree.listing(new.sha)
    out, wrong = [], []
    for name, found in tree.grouped(before, after, after).items():
        told, how, way, why = yes.get(name, (None, None, None, None))
        adapted = name in ("site:plan", "site:next")
        rest = {p: x for p, x in found.items() if p not in by_hand}
        if not adapted and rest and told is None:
            wrong.append(f"{name}: goes online without a yes, {len(rest)} files, for example {min(rest)}")
        elif not adapted and told and tree.mark(found) != told and not set(found) & set(by_hand):
            wrong.append(f"{name}: the yes was for {told}, this is {tree.mark(found)}")
        else:
            out.append({"group": name, "mark": tree.mark(found), "yes": told, "files": len(found), "approved": how or "linked", "route": way or "automatic"})
    return out, wrong


def release_lines(old, new, at, title, yes, read, look=lambda unit: []):
    """The lines of one release, or a list of what stands in its way: a text that changes without the owner's yes."""
    before, after, lines, wrong = versions(old), versions(new), [], []
    lines.append({"release": new.sha, "at": at, "time": "deployment", "title": title, "atoms": atoms(old, new)})
    reviews = {(r["unit"], r["text"]): r.get("url") for r in read}
    for unit, was, now in changes(before, after):
        mark, how, way, why = yes.get(unit, (None, None, None, None))
        if mark is None and was and now and only_linked(old, new, unit):
            mark, how, way, why = now, "linked", "automatic", "Names a reading that went online."
        if mark is None or (now and not now.startswith(mark)):
            wrong.append(f"{unit}: " + ("goes online without a yes" if mark is None else f"the yes was for {mark}, this is {now[:10]}"))
            continue
        lines.append({"release": new.sha, "text": unit, "how": "withdrawn" if not now else "changed" if was else "new", "version": now, "before": was,
                      "route": way or "yours", "why": why, "look": look(unit), "approved": how,
                      "lean": lean(new, unit) if now else None, "astra": reviews.get((unit, now))})
    return lines, wrong


# ---- the commands ----

def moment(told=None):
    """When a release was online, always written in UTC and with its zone."""
    utc = datetime.timezone.utc
    at = datetime.datetime.fromisoformat(told) if told else datetime.datetime.now(utc)
    return (at.astimezone(utc) if at.tzinfo else at.replace(tzinfo=utc)).isoformat(timespec="minutes")


def command_log(args):
    old, new = astra.Tree(args.before or [e for e in entries() if "at" in e][-1]["release"]), astra.Tree(args.release)
    at = moment(args.at)
    title = astra.git("log", "-1", "--format=%s", new.sha).strip()
    lines, wrong = release_lines(old, new, at, title, approvals(Path(args.yes).read_text(encoding="utf-8")), astra.ledger()[0],
                                 lambda u: [x["ask"] for x in (note(u) or {}).get("look", [])])
    lines[0]["groups"], more = group_lines(old, new, approvals(Path(args.yes).read_text(encoding="utf-8")), args.by_hand)
    wrong += more
    if args.by_hand:
        lines[0]["by_hand"] = args.by_hand
    import release_tree
    bare = release_tree.held_atoms(old, new)
    if args.unproved:
        lines[0]["unproved"] = {"why": args.unproved, "atoms": len(bare)}
    elif bare:
        wrong.append(f"{len(bare)} atoms say something new and have no certificate, for example {bare[0]}. Only the owner can let them online (--unproved).")
    if wrong:
        sys.exit("release: nothing is written.\n" + "\n".join(wrong))
    if args.dry_run:
        return print(f"{len(lines) - 1} texts and {len(lines[0]['groups'])} groups, each with a yes")
    with open(HOME / "log.jsonl", "a", encoding="utf-8") as log:
        log.writelines(json.dumps(line, ensure_ascii=False) + "\n" for line in lines)
    print(f"{len(lines) - 1} texts written into the log")


def command_prepare(args):
    import release_tree
    old, new = astra.Tree(args.online), astra.Tree(args.target)
    yes = {u: mark for u, (mark, *_) in approvals(Path(args.yes).read_text(encoding="utf-8")).items()}
    site = args.site or release_tree.merged()
    files, held, atoms, faults = release_tree.compose(old, new, yes, site, bool(args.unproved))
    if gone := release_tree.lost_tools(files, release_tree.listing(old.sha)):
        faults.append(f"{len(gone)} tools that are online would vanish, for example {gone[0]}. Make the target with `release.py target` and give the same commit as --site.")
    if faults:
        sys.exit("release: nothing is made.\n" + "\n".join(faults))
    if gone := release_tree.lost_files(files, release_tree.listing(old.sha)):
        print(f"{len(gone)} other files of the site that are online are not in the release:\n" + "\n".join(gone), file=sys.stderr)
    made = {}
    read = lambda path: made.get(path) or astra.blob(files[path][1])  # noqa: E731
    linked, lost = release_tree.link(files, read, new.read, new.files, old)
    made |= linked
    late = [u for u in held if u.startswith("story:") and u not in old.units() and new.parts(u)[0] not in files]
    untold = release_tree.untold(files, read, late)
    trimmed = release_tree.trim(files, read)
    sha = release_tree.commit(files, {**linked, **trimmed, **untold}, old.sha, args.title or f"Release of {datetime.date.today()}")
    print(f"{sha}\n{len(yes)} texts and groups approved, {len(held)} held back, {len(atoms)} atoms without a certificate held back"
          + "".join(f"\n{len(what)} files {how}" for what, how in ((linked, "of the plan name a reading that is new in them"),
                                                              (trimmed, "of the order and of /next left out what is not there")) if what)
          + "".join(f"\nno place in the plan: {name}" for name in lost) + "".join(f"\nwaits, its day leads to a reading: {u}" for u in late)
          + "".join(f"\na link of the site leads nowhere, repair it: {link}" for link in release_tree.nowhere(files, read)))
    wants, later = release_tree.wants(astra.Tree(sha), new, {u: m for u, m in yes.items() if ":" in u and u.split(":")[0] in astra.KINDS})
    for name, where in sorted(later.items()):
        print(f"to come: {name}, linked in {', '.join(where)}")
    if needy := release_tree.frame(files, release_tree.listing(site), yes):
        wants.append(f"{len(needy)} texts, for example {needy[0]}: the page around a text has changed (in site:web)")
    if wants:
        sys.exit("release: not ready. These approved texts use what is held back:\n" + "\n".join(wants))


def command_target(args):
    """The working branch with what only the site has, as a commit to hand to `prepare`."""
    import release_tree
    base = astra.git("merge-base", args.work, args.online).strip()
    if astra.git("rev-parse", "--is-shallow-repository").strip() == "true":
        sys.exit("release: this checkout has only part of the history, so nobody can say where the two parted. Run git fetch --unshallow.")
    known = release_tree.listing(args.work)
    if wrong := [p for p in args.ours if p not in known or p.startswith(("library/developments/", "library/drills/"))]:
        sys.exit("release: --ours takes files of the working branch, and no part of a reading, which goes as a whole: " + ", ".join(wrong))
    files, notes = release_tree.joined(*(release_tree.listing(ref) for ref in (args.work, args.online, base)),
                                       release_tree.stood(args.work, base), release_tree.stood(args.online, base), args.ours)
    written = {p: text for p, (_, text) in files.items() if "\n" in text}
    sha = release_tree.commit(files, written, astra.git("rev-parse", args.work).strip(), "Target of a release: the working branch, with what only the site has")
    print(sha)
    for name, what in (("kept", "files that only the site has, kept"), ("newer", "files newer online, taken from there"), ("online", "texts changed on both sides, as they are online"),
                       ("look", "of these are entries where the working branch has words of its own: compare, and name with --ours what to take from there"),
                       ("both", "files changed on both sides, from the working branch"), ("site", "files of the site changed on both sides: look at each. One that a release only cut comes whole with --ours"), ("gone", "files taken away on the working branch")):
        print(f"{len(notes[name])} {what}")
        if args.list or name in ("look", "site"):
            print("".join(f"    {path}\n" for path in notes[name]), end="")


def command_draw(args):
    import yaml
    texts = Path(args.texts).read_text(encoding="utf-8").split()
    subject = lambda u: ".".join(u.split(".")[1:2])  # noqa: E731
    batches = load("batches.yaml") or []
    if any(b["name"] == args.name or set(b["texts"]) & set(texts) for b in batches):
        sys.exit("release: this batch, or one of its texts, has been drawn already")
    day = datetime.date.today()
    batches.append({"name": args.name, "day": day, "seed": str(day), "drawn": draw(args.name, texts, args.n, str(day), subject), "texts": sorted(texts)})
    (HOME / "batches.yaml").write_text(yaml.safe_dump(batches, allow_unicode=True, sort_keys=False, width=150), encoding="utf-8")
    print("\n".join(batches[-1]["drawn"]))


def command_groups(args):
    import release_tree
    print(json.dumps(release_tree.groups(astra.Tree(args.online), astra.Tree(args.target), args.site, args.unproved), ensure_ascii=False, indent=1))


def command_show(args):
    log = entries()
    when = {e["release"]: e for e in log if "at" in e}
    if found := [(e, g) for e in when.values() for g in e.get("groups", []) if g["group"] == args.text]:
        for e, g in found:
            print(f"{e['at']}  {g['files']} files, {WAYS[g['approved']]}; mark {g['mark']}")
        return
    order, seen = list(when), None
    for e in (e for e in log if e.get("text") == args.text):
        r = when[e["release"]]
        print(f"{r['at']}  {e['how']}, {WAYS[e['approved']]}; route {e['route']}: {e['why'] or 'no reason kept'}")
        for ask in e.get("look") or []:
            print(f"    asked: {ask}")
        before = order[order.index(e["release"]) - 1] if e["before"] else None
        if before:
            print(f"    git diff {before[:9]} {e['release'][:9]} -- " + " ".join(astra.Tree(e["release"] if e["version"] else before).parts(args.text)))
        seen = e
    if not seen:
        sys.exit(f"release: {args.text} was never online")


def command_check(args):
    log = entries()
    try:
        now = state(log)
    except ValueError as error:
        sys.exit(f"release: {error}")
    last = [e for e in log if "at" in e][-1]["release"]
    apart = changes(now, versions(astra.Tree(last)))
    if apart:
        sys.exit("release: the log and the site differ in " + ", ".join(u for u, _, _ in apart[:20]))
    online = astra.git("rev-parse", "origin/online", fails=True).strip()
    if online and online != last:
        print(f"release: `online` stands at {online[:9]}, the log ends at {last[:9]}: the newest release is not in the log")
    print(f"release: {len([e for e in log if 'at' in e])} releases, {len(now)} texts online, all in the log")


def main():
    top = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    sub = top.add_subparsers(dest="command", required=True)
    p = sub.add_parser("log")
    p.add_argument("--release", required=True)
    p.add_argument("--before")
    p.add_argument("--yes", required=True, help="what the desk copied when the owner approved the release")
    p.add_argument("--at", help="when it was online, in UTC unless it names a zone; now if left out")
    p.add_argument("--dry-run", action="store_true")
    p.add_argument("--by-hand", nargs="*", default=[], metavar="PATH", help="files of the site that were repaired in the release itself; the log names them")
    p.add_argument("--unproved", metavar="WHY", help="only if the owner said so for this release: atoms without a certificate go online too, and the log keeps WHY")
    p = sub.add_parser("target")
    p.add_argument("--work", required=True, help="the working branch with main merged")
    p.add_argument("--online", default="origin/online")
    p.add_argument("--list", action="store_true", help="name each file")
    p.add_argument("--ours", nargs="*", default=[], metavar="PATH", help="files that somebody compared and takes from the working branch")
    p = sub.add_parser("prepare")
    p.add_argument("--online", default="origin/online")
    p.add_argument("--target", required=True, help="the merged and checked commit that the texts are taken from")
    p.add_argument("--yes", required=True, help="what the desk copied when the owner approved the release")
    p.add_argument("--title")
    p.add_argument("--site", help="the commit or tree that the site itself is taken from; the working branch merged with main if left out")
    p.add_argument("--unproved", metavar="WHY", help="only if the owner said so for this release: atoms without a certificate go online too, and the log keeps WHY")
    p = sub.add_parser("groups")
    p.add_argument("--unproved", action="store_true", help="with the atoms that have no certificate")
    p.add_argument("--online", default="origin/online")
    p.add_argument("--target", required=True, help="the commit that holds everything that is written")
    p.add_argument("--site")
    p = sub.add_parser("draw")
    p.add_argument("--name", required=True)
    p.add_argument("--n", type=int, default=7)
    p.add_argument("texts", help="a file with the names of finished texts")
    sub.add_parser("show").add_argument("text")
    sub.add_parser("check")
    args = top.parse_args()
    globals()[f"command_{args.command}"](args)


if __name__ == "__main__":
    main()
