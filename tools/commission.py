"""Reconstruct #170 §VI from public locators and the frozen ca3c72a9 ID lists."""
from collections import Counter, defaultdict
import csv
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "commission"
# SHA-256 of the public fields in the original work index, in assignment/kind/unit order.
INDEX = "2d6057ca9c745d5509e203c5afd0d622fb7ba404b69d4e9004a57a67516cda6c"
CLUSTERS = {
    "M082": ("foundations", "cosets"), "M083": ("actions", "linear"),
    "M084": ("products", "homomorphisms"), "M085": ("permutations", "classification"),
    "M086": ("free", "abelian"), "M087": ("series", "solvable"),
    "M088": ("pgroups", "sylow"), "M089": ("nilpotent", "extensions"),
    "M090": ("zoo", "techniques"), "M095": ("order",),
}
KINDS = ("passage", "exercise", "return", "investigation")


def rows(name):
    with (DATA / name).open(encoding="utf-8", newline="") as stream:
        yield from csv.DictReader(stream)


def inventory():
    assignments = {r["assignment"]: r for r in rows("assignments.csv")}
    units = {}
    counts = Counter()

    def add(key, assignment, kind, **metadata):
        if key in units:
            raise ValueError(f"duplicate unit {key}")
        owner = assignments[assignment]
        units[key] = dict(assignment=assignment, issue=int(owner["issue"]), kind=kind,
                          opening_blockers=owner["blockers"].split(), **metadata)
        counts[assignment, kind] += 1

    pages = {}
    editions = json.loads((DATA / "editions.json").read_text(encoding="utf-8"))
    for code, book in editions.items():
        first = 1
        for end, assignment in sorted((int(k), v) for k, v in book.pop("ends").items()):
            for start in range(first, end + 1, 4):
                stop = min(start + 3, end)
                key = f"{code}.p{start:03}-{stop:03}"
                add(key, assignment, "passage", page=start, through=stop,
                    task=f"Account for occurrences starting on PDF pages {start}–{stop}")
                for page in range(start, stop + 1):
                    pages[code, page] = key
            first = end + 1
        book.update(pages=first - 1, starts=0)

    for row in rows("starts.csv"):
        key, page = row["unit"], int(row["page"])
        passage = pages[key[0], page]
        add(key, units[passage]["assignment"], "exercise", page=page, y=float(row["y"]),
            passage=passage, task=f"Preserve and solve exercise {key[3:]} in order")
        editions[key[0]]["starts"] += 1

    for row in rows("extents.csv"):
        key, end = row["unit"], int(row["through"])
        exercise = units[key]
        if "through" in exercise or not exercise["page"] <= end <= editions[key[0]]["pages"]:
            raise ValueError(f"invalid or duplicate extent for {key}")
        exercise["through"] = end
        crossed = {pages[key[0], p] for p in range(exercise["page"], end + 1)}
        for continuation in crossed - {exercise["passage"]}:
            units[continuation].setdefault("continuations", []).append(key)

    for row in rows("inquiries.csv"):
        owner = row["assignment"]
        number = counts[owner, "investigation"] + 1
        add(f"{owner}.q{number:02}", owner, "investigation", task=row["task"])

    groups = defaultdict(list)
    for row in rows("groups.csv"):
        groups[row["cluster"]].extend(row["ids"].split())
    for owner, clusters in CLUSTERS.items():
        for cluster in clusters:
            ids = sorted(groups.pop(cluster))
            for offset in range(0, len(ids), 12):
                add(f"G.{cluster}.{1 + offset // 12:03}", owner, "return",
                    task=f"Assess a return to {cluster}", ids=ids[offset:offset + 12])
    if groups:
        raise ValueError("unassigned clusters")
    for owner, row in assignments.items():
        for kind in KINDS:
            if counts[owner, kind] != int(row[kind]):
                raise ValueError(f"{owner} {kind} count differs from commission")
    digest = hashlib.sha256()
    for key, unit in sorted(units.items(), key=lambda item: (
            item[1]["assignment"], item[1]["kind"], item[0])):
        payload = ""
        if unit["kind"] == "exercise":
            payload = f"PDF {unit['page']}, y {unit['y']}"
        elif unit["kind"] == "investigation":
            payload = unit["task"]
        elif unit["kind"] == "return":
            payload = " ".join(unit["ids"])
        digest.update(f"{unit['assignment']} {unit['issue']} {key} {payload}\n".encode())
    if digest.hexdigest() != INDEX:
        raise ValueError("original index changed; record deltas separately")
    return dict(units=units, counts=Counter(u["kind"] for u in units.values()), editions=editions)


def edition_delta(report, candidate):
    """Compare a full edition census. Never apply matches to the frozen edition."""
    import math
    import re
    code, sha, pages = candidate["code"], candidate["sha256"], candidate["pages"]
    original = report["editions"][code]
    if not re.fullmatch("[0-9a-f]{64}", sha) or type(pages) is not int or pages < 1:
        raise ValueError("invalid edition fingerprint or page count")
    old = {key: (u["page"], u["y"]) for key, u in report["units"].items()
           if key.startswith(code + ".x")}
    new = defaultdict(set)
    for row in candidate["starts"]:
        key, page, y = row["unit"], row["page"], row["y"]
        if (not key.startswith(code + ".x") or type(page) is not int or not 1 <= page <= pages
                or not math.isfinite(y) or y < 0 or (page, y) in new[key]):
            raise ValueError(f"invalid or duplicate heading {key}")
        new[key].add((page, y))
    added, missing, moved = [], [], []
    for key in sorted(old.keys() | new.keys()):
        if key in old and old[key] in new[key]:
            new[key].remove(old[key])
        elif key in old and len(new[key]) == 1:
            moved.append(dict(unit=key, before=old[key], after=new[key].pop()))
        elif key in old:
            missing.append(dict(unit=key, page=old[key][0], y=old[key][1]))
        added.extend(dict(unit=key, page=p, y=y) for p, y in sorted(new[key]))
    return dict(code=code, sha256=sha, changed_edition=sha != original["sha256"],
                page_change=pages - original["pages"], added=added, missing=missing, moved=moved)


def group_delta(units, catalogue):
    """Report changed cluster membership without rebatching the ca3c72a9 IDs."""
    if not catalogue.is_dir():
        raise ValueError("catalogue must be an atoms directory")
    pinned = defaultdict(set)
    for key, task in units.items():
        if task["kind"] == "return":
            pinned[key.split(".")[1]].update(task["ids"])
    changes = {}
    for cluster, baseline in pinned.items():
        live = {path.stem for path in (catalogue / cluster).glob("*.yaml")}
        if live != baseline:
            changes[cluster] = dict(added=sorted(live - baseline), missing=sorted(baseline - live))
    return changes
