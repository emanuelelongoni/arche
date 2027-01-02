"""Rehearse pinned Astra packets locally. No board, approvals or remote calls.

    python3 tools/astra_batch.py freeze ROSTER.json
    python3 tools/astra_batch.py status

See docs/agents/astra-batches.md for the two inputs and handoff protocol.
"""
import argparse
import hashlib
import io
import json
import os
import re
import subprocess
from collections import defaultdict
from pathlib import Path

import astra
import astra_queue as queue
from astra_packet import packet, pin, safe


ITEM = {"id", "unit", "source", "drills_sha", "assignment_sha", "references", "depends_on",
        "claim_id", "discussion", "pr", "base", "base_ref"}
NAME = re.compile(r"[A-Za-z0-9_-]{1,80}")


def require(ok, why):
    if not ok:
        raise ValueError(why)


def number(n):
    return type(n) is int and n > 0


def descendant(base, head):
    require(astra.git("merge-base", pin(base), pin(head)).strip() == base, "not based on the pinned commit")


def changed(base, head):
    paths = astra.git("diff", "--no-ext-diff", "--no-textconv", "--no-renames", "--name-only",
                      "--ignore-submodules=none", "-z", pin(base), pin(head), "--")
    return set(paths.split("\0")) - {""}


def route(row, base, umbrella):
    head = row.get("source", base)
    if umbrella is not None:
        require(isinstance(umbrella, dict) and set(umbrella) == {"branch", "pr", "draft"}
                and number(umbrella["pr"]) and isinstance(umbrella["branch"], str)
                and umbrella["branch"].strip() and umbrella["draft"] is True, "need a pinned draft umbrella")
    if not {"base", "base_ref", "pr"} & row.keys():
        require(head == base, "reuse the existing title at the batch pin")
        return
    require(umbrella and number(row.get("pr")) and row["pr"] != umbrella["pr"], "expected a child PR")
    require(row.get("base_ref") == umbrella["branch"] and row.get("base") == base, "wrong child PR base")
    require("source" in row and not {"drills_sha", "assignment_sha"} & row.keys(), "need one child head")
    descendant(base, head)


def validate(row, ids):
    unit = row.get("unit")
    require(row.keys() <= ITEM, "unknown item fields")
    require(isinstance(unit, str) and astra.UNIT.fullmatch(unit)
            and unit.startswith(("reading:", "inquiry:")), "expected a reading or inquiry")
    require("assignment_sha" not in row or unit.startswith("inquiry:"), "unexpected assignment source")
    require("drills_sha" not in row or unit.startswith("reading:"), "unexpected drills source")
    deps = row.get("depends_on", [])
    require(isinstance(deps, list) and all(isinstance(d, str) and d in ids and d != row["id"] for d in deps),
            "invalid item dependency")
    require(isinstance(row.get("references", []), list), "expected a list of reference paths")
    if "claim_id" in row or "discussion" in row:
        ref = row.get("discussion")
        require(number(row.get("claim_id")) and isinstance(ref, dict) and ref.get("type") == "end"
                and ref.get("delivered") is True and ref.get("missing") == []
                and ref.get("complete") is True and ref.get("fresh") is True
                and ref.get("changed") == dict(added=[], edited=[], deleted=[], claim=False)
                and isinstance(ref.get("ref"), str) and re.fullmatch(r"discussion:[A-Za-z0-9][\w.-]{0,119}", ref["ref"])
                and all(isinstance(ref.get(k), str) and re.fullmatch("[0-9a-f]{64}", ref[k])
                        for k in ("sha256", "text_sha256")),
                "need a claim ID and a complete, pinned discussion")
        # Ignore poll timestamps. Never put excerpts or other tickets in a reader's manifest.
        return {k: ref[k] for k in ("ref", "sha256", "text_sha256")}


def prepare(row, spec, ids, combined):
    """Keep local failures visible, including the identity of an incomplete title."""
    base, umbrella = spec["source"], spec.get("umbrella")
    p = dict(id=row["id"], unit=row.get("unit"), source=row.get("source", base), depends_on=[],
             claim_id=row.get("claim_id"), discussion=None, pr=row.get("pr"),
             assignment_sha=row.get("assignment_sha"), drills_sha=row.get("drills_sha"),
             umbrella=umbrella, base=row.get("base"), base_ref=row.get("base_ref"), blocked=None)
    try:
        p["discussion"] = validate(row, ids)
        p["depends_on"] = sorted(set(row.get("depends_on", [])))
        route(row, base, umbrella)
        p.update(packet(row, base))
        if p["pr"]:
            delta = changed(base, p["source"])
            require(delta, "empty child PR")
            outside = delta - p["assigned"].keys()
            require(not outside, "changes outside title: " + ", ".join(sorted(outside)))
        require(not p["missing"], "missing: " + ", ".join(p["missing"]))
        if combined:
            together = packet({k: row[k] for k in ("id", "unit", "references") if k in row}, combined)
            require(together["assigned"] == p["assigned"], "combined title differs from its pinned source")
            require(not together["missing"], "missing in combined tree: " + ", ".join(together["missing"]))
            p.update(combined=combined, references=together["references"])
    except (ValueError, SystemExit) as exc:  # astra.git exits on an unavailable object
        p["blocked"] = str(exc)
    return p


def freeze(spec, combined=None):
    """Validate identities first. Neither side of a collision gets a ticket."""
    require(isinstance(spec, dict) and spec.keys() <= {"batch", "source", "umbrella", "items"}
            and isinstance(spec.get("batch"), str) and NAME.fullmatch(spec["batch"]), "invalid batch")
    base = pin(spec.get("source"))
    rows = spec.get("items")
    require(isinstance(rows, list) and rows and all(isinstance(r, dict) and isinstance(r.get("id"), str)
            and NAME.fullmatch(r["id"]) for r in rows), "need named items")
    ids = {r["id"] for r in rows}
    require(len(ids) == len(rows), "ambiguous item ID")
    if combined is not None:
        try:
            descendant(base, combined)
        except SystemExit as exc:
            raise ValueError("unavailable combined commit") from exc
    packets = {r["id"]: prepare(r, spec, ids, combined) for r in rows}
    owners = defaultdict(list)
    for p in packets.values():
        for key in ("pr", "claim_id"):
            if number(p[key]):
                owners[key, p[key]].append(p)
        if p["discussion"]:
            owners["discussion", p["discussion"]["ref"]].append(p)
        if isinstance(p["unit"], str):
            owners["unit", p["unit"]].append(p)
        for path in p.get("assigned", {}):
            owners["file", path].append(p)
    for (kind, key), sharing in owners.items():
        if len(sharing) > 1:
            for p in sharing:
                p["blocked"] = p["blocked"] or f"duplicate {kind}: {key}"

    # Unrelated changes on a branch must not disturb receipts. Fingerprint the
    # actual files and declared prerequisites, including cycles, independently of order.
    keys = ("unit", "assigned", "references", "missing", "blocked", "depends_on",
            "claim_id", "discussion", "pr", "base_ref", "umbrella")
    direct = {i: queue.digest({k: p.get(k) for k in keys}) for i, p in packets.items()}
    for key, p in packets.items():
        deps, todo = {}, list(p["depends_on"])
        while todo:
            dep = todo.pop()
            if dep != key and dep not in deps:
                deps[dep] = direct[dep]
                todo.extend(packets[dep]["depends_on"])
        p.update(dependencies=deps, digest=queue.digest([direct[key], deps]))
    return list(packets.values())


def run(path, action, *, spec=None, receipt=None, report=None, reason=None, combined=None):
    if action in ("freeze", "recheck"):
        require(isinstance(spec, dict) and "batch" in spec, "need a batch roster")
        if action == "recheck":
            pin(combined)
        snapshot = dict(source=spec.get("source"), umbrella=spec.get("umbrella"),
                        roster=queue.digest(spec), combined=combined)
        def prepare_all():
            packets = freeze(spec, combined)
            if combined:
                # Surface otherwise invisible edits outside the entire batch.
                other = changed(spec["source"], combined)
                for p in packets:
                    other.difference_update(p.get("assigned", {}), p.get("references", {}))
                snapshot["outside_packets"] = sorted(other)
            return packets
        return queue.update(path, action="freeze", batch=spec["batch"], snapshot=snapshot, packets=prepare_all)
    return queue.update(path, action=action, receipt=receipt, report=report, reason=reason)


def ticket(state, receipt):
    item = next((i for i in state["items"] if i["receipt"] == receipt), None)
    require(receipt and item, "missing or stale receipt")
    return item


def export(state, receipt, directory):
    """One fresh, private reader directory. Write the manifest last as a completion marker."""
    item = ticket(state, receipt)
    require(item["status"] == "active", "need an active receipt")
    p = item["packet"]
    files = p["assigned"] | p["references"]
    directory.mkdir(mode=0o700, parents=True, exist_ok=False)
    objects = io.BytesIO(subprocess.check_output(
        ["git", "-C", str(astra.ROOT), "cat-file", "--batch"],
        input="".join(pin(oid) + "\n" for oid in files.values()).encode()))
    for path, oid in files.items():
        head = objects.readline().split()
        require(len(head) == 3 and head[:2] == [oid.encode(), b"blob"], f"missing blob for {path}")
        data = objects.read(int(head[2]))
        require(objects.read(1) == b"\n", f"truncated blob for {path}")
        target = directory / "files" / safe(path)
        target.parent.mkdir(parents=True, exist_ok=True)
        with target.open("xb") as stream:
            stream.write(data)
    manifest = dict(authority="none", batch=state["batch"], slot=item["slot"], receipt=receipt, packet=p)
    (directory / "packet.json").write_text(json.dumps(manifest, indent=2) + "\n")


def summary(state):
    result = dict(authority="none", batch=state["batch"], total=len(state["items"]),
                  packets_available=len(state["items"]) - state["counts"]["quarantined"],
                  counts=state["counts"], snapshot=state["snapshot"])
    for status in ("active", "reported", "adjudicated", "quarantined"):
        result[status] = []
        for item in state["items"]:
            if item["status"] == status:
                row = {k: item[k] for k in ("id", "slot", "receipt", "reason") if item[k] is not None}
                if item["report"]:
                    row["report_sha256"] = hashlib.sha256(item["report"].encode()).hexdigest()
                result[status].append(row)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--state", type=Path, default=Path("build/astra-batch/queue.json"))
    commands = parser.add_subparsers(dest="action", required=True)
    commands.add_parser("status").add_argument("receipt", nargs="?")
    for action in ("freeze", "recheck"):
        sub = commands.add_parser(action)
        sub.add_argument("roster", type=Path)
        if action == "recheck":
            sub.add_argument("combined")
    for action in ("export", "report", "adjudicate", "quarantine"):
        sub = commands.add_parser(action)
        sub.add_argument("receipt")
        if action in ("export", "report"):
            sub.add_argument("path", type=Path)
        else:
            sub.add_argument("reason")
    args = parser.parse_args()
    os.environ.update(GIT_NO_LAZY_FETCH="1", GIT_NO_REPLACE_OBJECTS="1", GIT_LITERAL_PATHSPECS="1")
    try:
        if args.action == "export":
            export(run(args.state, "status"), args.receipt, args.path)
            return
        state = run(args.state, args.action, receipt=getattr(args, "receipt", None),
                    report=args.path.read_bytes().decode() if args.action == "report" else None,
                    reason=getattr(args, "reason", None), combined=getattr(args, "combined", None),
                    spec=json.loads(args.roster.read_text()) if hasattr(args, "roster") else None)
        if args.action == "status" and args.receipt:
            item = ticket(state, args.receipt)
            print(json.dumps(dict(authority="none", **{k: v for k, v in item.items() if k != "history"}), indent=2))
        else:
            print(json.dumps(summary(state), indent=2))
    except (OSError, ValueError, subprocess.CalledProcessError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
