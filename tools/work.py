"""Allocate continuing work for the mathematics commission (#170)."""
import argparse
import fcntl
import json
import os
from pathlib import Path
import tempfile

from allocation import frontier, reconcile
from commission import ROOT, edition_delta, group_delta, inventory


def journal_fields(pairs):
    fields = dict(pairs)
    if len(fields) != len(pairs):
        raise ValueError("duplicate journal field")
    return fields


def insert(events, event):
    identity = event["id"]
    previous = events.setdefault(identity, event)
    # Python equates true, 1 and 1.0, even when nested in a record.
    if previous is not event and json.dumps(previous, sort_keys=True) != json.dumps(event, sort_keys=True):
        raise ValueError(f"reused event ID {identity}")


def replay(units, args, event=None):
    events = {}
    if args.journal and (event is None or args.journal.exists()):
        for line in args.journal.read_text(encoding="utf-8").splitlines():
            insert(events, json.loads(line, object_pairs_hook=journal_fields))
    if event is not None:
        if event["type"] == "claim" and event["id"] not in events:
            if not isinstance(event["key"], str):
                raise ValueError("invalid work key")
            unit = event["key"].split("/")[1]
            if units[unit]["kind"] in ("passage", "exercise") and unit[0] not in args.sources:
                raise ValueError(f"missing source {unit[0]}")
        insert(events, event)
    tasks, conflicts, holds, displaced, displaced_builds = reconcile(units, list(events.values()))
    report = frontier(tasks, args, displaced_builds)
    report.update(conflicts=conflicts, holds=holds, displaced=displaced)
    if event is not None:
        with tempfile.NamedTemporaryFile(mode="w", dir=args.journal.parent, delete=False) as out:
            for entry in events.values():
                print(json.dumps(entry, sort_keys=True), file=out)
            out.flush()
            os.fsync(out.fileno())
        os.replace(out.name, args.journal)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    listing = commands.add_parser("inventory", help="reconstruct the initial 4,133 units")
    listing.add_argument("--all", action="store_true", help="include all keys and locators")
    listing.add_argument("--compare", type=Path, help="compare a full edition census (JSON)")
    listing.add_argument("--catalogue", type=Path, default=ROOT / "library/atoms",
                         help="compare another checkout's library/atoms directory")
    for name, help_text in (
        ("replay", "show the frontier"),
        ("record", "atomically record one JSON event and show the frontier"),
        ("programme", "audit continuing work across the whole commission"),
    ):
        sub = commands.add_parser(name, help=help_text)
        if name == "record":
            sub.add_argument("journal", type=Path)
            sub.add_argument("event")
        else:
            sub.add_argument("journal", type=Path, nargs="?")
        sub.add_argument("--sources", default="", help="accessible edition codes, e.g. ABR")
        sub.add_argument("--role", choices=("writer", "verifier", "reviewer"),
                         help="offer only work for this role")
        sub.add_argument("--actor", help="exclude reviews this actor cannot undertake independently")
        sub.add_argument("--limit", default=5, type=int)
        sub.add_argument("--unit", action="append", default=[], help="focus on this unit (repeatable)")
        if name == "programme":
            sub.add_argument("--compare", type=Path, help="check an independent physical page and heading census")
            sub.add_argument("--summary", action="store_true", help="show totals and offers without the full ledger")
            sub.add_argument("--miniature", type=Path, help="also replay an isolated gluing verdict simulation")
            sub.add_argument("--assume-openings-closed", action="store_true",
                             help="simulate closure of all opening issues")
            sub.add_argument("--require-complete", action="store_true",
                             help="exit 1 after reporting unfinished work")
        else:
            sub.add_argument("--all", action="store_true", help="include every state")
    rehearsal = commands.add_parser("rehearse", help="combine two gluing lessons in a disposable copy")
    rehearsal.add_argument("journal", type=Path, nargs="?",
                           default=ROOT / "tests/fixtures/work/merge-simulation.jsonl")
    coverage = commands.add_parser("coverage", help="compare source maps and current work")
    coverage.add_argument("journal", type=Path, nargs="?")
    coverage.add_argument("--sources", default="", help="accessible edition codes, e.g. ABR")
    scope = coverage.add_mutually_exclusive_group(required=True)
    scope.add_argument("--edition", help="commissioned edition code, e.g. F")
    scope.add_argument("--cluster", help="legacy return cluster, e.g. actions")
    coverage.add_argument("--passage", help="only starts in this passage range")
    coverage.add_argument("--unit", dest="focus", help="inspect one row, preserving the list")
    coverage.add_argument("--part", help="inspect one part of that row")
    coverage.add_argument("--summary", action="store_true", help="omit the list of units")
    args = parser.parse_args()
    try:
        report = inventory()
        if args.command == "rehearse":
            from work_rehearsal import rehearse
            report = rehearse(args.journal)
        elif args.command == "coverage":
            from work_coverage import coverage_report, selection
            units = selection(report, args)
            focus = argparse.Namespace(**vars(args), unit=list(units), all=True, limit=5)
            report = coverage_report(report, units, replay(report["units"], focus), args)
        elif args.command == "programme":
            from work_programme import programme
            whole = argparse.Namespace(**dict(vars(args), unit=[], all=True))
            report = programme(report, replay(report["units"], whole), args)
            if args.miniature:
                from work_programme import miniature
                whole.journal = args.miniature
                report["miniature"] = miniature(whole, replay)
        elif args.command == "replay":
            report = replay(report["units"], args)
        elif args.command == "record":
            # Use a separate lock inode so atomic journal replacement cannot release it.
            with Path(str(args.journal) + ".lock").open("a") as lock:
                fcntl.flock(lock, fcntl.LOCK_EX)
                entry = json.loads(args.event, object_pairs_hook=journal_fields)
                if not isinstance(entry, dict):
                    raise ValueError("event must be a JSON object")
                report = replay(report["units"], args, entry)
        else:
            report["group_delta"] = group_delta(report["units"], args.catalogue)
            if args.compare:
                report["delta"] = edition_delta(report, json.loads(args.compare.read_text()))
            if not args.all:
                del report["units"]
        print(json.dumps(report, ensure_ascii=False, sort_keys=True))
        if args.command == "programme" and args.require_complete and not report["complete"]:
            raise SystemExit(1)
    except (OSError, ValueError, KeyError, TypeError, IndexError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
