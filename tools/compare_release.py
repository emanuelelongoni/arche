"""Compare a local release commit with the verified live commit and intended selection."""
import argparse
import json
from pathlib import Path

import astra
import release
from release_tree import listing


def resolve(ref, kind="commit"):
    return astra.git("rev-parse", "--verify", "--end-of-options", f"{ref}^{{{kind}}}").strip()


def changed(a, b):
    return {path for path in a.keys() | b.keys() if a.get(path) != b.get(path)}


def compare(live, candidate, expected, web_only, removals):
    delta = changed(live, candidate)
    deleted = live.keys() - candidate.keys()
    return {
        "changed_count": len(delta),
        "deleted": sorted(deleted),
        "unexpected_deletions": sorted(deleted - removals),
        "unused_removals": sorted(removals - deleted),
        "outside_web": sorted(p for p in delta if web_only and not p.startswith("web/")),
        "selection_mismatch": sorted(changed(expected, candidate)),
    }


def overlay(live, base, feature, resolutions):
    """Apply just the feature's web paths. Keep unrelated live files, including live-only tools."""
    paths = {p for p in changed(base, feature) if p.startswith("web/")}
    result = live.copy()
    for path in paths:
        if path in feature:
            result[path] = feature[path]
        else:
            result.pop(path, None)
    for path, blob in resolutions.items():
        if path not in paths or path not in feature or base.get(path) == live.get(path):
            raise ValueError(f"not a jointly changed feature file: {path}")
        result[path] = (feature[path][0], resolve(blob, "blob"))
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("live", help="verified live parent commit")
    parser.add_argument("candidate", help="assembled commit")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--feature", nargs=2, metavar=("BASE", "TIP"), help="web-only release")
    mode.add_argument("--expected", help="independently prepared approved tree or commit")
    parser.add_argument("--handoff", type=Path, help="Desk approval for a mixed release")
    parser.add_argument("--remove", action="append", default=[], metavar="EXACT_PATH")
    parser.add_argument("--resolved", action="append", default=[], metavar="PATH=BLOB")
    args = parser.parse_args()
    if args.expected and (not args.handoff or args.resolved):
        parser.error("--expected requires --handoff and does not take --resolved")
    if args.feature and args.handoff:
        parser.error("use --expected for a Desk release")
    live, candidate = resolve(args.live), resolve(args.candidate)
    before, after = listing(live), listing(candidate)
    parents = astra.git("show", "-s", "--format=%P", candidate).split()
    report = dict(live=live, parents=parents, candidate=candidate, tree=resolve(candidate, "tree"))
    errors = [] if parents == [live] else ["candidate must have exactly the live commit as parent"]
    if args.feature:
        base, tip = map(resolve, args.feature)
        try:
            resolutions = dict(item.rsplit("=", 1) for item in args.resolved)
            start, end = listing(base), listing(tip)
            expected = overlay(before, start, end, resolutions)
            for path in sorted(changed(start, end) & changed(start, before)):
                if (path.startswith("web/") and path in end and before.get(path) != end[path]
                        and path not in resolutions):
                    errors.append(f"joint change requires a reviewed resolution: {path}")
        except ValueError as exc:
            parser.error(str(exc))
        report.update(feature_base=base, feature=tip,
                      resolved={p: expected[p][1] for p in resolutions})
    else:
        report["expected_tree"] = resolve(args.expected, "tree")
        expected = listing(report["expected_tree"])
        yes = release.approvals(args.handoff.read_text(encoding="utf-8"))
        if not yes:
            parser.error("no Desk approvals found")
        report["approved"] = {unit: entry[0] for unit, entry in yes.items()}
        _, wrong = release.release_lines(astra.Tree(live), astra.Tree(candidate), "", "", yes, [])
        errors.extend(wrong)
    result = compare(before, after, expected, bool(args.feature), set(args.remove))
    failed = errors or any(result[k] for k in ("unexpected_deletions", "unused_removals",
                                              "outside_web", "selection_mismatch"))
    print(json.dumps(dict(report, **result, errors=errors, ok=not failed), indent=2))
    return int(bool(failed))


if __name__ == "__main__":
    raise SystemExit(main())
