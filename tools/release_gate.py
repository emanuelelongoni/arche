"""Verify one signed release receipt against a proposed online ref update. Never push."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from datetime import datetime, timezone
from zoneinfo import ZoneInfo

import compare_release as compare
import release
import astra

NAMESPACE = "arche-online-v1"
BRANCH = "refs/heads/online"
ROME = ZoneInfo("Europe/Rome")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def unique(pairs):
    result = dict(pairs)
    require(len(result) == len(pairs), "duplicate receipt field")
    return result


def signed(directory, trust):
    raw = (directory / "receipt.json").read_bytes()
    subprocess.run(["ssh-keygen", "-Y", "verify", "-f", str(trust), "-I", "arche-release",
                    "-n", NAMESPACE, "-s", str(directory / "receipt.json.sig")],
                   input=raw, check=True, stdout=subprocess.DEVNULL)
    return json.loads(raw, object_pairs_hook=unique), hashlib.sha256(raw).hexdigest()


def evidence(directory, receipt, key):
    raw = (directory / key).read_bytes()
    require(raw.strip() and hashlib.sha256(raw).hexdigest() == receipt[key], f"missing or changed {key}")
    return raw.decode("utf-8")


def verify(directory, trust, live, candidate, now=None):
    receipt, digest = signed(directory, trust)
    require(receipt["repository"] == "emanuelelongoni/arche" and receipt["ref"] == BRANCH,
            "wrong destination")
    for key, value in (("live", live), ("candidate", candidate)):
        require(re.fullmatch("[0-9a-f]{40}", value) and value == receipt[key] == compare.resolve(value),
                f"{key} changed")
    require(receipt["production"] == live, "production differs from online")
    require(astra.git("show", "-s", "--format=%P", candidate).split() == [live], "wrong parent")
    tree = compare.resolve(candidate, "tree")
    require(receipt["approved_tree"] == tree and tree != compare.resolve(live, "tree"),
            "wrong or unchanged tree")
    before, after = compare.listing(live), compare.listing(candidate)
    require(sorted(before.keys() - after.keys()) == receipt["remove"], "unapproved or missing removal")
    approval = evidence(directory, receipt, "approval")
    check = json.loads(evidence(directory, receipt, "checks"), object_pairs_hook=unique)
    require(check["candidate"] == candidate and check["tree"] == tree, "checks for a different build")
    for key in ("install", "build", "pages"):
        require(check[key] is True, f"missing or failed {key}")
    if receipt["selection"] == "desk":
        yes = release.approvals(approval)
        require(yes and check["log_dry_run"] is True, "missing Desk approval or log check")
        old, new = astra.Tree(live), astra.Tree(candidate)
        _, wrong = release.release_lines(old, new, "", "", yes, [])
        _, groups = release.group_lines(old, new, yes)
        require(not groups, "Desk group mismatch")
        require(not wrong, "Desk fingerprint mismatch")
    else:
        require(receipt["selection"] == "web", "unknown selection")
        base, tip = receipt["feature"]
        require(all(re.fullmatch("[0-9a-f]{40}", sha) and sha == compare.resolve(sha) for sha in (base, tip)),
                "pin both feature commits")
        start, end = compare.listing(base), compare.listing(tip)
        resolutions = receipt["resolved"]
        for path in compare.changed(start, end) & compare.changed(start, before):
            if path.startswith("web/") and path in end and before.get(path) != end[path]:
                require(path in resolutions, "unresolved joint change")
        require(all(re.fullmatch("[0-9a-f]{40}", blob) for blob in resolutions.values()), "pin resolved blobs")
        require(compare.overlay(before, start, end, resolutions) == after, "outside approved feature")

    # Check time last, including on the pre-push path. There is no CLI clock override.
    instant = (now or datetime.now(timezone.utc)).astimezone(ROME)
    require(instant.strftime("%Y-%m-%dT%H:%M%z") == receipt["rome_minute"], "outside signed Rome minute")
    if receipt["timing"] == "nightly":
        require((instant.hour, instant.minute) == (22, 0), "nightly requires 22:00 Rome")
    else:
        require(receipt["timing"] == "explicit", "unknown timing")
        evidence(directory, receipt, "early_request")
    return dict(candidate=candidate, parent=live, tree=tree, receipt_sha256=digest)


def proposed(lines):
    changes = [line.split() for line in lines]
    require(all(len(row) == 4 for row in changes), "malformed ref update")
    targets = [row for row in changes if row[2] == BRANCH]
    if not targets:
        return None
    require(len(changes) == 1, "publish only online in one push")
    _, candidate, _, live = targets[0]
    return live, candidate


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pre-push", action="store_true")
    parser.add_argument("commits", nargs="*", metavar="SHA")
    args = parser.parse_args()
    pair = proposed(sys.stdin) if args.pre_push else args.commits
    if pair is None:
        return
    require(len(pair) == 2, "supply LIVE CANDIDATE")
    os.environ["GIT_NO_REPLACE_OBJECTS"] = "1"
    home = Path.home() / ".config/arche"
    directory = Path(os.environ["ARCHE_RELEASE_RECEIPT"]).resolve()
    trust = (home / "release_signers").resolve()
    require(not any(p.is_relative_to(astra.ROOT.resolve()) for p in (directory, trust)),
            "keep receipt and trust outside the checkout")
    print(json.dumps(verify(directory, trust, *pair)))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, TypeError, KeyError, OSError, subprocess.CalledProcessError) as error:
        sys.exit(f"online refused: {error}")
