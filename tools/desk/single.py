"""Astra's reviews on the pull requests that hold one text each.

Such a pull request shows a text that is in the working branch already, so that a reviewer finds it alone in the diff. It is
never merged, and the ledger (issue 1242) knows nothing of it: the review stands there as a comment. Its base is a branch
`claude/review-…`, and its description names the text and the files of its tools.
"""
import json
import re
import sys

import astra

FIRST = "2026-12-30T20:00:00Z"  # no text had a pull request of its own before that
TEXT = re.compile(r"^- Text: `library/([^`]+)`", re.M)
REVIEW = re.compile(r"[#*\s]*GPT-6\.3 Astra review of `?([0-9a-f]{7,40})`?: *(settled|\d+ finding)")


def unit_of(path):
    """reading:<name> for library/developments/<name>.md, and so on."""
    if found := re.fullmatch(r"inquiries/([\w-]+)/text\.md", path):
        return f"inquiry:{found[1]}"
    folder, _, name = path.rpartition("/")
    return next((f"{kind}:{name.rpartition('.')[0]}" for kind, place in astra.KINDS.items() if place == f"library/{folder}"), None)


def pulls(known):
    """{number: [text, files of its tools]}. `known` is what the last call gave: only newer pull requests are asked for."""
    found, last, page = dict(known), max(known, default=0), 1
    while True:
        some = astra.gh(f"pulls?state=all&sort=created&direction=desc&per_page=100&page={page}")
        for p in some:
            text = TEXT.search(p["body"] or "")
            if text and p["base"]["ref"].startswith("claude/review-") and (unit := unit_of(text[1])):
                found[p["number"]] = [unit, sorted(set(re.findall(r"`(web/[^`]+)`", p["body"])))]
        if len(some) < 100 or some[-1]["number"] <= last or some[-1]["created_at"] < FIRST:
            return found
        page += 1


def tree(sha, unit):
    """The files of one text at one commit: a whole tree for each of some hundred reviews would take minutes."""
    whole, name = astra.git, unit.partition(":")[2]
    ends = ("", ".md", ".tsx", ".yaml", ".mathematics.yaml", ".bench.yaml", ".again.yaml")
    paths = [f"{place}/{name}{end}" for place in astra.KINDS.values() for end in ends] + [f"{place}/certificates/{name}.json" for place in astra.KINDS.values()]
    astra.git = lambda *a, **k: whole(*a[:a.index("--") + 1], *paths) if a[0] == "ls-tree" else whole(*a, **k)
    try:
        return astra.Tree(sha)
    finally:
        astra.git = whole


def reviews(kept):
    """{text: {settled, marks: {unit: fingerprint}, url, sha, tools}}, the last review of each. `kept` is a file that remembers
    which pull request holds which text, and the fingerprints at each commit that was reviewed."""
    try:
        memory = json.loads(kept.read_text())
    except (OSError, ValueError):
        memory = {"pulls": {}, "marks": {}}
    of, page, last = pulls({int(n): v for n, v in memory["pulls"].items()}), 1, {}
    while True:
        some = astra.gh(f"issues/comments?since={FIRST}&sort=created&direction=asc&per_page=100&page={page}")
        for c in some:
            number = int(c["issue_url"].rpartition("/")[2])
            if number in of and astra.ours(c) and (said := REVIEW.match(c["body"])):
                last.pop(number, None)  # the newest review stands last
                last[number] = (said[1], said[2] == "settled", c["html_url"])
        if len(some) < 100:
            break
        page += 1
    marks = {f"{n} {sha}": memory["marks"].get(f"{n} {sha}") for n, (sha, *_) in last.items()}
    new = sorted({int(key.split()[0]) for key, value in marks.items() if value is None})
    for i in range(0, len(new), 60):
        astra.git("fetch", "-q", "origin", *[f"+refs/pull/{n}/head:refs/pr/{n}" for n in new[i:i + 60]])
    out = {}
    for n, (sha, settled, url) in last.items():
        unit, tools = of[n]
        key = f"{n} {sha}"
        if marks[key] is None:
            try:
                at = tree(sha, unit)
                marks[key] = {u: at.fingerprint(u) for u in (unit, f"drills:{unit.partition(':')[2]}") if at.has(u)}
            except SystemExit as gone:  # the commit was thrown away: nobody can say which wording was read
                print(f"Pull request {n}: {gone}", file=sys.stderr)
        out.pop(unit, None)
        out[unit] = {"settled": settled and marks[key] is not None, "marks": marks[key] or {}, "url": url, "sha": sha, "tools": tools}
    kept.parent.mkdir(parents=True, exist_ok=True)
    kept.write_text(json.dumps({"pulls": of, "marks": marks}))
    return out
