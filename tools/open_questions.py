#!/usr/bin/env python3
"""Lists the sentences that call a question open, each with the results of a public catalogue of new proofs that may concern it.

    python3 tools/open_questions.py <commit> --against origin/online    # only sentences that are not online yet
    python3 tools/open_questions.py <commit>                            # all of them

The catalogue is https://github.com/openai/math. It says what was claimed, not what is accepted. A machine only proposes
results, because they share rare words with the text: on 28 December 2026 it named the right one for seven of nine sentences
that the catalogue concerns. So search the catalogue yourself for the name of the question, and the web, since a proof may
stand elsewhere. What to do with an outdated sentence is in docs/releases/README.md.
"""
import argparse
import collections
import html
import math
import re
import subprocess
import urllib.request

CATALOGUE = "https://raw.githubusercontent.com/openai/math/main/CONTENTS.md"
PLACES = ["library/atoms", "library/arcs", "library/developments", "library/drills", "library/inquiries", "library/pages",
          "library/subjects", "library/treatises", "web/components/days"]
SKIP = re.compile(r"README|/(?:checks|certificates)/|mathematics\.yaml$|notes\.md$")
OPEN = re.compile(r"""\bopen\ (?:question|problem|conjecture)s?\b | \b(?:question|problem|conjecture|case)\b[^.$]{0,50}\b(?:is|was|are|remains?|called)\ (?:still\ )?open\b
    | \bstill\ (?:called\ )?open\b | \b(?:nobody|no\ one)\ (?:knows|has\ (?:ever\ |yet\ )?(?:found|proved|shown|been\ able))\b
    | \b(?:is|are)\ (?:still\ )?(?:not\ (?:yet\ )?known|unknown)(?:\ (?:whether|if)\b|\.) | \b(?:no|none)\b[^.$]{0,40}\bis\ known\b
    | \bunsolved\b | \bconjectured?\ (?:of|by|that|is|says)\b | \b[A-Z]\w+['’]s\ conjecture\b | \bfamous\ question\b""", re.VERBOSE | re.IGNORECASE)
WORD = re.compile(r"[A-Za-zÀ-ž]{4,}")


def words(text):
    return {w.lower().removesuffix("s") for w in WORD.findall(text)}


def results(page):
    """[(number, title, words of the result and of its papers)] of the catalogue."""
    out = []
    for block in page.split("<tbody>"):
        text = " ".join(html.unescape(re.sub(r"<[^>]+>", "", block)).split())
        if head := re.match(r"\*\*(\d+)\. (.+?)\*\*", text):
            out.append([head[1], head[2], set()])
        if out:
            out[-1][2] |= words(re.sub(r"\]\([^)]*\)", "]", text))
    return out


def nearest(text, found, n=6):
    """The results whose rare words stand in a text, each measured against all its own words."""
    often = collections.Counter(w for _, _, own in found for w in own)
    rare = lambda some: sum(math.log(len(found) / often[w]) ** 2 for w in some)
    here = words(text)
    marks = sorted(((rare(here & own) / math.sqrt(rare(own) + 100), number, title) for number, title, own in found), reverse=True)
    return [(number, title) for mark, number, title in marks[:n] if mark > 0]


def sentences(text):
    """[(line, sentence, the text around it)] for each sentence that calls a question open."""
    lines = text.splitlines()
    return [(k + 1, part.strip(), " ".join(lines[max(0, k - 1):k + 2])) for k, line in enumerate(lines)
            for part in re.split(r"(?<=[.?!])\s+(?=[A-Z*\[])", line) if OPEN.search(part)]


def texts(commit):
    """{path: text}. Only files that may hold such a sentence are read."""
    git = lambda *args, **more: subprocess.run(["git", *args], capture_output=True, **{"check": False, **more}).stdout
    git("rev-parse", "--verify", f"{commit}^{{commit}}", check=True)
    names = git("grep", "-lIiE", "open|known|unsolved|conjectur|nobody|no one|famous question", commit, "--", *PLACES).decode().splitlines()
    names = [n for n in names if not SKIP.search(n)]
    rest, out = git("cat-file", "--batch", input="\n".join(names).encode()), {}
    for name in names:
        head, _, rest = rest.partition(b"\n")
        size = int(head.split()[-1])
        out[name.split(":", 1)[1]], rest = rest[:size].decode(), rest[size + 1:]
    return out


def main():
    top = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    top.add_argument("commit")
    top.add_argument("--against", help="leave out the sentences that this commit has as well")
    args = top.parse_args()
    known = {s for text in texts(args.against).values() for _, s, _ in sentences(text)} if args.against else set()
    with urllib.request.urlopen(CATALOGUE, timeout=60) as page:
        found = results(page.read().decode())
    if len(found) < 300:
        raise SystemExit(f"open_questions: only {len(found)} results read, so the catalogue has another form now. Look at it by hand: {CATALOGUE}")
    count = 0
    for path, text in sorted(texts(args.commit).items()):
        for line, sentence, around in sentences(text):
            if sentence not in known:
                count += 1
                print(f"{path}:{line}: {sentence[:400]}")
                for number, title in nearest(around, found):
                    print(f"    {number} {title}")
    print(f"{count} sentences, compared with {len(found)} results")


if __name__ == "__main__":
    main()
