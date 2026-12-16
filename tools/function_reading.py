"""Interleave the published function-space and set challenges with their return."""

from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
STUDY = ROOT / "library/study"
OUTPUT = ROOT / "build/study/functions.html"


def include(match):
    lesson, part = match.groups()
    body = (STUDY / f"{lesson}.html").read_text(encoding="utf-8")
    start = f"<!-- reading:{part} -->"
    end = f"<!-- /reading:{part} -->"
    if body.count(start) != 1 or body.count(end) != 1 or body.index(end) < body.index(start):
        raise ValueError(f"{lesson}: missing or ambiguous passage {part}")
    return body.split(start)[1].split(end)[0]


def main():
    source = (STUDY / "functions.template.html").read_text(encoding="utf-8")
    html = re.sub(r"<!-- include ([\w-]+):([\w-]+) -->", include, source)
    html = html.replace('href="evaluation.html#point-first" target="_blank" rel="noopener"',
                        'href="#point-first"').replace("in a new tab. Our family", "below. Our family")
    html = html.replace("Close that tab to resume here.", "Follow the link back to the two directions.")
    html = re.sub(r'((?:href|src)=")(?!#)', r'\1../../library/study/', html)
    OUTPUT.parent.mkdir(parents=True, exist_ok=True)
    OUTPUT.write_text(html, encoding="utf-8")
    print(OUTPUT.relative_to(ROOT))


if __name__ == "__main__":
    main()
