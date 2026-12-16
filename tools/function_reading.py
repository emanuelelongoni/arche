"""Interleave the published function-space and set challenges with their return."""

from pathlib import Path
import re

from reading_passage import passage as extract

ROOT = Path(__file__).resolve().parents[1]
STUDY = ROOT / "library/study"
OUTPUT = ROOT / "build/study/functions.html"


def include(match):
    lesson, part = match.groups()
    body = (STUDY / f"{lesson}.html").read_text(encoding="utf-8")
    return extract(body, part, lesson)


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
