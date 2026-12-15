"""Build the offline product return from the same public lessons used separately."""

from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
STUDY = ROOT / "library/study"
OUTPUT = ROOT / "build/study/product-return.html"


def passage(match):
    lesson, part = match.groups()
    body = (STUDY / f"{lesson}.html").read_text(encoding="utf-8")
    start = f"<!-- reading:{part} -->"
    end = f"<!-- /reading:{part} -->"
    if body.count(start) != 1 or body.count(end) != 1 or body.index(end) < body.index(start):
        raise ValueError(f"{lesson}: missing or ambiguous passage {part}")
    fragment = body.split(start)[1].split(end)[0]
    # Each standalone prediction has its own form label and local return links.
    return re.sub(r'((?:id|for|href)="#?)prediction"', rf'\1{lesson}-prediction"', fragment)


def main():
    source = (STUDY / "product-return.template.html").read_text(encoding="utf-8")
    html = re.sub(r"<!-- include ([\w-]+):([\w-]+) -->", passage, source)
    # In this reading the prerequisite is already here, with a way back.
    html = html.replace('href="one-probe.html" target="_blank" rel="noopener"', 'href="#probe"')
    html = re.sub(r'((?:href|src)=")(?!#)', r'\1../../library/study/', html)
    OUTPUT.parent.mkdir(parents=True, exist_ok=True)
    OUTPUT.write_text(html, encoding="utf-8")
    print(OUTPUT.relative_to(ROOT))


if __name__ == "__main__":
    main()
