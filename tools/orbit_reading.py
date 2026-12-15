"""Assemble the offline orbit-counting return from the public study pages."""
import argparse
import re

from product_reading import ROOT, STUDY, passage


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--without-example", action="store_true", help="omit the optional matrix example")
    args = parser.parse_args()
    source = (STUDY / "orbit-return.template.html").read_text(encoding="utf-8")
    if args.without_example:
        source = re.sub("<!-- example -->.*?<!-- /example -->", "", source, flags=re.DOTALL)
    html = re.sub(r"<!-- include ([\w-]+):([\w-]+) -->", passage, source)
    # Inspect the original records without navigating away from a private attempt.
    html = re.sub(r'<a href="(?!#)', '<a target="_blank" rel="noopener" download href="', html)
    html = re.sub(r'((?:href|src)=")(?!#)', r'\1../../library/study/', html)
    name = "orbit-return-short.html" if args.without_example else "orbit-return.html"
    output = ROOT / "build/study" / name
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(html, encoding="utf-8")
    print(output.relative_to(ROOT))


if __name__ == "__main__":
    main()
