"""Assemble the offline orbit-counting return from the public study pages."""
import argparse
import re

from product_reading import ROOT, STUDY, passage


def orbit_passage(match):
    if match.groups() != ("basis-extension", "join"):
        return passage(match)
    # #266 fingerprints the whole reviewed page. Use its existing named steps
    # without inserting markers or including the following extension argument.
    lesson = (STUDY / "basis-extension.html").read_text(encoding="utf-8")
    blocks = re.findall(
        r"<p><strong>Tag and span\.</strong>[^<]+</p>\s*"
        r"<p><strong>Split a relation\.</strong>[^<]+</p>", lesson)
    if len(blocks) != 1:
        raise ValueError("basis-extension: missing or ambiguous joined basis proof")
    return blocks[0]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--without-example", action="store_true", help="omit the optional matrix example")
    args = parser.parse_args()
    source = (STUDY / "orbit-return.template.html").read_text(encoding="utf-8")
    if args.without_example:
        source = re.sub("<!-- example -->.*?<!-- /example -->", "", source, flags=re.DOTALL)
    html = re.sub(r"<!-- include ([\w-]+):([\w-]+) -->", orbit_passage, source)
    # Keep the downloads for both template links and already protected lesson links.
    html = re.sub(r'<a (?:target="_blank" rel="noopener" )?href="(?!#)',
                  '<a target="_blank" rel="noopener" download href="', html)
    html = re.sub(r'((?:href|src)=")(?!#)', r'\1../../library/study/', html)
    name = "orbit-return-short.html" if args.without_example else "orbit-return.html"
    output = ROOT / "build/study" / name
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(html, encoding="utf-8")
    print(output.relative_to(ROOT))


if __name__ == "__main__":
    main()
