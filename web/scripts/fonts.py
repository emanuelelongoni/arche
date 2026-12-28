#!/usr/bin/env python3
"""Cuts the letters of the site out of Newsreader: python3 scripts/fonts.py (needs fonttools and brotli).

Google serves Newsreader as two files of 130 and 145 KB, for all weights and sizes at once, and every page waits for
both. The site uses a few weights, and nearly every page only plain letters. So each file here holds one weight (or the
bold ones) of one part of the alphabet, and a page fetches what stands on it. The optical sizes stay, so that nothing
looks different; only the bold cuts stand at one optical size, that of the text, since they are used at 14 to 26 pixels.
Writes public/fonts/*.woff2, app/fonts/newsreader.css and app/fonts/first.json, which names the file that every page asks
for ahead. The names carry a sum of what is in them, since browsers keep them for a year.
"""
import hashlib
import io
import json
import re
import urllib.parse
import urllib.request
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

from fontTools import subset
from fontTools.ttLib import TTFont
from fontTools.varLib import instancer

WEB = Path(__file__).resolve().parent.parent
CSS = "https://fonts.googleapis.com/css2?family=Newsreader:ital,opsz,wght@0,6..72,200..800;1,6..72,200..800"
# Google gives woff2 only to a browser that it knows.
BROWSER = {"User-Agent": "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/130.0.0.0 Safari/537.36"}
# On nearly every page: these letters come in one file, whichever part of Google's font they are from.
PLAIN = "".join(map(chr, range(0x20, 0x7F))) + "\u00a0·×−–—‘’“”…ēéèöüäó²³¹½°±′‹›§•àçñ"
BOLD = ("bold", "500 700", {"wght": (500, 700), "opsz": 18})
# Name of the file, weights that it answers for, and what is kept of the axes.
CUTS = [("400", "200 400", {"wght": 400}), BOLD]


def fetch(url: str) -> bytes:
    return urllib.request.urlopen(urllib.request.Request(url, headers=BROWSER), timeout=60).read()


def ranges(points: set[int]) -> str:
    out: list[list[int]] = []
    for p in sorted(points):
        if out and p == out[-1][1] + 1:
            out[-1][1] = p
        else:
            out.append([p, p])
    return ", ".join(f"U+{a:X}" if a == b else f"U+{a:X}-{b:X}" for a, b in out)


def cut(job):
    data, points, limits = job
    font = TTFont(io.BytesIO(data))
    options = subset.Options()
    options.layout_features = ["*"]
    options.notdef_outline = True
    subsetter = subset.Subsetter(options)
    subsetter.populate(unicodes=points)
    subsetter.subset(font)
    font = instancer.instantiateVariableFont(font, limits)
    font.flavor = "woff2"
    font["head"].modified = font["head"].created  # the same letters give the same file
    out = io.BytesIO()
    font.save(out, reorderTables=True)
    return out.getvalue()


def main():
    faces, jobs = [], []

    def add(part, body, points):
        style = re.search(r"font-style: (\w+)", body)[1]
        data = fetch(re.search(r"url\(([^)]+)\)", body)[1])
        points = points(style, set(TTFont(io.BytesIO(data)).getBestCmap()))
        for file, answers, limits in CUTS:
            faces.append((f"newsreader-{style}-{file}{part}", style, answers, points))
            jobs.append((data, points, limits))

    block = r"@font-face \{(.*?)\}"
    done = {"normal": set(), "italic": set()}

    def new(style, have):
        points = have - done[style]
        done[style] |= points
        return points

    for body in re.findall(block, fetch(f"{CSS}&text={urllib.parse.quote(PLAIN)}").decode(), re.S):
        add("", body, lambda style, have: new(style, have & set(map(ord, PLAIN))))
    # Google repeats some marks in several parts. Here each letter is in one, the first of these that has it.
    rest = re.findall(r"/\* ([\w-]+) \*/\s*" + block, fetch(CSS).decode(), re.S)
    for name in ("latin", "latin-ext", "vietnamese"):
        for part, body in rest:
            if part == name:
                add(f"-{name}", body, new)
    folder = WEB / "public" / "fonts"
    folder.mkdir(exist_ok=True)
    for old in folder.glob("newsreader-*.woff2"):
        old.unlink()
    css = ["/* Made by scripts/fonts.py; do not change it by hand. */"]
    with ProcessPoolExecutor() as pool:
        for (name, style, answers, points), data in zip(faces, pool.map(cut, jobs)):
            file = f"{name}.{hashlib.sha256(data).hexdigest()[:8]}.woff2"
            (folder / file).write_bytes(data)
            print(f"{len(data) / 1024:6.1f} KB  {file}")
            css.append(
                f'@font-face {{ font-family: "Newsreader Cut"; font-style: {style}; font-weight: {answers}; font-display: swap; '
                f'src: url(/fonts/{file}) format("woff2"); unicode-range: {ranges(points)}; }}'
            )
    # What stands there until the letters have come, with their measures, so that lines do not jump (from next/font).
    css.append('@font-face { font-family: "Newsreader Fallback"; src: local("Times New Roman"); ascent-override: 69.68%; descent-override: 25.12%; line-gap-override: 0%; size-adjust: 105.48%; }')
    (WEB / "app" / "fonts" / "newsreader.css").write_text("\n".join(css) + "\n", encoding="utf-8")
    first = next(f.name for f in folder.glob("newsreader-normal-400.*.woff2"))
    (WEB / "app" / "fonts" / "first.json").write_text(json.dumps({"text": f"/fonts/{first}"}) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
