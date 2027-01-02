#!/usr/bin/env python3
"""Checks a translation of a text of Archē against the English, without changing how the English is stored.

    python3 tools/translations.py units <source> > <translation>   # the English in numbered pieces, to be translated in place
    python3 tools/translations.py stamp <source> <translation>     # replaces the numbers by fingerprints of the English
    python3 tools/translations.py check <source> <translation>     # errors and warnings, exit code 1 if there is an error
    python3 tools/translations.py build <source> <translation>     # the whole text, in the form of the source, in the language

A source is a Markdown text (reading, guide) or a story in TSX. A translation is a text file: a head with `language: it`,
then for each piece a line `@ <number or fingerprint>` and the piece below it. A piece is a paragraph, a title or a heading.
Everything else (names of input fields, drills, imports, pictures) is copied from the source and can't be mistranslated.
A fingerprint belongs to one English paragraph, so after a change of the source `check` names the pieces to be done again,
and no others.

What it compares, and what it can't see, is in docs/translations/README.md.
"""
import argparse
import collections
import hashlib
import pathlib
import re
import sys

import yaml

GLOSSARY = pathlib.Path(__file__).resolve().parent.parent / "docs/translations/glossary.yaml"
FORMULA = re.compile(r"\$\$.+?\$\$|(?<!\\)\$[^$]+?(?<!\\)\$", re.DOTALL)
STRUCTURE = re.compile(r":::\s*$|::[a-z]|\+\+\+|---\s*$")
HEAD_KEYS = re.compile(r"(title|purpose): (.*)")
TSX = re.compile(r'^ {6}(?:title|lead|trust)="([^"]*)"|<p>(.*?)</p>|<h3>(.*?)</h3>', re.DOTALL | re.MULTILINE)
TAG = re.compile(r"</?[A-Za-z][^<>]*>")
LINK = re.compile(r"\]\(([^()\s]*(?:\([^()]*\)[^()\s]*)*)\)")
NOTE = re.compile(r"\[\^[^\]]+\]:?|!\[[^\]]*\]|\[\[[^\]|]+")
STARS = re.compile(r"\*{1,2}")
NUMBER = re.compile(r"\d+(?:[.,\u202f\u00a0 ]\d{3})*(?:[.,]\d+)?")
ENGLISH = re.compile(r"\b(?:the|and|of|which|that|with|this|from|is|are|we)\b", re.IGNORECASE)
ARABIC = re.compile(r"[\u0600-\u06ff]")


def segments(name, text):
    """The source as a list of (is it a piece to translate, text). Joined together they are the source."""
    out, last = [], 0

    def piece(start, end):
        nonlocal last
        if text[start:end].strip():
            out.extend([(False, text[last:start]), (True, text[start:end])])
            last = end

    if name.endswith(".tsx"):
        for found in TSX.finditer(text):
            group = found.lastindex
            inner = found.group(group)
            start = found.start(group) + len(inner) - len(inner.lstrip())
            piece(start, start + len(inner.strip()))
    else:
        position, begin, in_head, in_display = 0, None, False, False
        for number, line in enumerate(text.splitlines(keepends=True)):
            bare = line.rstrip("\n")
            if number == 0 and bare == "---":
                in_head = True
            elif in_head:
                if bare == "---":
                    in_head = False
                elif found := HEAD_KEYS.fullmatch(bare):
                    piece(position + found.start(2), position + found.end(2))
            elif not in_display and (not bare.strip() or bare.startswith(":::") or STRUCTURE.match(bare)):
                if begin is not None:
                    piece(begin, position - 1)
                    begin = None
                if bare.startswith(":::") and "|" in bare:
                    piece(position + bare.index("|") + 2, position + len(bare))
            else:
                begin = position if begin is None else begin
                in_display ^= bare.count("$$") % 2 == 1
            position += len(line)
        if begin is not None:
            piece(begin, len(text.rstrip("\n")))
    out.append((False, text[last:]))
    return out


def to_translate(piece):
    """False for a piece that is only a formula without words."""
    return bool(re.search(r"\\text\w*\{[^{}]*[A-Za-z]{2}", piece) or re.search(r"[^\W\d_]{2}", FORMULA.sub("", TAG.sub("", piece))))


def pieces(name, text):
    """{fingerprint: English}, in the order of the text. A paragraph that comes twice gets the ending -2."""
    out, seen = {}, collections.Counter()
    for translate, piece in segments(name, text):
        if translate and to_translate(piece):
            mark = hashlib.sha256(" ".join(piece.split()).encode()).hexdigest()[:10]
            seen[mark] += 1
            out[mark if seen[mark] == 1 else f"{mark}-{seen[mark]}"] = piece
    return out


def read(text):
    """(language, {number or fingerprint: translated piece}) of a translation file."""
    head, *parts = re.split(r"^@ (\S+)[^\n]*\n", text, flags=re.MULTILINE)
    language = re.search(r"^language: (\S+)", head, re.MULTILINE)
    if not language:
        raise SystemExit("the translation needs a first line such as `language: it`")
    keys = parts[::2]
    if twice := [key for key, count in collections.Counter(keys).items() if count > 1]:
        raise SystemExit(f"pieces that are there twice: {', '.join(twice)}")
    return language.group(1), {key: body.strip() for key, body in zip(keys, parts[1::2])}


def by_mark(english, translated):
    """The translation with fingerprints as keys, whether it was written with numbers or with fingerprints."""
    marks = list(english)
    return {marks[int(key) - 1] if len(key) < 5 and key.isdigit() and int(key) <= len(marks) else key: body
            for key, body in translated.items()}


def formulas(piece, language, glossary):
    """The formulas without the words in them, and with the decimal sign and the operators of English."""
    names = {there: here for here, there in glossary.get("operators", {}).get(language, {}).items()}

    def plain(formula):
        formula = re.sub(r"(?<=\d)\{,\}(?=\d)", ".", formula)
        formula = re.sub(r"\\operatorname\{(\w+)\}", lambda m: "\\operatorname{" + names.get(m[1], m[1]) + "}", formula)
        formula = re.sub(r"\\(?:text|textit|textbf|mbox)\{[^{}]*\}", r"\\text{}", formula)
        return re.sub(r"\s+|[.,،;]?(?=\$\$$)", "", re.sub(r"\s*[.,،;]\s*\$\$$", "$$", formula))

    return collections.Counter(map(plain, FORMULA.findall(piece)))


def prose(piece):
    return NOTE.sub(" ", LINK.sub("]", TAG.sub(" ", FORMULA.sub(" ", piece))))


def numbers(piece):
    return collections.Counter(re.sub(r"\D", "", n) for n in NUMBER.findall(prose(piece)))


def difference(here, there):
    """What the first counter has more than the second, and the other way round, in words."""
    lost, new = here - there, there - here
    return "; ".join(f"{word} {', '.join(sorted(c.elements()))}" for word, c in (("missing:", lost), ("only here:", new)) if c)


def compare(english, there, language, glossary):
    """(errors, warnings) for one piece."""
    errors, warnings = [], []
    for what, find in (("formulas", lambda p: formulas(p, language, glossary)),
                       ("tags", lambda p: collections.Counter(TAG.findall(p))),
                       ("links", lambda p: collections.Counter(LINK.findall(p))),
                       ("notes and figures", lambda p: collections.Counter(NOTE.findall(p)))):
        if find(english) != find(there):
            errors.append(f"{what}: {difference(find(english), find(there))}")
    if there.count("$") % 2 or there.count("[") != there.count("]"):
        errors.append("a dollar sign or a bracket without its partner")
    if len(re.findall(r"^(?:- |#+ |\d+\. |> )", english, re.MULTILINE)) != len(re.findall(r"^(?:- |#+ |\d+\. |> )", there, re.MULTILINE)):
        errors.append("another number of headings or points of a list")
    if " ".join(there.split()) == " ".join(english.split()) and len(re.findall(r"[a-z]{3,}", prose(english))) > 3:
        errors.append("still in English")

    plain, plain_there = prose(english), prose(there)
    if numbers(english) != numbers(there):
        warnings.append(f"numbers: {difference(numbers(english), numbers(there))}")
    if len(STARS.findall(FORMULA.sub("", english))) != len(STARS.findall(FORMULA.sub("", there))):
        warnings.append("another number of stars for emphasis")
    if len(plain) > 80 and not 0.5 < len(plain_there) / len(plain) < 1.7:
        warnings.append(f"length {len(plain_there) / len(plain):.1f} times the English: is something left out or added?")
    if left := ENGLISH.findall(plain_there):
        if len(left) > 2:
            warnings.append(f"English words: {', '.join(left[:5])}")
    if ARABIC.search(there) and re.search(r"[\u0600-\u06ff]\s*[,;?]", plain_there):
        warnings.append("a Latin comma, semicolon or question mark after an Arabic word")
    for term in glossary.get("terms", []):
        form = term.get(language)
        if form and re.search(rf"\b(?:{term['find']})\b", plain, re.IGNORECASE):
            if not re.search(form.get("accept") or re.escape(form["use"]), strip_vowels(plain_there), re.IGNORECASE):
                warnings.append(f"glossary: “{term['en']}” is “{form['use']}”")
    return errors, warnings


def strip_vowels(text):
    return re.sub(r"[\u064b-\u0652\u0640]", "", text)


def check(name, text, translation, glossary):
    """(errors, warnings) of a whole translation, each as (position, English beginning, message)."""
    english = pieces(name, text)
    language, translated = read(translation)
    translated = by_mark(english, translated)
    errors, warnings = [], []
    for number, (mark, piece) in enumerate(english.items(), 1):
        where = (number, " ".join(piece.split())[:60])
        if not translated.get(mark):
            errors.append((*where, "not translated, or the English has changed since"))
            continue
        if name.endswith(".tsx") and re.search(r'["{}<>]', TAG.sub("", translated[mark])):
            errors.append((*where, 'one of the signs " { } < > would break the code'))
        wrong, doubtful = compare(piece, translated[mark], language, glossary)
        errors += [(*where, message) for message in wrong]
        warnings += [(*where, message) for message in doubtful]
    errors += [(0, " ".join(translated[key].split())[:60], f"belongs to no English piece ({key}): the English has changed")
               for key in translated if key not in english]
    return errors, warnings


def build(name, text, translation):
    english = pieces(name, text)
    language, translated = read(translation)
    translated = by_mark(english, translated)
    marks = iter(english)
    return "".join(translated.get(next(marks), piece) if translate and to_translate(piece) else piece
                   for translate, piece in segments(name, text))


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("do", choices=["units", "stamp", "check", "build"])
    parser.add_argument("source", type=pathlib.Path)
    parser.add_argument("translation", type=pathlib.Path, nargs="?")
    args = parser.parse_args()
    name, text = args.source.name, args.source.read_text(encoding="utf-8")
    if args.do == "units":
        print("language: ??\n")
        for number, piece in enumerate(pieces(name, text).values(), 1):
            print(f"@ {number}\n{piece}\n")
        return 0
    if not args.translation:
        parser.error("name the translation")
    translation = args.translation.read_text(encoding="utf-8")
    if args.do == "build":
        print(build(name, text, translation), end="")
        return 0
    if args.do == "stamp":
        english = pieces(name, text)
        language, translated = read(translation)
        body = "".join(f"@ {mark}\n{piece}\n\n" for mark, piece in by_mark(english, translated).items())
        args.translation.write_text(translation.split("\n@ ", 1)[0].rstrip() + "\n\n" + body.rstrip() + "\n", encoding="utf-8")
        return 0
    glossary = yaml.safe_load(GLOSSARY.read_text(encoding="utf-8")) if GLOSSARY.exists() else {}
    errors, warnings = check(name, text, translation, glossary)
    for kind, found in (("ERROR", errors), ("warning", warnings)):
        for number, begin, message in found:
            print(f"{kind}  {number}. “{begin}”: {message}")
    print(f"{args.translation.name}: {len(pieces(name, text))} pieces, {len(errors)} errors, {len(warnings)} warnings")
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
