import copy
import importlib.util
from pathlib import Path

spec = importlib.util.spec_from_file_location("sources", Path(__file__).resolve().parent.parent / "tools/sources.py")
sources = importlib.util.module_from_spec(spec)
spec.loader.exec_module(sources)

PAGE = '''---
title: "a title with more than six words in it"
---
He says it [in one place](https://example.org/a#two):

> "One two three
> four *five* six seven."

"One, no more" is short.
'''
RECORD = {"works": [{"id": "a", "work": "A", "url": "https://example.org/a", "access": "direct", "opened": "2026-12-25",
                     "rights": "free", "copy": "a.txt", "passages": [{
                         "place": "p. 1", "quote": "one two three four five six seven", "says": "counts", "stance": "asserts",
                         "used": "He says it in one place", "second_reader": {"verdict": "agrees"}}]}]}


def test_a_sound_record_passes(tmp_path):
    page = PAGE.replace("[in one place](https://example.org/a#two)", "in one place, [here](https://example.org/a#two)")
    assert sources.check(page, copy.deepcopy(RECORD)) == []
    (tmp_path / "a.txt").write_text("Zero, one two —\nthree four five six seven")
    assert sources.check(page, copy.deepcopy(RECORD), tmp_path) == []
    (tmp_path / "a.txt").write_text("one two three four, six seven")
    assert "not in the saved copy" in sources.check(page, copy.deepcopy(RECORD), tmp_path)[0]


def test_what_is_missing_is_named():
    page = PAGE.replace("[in one place](https://example.org/a#two)", "in one place, [here](https://example.org/a#two)")

    def found(page=page, **passage):
        record = copy.deepcopy(RECORD)
        record["works"][0]["passages"][0].update(passage)
        return "\n".join(sources.check(page, record))

    assert "no second reader" in found(second_reader=None)
    assert "stance is one of" in found(stance="proves")
    assert "does not have the words" in found(used="He denies it")
    assert "a quotation without a record" in found(page.replace("four", "forty"))
    assert "an address without a record: https://other.org" in found(page + "[x](https://other.org)")
    assert "a quotation without a record" not in found(page.replace("three\n> four *five*", "three …"))
