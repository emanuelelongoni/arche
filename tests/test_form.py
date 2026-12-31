"""tools/form.py reads the marks as the site does: web/tests/unit/form.test.ts asks the same of web/lib/form.ts."""
import json
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import form  # noqa: E402

EXAMPLES = json.loads((ROOT / "tests/fixtures/form/examples.json").read_text(encoding="utf-8"))


@pytest.mark.parametrize("example", EXAMPLES, ids=lambda e: e["name"])
def test_example(example):
    items, faults = form.read(example["source"])
    assert items == example["items"]
    assert [list(f) for f in faults] == example["faults"]


def test_a_fault_is_named_by_file_and_line(tmp_path, capsys):
    text = tmp_path / "a.md"
    text.write_text("---\nid: a\n---\nText.\n:::problem x\n:::\n", encoding="utf-8")
    assert form.main([str(text)]) == 1
    assert "a.md:5: :::problem x is no mark" in capsys.readouterr().out


def test_the_library_has_no_fault():
    assert form.main([]) == 0
