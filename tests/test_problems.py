import pathlib
import shutil
import sys

import yaml

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import problems  # noqa: E402

ONE = ROOT / "library/problems/x.nt.counting-squares.exactly-2027.yaml"


def test_library_is_in_form():
    assert problems.faults() == []


def test_a_wrong_reading_and_a_missing_help_are_seen(tmp_path):
    h = yaml.safe_load(ONE.read_text(encoding="utf-8"))
    h["follows"], h["helps"] = ["dev.no.such"], h["helps"][:2]
    file = tmp_path / ONE.name
    file.write_text(yaml.safe_dump(h), encoding="utf-8")
    assert problems.hard(file) == ["no reading dev.no.such", "has not three helps"]


def test_a_name_that_stands_twice_is_seen(tmp_path):
    source = ROOT / "library/problems/paths/sums-squares.yaml"
    file = tmp_path / source.name
    shutil.copy(source, file)
    p = yaml.safe_load(file.read_text(encoding="utf-8"))
    p["moves"][1]["id"] = p["moves"][0]["id"]
    file.write_text(yaml.safe_dump(p), encoding="utf-8")
    assert len(problems.end_of_path(file)) == 2
