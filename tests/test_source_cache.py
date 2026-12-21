"""tools/source.py remembers which source maps passed the schema, and nothing else."""
import json
import shutil
import sys
from pathlib import Path

import pytest
from jsonschema import Draft202012Validator

from conftest import REPO

sys.path.insert(0, str(REPO / "tools"))
import source  # noqa: E402

UNITS = ("F.x11.18", "F.x11.19", "F.x11.20")


@pytest.fixture
def library(tmp_path, monkeypatch):
    """Three frozen source maps and the schema, with a counter on the schema check."""
    lib = tmp_path / "library"
    shutil.copytree(REPO / "tests/fixtures/library/sources", lib / "sources")
    (tmp_path / "schema").mkdir()
    shutil.copy(REPO / "schema/source.schema.json", tmp_path / "schema")
    monkeypatch.setattr(source, "LIB", lib)
    monkeypatch.setattr(source, "CACHE", tmp_path / ".cache/valid-sources.json")
    checked = []
    original = Draft202012Validator.iter_errors

    def counting(self, instance, *args, **kwargs):
        if isinstance(instance, dict) and "unit" in instance and not args and not kwargs:
            checked.append(instance["unit"])
        return original(self, instance, *args, **kwargs)

    monkeypatch.setattr(Draft202012Validator, "iter_errors", counting)

    def read(**options):
        checked.clear()
        units = [record["unit"] for _, record in source.sources(lib, **options)]
        assert sorted(units) == list(UNITS)
        return sorted(checked)

    read.lib = lib
    return read


def edit(library, unit, change):
    path = library.lib / f"sources/{unit}.json"
    record = json.loads(path.read_text())
    change(record)
    path.write_text(json.dumps(record))


def test_a_map_is_checked_once_and_again_only_after_it_changes(library):
    assert library() == list(UNITS)
    assert len(json.loads(source.CACHE.read_text())) == 3
    assert library() == []
    edit(library, "F.x11.19", lambda record: record["occurrences"]["F.x11.19"].update(summary="Reworded."))
    assert library() == ["F.x11.19"]
    assert library() == []


def test_a_remembered_map_that_becomes_invalid_is_rejected(library):
    library()
    edit(library, "F.x11.20", lambda record: record.update(surprise=True))
    with pytest.raises(ValueError, match="F.x11.20: invalid public source"):
        library()
    with pytest.raises(ValueError, match="F.x11.20: invalid public source"):
        library()  # A failure is never remembered.


def test_checks_outside_the_schema_run_on_remembered_maps(library):
    library()
    original = (library.lib / "sources/F.x11.19.json").read_bytes()
    shutil.copy(library.lib / "sources/F.x11.19.json", library.lib / "sources/F.x11.21.json")
    with pytest.raises(ValueError, match="F.x11.21: missing exercise heading"):
        library()
    assert (library.lib / "sources/F.x11.21.json").read_bytes() == original


def test_changing_the_schema_forgets_every_map(library):
    library()
    schema = source.LIB.parent / "schema/source.schema.json"
    schema.write_text(schema.read_text() + "\n")
    assert library() == list(UNITS)
    assert library() == []


def test_the_validator_can_refuse_the_memory(library):
    library()
    before = source.CACHE.read_bytes()
    assert library(cache=False) == list(UNITS)
    assert source.CACHE.read_bytes() == before
    source.CACHE.unlink()
    assert library(cache=False) == list(UNITS)
    assert not source.CACHE.exists()
    text = (REPO / "tools/validate_atoms.py").read_text()
    assert text.count("sources(") == text.count("sources(LIB, cache=False)") == 1


@pytest.mark.parametrize("damage", ["", "not json", "{}", '{"a": 1}', "[1, [2]]", "null"])
def test_a_damaged_memory_is_ignored_and_replaced(library, damage):
    source.CACHE.parent.mkdir()
    source.CACHE.write_text(damage)
    assert library() == list(UNITS)
    assert library() == []


def test_a_checkout_that_cannot_be_written_still_answers(library, tmp_path):
    (tmp_path / ".cache").write_text("a file where the folder should be")
    assert library() == list(UNITS)
    assert library() == list(UNITS)
