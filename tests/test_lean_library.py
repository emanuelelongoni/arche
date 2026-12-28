"""The tool that compiles single modules of TauCeti and Hex."""
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "tools"))
import lean_library as ll


@pytest.fixture
def packages(tmp_path, monkeypatch):
    monkeypatch.setattr(ll, "LEAN", tmp_path)
    ll.lean_outside.source.cache_clear()
    tmp_path = tmp_path / ".lake/packages"
    monkeypatch.setattr(ll, "PACKAGES", tmp_path)
    files = {
        "TauCeti/TauCeti/A.lean": "module\n\npublic import Mathlib.Data.Nat.Basic\npublic import TauCeti.B\n",
        "TauCeti/TauCeti/B.lean": "import Mathlib\n",
        "TauCeti/TauCeti/C.lean": "import TauCeti.A\n",
        "HexRCF/HexRCF.lean": "module\npublic import HexRCF.Decision\npublic meta import TauCeti.B\n",
        "HexRCF/HexRCF/Decision.lean": "",
        "hex/Hex.lean": "public import HexRCF\n",
    }
    for name, text in files.items():
        p = tmp_path / name
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(text, encoding="utf-8")
    return tmp_path


def test_closure_crosses_the_two_libraries_and_leaves_mathlib_out(packages):
    assert ll.closure(["TauCeti.A"]) == {"TauCeti.A", "TauCeti.B"}
    assert ll.closure(["Hex"]) == {"Hex", "HexRCF", "HexRCF.Decision", "TauCeti.B"}


def run(monkeypatch, *args):
    monkeypatch.setattr(sys, "argv", ["lean_library.py", *args])
    return ll.main()


def test_unknown_module_is_refused(packages, monkeypatch, capsys):
    assert run(monkeypatch, "TauCeti.Nowhere") == 2
    assert run(monkeypatch, "Mathlib.Data.Nat.Basic") == 2


def test_large_builds_are_refused_and_compiled_modules_do_not_count(packages, monkeypatch, capsys):
    monkeypatch.setattr(ll.subprocess, "run", lambda *a, **k: pytest.fail("must not build"))
    assert run(monkeypatch, "--limit", "1", "TauCeti.A") == 3
    olean = packages / "TauCeti/.lake/build/lib/lean/TauCeti/B.olean"
    olean.parent.mkdir(parents=True)
    olean.write_text("")
    assert run(monkeypatch, "--count", "TauCeti.A") == 0
    assert "2 modules needed, 1 not compiled yet" in capsys.readouterr().out
