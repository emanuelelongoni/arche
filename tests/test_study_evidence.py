"""A broken proof map must stop publication even when both endpoints have the same type."""
import pytest

from conftest import REPO, run_tool


@pytest.mark.parametrize("old,new,missing", [
    ("Arche.OrbitCounting.countFirst", "Arche.OrbitCounting.splitFirst", "countFirst"),
    ("<code>Nonempty X</code>", "", "Nonempty X"),
])
def test_incomplete_study_evidence(tmp_path, old, new, missing):
    # A test-only copy of the real study entry. The shared validator must
    # reject it before running Lake or issuing any build status.
    page = tmp_path / "orbit-counting.html"
    source = (REPO / "library/study" / page.name).read_text()
    assert source.count(old) == 1
    page.write_text(source.replace(old, new))
    result = run_tool("validate_atoms.py", "--study", str(page))
    assert result.returncode != 0
    assert "grp.actions.orbit-counting.proof-" in result.stderr
    assert missing in result.stderr
