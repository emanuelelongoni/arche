"""A candidate cannot claim the projection by linking the equal-typed grid proof."""
import pytest
from conftest import REPO, run_tool


@pytest.mark.parametrize("old,new,missing", [
    ("Arche.OrbitTrace.byProjection", "Arche.OrbitTrace.byColumns", "byProjection"),
    ("<code>supplied basis of U</code>", "", "supplied basis of U"),
    ("<code>finite-dimensional V</code>", "", "finite-dimensional V"),
    ("<code>nonzero order in K</code>", "", "nonzero order in K"),
])
def test_trace_preview_rejects_another_route_or_missing_assumption(tmp_path, old, new, missing):
    page = tmp_path / "orbit-trace.html"
    source = (REPO / "library/study" / page.name).read_text()
    assert old in source
    page.write_text(source.replace(old, new))
    result = run_tool("validate_atoms.py", "--study", str(page))
    assert result.returncode != 0
    assert "grp.actions.orbit-counting.proof-" in result.stderr
    assert missing in result.stderr
