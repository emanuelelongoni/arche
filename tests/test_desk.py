"""The rules of the editor's desk (tools/desk), which are written in JavaScript."""
import shutil
import subprocess
from pathlib import Path

import pytest

DESK = Path(__file__).parent.parent / "tools" / "desk"


@pytest.mark.skipif(not shutil.which("node"), reason="needs Node")
def test_rules():
    ran = subprocess.run(["node", "--test", "store.test.mjs"], cwd=DESK, capture_output=True, text=True)
    assert ran.returncode == 0, ran.stdout + ran.stderr
