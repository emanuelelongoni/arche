"""Pair the two offline returns with their inherited group lesson passages."""
import argparse
from hashlib import sha256
from html import escape
import json
import os
from pathlib import Path
import subprocess
import sys

import yaml


ROOT = Path(__file__).resolve().parents[1]
STUDY = ROOT / "library/study"
OUTPUT = ROOT / "build/study/paired-reading.html"

REVISION = "376511c977fee306c899b705f2258dd47a11c44e"
PRODUCT = "x.grp.products.direct-product.11"
PASSAGES = {
    "exercise": ("products", PRODUCT, 805, 805),
    "solution": ("products", PRODUCT + ".solution", 810, 824),
    "theorem": ("actions", "grp.actions.orbit-counting", 126, 132),
    "lemma": ("actions", "grp.actions.fixing-pairs-count", 115, 123),
    "count": ("actions", "grp.actions.fixing-pairs-count.proof-sort-the-pairs", 176, 184),
    "proofA": ("actions", "grp.actions.orbit-counting.proof-count-pairs-two-ways", 190, 198),
    "proofC": ("actions", "grp.actions.orbit-counting.proof-trace-of-the-averaging-operator", 220, 240),
}


def archive():
    manifest = json.loads((ROOT / "library/migration/revision.json").read_text(encoding="utf-8"))
    if manifest["revision"] != REVISION:
        raise SystemExit("Archive pin changed. Recheck the matched passages before proceeding.")
    lessons = {}
    for cluster, filename in (("products", "01-direct-product"), ("actions", "10-orbit-counting")):
        path = f"lessons/groups/{cluster}/{filename}.md"
        try:
            raw = subprocess.check_output(
                ["git", "show", f"{REVISION}:{path}"], cwd=ROOT, stderr=subprocess.PIPE,
                env={**os.environ, "GIT_NO_LAZY_FETCH": "1"})
        except (FileNotFoundError, subprocess.CalledProcessError):
            raise SystemExit(f"{REVISION} unavailable for {path}. Run without --archive "
                             "for current catalogue extracts only.") from None
        if sha256(raw).hexdigest() != manifest["source_files"][path]:
            raise SystemExit(f"{path} differs from its migration digest. Recheck the source.")
        lessons[cluster] = raw.decode("utf-8").splitlines()
    return lessons


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", action="store_true", help="require both local Git originals")
    args = parser.parse_args()
    lessons = archive() if args.archive else {}
    html = (STUDY / "paired-reading.template.html").read_text(encoding="utf-8")
    source = (f"Original extracts from {REVISION[:8]}. Both lesson digests match the archive manifest."
              if lessons else "Current catalogue extracts. Historical archive unchecked.")
    html = html.replace("{source}", source)
    for name, (cluster, key, first, last) in PASSAGES.items():
        if lessons:
            body = "\n".join(lessons[cluster][first - 1:last])
        else:
            path = ROOT / "library/atoms" / cluster / (key + ".yaml")
            body = yaml.safe_load(path.read_text(encoding="utf-8"))["body"]
        html = html.replace("{" + name + "}", escape(body))

    for builder in ("product_reading.py", "orbit_reading.py"):
        subprocess.run([sys.executable, ROOT / "tools" / builder], check=True,
                       stdout=subprocess.DEVNULL)
    output = OUTPUT.with_name("paired-reading-archive.html") if lessons else OUTPUT
    output.write_text(html, encoding="utf-8")
    print(output.relative_to(ROOT))


if __name__ == "__main__":
    main()
