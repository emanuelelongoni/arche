"""Judge a theorem that another project proves with its own Lean and Mathlib, and keep the record for our texts.

    python3 tools/lean_elsewhere.py <its folder with lakefile, built> ComparatorChallenges/EuclideanFiveColor.json \\
        --source https://github.com/openai/math/tree/<commit>/lean [--exporter <lean4export>]

For a proof that cannot be compiled against our Mathlib. The configuration (JSON) is that of `lake comparator`: a
module with the bare statement, a module with the proof, the names of the theorems. The other project's own Lean
exports both. Then the newest Lean here compares the statements, looks for axioms, and checks the whole proof from
nothing with every kernel. What is judged is data by then, so nothing of the other project runs in this step; it does
run while its modules are compiled, so compile them as docs/agents/lean-libraries.md says.

If all accept, the statement is kept in library/evidence/outside-lean/<Name>.lean with where, when and how. A page or an
atom cites that file as its certificate. Whether the statement says what our text says is for you to read.
"""
import argparse
import datetime
import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import lean_outside  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
KEPT = ROOT / "library/evidence/outside-lean"
AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
# What the comparator wants to see in both exports: the constants that a kernel computes with by itself.
BUILT_IN = """Quot Quot.mk Quot.lift Quot.ind Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble
Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char
optParam autoParam semiOutParam outParam""".split()


# The words with which lean4lean gives up at the first natural number of a Lean older than itself. They say nothing
# about the proof. Any other refusal counts, of lean4lean as well.
TOO_OLD = "at Nat.mod: (kernel) unknown constant 'Decidable.intro'"


def judged(answer: str) -> tuple[list[str], list[str]]:
    """(objections, the kernels that accepted) in the report of `lake comparator`."""
    bad = lean_outside.verdict(answer, "compare_statements")
    old = [b for b in bad if b.startswith("kernel lean4lean: ") and TOO_OLD in b]
    kernels = json.loads(answer[answer.index("{"):])["report"]["kernel_reports"] if "{" in answer else {}
    passed = [k for k, v in kernels.items() if v.get("judgement") == "success"]
    return bad if len(bad) != len(old) or len(passed) < 5 else [], passed


def record(config: dict, statement: str, source: str, toolchain: str, kernels: list[str], day: str) -> str:
    """The file that our texts cite: where the proof is and who checked it, then the statement as published."""
    spaces = sorted({t.rpartition(".")[0] for t in config["theorem_names"]})
    return (f"/-\nThe statement alone. Its proof is not in this repository, and this file is not compiled here.\n\n"
            f"Proof      {source}, module {config['solution_module']}\n"
            f"Statement  {config['challenge_module']} there, copied below without a change\n"
            f"Theorem    {', '.join(config['theorem_names'])}, in the namespace {', '.join(spaces)}\n"
            f"Compiled   with {toolchain}, the version that the project pins\n"
            f"Accepted   {day}, by tools/lean_elsewhere.py: the same statement, no axiom but {', '.join(sorted(AXIOMS))},\n"
            f"           the proof checked from nothing by {', '.join(sorted(kernels))}\n-/\n{statement}")


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("project", type=Path)
    ap.add_argument("config", type=Path, help="relative to the project")
    ap.add_argument("--source", required=True, help="public address of the project at the commit that was compiled")
    ap.add_argument("--exporter", type=Path, help="lean4export built with the project's Lean, if that Lean has no leanexport")
    args = ap.parse_args()
    project = args.project.resolve()
    config = json.loads((project / args.config).read_text(encoding="utf-8"))
    if set(config["permitted_axioms"]) - AXIOMS or config.get("definition_names"):
        print("it allows another axiom, or leaves a definition open: read it yourself")
        return 1
    toolchain = (project / "lean-toolchain").read_text().strip()
    prefix = Path(lean_outside.run(project, "lake", "env", "lean", "--print-prefix").stdout.strip())
    exporter = args.exporter.resolve() if args.exporter else prefix / "bin/leanexport"
    if not exporter.exists():
        print(f"{toolchain} has no leanexport: build github.com/leanprover/lean4export with it, and name it with --exporter")
        return 2
    with tempfile.TemporaryDirectory(dir=os.environ.get("TMPDIR")) as folder:
        files = {}
        for part in ("challenge", "solution"):
            files[part] = Path(folder) / f"{part}.ndjson"
            with open(files[part], "w", encoding="utf-8") as out:
                r = lean_outside.run(project, "lake", "env", exporter, config[f"{part}_module"], "--",
                                     *config["theorem_names"], *sorted(AXIOMS), *BUILT_IN, stdout=out)
            if r.returncode:
                print(f"the export of the {part} fails: {r.stderr[-1500:]}")
                return 1
        ours = Path(folder) / "config.json"
        ours.write_text(json.dumps({**config, "permitted_axioms": sorted(AXIOMS)}), encoding="utf-8")
        free = [] if shutil.which("bwrap") else ["--inadvisably-no-sandbox"]
        r = lean_outside.run(ROOT / "lean", "lake", "comparator", "--config", ours, "--challenge-from-export", files["challenge"],
                             "--solution-from-export", files["solution"], "--paranoid", "--json", *free)
    bad, kernels = judged(r.stdout or r.stderr)
    if bad:
        print("NOT ACCEPTED", *bad, sep="\n  ")
        return 1
    statement = (project / (config["challenge_module"].replace(".", "/") + ".lean")).read_text(encoding="utf-8")
    KEPT.mkdir(parents=True, exist_ok=True)
    kept = KEPT / f"{config['challenge_module'].rpartition('.')[2]}.lean"
    kept.write_text(record(config, statement, args.source, toolchain, kernels, datetime.date.today().isoformat()), encoding="utf-8")
    print(f"ACCEPTED by {', '.join(kernels)}\nkept in {kept.relative_to(ROOT)}\nNow read the statement against your text.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
