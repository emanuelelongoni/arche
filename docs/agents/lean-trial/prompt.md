Your goal: write Lean 4 certificates for 50 short pieces of the mathematical library in this repository (emanuelelongoni/arche), each as carefully as if it were the only one. This is a test of how well you do it, so the rules are the same for every model that takes it.

**1. Get the right files.** Run `git fetch origin claude/project-thread-k54v2o`. The test lives only on that branch, in `docs/agents/lean-trial/`. Create your branch from it: `git switch -c cursor/lean-trial-grok FETCH_HEAD`. If Cursor has already given you a branch with another name, keep the name, and if it has no work of its own, run `git reset --hard FETCH_HEAD` there. Check that `docs/agents/lean-trial/names.txt` has 50 lines, and stop and tell me if it has not.

**2. Get Lean ready.** From the root of the repository run `(cd lean && lake env lean --version)`. If that fails, or Mathlib is missing, run `bash tools/cloud_lean.sh` and open a new shell.

**3. Read `docs/agents/lean-trial/brief.md` in full.** It holds the rules. The most important: the Lean theorem has to say what the text says, every part of it, with the same objects and the same generality. That it compiles is not enough. No `sorry`, no `native_decide`, no new axioms. If you cannot finish a piece, hand in what you have as `partial` and say what is missing.

**4. Do the 50 pieces** in the order of `names.txt`. If you can run subagents, give each piece to a fresh one that runs on the same model as you, a few at a time as the memory allows (about 4 GB for each compilation). For a piece NAME:
- read `docs/agents/lean-trial/packets/NAME.md`, which is all that you get;
- write `docs/agents/lean-trial/work/NAME.lean`;
- compile with `python3 docs/agents/lean-trial/trial.py try NAME`, at most 30 times and within 50 minutes of the first one. Compile in no other way, so that the count is right;
- hand in with `python3 docs/agents/lean-trial/trial.py submit NAME complete "scope"` (or `partial`, `false`, `not-formalisable`). The first time it prints questions for a second look. Work through them, then submit again.

You may read and search Mathlib in `lean/.lake/packages/mathlib`, also with `python3 tools/lean_search.py --in Mathlib <words>`. Do not open the files under `lean/Arche`, do not use the internet for proofs, and do not look at the results of other models. Do not change `trial.py`, the brief or the packets.

**5. Save as you go.** After every five pieces commit `docs/agents/lean-trial/out` and `work` and push your branch. `python3 docs/agents/lean-trial/trial.py state` shows what is left. Go on without waiting for me until nothing is left.

**6. Finish.** Open a draft pull request from your branch into `claude/inquiry-uniform-fibres` with the title "Lean trial: Grok, 50 pieces". Say in it which model you are, with name and version, how many pieces are complete, partial, false or not formalisable, and whether you used subagents. Do not merge it, do not touch any other branch or file, and keep personal details out of commits and text.
