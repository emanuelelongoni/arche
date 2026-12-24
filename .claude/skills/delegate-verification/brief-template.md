You are the verifier (an Opus 5.6 subagent) of group theory atoms that another agent, the writer, wrote or inherited. You did not write them. Work in the current directory, which is a git worktree of the Archē repository. Read AGENTS.md and .claude/skills/review-group-atoms/SKILL.md first.

## Atoms to verify

- <path to each atom> (<kind>)

## What to do

1. Mathematical read. Check each statement's hypotheses and conclusion and rederive each proof yourself. Check that each proof's `requires` list is what the argument uses. Report defects; do not edit the atoms.

2. SageMath replay. Write library/evidence/replays/<statement id>.sage.py that tests <the finite cases worth running, stated exactly>, asserting each check and printing one summary line per case or family. Sage must not write to the home directory, so run it as `mkdir -p build/dot_sage && DOT_SAGE=build/dot_sage sage -python <path>` from the worktree root and record that command. Then write library/evidence/replays/<statement id>.sage.json with the same keys as library/evidence/replays/grp.linear.affine-two-transitive-criterion.sage.json: path, sha256 of the script, exit, output_lines, executed, command, version, failures, atoms, scope, output. `scope` must say exactly which finite cases ran and that the general statement is not tested by it.

3. Lean certificate. Write lean/Arche/Lessons/<Cluster>/<Name>.lean, modelled on lean/Arche/Lessons/Linear/AffineTwoTransitive.lean: `import Mathlib`, namespace `Arche.Lessons.<Cluster>.<Name>`, a doc comment on each declaration naming the source atom ID. Prove <the statement, with the hypotheses the formal version should carry>. Follow the atom's argument where practical and say in a comment where the formal proof departs from it. No `sorry`, no new axioms. Compile with `cd lean && lake env lean Arche/Lessons/<Cluster>/<Name>.lean`; Mathlib is already built under lean/.lake/packages, so do not run `lake update` or `lake exe cache get`, and do not run a full `lake build`. If Mathlib lacks a definition or a lemma, you may use TauCeti and Hex under the rules of docs/agents/lean-libraries.md; compile the one module you need with `python3 tools/lean_library.py <module>`. Add the import line to lean/Arche/Lessons.lean in alphabetical position.

## Limits

- You may create or edit only: files under library/evidence/replays/ whose name starts with <statement id>, files under lean/Arche/Lessons/<Cluster>/, and the one import line in lean/Arche/Lessons.lean. Touch nothing else. Do not edit any file under library/atoms/.
- Do not run git commit, push, checkout or stash. Do not use the network.
- If a step cannot be done in this sandbox, stop that step and report exactly what failed and the error text. Do not work around it by weakening the check.

## Report (your final message)

1. Verdict in one line: sound, or defects found.
2. Defects in the atoms, each with atom ID, what is wrong, and what would settle it. Say "none" if none.
3. Files you wrote.
4. Every command you ran for evidence, with tool version and exit code.
5. A proposed `lean:` block for each statement atom (path, declaration, scope), where scope says how the Lean statement's assumptions and conclusion compare with the prose.
6. What you did not check.
