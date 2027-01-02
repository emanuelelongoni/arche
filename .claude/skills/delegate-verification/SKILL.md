---
name: delegate-verification
description: Hand the verification of drafted atoms (first mathematical read, SageMath replay, Lean certificate) to Opus 5.6 subagents. Use after writing or changing atoms and before opening the PR.
---

The writer writes atoms. The verifier, an Opus 5.6 subagent, produces their evidence. Do not write Sage replays or Lean certificates in the main session: brief a subagent, check what comes back, and commit it. The subagent is briefed by the writer and runs on the same model, so its reading is a pre-review. The independent review by GPT-6.3 Astra on the PR still happens (see review-group-atoms).

Since 25 December 2026 the owner leaves Lean certificates to GPT-6.3 Astra's batches ([astra-reviews.md](../../../docs/agents/astra-reviews.md)): what is merged without one enters Astra's work by itself. Use this skill for a certificate only where the work cannot wait for a batch, and for the first read and the Sage replay as before.

Until 23 December 2026 GPT-6.3 Astra held this role through the Codex plugin. It is now kept for reviews. Do not start plugin runs for evidence.

## Prepare the worktree

- Lean must compile without the network. A fresh worktree has no `lean/.lake/`. Give it its own copy of the packages of a checkout that has built the pinned Mathlib: `mkdir -p lean/.lake && cp -cR <that checkout>/lean/.lake/packages lean/.lake/packages`. On macOS such a copy takes a minute and almost no space. First check that both `lean/lake-manifest.json` files are the same. Do not link to the other checkout: compiling a module of TauCeti or Hex would then write into it. `lean/.lake/` is git-ignored.
- Scout first: `python3 tools/lean_search.py --scout <proof atoms> > build/scout.txt`, and name that file in the brief. It lists what Archē has already certified and what the libraries hold.
- The verifier may use TauCeti, Hex, Foundation and, once checked, any other library beside Mathlib: [docs/agents/lean-libraries.md](../../../docs/agents/lean-libraries.md) has the rules. If you know a module that helps, compile it before the run with `python3 tools/lean_library.py <module>` and name it in the brief.
- The shell is zsh on macOS. Quote a `rev:path` argument (`git show "$B:library/x"`): unquoted, `$B:l` is a history modifier and the path loses its first letter. `sed -i` needs an empty suffix (`sed -i '' …`), and fails silently into building the unedited file if a subagent forgets. Say both in any brief to a subagent that edits or builds.
- Sage must not write to the home directory. The brief tells the verifier to set `DOT_SAGE` to `build/dot_sage` inside the worktree. `build/` is git-ignored.

## Brief the verifier

Copy [brief-template.md](brief-template.md) to a scratch file outside the repository and fill it in. One brief covers one connected family: a statement, its proofs, and any witness that goes with it.

- Name every atom by path. The verifier reads the files, so do not paste their bodies or your own reasons for thinking them right.
- Say exactly which finite cases the Sage replay should run and which hypotheses the Lean statement should carry. Leave out a step that cannot apply (a claim about infinite groups has no finite replay) and say so in the PR.
- Keep the write limits as the template has them. The verifier writes evidence files only and never edits atoms.

## Run

Start the subagent with the Agent tool, in the background, with the brief as its prompt or with the path of the brief file. Do not name a model below Opus 5.6.

- On the owner's machine, at most four subagents at once. In a cloud session there is no fixed number: start as many as the machine carries, and run every Lean command through `tools/lean_slot.sh`, which waits for a free core and enough memory. Each subagent runs one Lean process at a time.
- One family, or half of a large one, for each subagent. Two subagents never write the same file.
- While it runs, do not edit the files it may write.
- For a re-check after you have fixed atoms, or to retry one failed step, send the same subagent a message. It keeps its context.

## Check what came back

The verifier's report is a claim, like any other agent's. Before you commit:

1. `git status --short` shows only the files the brief allowed. Revert anything else and note it in the PR.
2. Rerun the evidence yourself. The Sage script exits 0, its output equals the `output` in the JSON record, and its SHA-256 equals the recorded one. `cd lean && lake env lean <file>` exits 0, and the file has no `sorry` and no new axiom.
3. Read the Lean statement against the prose: same hypotheses, same conclusion. Read each `scope` text: a finite replay must not be described as testing the general statement, and no recorded command may contain a home-directory path.
4. Compare what the certificate uses with the entry's `requires`. A result that the written argument uses too, and that the list lacks, is added ([library/requires/README.md](../../../library/requires/README.md)).
5. Run the checks in AGENTS.md. Run a full `lake build` once the family is settled, since the verifier compiles only its own file.

Then act on the report. For each defect it names in your atoms, fix it yourself or record why it is not one. Copy the proposed `lean:` block onto the statement atom once you agree with its scope. Commit atoms and evidence together, with a message that says an Opus 5.6 subagent produced the evidence.

## In the PR

Add a section "Verification by an Opus 5.6 subagent, at `<sha>`" holding the report, what you changed in response, and what you reran yourself. Put any defect you did not accept among the judgment calls. Say that the independent review is still to come.

A cloud session works in the same way. For the tickets of the atom commission, [cloud.md](../../../docs/commissions/atoms-2026-12/cloud.md) has the brief.
