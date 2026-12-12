---
name: delegate-verification
description: Hand the verification of drafted group theory atoms (first mathematical read, SageMath replay, Lean certificate) to Astra through the Codex plugin for Claude Code. Use in a local Fable session after writing or changing atoms and before opening the PR.
---

Fable writes atoms. Astra produces their evidence. When the plugin is available, do not write Sage replays or Lean certificates yourself: brief Astra, check what comes back, and commit it. The run is briefed by the writer, so it is a pre-review. The independent Astra or Astra review on the PR still happens (see review-group-atoms).

## Before the first run on a machine

- The Codex plugin for Claude Code is installed (plugin `codex` from the `openai-codex` marketplace) and `/codex:setup` reports ready and logged in.
- The Codex CLI on the PATH is current: `npm install -g @openai/codex@latest`. An old CLI fails at once with `model_not_found` for the configured default model. The plugin keeps a background broker alive between runs, so after updating the CLI stop the `app-server-broker.mjs` process (or restart Claude Code), otherwise the old CLI keeps answering.
- Pass `--model gpt-6.3-astra` on every run and leave `--effort` unset. The Codex default model is Sol; the owner chose GPT-6.3 Astra for verification, so the flag is required. Do not edit the Codex configuration to change the default.

## Prepare the worktree

- Lean must compile without the network. A fresh worktree has no `lean/.lake/`. Link the package cache of a checkout that has built the pinned Mathlib: `mkdir -p lean/.lake && ln -s <that checkout>/lean/.lake/packages lean/.lake/packages`. First check that both `lean/lake-manifest.json` files name the same Mathlib revision. `lean/.lake/` is git-ignored.
- Sage must not write to the home directory, which Astra's sandbox forbids. The brief tells Astra to set `DOT_SAGE` to `build/dot_sage` inside the worktree. `build/` is git-ignored.

## Brief Astra

Copy [brief-template.md](brief-template.md) to a scratch file outside the repository and fill it in. One brief covers one connected family: a statement, its proofs, and any witness that goes with it.

- Name every atom by path. Astra reads the files, so do not paste their bodies or your own reasons for thinking them right.
- Say exactly which finite cases the Sage replay should run and which hypotheses the Lean statement should carry. Leave out a step that cannot apply (a claim about infinite groups has no finite replay) and say so in the PR.
- Keep the write limits as the template has them. Astra writes evidence files only and never edits atoms.

## Run

Call the plugin's companion script directly, in the background. A run takes several minutes, which is longer than the plugin's forwarding subagent waits in the foreground.

```sh
C=$(ls -d ~/.claude/plugins/cache/openai-codex/codex/*/scripts/codex-companion.mjs | sort -V | tail -1)
node "$C" task --write --fresh --model gpt-6.3-astra --cwd "$PWD" --prompt-file <absolute path of the brief>
```

- Start one run at a time and wait for it. Several runs in parallel have exhausted the machine. Astra's sandbox refuses `nice`, so do not ask for it in the brief.
- `--write` is required. A read-only run cannot compile Lean or save a script.
- The command prints Astra's progress and ends with its report. `node "$C" status --cwd "$PWD"` lists jobs and `node "$C" result <job id> --cwd "$PWD"` prints a report again.
- While it runs, do not edit the files Astra may write.
- For a re-check after you have fixed atoms, or to retry one failed step, write a short follow-up brief and use `--resume-last` in place of `--fresh`, keeping `--model gpt-6.3-astra`. Astra keeps the context of the first run.

## Check what came back

Astra's report is a claim, like any other agent's. Before you commit:

1. `git status --short` shows only the files the brief allowed. Revert anything else and note it in the PR.
2. Rerun the evidence yourself. The Sage script exits 0, its output equals the `output` in the JSON record, and its SHA-256 equals the recorded one. `cd lean && lake env lean <file>` exits 0, and the file has no `sorry` and no new axiom.
3. Read the Lean statement against the prose: same hypotheses, same conclusion. Read each `scope` text: a finite replay must not be described as testing the general statement, and no recorded command may contain a home-directory path.
4. Run the checks in AGENTS.md. Run a full `lake build` once the family is settled, since Astra compiles only its own file.

Then act on the report. For each defect Astra names in your atoms, fix it yourself or record why it is not one. Copy the proposed `lean:` block onto the statement atom once you agree with its scope. Record the result on each statement as `evidence_assessment`, with `assessor: Astra` since Astra produced the evidence: `certified` when the `lean` link is in place, `replayed` when only the replay exists (its JSON record must list the statement under `atoms`), and `not-formalised` or `not-machine-checkable` with Astra's stated reason when a step could not apply. Astra never edits atoms, so you write this record. Commit atoms and evidence together, with a message that says Astra produced the evidence through the plugin.

## In the PR

Add a section "Astra verification through the plugin, at `<sha>`" holding the report verbatim, what you changed in response, and what you reran yourself. Put any defect you did not accept among the judgment calls. Say that the independent review is still to come.

A cloud session has no plugin. There, leave the evidence to the reviewer and say so in the PR.
