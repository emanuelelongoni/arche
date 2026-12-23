---
name: delegate-verification
description: Hand the verification of drafted group theory atoms (first mathematical read, SageMath replay, Lean certificate) to GPT-6.3 Astra through the Codex plugin for Claude Code. Use in a local writing session after writing or changing atoms and before opening the PR.
---

The writer writes atoms. The verifier, GPT-6.3 Astra, produces their evidence. When the plugin is available, do not write Sage replays or Lean certificates yourself: brief the verifier, check what comes back, and commit it. The run is briefed by the writer, so it is a pre-review. The independent review on the PR still happens (see review-group-atoms).

## Before the first run on a machine

- The Codex plugin for Claude Code is installed (plugin `codex` from the `openai-codex` marketplace) and `/codex:setup` reports ready and logged in.
- The Codex CLI on the PATH is current: `npm install -g @openai/codex@latest`. An old CLI fails at once with `model_not_found` for the configured default model. The plugin keeps a background broker alive between runs, so after updating the CLI stop the `app-server-broker.mjs` process (or restart Claude Code), otherwise the old CLI keeps answering.
- Pass `--model gpt-6.3-astra` on every run, as below: without it Codex uses its configured default, which is another model. Leave `--effort` unset. To see which model ran, look for `"model"` in the session's log under `~/.codex/sessions/<yyyy>/<mm>/<dd>/`.

## Prepare the worktree

- Lean must compile without the network. A fresh worktree has no `lean/.lake/`. Give it its own copy of the packages of a checkout that has built the pinned Mathlib: `mkdir -p lean/.lake && cp -cR <that checkout>/lean/.lake/packages lean/.lake/packages`. On macOS such a copy takes a minute and almost no space. First check that both `lean/lake-manifest.json` files are the same. A link to the other checkout is enough for Mathlib alone, but the verifier may write only inside its worktree, so with a link it cannot compile a module of TauCeti or Hex. `lean/.lake/` is git-ignored.
- The verifier may use TauCeti and Hex beside Mathlib: [docs/agents/lean-libraries.md](../../../docs/agents/lean-libraries.md) has the rules. If you know a module that helps, compile it before the run with `python3 tools/lean_library.py <module>` and name it in the brief.
- Codex copies the repository's skills into an untracked `.agents/` directory in the worktree it runs in. Remove it after the run; never commit it.
- The shell is zsh on macOS. Quote a `rev:path` argument (`git show "$B:library/x"`): unquoted, `$B:l` is a history modifier and the path loses its first letter. `sed -i` needs an empty suffix (`sed -i '' …`), and fails silently into building the unedited file if a subagent forgets. Say both in any brief to a subagent that edits or builds.
- Sage must not write to the home directory, which the verifier's sandbox forbids. The brief tells it to set `DOT_SAGE` to `build/dot_sage` inside the worktree. `build/` is git-ignored.

## Brief the verifier

Copy [brief-template.md](brief-template.md) to a scratch file outside the repository and fill it in. One brief covers one connected family: a statement, its proofs, and any witness that goes with it.

- Name every atom by path. The verifier reads the files, so do not paste their bodies or your own reasons for thinking them right.
- Say exactly which finite cases the Sage replay should run and which hypotheses the Lean statement should carry. Leave out a step that cannot apply (a claim about infinite groups has no finite replay) and say so in the PR.
- Keep the write limits as the template has them. The verifier writes evidence files only and never edits atoms.

## Run

Call the plugin's companion script directly, in the background. A run takes several minutes, which is longer than the plugin's forwarding subagent waits in the foreground.

```sh
C=$(ls -d ~/.claude/plugins/cache/openai-codex/codex/*/scripts/codex-companion.mjs | sort -V | tail -1)
node "$C" task --write --fresh --model gpt-6.3-astra --cwd "$PWD" --prompt-file <absolute path of the brief>
```

- `--write` is required. A read-only run cannot compile Lean or save a script.
- The command prints the verifier's progress and ends with its report. `node "$C" status --cwd "$PWD"` lists jobs and `node "$C" result <job id> --cwd "$PWD"` prints a report again.
- While it runs, do not edit the files the verifier may write.
- For a re-check after you have fixed atoms, or to retry one failed step, write a short follow-up brief and use `--resume-last` in place of `--fresh`. The verifier keeps the context of the first run.

## Check what came back

The verifier's report is a claim, like any other agent's. Before you commit:

1. `git status --short` shows only the files the brief allowed. Revert anything else and note it in the PR.
2. Rerun the evidence yourself. The Sage script exits 0, its output equals the `output` in the JSON record, and its SHA-256 equals the recorded one. `cd lean && lake env lean <file>` exits 0, and the file has no `sorry` and no new axiom.
3. Read the Lean statement against the prose: same hypotheses, same conclusion. Read each `scope` text: a finite replay must not be described as testing the general statement, and no recorded command may contain a home-directory path.
4. Run the checks in AGENTS.md. Run a full `lake build` once the family is settled, since the verifier compiles only its own file.

Then act on the report. For each defect it names in your atoms, fix it yourself or record why it is not one. Copy the proposed `lean:` block onto the statement atom once you agree with its scope. Commit atoms and evidence together, with a message that says GPT-6.3 Astra produced the evidence through the plugin.

## In the PR

Add a section "GPT-6.3 Astra verification through the plugin, at `<sha>`" holding the report verbatim, what you changed in response, and what you reran yourself. Put any defect you did not accept among the judgment calls. Say that the independent review is still to come.

A cloud session has no plugin. There, leave the evidence to the reviewer and say so in the PR.
