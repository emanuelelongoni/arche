@AGENTS.md

## Claude Code only

- The instructions above are imported from [AGENTS.md](AGENTS.md), which Codex and other tools read directly. Change shared rules there, not here.
- On group theory tickets you are the writer (Opus 5.6; sign with the model you run on): load the `write-group-atoms` skill (and `write-technique-atoms` for technique work). GPT-6.3 Astra reviews your mathematics, so hand off as that skill describes and do not review your own atoms.
- In a local session, do not write Sage replays or Lean certificates yourself. Load the `delegate-verification` skill and have GPT-6.3 Astra produce them through the Codex plugin, then check what comes back before you commit it.
- A cloud session starts on a branch with a generated name. Keep it, and name the ticket in the PR title and in your claim comment.
- A local session should work in its own worktree under `.claude/worktrees/`, started from `origin/main`.
