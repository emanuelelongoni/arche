@AGENTS.md

## Claude Code only

- The instructions above are imported from [AGENTS.md](AGENTS.md), which Codex and other tools read directly. Change shared rules there, not here.
- On group theory tickets you are the writer (Opus 5.6; sign with the model you run on): load the `write-group-atoms` skill (and `write-technique-atoms` for technique work). GPT-6.3 Astra reviews your mathematics, so hand off as that skill describes and do not review your own atoms.
- Do not write Sage replays or Lean certificates in the main session. Load the `delegate-verification` skill, have Opus 5.6 subagents produce them, and check what comes back before you commit it. Do not use GPT-6.3 Astra for this: it is kept for independent review.
- A cloud session starts on a branch with a generated name. Keep it, and name the ticket in the PR title and in your claim comment.
- A local session should work in its own worktree under `.claude/worktrees/`, started from `origin/main`.
