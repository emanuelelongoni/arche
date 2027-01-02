---
name: review-group-atoms
description: Independently review another agent's group theory atoms, or curate inherited ones (proof targets, prerequisites, citations). Use in Codex sessions, and for any agent asked to check mathematics it did not write.
---

Read AGENTS.md first. You review only mathematics you did not write. If a writer's session called you through the Codex plugin with a verification brief, follow that brief and its write limits; this skill is your standard for the mathematical read. A PR may already carry such a plugin report: treat it as the writer's evidence, replay it, and do not count it as your review. Work in your own worktree: check out the PR head detached, or branch `codex/revise-pr-<number>` from it if you will publish a revision. Leave the writer's worktree and branch alone.

## Review a writer's PR

Follow the path a reader would take. Start from the blueprint item or the consuming exercise named in the ticket and go to the exact statement, its proof, the prerequisites and the boundary witness.

* Statement. Check objects, quantifiers, hypotheses and conclusion against the blueprint item and against each caller. A finite case, one direction, or one part of a bundled claim needs its own ID.
* Proof. Rederive it yourself before reading the writer's justification. `proves` must name the statement the argument establishes, with nothing more and nothing less.
* Prerequisites, by [library/PREREQUISITES.md](../../../library/PREREQUISITES.md). Each `requires` sits on the atom that consumes it and has a specific reason. Look for a step that uses something unlisted. On a problem, keep what is needed to read it apart from what the solution uses.
* Witnesses. A witness satisfies every hypothesis of the refuted claim and violates its conclusion. A claimed least order needs a lower-bound argument, otherwise leave minimality open.
* Evidence. Replay the attached Sage, GAP and Lean checks yourself and record tool versions. State what each one covers: a finite computation supports the cases it ran, and a Lean declaration supports its own assumptions and conclusion, which you compare with the prose.
* Callers and ledgers. Check each retargeted citation still gets what it uses. Check the pending ledgers, target status and cluster inventories match the atoms.

Run the checks listed in AGENTS.md on the PR head merged with origin/main.

## Review an edit to atoms that exist

Run `python3 tools/lint_atom_edits.py --base <the PR's base branch>` on the PR's branch first. It compares each changed atom with its earlier version; its errors are findings, and the writer owes an answer in the PR to each of its review findings. Then read old against new (`git diff <base> -- <atom>`) for what no lint can judge, by the rules under "Editing an existing atom" in library/CONTRACT.md:

* Loss. Every reason, motivation and caveat of the earlier body is in the new one or in a named atom.
* Assertion. The atom asserts what it did; a changed assertion has a new ID or a recorded successor.
* Hypotheses. Each row is true of the step it names as that step now stands.
* Attribution. Each atom the body cites for an argument contains that argument: open it.
* Developments. Each development the lint lists still reads true: its prose, its checks' answers, its sidecar.
* Reasons. A part, prerequisite or relation reason says something only this atom could say.

## Report

Post a PR review headed "<your model and version> review of `<sha>`". Say first whether anything blocks merge. Number the required changes, each with the atom ID, what is wrong and what would settle it. Then list what you checked and found sound, and what you could not check. On re-review, head it "<your model and version> re-review of `<sha>`" and answer each earlier item.

Outside a plugin run, publish a revision instead when the fixes are yours to make: commit them on `codex/revise-pr-<number>`, open a PR that names the original, and describe each review decision. The writer's commits must stay ancestors of the result. The merge decision is the owner's. Statuses stay `draft`.

## Curate inherited atoms

For a cluster pass under the curation tracker, apply the same tests to extracted material. Match each proof to the hypotheses, quantifiers and conclusions it really establishes, and extract a separate statement when it proves less than its label. Record the prerequisites the particular argument uses. A citation inside a comparison or a historical note is a reference, never a prerequisite. Keep an unresolved name in the pending ledger with its callers; do not create an atom under a compound blueprint ID to make citations resolve. A gap that needs new mathematics goes to a writer's ticket.

Keep one cluster or one family per PR, and report the cluster's row from `python3 tools/validate_atoms.py --report` before and after.
