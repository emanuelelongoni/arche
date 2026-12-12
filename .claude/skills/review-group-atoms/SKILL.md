---
name: review-group-atoms
description: Independently review another agent's group theory atoms, or curate inherited ones (proof targets, prerequisites, citations). Use for Sol and Astra sessions in Codex, and for any agent asked to check mathematics it did not write.
---

Read AGENTS.md first. You review only mathematics you did not write. If a Fable session called you through the Codex plugin with a verification brief, follow that brief and its write limits; this skill is your standard for the mathematical read. A PR may already carry such a plugin report: treat it as the writer's evidence, replay it, and do not count it as your review. Work in your own worktree: check out the PR head detached, or branch `codex/revise-pr-<number>` from it if you will publish a revision. Leave the writer's worktree and branch alone.

## Review a writer's PR

Follow the path a reader would take. Start from the blueprint item or the consuming exercise named in the ticket and go to the exact statement, its proof, the prerequisites and the boundary witness.

* Statement. Check objects, quantifiers, hypotheses and conclusion against the blueprint item and against each caller. A finite case, one direction, or one part of a bundled claim needs its own ID.
* Proof. Rederive it yourself before reading the writer's justification. `proves` must name the statement the argument establishes, with nothing more and nothing less.
* Proof and its certificate. Every proof atom needs a `lean` link to a formal proof that follows the atom's own argument, step for step; open the declaration and compare its structure with the atom's `steps`. A formal proof by another route certifies the statement only and is a required change on the proof. Check the scope names every step left out.
* Readability. Read each prose proof as a learner who knows only its prerequisites: the idea is stated first, the steps are named, the core step is explained in full, and nothing is used before it is introduced. A proof that is correct but hard to follow is a required change.
* Prerequisites. Each `requires` sits on the atom that consumes it and has a specific reason. Look for a step that uses something unlisted. On a problem, keep what is needed to read it apart from what the solution uses. A `prerequisite_assessment` claims the list is complete: check that claim, and check the `reason` when the list is empty.
* Witnesses. A witness satisfies every hypothesis of the refuted claim and violates its conclusion. A claimed least order needs a lower-bound argument, otherwise leave minimality open.
* Evidence. Replay the attached Sage, GAP and Lean checks yourself and record tool versions. State what each one covers: a finite computation supports the cases it ran, and a Lean declaration supports its own assumptions and conclusion, which you compare with the prose. Check each statement's `evidence_assessment` against what is attached: `certified` needs a matching declaration, `replayed` a replay record that lists the atom, and the other two a reason that holds.
* Callers and ledgers. Check each retargeted citation still gets what it uses. Check the pending ledgers, target status and cluster inventories match the atoms.

Run the checks listed in AGENTS.md on the PR head merged with origin/main.

## Report

Post a PR review headed "<your name> review of `<sha>`". Say first whether anything blocks merge. Number the required changes, each with the atom ID, what is wrong and what would settle it. Then list what you checked and found sound, and what you could not check. On re-review, head it "<your name> re-review of `<sha>`" and answer each earlier item.

Outside a plugin run, publish a revision instead when the fixes are yours to make: commit them on `codex/revise-pr-<number>`, open a PR that names the original, and describe each review decision. The writer's commits must stay ancestors of the result. The merge decision is the owner's. Statuses stay `draft`.

## Curate inherited atoms

For a cluster pass under the curation tracker, apply the same tests to extracted material. Match each proof to the hypotheses, quantifiers and conclusions it really establishes, and extract a separate statement when it proves less than its label. Record the prerequisites the particular argument uses. When you have assessed an atom's prerequisites and the list is complete, add `prerequisite_assessment` with your agent name as `assessor`, and a `reason` when the list is empty. When you have decided a statement's evidence, add `evidence_assessment` with `value` one of `certified`, `replayed`, `not-formalised`, `not-machine-checkable`, your name as `assessor`, and a `reason` for the last two. The library guide describes both records. A citation inside a comparison or a historical note is a reference, never a prerequisite. Keep an unresolved name in the pending ledger with its callers; do not create an atom under a compound blueprint ID to make citations resolve. A gap that needs new mathematics goes to a writer's ticket.

Keep one cluster or one family per PR, and report the cluster's rows from `python3 tools/validate_atoms.py --report`, including its Completeness rows, before and after. To triage a blueprint item printed by `python3 tools/blueprint_candidates.py`, record its outcome in migration/target-status.json; the tool then stops printing it.
