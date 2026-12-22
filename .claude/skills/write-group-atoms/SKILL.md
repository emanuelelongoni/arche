---
name: write-group-atoms
description: Author or reconcile a ticketed group theory blueprint claim as linked draft Archē atoms. Use for writing sessions in Claude Code, in the cloud or in a local worktree.
---

## Pick the mathematical target

Read AGENTS.md for the branch, worktree and review rules shared with the Codex agents. Read the assigned child issue, its parent spec, the library guide and the atom schema. Fetch and start a fresh topic branch at current origin/main, in its own worktree when working locally. One writer owns one unassigned, unblocked ticket and opens one PR against main. Record the ticket claim on the issue, signed with your model's name and version, before writing. A dependant starts after its required atoms land. For independent clusters use sibling branches.

Find the cluster scope and named item in library/migration/source/blueprint and the available plans under library/migration/source/groups. Search atom IDs, bodies, hypotheses, cross-cluster equivalents and migration/crosswalk.json. Check the planned target ledger too. That ledger enumerates cited gaps only. An absent spelling can denote existing mathematics. Compare the actual assertions and proof methods. Record the blueprint item, existing IDs and exact uncovered conclusion in the PR. If fully covered, give the issue the matching IDs and evidence and request the reviewer's coverage decision.

Run `python3 tools/blueprint_candidates.py --cluster permutations` (or omit the filter for all clusters). The output covers named anchors in all 18 clusters and named statements, false claims and proof methods in the 11 detailed blueprint files. It lists ID mismatches for inspection. Check unnumbered examples, exercise themes, individual cluster plans and the scope of matching IDs by reading them. A matching ID can still conceal a missing argument. Keep private must-cover material out of public branches.

## Write the atoms

Every new atom, and every atom you edit for a development, follows library/CONTRACT.md: title, gist, a body that stands alone with tagged references, named parts, and for a proof its steps, hypotheses and technique spans. Read it before writing. Editing an atom that exists has its own rules there, under "Editing an existing atom": follow them, and run `python3 tools/lint_atom_edits.py --base <your base branch>` before the pull request.

Use one YAML file per ID under library/atoms/<cluster>. Start with the smallest connected family that fulfils the ticket. Read the general, index and finite orbit–stabiliser records and their proofs for worked examples. Follow the schema for required fields, including status draft, references and source.path. Cite the real repository blueprint or plan in source.path for new work. Give a line span only when it locates the actual source passage. Describe original arguments and their justification in the review handoff.

* State the objects, quantifiers, hypotheses and conclusion independently of lesson order. Give a restricted result its own ID when its scope differs. A proof names its exact statement in proves. Give each genuinely different argument its own proof. A comparison names the relevant proofs and explains what each establishes or assumes.
* Record each indispensable prerequisite on the atom that consumes it, with the capability and a reason. Method-specific dependencies belong on the proof. A mention goes in references. State a mathematical reason for each outgoing relation and use a relation type accepted by the schema.
* Reuse objects and techniques across clusters. Give a failed implication its own refuted claim and a witness that satisfies the hypotheses and violates the conclusion. Separate problems from solutions. Keep historical verification notes in evidence or the PR.
* Resolve incoming citations when the ticket supplies their exact target. Update the live unresolved-reference and technique ledgers to match, including resolved catalogue-instance edges where applicable. Preserve original migration crosswalks, blueprint plans and historical evidence. Explain changed target status in the PR. For technique work load write-technique-atoms.
* Check disputed conventions, boundary cases and examples. In a local session, load delegate-verification and have the verifier produce the SageMath replay and the Lean certificate through the Codex plugin; in a cloud session, leave them to the reviewer and say so. Either way the PR retains the actual command, version, result and exact atoms checked. Give a curated Lean link only for a declaration whose assumptions and conclusion match. Build the pinned Lean project when adding or changing certificates. Record evidence gaps explicitly.

## Hand off to the reviewer

Run `python3 tools/validate_atoms.py --report`, `python3 tools/validate.py`, and `python3 tools/affected_tests.py --run` (the tests that name a file you changed; not the full suite, which CI runs). Include the diff in coverage, source item, atom IDs, proof scope, prerequisites, counterexamples, commands and outstanding uncertainties in the draft PR. Link the ticket. The reviewer independently checks the argument and attached evidence. The writer writes and fixes the draft. The review decision belongs to the reviewer. Keep all atom statuses draft under the current schema.

A review arrives as a PR review headed with the reviewer's name and the commit reviewed, or as a reviewer's revision on codex/revise-pr-<number>. Answer a review item by item in the PR description, say where you departed from its wording and why, and push fixes to your own branch. When a revision supersedes your PR, check that your commits are ancestors of main before the branch is deleted. Merge origin/main and recompute the shared ledgers and cluster inventories before each request for re-review.
