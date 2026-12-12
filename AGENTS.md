# Instructions for agents working in this repo

Archē is an open mathematical library for long-term study. This repo is content as code: YAML checked by validators, by computer algebra and by Lean. Several agents work on it at once, from different tools, on one machine and in the cloud. This file is the shared contract. Claude Code reads it through `CLAUDE.md`; OpenAI Codex reads it directly.

## Which work are you doing?

| Work | Status | Where | Start by reading |
|---|---|---|---|
| Group theory atoms | Current | `library/` | [library/README.md](library/README.md), `schema/atom.schema.json`, the skill for your role (below) |
| Research reports | On assignment only | `docs/research/` | [docs/vision/vision-statement.md](docs/vision/vision-statement.md), then "Research assignments" below |
| Analysis and category theory graph | Frozen | `graph/`, `spec/`, `jobs/` | Do not write nodes, courses, viewpoints or the node schema. All jobs are retired. [docs/agents/older-model.md](docs/agents/older-model.md) keeps the old instructions for reference. |

Work only the ticket or task named in your prompt. If you were given none, ask the owner. Tickets are GitHub issues ([docs/agents/issue-tracker.md](docs/agents/issue-tracker.md), labels in [docs/agents/triage-labels.md](docs/agents/triage-labels.md)). The two standing trackers for group theory are issue 54 (authoring the blueprint gaps) and issue 71 (curating the inherited catalogue).

## Who does what

| Name | Runs in | Does |
|---|---|---|
| Fable | Claude Code, in the cloud or in a local worktree | Writes new draft atoms for one ticket and fixes them after review. |
| Astra, as verifier | OpenAI Codex running GPT-6.3 Astra (`--model gpt-6.3-astra`), called by a local Fable session through the Codex plugin for Claude Code | Gives the drafted atoms a first mathematical read and produces their evidence: the SageMath replay and the Lean certificate. Writes evidence files only, in Fable's worktree. |
| Sol, Astra, as reviewers | OpenAI Codex, in their own local worktrees | Curate the inherited catalogue (proof targets, prerequisites, citations) and review Fable's mathematics independently on the PR. |
| The owner | GitHub | Assigns tickets, samples the result, merges. Only the owner changes an atom's status away from `draft`. |

Verification is delegated to keep each model on the work it does most cheaply: Fable does not write Sage replays or Lean certificates when the plugin is available. A plugin run is briefed by the writer and happens before the PR, so it does not count as the independent review. That review still happens on the PR, by a session the writer did not brief. The verifier model is the owner's choice: GPT-6.3 Astra since 12 December 2026, Sol (the Codex default) before that, which is why earlier evidence records and assessments name Sol. New assessments name Astra as assessor.

The writer of a piece of mathematics never reviews it. A reviewer who wants changes either posts a review on the PR, headed with the reviewer's name and the commit reviewed ("Sol review of `<sha>`"), or publishes a corrected revision on `codex/revise-pr-<number>` and says in that PR what changed and why. All agents may post through the same GitHub account, so sign reviews and claims with your agent name.

Four things are different and none implies the next: the validators pass; a Sage, GAP or Lean check passed for a stated scope; another agent reviewed the mathematics; the owner accepted it. Say which of these happened. Do not write "verified" for a structural check.

## Proofs: two standing rules

The owner set these on 12 December 2026. They apply to every proof atom written from then on, and the proofs written earlier under the group theory completion spec are being brought up to them.

1. **Every proof has its own Lean certificate, and the certificate formalises that proof.** A proof atom carries a `lean` link to a declaration whose formal proof follows the atom's argument: the same decomposition, the same intermediate claims, the same key lemma at the same place. A certificate that reaches the statement by another route (a Mathlib theorem that already gives the result, a brute-force decision, a different induction) certifies the statement, not the proof, and does not meet this rule. A statement with three proofs needs three formal proofs. Results from Mathlib, and from the TauCeti and Hex Lean libraries, may be used for what the prose proof itself quotes or treats as known; cite the declaration used. Both are Lake dependencies of this project (`lean/lakefile.toml`), so a certificate may import the module it needs (`import TauCeti.GroupTheory.…`, `import HexPermGroup…`) beside Mathlib; name the declaration used in a comment. Nothing from them is compiled until a certificate imports it, and there is no prebuilt cache for them at our pin, so import the narrowest module and expect the first build to take a while. TauCeti is pinned to its last commit on our toolchain. Hex v0.12.0 targets an older Lean: at our pin `HexPermGroup.Build.Bounded`, `HexPermGroupTheory.Search` and `HexPermGroupTheory.Solvable` do not compile and the other Hex libraries are untested, so check that a Hex module builds before relying on it. Where a step cannot be formalised with what is available, the certificate stops there, the atom's `lean.scope` names the step and the reason, and the proof counts as not yet certified; never swap in another route silently. Mark such a link `partial: true`: the report then counts the proof as without a certificate.
2. **A prose proof is written for a person learning the subject.** It opens with the idea in a sentence or two, then proceeds in a small number of named steps, each saying what it shows and why that is needed. The step that carries the argument is marked and explained in full, with no "clearly" or "it is easy to see" at that point. Notation is introduced before it is used, each hypothesis is used visibly, and the proof ends by saying where each hypothesis entered. The named steps are recorded in the atom's `steps`, and the Lean certificate's structure matches them.

## One topic, one branch, one worktree, one PR

- Run `git fetch origin` and branch from `origin/main`. A local `main`, or the checkout you were started in, may be hundreds of commits behind.
- Branch names: `claude/issue-<number>-<slug>` for a ticket taken by Fable, `codex/<verb>-<topic>` for curation and tooling, `codex/revise-pr-<number>` for a reviewer's revision.
- Each branch gets its own worktree. Codex keeps them at `~/.codex/worktrees/<topic>/arche`. Claude Code keeps them under `.claude/worktrees/` in the checkout it was started in. Never edit files in another agent's worktree and never push to another agent's branch. The one exception is Sol called through the plugin, which writes the evidence files its brief names into the caller's worktree and nothing else. To change someone else's work, review it or revise it on your own branch.
- Claim the ticket before you write: comment on the issue with your agent name, branch and intended scope.
- Commit before you stop, even if unfinished, and push if the work should survive the session. Uncommitted files in a worktree are invisible to every other agent and are lost when the worktree is removed.
- Before asking for review, merge `origin/main` into your branch and rerun the checks. After the PR merges, remove the worktree and delete the branch.
- Keep PRs small: one connected family of atoms, or one cluster's curation pass.

## Where parallel work collides

Atoms are one ID per file under `library/atoms/<cluster>/`, and each atom owns its outgoing links, so two agents writing different atoms do not touch the same file. These shared files are where merges conflict:

- `library/clusters/*.json` (inventories and counts per cluster)
- `library/migration/target-status.json`, `pending-references.json`, `pending-technique-links.json`, `technique-link-decisions.json`, `crosswalk.json`
- `library/evidence/*.json`
- `library/README.md` and this file

Change them only as far as your ticket requires. After merging `origin/main`, do not resolve a count or ledger conflict by picking a side: recompute it from the atoms, then run `python3 tools/validate_atoms.py`, which checks each inventory against the catalogue. If your atom resolves a name another atom cites, update the pending ledgers in the same PR.

## Checks before you ask for review

```sh
python3 tools/validate_atoms.py            # atom schema, IDs, targets, cycles, ledgers; must exit 0
python3 tools/validate_atoms.py --report   # paste the changed cluster rows into the PR
python3 tools/validate.py                  # the frozen graph must still pass
python3 tools/gen_anchor_check.py --check
python3 -m pytest -q tests
(cd lean && lake exe cache get && lake build)   # when you add or change a Lean certificate; CI runs it anyway
```

Fix every error, and every warning your change introduced. Computational evidence goes in `library/evidence/replays/` with the command, tool version, result and the exact atom IDs it covers. Prefer local SageMath or GAP to a remote service.

## The PR

Open it as a draft against `main` and link the ticket. Put first every judgment call a reviewer should check: scope decisions, items split or merged, prerequisites you were unsure of, evidence gaps. Then the source blueprint item, the atom IDs, the commands you ran, and "Noticed, not changed" for problems outside your ticket.

Keep the owner's personal details out of everything public: files, commit messages, issues, PR text and briefs to other agents. That includes home-directory paths.

## Skills

Skills are plain Markdown under `.claude/skills/<name>/SKILL.md`. Claude Code loads them by name. From any other tool, open the file and follow it.

- [write-group-atoms](.claude/skills/write-group-atoms/SKILL.md): author or reconcile a ticketed blueprint claim as draft atoms.
- [write-technique-atoms](.claude/skills/write-technique-atoms/SKILL.md): write a reusable technique and its occurrences.
- [delegate-verification](.claude/skills/delegate-verification/SKILL.md): from Claude Code, hand the first read, the Sage replay and the Lean certificate to Astra through the Codex plugin, then check and commit what comes back.
- [review-group-atoms](.claude/skills/review-group-atoms/SKILL.md): review another agent's atoms, or curate inherited ones, independently.

## Research assignments

The research phase that began on 29 November 2026 still governs research work.

- Read `docs/vision/vision-statement.md` first. It says what is fixed, what is a hypothesis, which fields are in scope and how the research runs.
- Reports live in `docs/research/`. Each must meet the four criteria under "What every report must meet" in the vision statement.
- Leave the validators and tests passing.

## Vocabulary

[GLOSSARY.md](GLOSSARY.md) defines the terms of the frozen graph (node, knowledge point, viewpoint, job). The atom library's terms (atom, cluster, proof target, witness, technique, crosswalk) are defined in [library/README.md](library/README.md) and the atom schema. See [docs/agents/domain.md](docs/agents/domain.md).
