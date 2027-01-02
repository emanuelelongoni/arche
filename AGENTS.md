# Instructions for agents working in this repo

Archē is an open mathematical library for long-term study. This repo is content as code: YAML checked by validators, by computer algebra and by Lean. Several agents work on it at once, from different tools, on one machine and in the cloud. This file is the shared contract. Claude Code reads it through `CLAUDE.md`; OpenAI Codex reads it directly.

**Read the standing decisions first**: one short page with what the owner has decided, for every tool. It lives on the working branch, so read its newest version there, whichever branch you are on: `git fetch origin claude/inquiry-uniform-fibres && git show FETCH_HEAD:docs/decisions.md`.

What Archē is, and what the owner has ruled, is in [docs/vision/vision.md](docs/vision/vision.md); the plan is in [docs/vision/strategy.md](docs/vision/strategy.md). Where any other document disagrees with the vision, the vision wins.

## Which work are you doing?

| Work | Status | Where | Start by reading |
|---|---|---|---|
| Group theory atoms | Current | `library/atoms/` | [library/README.md](library/README.md), [library/CONTRACT.md](library/CONTRACT.md) (the form of a new or edited atom), the skill for your role (below) |
| Readings, called developments in IDs and paths (exposition built from atoms, with checks) | Current, by ticket | `library/developments/` | [library/developments/README.md](library/developments/README.md), which has its own rules for base branch, Lean and review |
| Pages that teach one atom | By ticket or task | `library/pages/`, drills in `library/drills/` | [library/pages/README.md](library/pages/README.md) |
| Findings from the live site (errors, slowness) | Each day, by the one thread that has this round | `web/` | [docs/agents/live-findings.md](docs/agents/live-findings.md) |
| Research reports | On assignment only | `docs/research/` | [docs/vision/vision-statement.md](docs/vision/vision-statement.md), then "Research assignments" below |
| Analysis and category theory graph | Frozen | `graph/`, `spec/`, `jobs/` | Do not write nodes, courses, viewpoints or the node schema. All jobs are retired. [docs/agents/older-model.md](docs/agents/older-model.md) keeps the old instructions for reference. |

Work only the ticket or task named in your prompt. If you were given none, ask the owner. Tickets are GitHub issues ([docs/agents/issue-tracker.md](docs/agents/issue-tracker.md), labels in [docs/agents/triage-labels.md](docs/agents/triage-labels.md)). The tracker for new families of atoms is issue 740; what is left of the older group theory plan is issue 120. Reading books into atoms is suspended (R5 of the vision).

## Who does what

| Role | Model | Runs in | Does |
|---|---|---|---|
| Writer | Opus 5.6 | Claude Code, in the cloud or in a local worktree | Writes new draft atoms for one ticket, and developments, and fixes them after review. |
| Verifier | Opus 5.6 | Subagents of the writer's session in Claude Code, local or in the cloud | Gives the drafted atoms a first mathematical read and produces their evidence: the SageMath replay and the Lean certificate. Writes evidence files only, in the writer's worktree. At most four at once on the owner's machine; in the cloud, as many as the machine carries. |
| Reviewer, and certifier in batches | GPT-6.3 Astra | OpenAI Codex, in cloud sessions started by the owner | Writes the missing Lean certificates in batches (since 25 December 2026). Curates the inherited catalogue (proof targets, prerequisites, citations) and reviews Opus 5.6's mathematics independently on the PR. |
| Editors' comments | Opus 5.6 sorts them and does the larger work, Sonnet 5.6 the smaller | Claude Code in the cloud, twice a day | Works on what editors write on the live site, by [docs/agents/editorial.md](docs/agents/editorial.md). |
| The owner | | GitHub | Assigns tickets, samples the result, and says yes to what goes online. Only the owner changes an atom's status away from `draft`. |

This table decides which model holds a role. The skills mostly name the role; where one names a model, it follows this table. Older tickets and documents say "Fable" for the writer and "Sol" for the verifier or reviewer: read them as the roles above.

**Sign with the model that ran, name and version**: "Opus 5.6", "GPT-6.3 Astra", "Fable 5.2", never "Opus", "Astra" or "Fable" alone. This holds for commits, claims, reviews and PR text, and for a subagent's work ("read by an Opus 5.6 subagent"). If you do not know which model you are, or which one a run used, say so. Leave signatures already written as they are.

**Three passes before any verification** (the owner, 1 January 2027): a reading is drafted, lifted by a second session and given to a third one for its spark. Astra verifies it only after that. The briefs, the checklist and the record are in [docs/quality](docs/quality/README.md).

Since 25 December 2026 the owner leaves missing Lean certificates, of old and new proofs, and the extensive reviews to GPT-6.3 Astra's batches, so that sessions here can give their time to ideas, designs and explanation. Where a piece of work cannot wait, Opus 5.6 subagents still write its Sage replay and its Lean certificate. A subagent is briefed by the writer, runs on the writer's model and works before the PR, so its reading does not count as the independent review. That review still happens on the PR, by a session the writer did not brief.

The writer of a piece of mathematics never reviews it. A reviewer who wants changes either posts a review on the PR, headed with the reviewer's name and the commit reviewed ("GPT-6.3 Astra review of `<sha>`"), or publishes a corrected revision on `codex/revise-pr-<number>` and says in that PR what changed and why. All agents may post through the same GitHub account, so sign reviews and claims as above.

**Astra works in batches only (the owner, 24 and 25 December 2026).** It certifies proofs and reviews texts. Do not ask for a review on a pull request, neither with `/astra` nor with `@codex review`, and that holds for code too. This ends when the owner says that the API credits work. Until then:

- What is merged into `claude/inquiry-uniform-fibres` or `main` enters the work for Astra by itself: proofs without a certificate, and readings, treatises, pages, inquiries, designs and drills, again if and only if their mathematics changes (next point). New atoms are reviewed only if someone asks: once your pull request is finished, run `python3 tools/astra.py want --pr <number>`.
- **Astra reviews a change if and only if it changes the mathematics** (the owner, 27 December 2026). Mathematics is every statement, hypothesis, proof step, example, number, question and answer, and every reason given for one. Design, tools that only show what the text says, repaired markup, and wording that leaves the meaning alone are not. Say it with the change: a raised reading with `mathematics-changed: no` in its front matter, anything else with `python3 tools/astra.py same --pr <number> <kind>:<id> … --why "<what changed, who compared>"`. If you are not sure, it changed. Without a word, a changed text is reviewed. A text that keeps the mathematics of one that Astra has not read still gets that reading.
- **How a text gets online** (the owner, 27 December 2026): certified, settled by Astra, read once for the house style by a session that did not write it, then by one of three routes, and only with the owner's yes for the release. Read [docs/releases/README.md](docs/releases/README.md) before you publish, ask the owner to read something, or answer one of their comments. Do not ask the owner to read a text that is not finished.
- Nothing unverified goes online (the owner, 25 December 2026). Say in the PR what has no certificate and that no independent review has happened yet. A pull request that waits for Astra stays open and is not a draft; Astra then takes it first.
- The owner starts the batches in Codex. Certificates arrive as pull requests from `codex/cert-…`, reviews as comments on the PR they concern, or on [issue 1242](https://github.com/emanuelelongoni/arche/issues/1242) if the text is merged already. For claims, replies, pauses or restarts, run `python3 tools/astra_work.py board --status` and follow [the review procedure](docs/agents/astra-reviews.md). Check each finding on your text before you act on it, and answer with `tools/astra_work.py answer`, so that Astra looks again.

How batches work, how a certificate is accepted, and the two ways that are switched off: [docs/agents/astra-reviews.md](docs/agents/astra-reviews.md).

Four things are different and none implies the next: the validators pass; a Sage, GAP or Lean check passed for a stated scope; another agent reviewed the mathematics; the owner accepted it. Say which of these happened. Do not write "verified" for a structural check.

## One topic, one branch, one worktree, one PR

- Run `git fetch origin` and branch from `origin/main`. A local `main`, or the checkout you were started in, may be hundreds of commits behind.
- Branch names: `claude/issue-<number>-<slug>` for a ticket taken in Claude Code, `codex/<verb>-<topic>` for curation and tooling, `codex/revise-pr-<number>` for a reviewer's revision.
- Each branch gets its own worktree. Codex keeps them at `~/.codex/worktrees/<topic>/arche`. Claude Code keeps them under `.claude/worktrees/` in the checkout it was started in. Never edit files in another agent's worktree and never push to another agent's branch. The one exception is the verifier, which writes the evidence files its brief names into the caller's worktree and nothing else. To change someone else's work, review it or revise it on your own branch.
- Before drafting a reading, run `python3 tools/begun.py <inquiry> --id <reading-ID>`. Check the entry and the ID together because two writers can choose different IDs. Inspect each hit (exit 1) and stop on any gap (exit 2 if there are no hits). A complete scan with no hit (exit 0) reserves nothing. Agree on one writer and open a draft early.
- Claim the ticket before you write: comment on the issue with your model's name and version, branch and intended scope.
- Commit before you stop, even if unfinished, and push if the work should survive the session. Uncommitted files in a worktree are invisible to every other agent and are lost when the worktree is removed.
- Before asking for review, merge `origin/main` into your branch and rerun the checks. After the PR merges, remove the worktree and delete the branch.
- Keep PRs small: one connected family of atoms, or one cluster's curation pass.

## Where parallel work collides

Atoms are one ID per file under `library/atoms/<cluster>/`, and each atom owns its outgoing links, so two agents writing different atoms do not touch the same file. These shared files are where merges conflict:

- `library/clusters/*.json` (inventories and counts per cluster)
- `library/migration/target-status.json`, `pending-references.json`, `pending-technique-links.json`, `crosswalk.json`
- `library/evidence/*.json`
- `lean/Arche/Lessons.lean` and `lean/Arche/Developments.lean` (import lists: on a conflict keep every line)
- `library/index/RG/` and the other book indexes (generated: on a conflict or a failing index test, run `python3 tools/book_index.py --write`)
- `library/README.md` and this file

Change them only as far as your ticket requires. After merging `origin/main`, do not resolve a count or ledger conflict by picking a side: recompute it from the atoms, then run `python3 tools/validate_atoms.py`, which checks each inventory against the catalogue. If your atom resolves a name another atom cites, update the pending ledgers in the same PR.

## Checks before you ask for review

```sh
python3 tools/check.py                     # --base origin/claude/inquiry-uniform-fibres for a pull request into that branch
python3 tools/validate_atoms.py --report   # paste the changed cluster rows into the PR
python3 tools/lint_atom_edits.py --base <base>   # each atom you changed against its earlier version; paste the table into the PR
```

**GitHub checks no pull request and no merge** (the owner, 26 December 2026): its minutes are billed in a private repository, so the session that makes a change does the work. `tools/check.py` runs what the change can affect and nothing else:

- the validators and linters on the whole library, about half a minute;
- the Python tests that [`tools/affected_tests.py`](tools/affected_tests.py) selects, often none;
- Lean: the modules you changed, those that import them, those your atoms name, and each declaration named there;
- for a change in `web/`, the types, tests and build of the site, and every page of it.

Before a merge:

1. Merge the newest base branch into yours and commit. The result of the merge is what must pass.
2. Push and open the pull request, then run `python3 tools/check.py --record` (with `--base` as above). It must end with 0 failed. `--record` writes the commit and the result into the description of the open pull request, as "Checks in the session". Whoever merges compares that commit with the newest one, and runs the command if they differ or the line is missing.
3. Do not wait for a check from GitHub: none will come.

**Say what it rests on** (the owner, 28 December 2026). New content without its prerequisites fails `tools/check.py`: an entry without `requires`, a designed reading without `needs`, and an inquiry in chapters, treatise, subject page, arc, atlas page or story without its file in `library/requires/`. Where each list stands and what counts is in [library/requires/README.md](library/requires/README.md). If you certify a proof, compare what it uses with the entry's list.

While you work, `--only content`, `tests`, `lean` or `web` runs one part. Do not run the full Python suite as a routine: it mostly retests content you did not touch. The safety net on GitHub ([`validate.yml`](.github/workflows/validate.yml)) builds all of Lean and runs the full suite on `main`, Monday and Thursday night. If it fails after a merge of yours, the fix is yours. Lean is not ready in a fresh cloud checkout until `bash tools/cloud_lean.sh` has run.

Certificates may use TauCeti, Hex and Foundation beside Mathlib, and since 28 December 2026 any other library that passes the check for cheating. Search them and our own files with `tools/lean_search.py`, and share lemmas instead of copying them: [docs/agents/lean-libraries.md](docs/agents/lean-libraries.md) says for what and how. A fresh worktree has no Mathlib. Copy the packages of a checkout that has built it, as [delegate-verification](.claude/skills/delegate-verification/SKILL.md) describes under "Prepare the worktree"; `lake exe cache get` downloads it again and has taken twenty minutes. `python3 tools/show_atom.py <id>` prints an atom, its body, or where it is cited. `git config core.hooksPath .githooks` makes each commit refuse conflict markers and home-directory paths; `tools/check.py` looks for them too. The atom validator also refuses `§` where a LaTeX backslash was lost (`§subseteq`), and `tools/unseen.py` a control character in any file of `library/`: in a double-quoted string `"\frac"` is a form feed and `rac`, so write `"\\frac"`.

Fix every error, and every warning your change introduced. Computational evidence goes in `library/evidence/replays/` with the command, tool version, result and the exact atom IDs it covers. Prefer local SageMath or GAP to a remote service.

## The PR

Open it as a draft against `main` and link the ticket. Put first every judgment call a reviewer should check: scope decisions, items split or merged, prerequisites you were unsure of, evidence gaps. Then the source blueprint item, the atom IDs, the commands you ran, and "Noticed, not changed" for problems outside your ticket.

Keep the owner's personal details out of everything public: files, commit messages, issues, PR text and briefs to other agents. That includes home-directory paths.

## Code Review Rules

These rules are for every reviewer. Astra reports every finding, not only P0 and P1. In this library a false sentence does the harm that a crash does elsewhere, so rank by what the reader would come to believe, not by whether anything stops working.

### Mathematics (`library/`, `docs/proposals/`)

- P1: any mathematical sentence that is false or claims more than is proved, wherever it stands: a statement, a proof step, an explanation, a margin note, a caption, a takeaway. Most errors found so far were in the prose around correct theorems, not in the theorems. Rederive each statement, proof step and answer before you read the reason given for it, and try it on the trivial group, equal subgroups, the empty set, an infinite group and a non-abelian one, or the like in the subject at hand.
- P1: a missing hypothesis (finite, proper, non-empty, distinct, normal in which group), "is not" where only "need not be" was shown, one direction given for an equivalence, an invalid reason for a true conclusion, or a step that uses what the page neither states, links nor assumes.
- P1: a question whose key is wrong or incomplete, or that has another answer under a second honest reading. Work it out before you open the key.
- P1: a prerequisite or citation that does not contain what is taken from it. Open the atom.
- In each finding give the file, the ID, the sentence, a concrete counterexample or the failing step, and a replacement. Report every instance, and read every changed file to its end.
- Leave out taste in wording, and anything the validators check.

### Lean and computed evidence (`lean/`, `library/evidence/`)

- P1: a Lean theorem that says less than, or something other than, the claim that cites it: a special case, an added assumption, hypotheses that cannot all hold, a changed definition. Compare it with the prose, and check that `scope` admits what is left out. That it compiles is for `tools/check.py`, whose result the pull request shows.
- P1: `sorry`, `native_decide` or a new axiom behind a claim presented as proved.

### Code (`web/`, `tools/`)

- P0: anything that can lose, overwrite or show to someone else what a reader has written. Answers are kept under their names, so renaming a `:::write` or the key of a stored answer loses them.
- P1: text that a reader typed, LaTeX included, reaching the page as HTML without being escaped or sanitised.
- P1: a validator, test or linter made weaker so that content passes, unless the pull request says so and why.

## Skills

Skills are plain Markdown under `.claude/skills/<name>/SKILL.md`. Claude Code loads them by name. From any other tool, open the file and follow it.

- [write-group-atoms](.claude/skills/write-group-atoms/SKILL.md): author or reconcile a ticketed blueprint claim as draft atoms.
- [write-technique-atoms](.claude/skills/write-technique-atoms/SKILL.md): write a reusable technique and its occurrences.
- [delegate-verification](.claude/skills/delegate-verification/SKILL.md): from Claude Code, hand the first read, the Sage replay and the Lean certificate to the verifier (an Opus 5.6 subagent), then check and commit what comes back.
- [review-group-atoms](.claude/skills/review-group-atoms/SKILL.md): review another agent's atoms, or curate inherited ones, independently.

## Research assignments

The research phase that began on 29 November 2026 still governs research work.

- Read `docs/vision/vision-statement.md` first. It says which fields are in scope and how the research runs. Its account of what Archē is has been replaced by `docs/vision/vision.md`.
- Reports live in `docs/research/`. Each must meet the four criteria under "What every report must meet" in the vision statement.
- Leave the validators and tests passing.

## Vocabulary

[GLOSSARY.md](GLOSSARY.md) defines the terms of the frozen graph (node, knowledge point, viewpoint, job). The atom library's terms (atom, cluster, proof target, witness, technique, crosswalk) are defined in [library/README.md](library/README.md) and the atom schema. See [docs/agents/domain.md](docs/agents/domain.md).
