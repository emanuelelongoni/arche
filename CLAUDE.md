# Instructions for agents working in this repo

## Research phase: read this first

Since 29 November 2026 the project is in a research phase. Until this notice is removed, it overrides the rest of this file wherever the two disagree.

- **Do not take a job.** All jobs are retired (`jobs/retired/`). Do not write or edit nodes, courses, viewpoints, the schema or the site.
- **Read `docs/vision/vision-statement.md` before anything else.** It says what is fixed, what is a hypothesis, which fields are in scope, and how the research runs.
- **Work only the research task named in your prompt or ticket.** If you were given none, ask the owner what they want.
- **Research reports live in `docs/research/`.** Each must meet the four criteria under "What every report must meet" in the vision statement.
- **Keep the owner's personal details out of everything public:** files, issues, pull request text and briefs to other agents.
- Still run `python3 tools/validate.py` and `python3 -m pytest -q tests` before you commit, and leave both passing.

### Test lessons: the owner's ruling of 4 December 2026

On 4 December 2026 the owner stopped the research loop after the second synthesis and ruled that the next step is to design and test new approaches directly, starting with many test lessons written in depth. Where this ruling and the notice above disagree, this ruling wins.

- **Test lessons may be written, and only under `lessons/`.** Still do not write or edit `graph/`, courses, viewpoints, the schema or `site/`.
- **Read `lessons/FORMAT.md` in full before writing or checking a lesson.** It sets the units, the ids, the sections, the exercises and what may be claimed about checking.
- **If you were started with a cluster brief, write only inside that cluster's directory.** Shared files under `lessons/` belong to the orchestrating session; put requests in your cluster's `proposals.yaml`.
- **Everything is written in Archē's own words.** Copy no text from any book, notes or website, and never commit a book, a PDF or an extract from one.
- **Models, from 9 December 2026.** Writers and fixers of lessons run on Fable 5.2 at medium effort (`model: "fable"`, `effort: "medium"`). Attackers and second attackers run on Opus 5.5 at medium effort (`model: "opus"`, `effort: "medium"`) and recompute every concrete claim with a computer algebra system (GAP via `pip install passagemath-gap`, and sympy). The details are in `lessons/briefs/cluster-session.md` under "Models and checking".
- Before every commit run `python3 tools/check_lessons.py --run-checks` as well as the two commands above, and leave all three passing.

The sections below describe the older model. They stay for reference.

## The older model

This repo holds the knowledge graph of Archē (arche.academy), an open-source learning platform for "monk-mathematicians". It is content as code: YAML files checked by validators and by Lean. You will usually be running unattended on a scheduled task. A human reviews your pull request later with a small daily budget, so make PRs small and easy to review.

## Before anything else

1. Read `spec/SCHEMA.md` (the data model) and `spec/STYLE.md` (how to write content). They override anything you remember about other knowledge graphs. Use the terms as [`GLOSSARY.md`](GLOSSARY.md) defines them.
2. Run `python3 tools/validate.py` and confirm it passes on `main` before you change anything. If it doesn't, stop and open an issue instead of a PR.

## How to pick work

- Take the lowest-numbered job in `jobs/open/` with `status: open` whose `depends_on` jobs are all `done`, or the job named in your task prompt.
- Set `status: claimed` and `claimed_by` in the job file as the first commit on your branch (`job/<id>`).
- Do only what the job's scope says. If you find other problems, list them in the PR description under "Noticed, not changed".

## Writing nodes

- One node per file at `graph/nodes/<course-id>/<node-id>.yaml`. To write many nodes, author them as one multi-document YAML file under `authoring/` and run `python3 tools/split_bundle.py authoring/<file>.yaml`, which writes the individual files. Then delete the bundle.
- Use the gold-standard slice as your model of quality and density: `graph/nodes/ib-topological-spaces/` and `graph/nodes/ib-analysis-ii/`.
- Every `requires` edge needs a specific `reason`. Every anchor must exist in the pinned Mathlib: check with the lean-lsp-mcp server if it's configured, otherwise search the Mathlib source at the commit in `lean/lakefile.toml`.
- New nodes are `status: draft`. Never set `status: reviewed`; only a human does that.
- Don't edit a node with `status: reviewed` unless the job explicitly lists it.

## Checks before opening a PR

```sh
python3 tools/validate.py              # must exit 0
python3 -m pytest -q tests             # validator and planner tests; must pass
python3 tools/validate.py --report     # paste the coverage lines for your course into the PR
python3 tools/gen_anchor_check.py      # regenerates lean/Arche/Anchors.lean
(cd lean && lake build)                # if Lean is available; CI runs it anyway
```

Fix every error, and fix the warnings your change introduced.

The website (`site/`) is generated from `graph/` at build time. Never edit `site/` to change content; change the graph.

## The PR

- Title: `<job id>: <job title>`.
- Description: what you did; the coverage lines for the course; every judgment call a reviewer should check, listed first (edges you were unsure of, items you split or merged, anchors you couldn't find); "Noticed, not changed".
- Move the job file to `jobs/done/` only when the PR is merged. In your PR, set it to `status: in-review` with `pr:` set.

## Agent skills

### Issue tracker

Issues live in GitHub Issues for `emanuelelongoni/arche` (via the `gh` CLI). See `docs/agents/issue-tracker.md`.

### Triage labels

Default vocabulary: `needs-triage`, `needs-info`, `ready-for-agent`, `ready-for-human`, `wontfix`. See `docs/agents/triage-labels.md`.

### Domain docs

Single-context: one [`GLOSSARY.md`](GLOSSARY.md) and `docs/adr/` at the repo root. See `docs/agents/domain.md`.
