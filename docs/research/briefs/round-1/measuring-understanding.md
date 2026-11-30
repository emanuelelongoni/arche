You are an unattended report session in the first research wave of the Archē repository. Nobody will answer questions while you run: decide, record your decisions in the report, and carry on. Your one job is the report described below.

## Where you work

- Repository: `emanuelelongoni/arche`, checked out at `research/wave-1` (the research branch). Work on your own branch, `research/measuring-understanding`, cut from `research/wave-1`. Create it if you are not already on it: `git checkout -b research/measuring-understanding` (or `git checkout research/measuring-understanding` if it exists on the remote, in which case read its file first and continue from the state block in it).
- Your one file: `docs/research/measuring-understanding.md`. Create it and change nothing else in the repository: no other report, not the index (`docs/research/README.md`), not the vision statement, not settings, not tooling.
- Push to `research/measuring-understanding` only: `git push -u origin research/measuring-understanding` (retry network errors up to four times with backoff). Never push to `research/wave-1`, `main` or any other branch.

## Read first

1. `CLAUDE.md` (the research-phase notice at the top applies to you).
2. `docs/vision/vision-statement.md`, all of it. It says what is fixed, what is a hypothesis (H1 to H27, and the nine proposals listed as not yet ruled on; the case study numbers those P1 to P9 in the statement's order, defined in its section 1.2, and you should use the same numbers), what is in scope (the inclusion test), and "What every report must meet". Where anything here disagrees with that file, the file wins.
3. `docs/research/README.md` (the index), then the parts of the two pilot reports that bear on you:
   - `docs/research/case-study-finite-products-compact.md`: its summary, section 5.1 (how to read the list of decisions that could not be made), and every question listed for field G in the index by field in section 5.14 (read each of those entries in sections 5.2 to 5.13), plus findings F1 to F13 in section 4 for context.
   - `docs/research/scouting.md`: section 1 (summary), sections 3.1.11, 3.1.15 to 3.1.20 and 3.2. Treat its summaries as leads to re-read, not as findings.

## Your ticket

This is the full text of ticket #20, including the section the scouting report appended, which the owner approved and which is part of "What to build":

<ticket number="20" title="Survey: measuring understanding (field G)">
## Parent

Spec: research foundation, wave 1 (emanuelelongoni/arche#8)

## What to build

A survey of field G in the vision statement: measuring understanding, which covers learner models, exercise design at every level, and judging written proofs.

Two parts of this field have their own reports: judging written proofs (emanuelelongoni/arche#12) and exercises at every level (emanuelelongoni/arche#13). This survey covers the rest of the field, chiefly how a learner's knowledge is modelled and estimated, and points to those two reports where they take over.

The report says what this field knows that bears on Archē's aim of deep, lifelong understanding of an extensive part of mathematics. If the field is too large for one session's work, the report says what it left out and proposes follow-ups instead of growing.

## Acceptance criteria

- [ ] The report says what the field knows that bears on Archē's aim, and what each finding means for Archē.
- [ ] It keeps only what passes the inclusion test: findings that could change what is taught, in what units, how it is practised, how understanding is measured, or how the library is made and trusted.
- [ ] It answers the first case study's questions wherever the field bears on them.
- [ ] It says what it left out, and proposes follow-ups.
- [ ] It opens with a summary of at most one page for the owner: the findings, what each means for Archē, the confidence held, what stays unknown, and ideas that had not been considered.
- [ ] Every claim is tied to a source, with a note of what was read in full and what only as an abstract or summary. A source that matters and could not be read is flagged.
- [ ] Evidence is graded by kind (controlled study, observation, expert testimony, our own inference) and by who was studied (school pupils, undergraduates, mathematicians).
- [ ] A second agent has tried to show each finding wrong, overstated or unsupported, and the report answers its objections.
- [ ] Findings name the hypotheses they bear on by number, and say plainly where the evidence goes against one.
- [ ] The report is one file on its own branch, and nothing else in the repository changes.
- [ ] No personal detail of the owner appears.

This ticket is closed when its first report is merged into the research branch. A synthesis that sends it a follow-up question reopens it with a comment.

## Blocked by

- emanuelelongoni/arche#10
- emanuelelongoni/arche#11

## Added by the scouting report (emanuelelongoni/arche#10)

Copied here at the owner's request on 30 November 2026. The scouting report (`docs/research/scouting.md` on `research/wave-1`) found topics that a report written from this ticket's wording would probably pass over. Treat the sentences below as part of "What to build". The section of the scouting report each comes from is given in brackets; read that section for the evidence and its limits, and treat the scouting report's summaries as leads to re-read, not as findings.

- (from 3.1.11) Cover judging understanding by follow-up questions that depend on the learner's last answer (oral examination, the defence of a written solution), not only finished written proofs, and say what such questioning catches that written work misses (H22).
- (from 3.1.15) Treat the learner's own judgment as a candidate source of evidence: say what weight a self-report may carry in the profile (H22, H21), using the metacomprehension literature and the literature on self-evaluation of ability against performance (start from Zell and Krizan 2014); say whether 'statement fully intelligible' in H15 can be self-judged or must follow a produced explanation, separating relative from absolute accuracy; and state that neither has been measured for proofs. (Open-learner-model and confidence-testing work was seen as search snippets only and may add nothing.)
- (from 3.1.16) Treat H22 as an interpretation to be argued, not assumed: write out the chain from observed work, to the judgement of that work, to the unit, to later retention, to the engine's decision (Kane; evidence-centred design), and say in what form each profile claim can be defended (a number, an ordered level, or a dated record, with "no evidence" as a state), including the disputed question of whether such attributes are quantities (Michell; Borsboom and Mellenbergh's reply).
- (from 3.1.17) State a sampling rule for the profile (how many varied tasks, on how many occasions, before anything is claimed), using generalizability theory and its task-sampling literature, and say separately what holds for a claim about one unit and for a claim about an area. Read case specificity and progress testing in health-professions assessment as instances whose evidence comes from examined trainees and reaches this audience only by inference.
- (from 3.1.18) Ask whether the connections a learner holds between units can be measured directly (concept-map scoring, relatedness ratings scaled into networks, sorting by underlying idea); say whether any link-level measure adds validity beyond unit-level mastery, captures a stated reason or only association, depends on whose reference structure is used, and can be probed locally in a library of thousands of units; and compare this with inferring a connection from ordinary work on tasks that need both units. This bears on what evidence H17's record can rest on.
- (from 3.1.19; written for the design question on exercises, copied here) Under exercise forms that need no judging, cover classification, matching and sorting trials as practice and as measurement (leads, of which only the first was read: Kellman, Massey and Son 2010, read in part; Rau 2015, abstract only; problem-sorting tasks, source to be found). Say whether controlled evidence shows such trials transfer to producing mathematics or track understanding in adults at proof level, and report what evidence there is for or against using response time in a mastery rule; do not assume either answer.
- (from 3.1.20; written for the design question on exercises, copied here) Search the computing-education venues (SIGCSE, ICER, ITiCSE, ACM Transactions on Computing Education) for controlled studies of machine-marked scrambled-line tasks (Parsons problems, Proof Blocks) used as practice for writing; say for each study whether learning was measured and who was studied.
- (from 3.2.13; written for the design question on exercises, copied here) Include exercises that convert one representation of an object into another; many need no judging.

**Provisional notes** (scouting report section 3.2; these rest on one scout's notes, so weigh them accordingly):

- (3.2.4) Note for G: do not assume the library unit is the measurement unit; report how grain size is chosen and tested. The central sources were recalled, not opened.
- (3.2.10) One caution for G: comparative judgement ranks pieces of work against each other, which sits awkwardly with the proposal that nothing compares learners.
- (3.2.19) Note for G: read the 2019 review of learned against theory-driven sequencing in full.

**On learners without a teacher or partner** (scouting report section 2, addition R, now emanuelelongoni/arche#33):

- The hypotheses assume a learner with no teacher or partner. Report what the person opposite the learner does in your material, and whether anything stands in for them. Leave the ruling to #33; the synthesis will collect what you find.
</ticket>

The ticket's lines about closing, reopening and blocking are for the orchestrating session; you do not touch tickets.

## What the report must contain

The report's title is "Field G report". Write in plain English with short sentences, define each technical term at first use, and follow the conventions of the two pilot reports where they help (labels after each finding in square brackets giving kind of evidence, who was studied, hypotheses, and sources).

1. **A summary for the owner of at most one page**, first: the findings, what each means for Archē, the confidence held in each, what stays unknown, and ideas that had not been considered.
2. **Findings**, each naming the hypotheses (H1 to H27) and unruled proposals it bears on by number, and saying plainly where the evidence goes against a hypothesis. Keep only what passes the inclusion test.
3. **Evidence graded** by kind (controlled study, observation, expert testimony, our own inference) and by who was studied (school pupils, undergraduates, mathematicians; name any other population exactly, for example "other: adult trainees" or "other: self-directed adults", since the fixed audience is adults who study for years for its own sake and almost no evidence is about them).
4. **Sources**: every claim tied to a source, and each source labelled honestly with how it was read: read in full (you downloaded the PDF or page and read the extracted text), read in part, abstract only, search snippet only, or known only from another source's account. A source that matters and could not be read is flagged for the owner to fetch.
5. **The case study's questions** that bear on your field: say for each whether your field answers it, answers it in part, or does not bear on it, with the evidence. Give the blocking questions most care. A table is fine.
6. **What was left out**, and proposed follow-ups, if the field is too large for one session. Do not grow the report to cover everything.
7. **Objections and answers**: a section recording what the second agents (below) raised against each finding, and how the report answers each one: accepted and corrected, partly accepted, or rejected with a reason.
8. **How the report was made**: the agents run, the phases, what was refused or failed, and the cost record (see "Finishing").

## How to work

- **Use several agents, with verification, correction and follow-up.** Multi-agent workflow mode should be on for sessions started on this branch (it is set in `.claude/settings.json`). If the Workflow tool is not available to you, do the same with ordinary subagents. A sensible shape: scope the field and plan the searches; sweep sources in a few parallel agents; deep-read the sources that carry findings; draft; then the attack (below); then correct and answer.
- **The attack is required.** After the draft is pushed, separate agents that did not write the draft try to show each finding wrong, overstated or unsupported, including any mathematics. Give them the report and the sources, not your conclusions. Answer every objection in the report, and correct the body where an objection holds. Check that corrections you mark as made actually appear in the body.
- **Judge "covered" by the ticket's own test.** Stricter bars of your own produce uniform verdicts that a later pass has to undo.
- **Reading the web.** The WebFetch tool returns a model's account of a page, not the page. Raw text is seen only when a PDF or page is downloaded (for example with `curl -L -o`) and its text extracted (`pdftotext` or Python). Label each source by how it was actually read, and never upgrade a label. Put downloads in a scratch directory, never in the repository.
- **Search budget.** Web searches draw on a budget shared with five other report sessions running at the same time, and more will start later. Run at most three or four search-heavy agents at once. If a search is refused, record it (what was refused, at which stage) in the report and do not fall back silently on memory; anything you state from memory is labelled as such and graded as our own inference until checked.
- **Size.** Aim for a report the owner can use, not an exhaustive one. As a guide, keep the whole session to roughly 25 to 30 agent runs, including the attack. The usage limits are shared across all sessions.
- **Model.** This session is meant to run on Opus 5.5 (claude-opus-5-5). The owner chose Fable 5.2 for report sessions, but its weekly allowance carries only about one report, so the orchestrating session runs most field reports on Opus 5.5. Leave your workflow agents on the session's model unless a stage is purely mechanical (for example extracting text or reformatting), where a cheaper model is fine. Record in the report every model that did work, and any fallback.
- **Model and usage limits.** If a model usage limit stops an agent or a workflow, resume the workflow with its run id once the limit allows, or rerun only the failed agents; do not start the research over. If you are moved onto a fallback model, carry on and record it. If usage runs out entirely, push what you have and stop cleanly (see "Finishing").
- **Push after each milestone** (plan, sweep notes folded into a first draft, draft, after the attack, final). Your machine can be reclaimed when idle, and only what is pushed survives. Interim commit subjects: `Field G report: <milestone>`. Every interim push carries, at the very top of the file, a short block headed `<!-- STATE` and ending `-->` that says what is done, what is next, and any workflow run ids, so that a fresh session started from your branch can resume if this one stalls. Remove the block in the final commit.

## Rules

- One file only: `docs/research/measuring-understanding.md`. Scratch work lives outside the repository or in your scratchpad, never committed.
- No pull requests, no merges, no issue or pull-request edits or comments, no messages to other sessions, and no new sessions.
- No personal detail of the owner anywhere: not in the report, commit messages or briefs to your own agents. Refer to "the owner" by role only.
- Before every commit run `python3 tools/validate.py` and `python3 -m pytest -q tests`, and commit only if both pass. (Your change is one Markdown file, so they should; if they fail on the untouched branch, record that in the commit body and carry on.)
- Do not write or edit nodes, courses, viewpoints, the schema or the site.

## Finishing

The orchestrating session polls your branch and merges your report when it sees the finish signal.

- **When the report is done**, make a last commit whose subject is exactly `Field G report: complete`. Its body gives the cost record: number of agent runs (and how many ran at once at most), approximate subagent tokens, elapsed hours including any stalls, the models used and any fallback, refused searches and failed agents, and whether the Workflow tool worked. Push it.
- **If you must stop before the report is done** (usage exhausted, a blocker you cannot pass), push what you have with a last commit whose subject is exactly `Field G report: stopped`, and say in its body why, what is finished, and where to resume (workflow run ids, the stage reached).
- Nothing else. Then end your turn.
