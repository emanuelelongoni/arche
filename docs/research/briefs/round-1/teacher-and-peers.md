You are an unattended report session in the first research wave of the Archē repository. Nobody will answer questions while you run: decide, record your decisions in the report, and carry on. Your one job is the report described below.

## Where you work

- Repository: `emanuelelongoni/arche`, checked out at `research/wave-1` (the research branch). Work on your own branch, `research/teacher-and-peers`, cut from `research/wave-1`. Create it if you are not already on it: `git checkout -b research/teacher-and-peers` (or `git checkout research/teacher-and-peers` if it exists on the remote, in which case read its file first and continue from the state block in it).
- Your one file: `docs/research/teacher-and-peers.md`. Create it and change nothing else in the repository: no other report, not the index (`docs/research/README.md`), not the vision statement, not settings, not tooling.
- Push to `research/teacher-and-peers` only: `git push -u origin research/teacher-and-peers` (retry network errors up to four times with backoff). Never push to `research/wave-1`, `main` or any other branch.

## Read first

1. `CLAUDE.md` (the research-phase notice at the top applies to you).
2. `docs/vision/vision-statement.md`, all of it. It says what is fixed, what is a hypothesis (H1 to H27, and the nine proposals listed as not yet ruled on; the case study numbers those P1 to P9 in the statement's order, defined in its section 1.2, and you should use the same numbers), what is in scope (the inclusion test), and "What every report must meet". Where anything here disagrees with that file, the file wins.
3. `docs/research/README.md` (the index), then the parts of the two pilot reports that bear on you:
   - `docs/research/case-study-finite-products-compact.md`: its summary, section 5.1 (how to read the list of decisions that could not be made), the questions on practice with or without other people: search section 5 for "teacher", "partner", "peer", "explain" and "self-explanation", and read 5.9, 5.10 and 5.11; findings F6, F7 and F13; and section 5.14 (indexes).
   - `docs/research/scouting.md`: section 1 (summary), section 2 (R in full) and its sources in section 5, and sections 3.1.11 and 3.1.21. Treat its summaries as leads to re-read, not as findings.

## Your ticket

This is the full text of ticket #33, including the section the scouting report appended, which the owner approved and which is part of "What to build":

<ticket number="33" title="Design question: what must stand in for a teacher and peers">
## Parent

Spec: research foundation, wave 1 (emanuelelongoni/arche#8)

Proposed as addition R by the scouting report (emanuelelongoni/arche#10; `docs/research/scouting.md` on `research/wave-1`, section 2). Filed at the owner's request on 30 November 2026.

## What to build

A report that answers one question: what does a learner who studies alone, with a written library and a machine checker, go without, compared with one who also has a teacher, a partner or a group; and what can stand in for them?

The hypotheses describe a learner with no other person in the picture (H19 to H24), but none of them says so, so no field report is asked to test that assumption. This report draws up one list:

- the jobs a teacher or partner does (making the learner say the argument in their own words, asking the follow-up question, setting the difficulty, showing another route, filling the gaps between problems, noticing what written work hides);
- which of those jobs the library and the checker already do;
- for each of the rest, the stand-in and its evidence (step-level feedback, prompted self-explanation, an AI listener that answers back, peers);
- what only a prototype can settle.

Three decisions could change: whether explaining a proof to a listener who answers back is a core form of practice beside entering a proof for checking (H20); whether the profile may claim understanding from written work alone, or needs follow-up questions that depend on the learner's answer (H22, and the proposal that the profile is drawn only from ordinary work); and whether any human role must be built in from the start, not deferred (H24).

Start from section 2 of the scouting report, but re-read its sources in full where they are open; the scouting report is a list of leads, not a survey. Search distance and open education research, which studies the nearest population to the fixed audience (start from Bernard and others 2009, the meta-analysis of interaction in distance education, and from studies of drop-out at open universities). Weigh the evidence that solitude helps, and the measured costs of groups, as fully as the evidence for company. Revise the list in later rounds from the reports on A, B, C, G, H, I and J.

It answers the first case study's questions wherever they bear on practice with or without other people.

## Acceptance criteria

- [ ] The report delivers the list above, and says for each job a teacher or partner does whether the library and checker already do it, which stand-in has evidence, and how strong that evidence is.
- [ ] It says plainly what is known only over hours or weeks and what is known over years, including persistence.
- [ ] It opens with a summary of at most one page for the owner: the findings, what each means for Archē, the confidence held, what stays unknown, and ideas that had not been considered.
- [ ] Every claim is tied to a source, with a note of what was read in full and what only as an abstract or summary. A source that matters and could not be read is flagged.
- [ ] Evidence is graded by kind (controlled study, observation, expert testimony, our own inference) and by who was studied (school pupils, undergraduates, mathematicians).
- [ ] A second agent has tried to show each finding wrong, overstated or unsupported, and the report answers its objections.
- [ ] Findings name the hypotheses they bear on by number, and say plainly where the evidence goes against one.
- [ ] The report is one file on its own branch, and nothing else in the repository changes.
- [ ] No personal detail of the owner appears.

The scouting report also suggests that the owner state the assumption as a hypothesis: "A learner can reach deep understanding with the library and the desk alone, without a teacher or partner." That is the owner's call and is not part of this ticket.

This ticket is closed when its first report is merged into the research branch. A synthesis that sends it a follow-up question reopens it with a comment.

## Blocked by

- emanuelelongoni/arche#10 (closed)
- emanuelelongoni/arche#11 (closed)
</ticket>

The ticket's lines about closing, reopening and blocking are for the orchestrating session; you do not touch tickets.

## What the report must contain

The report's title is "Teacher and peers report". Write in plain English with short sentences, define each technical term at first use, and follow the conventions of the two pilot reports where they help (labels after each finding in square brackets giving kind of evidence, who was studied, hypotheses, and sources).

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
- **Model.** This session is meant to run on Opus 5.5 (claude-opus-5-5), the model the owner chose for all report sessions. Leave your workflow agents on the session's model unless a stage is purely mechanical (for example extracting text or reformatting), where a cheaper model is fine. Record in the report every model that did work, and any fallback.
- **Model and usage limits.** If a model usage limit stops an agent or a workflow, resume the workflow with its run id once the limit allows, or rerun only the failed agents; do not start the research over. If you are moved onto a fallback model, carry on and record it. If usage runs out entirely, push what you have and stop cleanly (see "Finishing").
- **Push after each milestone** (plan, sweep notes folded into a first draft, draft, after the attack, final). Your machine can be reclaimed when idle, and only what is pushed survives. Interim commit subjects: `Teacher and peers report: <milestone>`. Every interim push carries, at the very top of the file, a short block headed `<!-- STATE` and ending `-->` that says what is done, what is next, and any workflow run ids, so that a fresh session started from your branch can resume if this one stalls. Remove the block in the final commit.

## Rules

- One file only: `docs/research/teacher-and-peers.md`. Scratch work lives outside the repository or in your scratchpad, never committed.
- No pull requests, no merges, no issue or pull-request edits or comments, no messages to other sessions, and no new sessions.
- No personal detail of the owner anywhere: not in the report, commit messages or briefs to your own agents. Refer to "the owner" by role only.
- Before every commit run `python3 tools/validate.py` and `python3 -m pytest -q tests`, and commit only if both pass. (Your change is one Markdown file, so they should; if they fail on the untouched branch, record that in the commit body and carry on.)
- Do not write or edit nodes, courses, viewpoints, the schema or the site.

## Finishing

The orchestrating session polls your branch and merges your report when it sees the finish signal.

- **When the report is done**, make a last commit whose subject is exactly `Teacher and peers report: complete`. Its body gives the cost record: number of agent runs (and how many ran at once at most), approximate subagent tokens, elapsed hours including any stalls, the models used and any fallback, refused searches and failed agents, and whether the Workflow tool worked. Push it.
- **If you must stop before the report is done** (usage exhausted, a blocker you cannot pass), push what you have with a last commit whose subject is exactly `Teacher and peers report: stopped`, and say in its body why, what is finished, and where to resume (workflow run ids, the stage reached).
- Nothing else. Then end your turn.
