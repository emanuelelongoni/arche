# Archē: vision statement

**Record, not current.** Since 19 December 2026 the statement of what Archē is lives in [vision.md](vision.md), which overrides this file. This file is kept as the record of 29 November and as the rules the research reports were written under.

Written on 29 November 2026 from two working conversations between the repo owner and Claude. Where it differs from Part 1 of [the 27 November record](2026-11-27-conversation.md), this file is the later one. Three rulings the owner made after it was written are recorded where they apply, under "How the research runs", "Where reports live" and "What every report must meet".

**If you are an agent starting a new session:** do not take a job; all jobs are retired. The specs, glossary and README still describe an older model, and `CLAUDE.md` opens with a notice for the research phase. Work the research task you were given, or ask the owner what they want.

## In one sentence

Archē is a free place to study mathematics for a lifetime: an endless library, a desk to work at, and a truthful picture of what you understand.

## Fixed

Only these two things are fixed. Research may not overturn them.

1. **The aim.** Archē exists to produce deep, lifelong understanding of an extensive part of mathematics. Everything is judged by the understanding itself, never by the feeling of it or by a score.
2. **Who it is for.** People with an intrinsic interest in mathematics who give it hours a day for years, and who study to understand, not for output, standing or advancement.

## Hypotheses

Everything below is a hypothesis. The owner holds each one today, and the research is asked to confirm, sharpen or overturn it, and to say plainly where the evidence goes against it.

### Understanding

- **H1.** To understand a piece of mathematics is to be fluent in its language and concepts, to see what it uses and illuminates and what uses and illuminates it, and to know it apart from its near neighbours.
- **H2.** Depth is breadth concentrated around a point. The ideal is that the mind dwells in the mathematics and the mathematics in the mind.
- **H3.** A technique is understood in the same three ways as a theorem, and understanding techniques ranks just below understanding theorems. Every proof and exercise shows where else its techniques appear, so no learner has to think of asking.

### The library

- **H4.** The library is an ever-growing collection of small units in organic clusters. Its kinds are statements (definitions and theorems), proofs, techniques, and examples (including counterexamples).
- **H5.** Each theorem has many proofs and each idea many explanations. Each has its own prerequisites, and a learner sees those within reach.
- **H6.** A proof has an idea and a logical packaging (direct, contrapositive, contradiction). Variants are grouped under one idea.
- **H7.** Ways of making definitions and conjectures are seen and practised, as proving techniques are.
- **H8.** The library keeps finding new proofs and simplifying old ones, so the route from any learner to any theorem gets shorter. Who or what produced a proof does not matter. New results may be contributed to research where that is welcome.
- **H9.** The library shows unity where mathematics is unified and invents none where it is not.
- **H10.** Content lives in git, is validated, is checked against Lean where possible, and is reviewed. Only learner data lives natively in the database. Archē may use external formal libraries and contribute to them.
- **H11.** There is no drafted canon. The source universe is the union of leading undergraduate and master's programmes, Mathlib, Tau Ceti, Groupprops, the Stacks project, Kerodon, open textbooks, the contents of textbooks in leading series, and the nLab. If the human material proves too messy, work starts from Mathlib, Tau Ceti and free books the owner selects. Everything is written in Archē's own words. Importance is derived from the network, relative to a learner's goals, and any canon is a computed view.
- **H12.** Archē starts where proofs begin: after the computational courses of the first year or two at an American university.

### Study

- **H13.** There are no courses and nothing is ever completed. A subject is lived with for years.
- **H14.** Any unit can be studied at any time: from the foundations up, from a target down, or mixed.
- **H15.** A theorem unlocks when its statement is fully intelligible and at least one proof is within reach. Using a result on trust is a rare exception, mainly for computational, notation-heavy results, and is recorded as a debt.
- **H16.** Curricula are recommendations computed for a chosen depth, breadth and time, such as the equivalent of an honours degree with extra sections per branch and extra branches. Paths are built with Math Academy's pedagogical principles and others.
- **H17.** Progress is recorded on connections between units, not only on units. The system thickens understanding before it extends it, and the learner sets that balance within a recommended band.
- **H18.** A learner may choose to find some theorems for themselves before being shown them. The system recommends which.
- **H19.** The hours of study are spent in Archē itself. The interface stays out of the way, and the learner can always choose what to study.
- **H20.** When a learner enters a proof, the system checks it, recognises its techniques and shows other approaches. Over time it notices what the learner leans on and widens their repertoire.
- **H21.** A learner can upload papers, notes or a reading list, either as evidence of what they know or as a target to reach, optionally by a date.

### The knowledge profile

- **H22.** Archē keeps a faithful picture of each learner's actual, present knowledge, with stated confidence. It starts from what the learner reports and an entrance examination, and is redrawn from their work.
- **H23.** One engine reads the profile against the library: first to prevent un-learning, then to deepen and further understanding, then perhaps to expand it.
- **H24.** A learner may make their profile public, perhaps anonymously, so that others with a matching profile can find them and talk away from the platform. This is not a first-release feature.

### Terms and scope

- **H25.** Archē is free to use. AI features that cost money are charged at cost, and the rest runs on donations.
- **H26.** New application work uses Next.js, Vercel and Neon.
- **H27.** Mathematics comes first, at full depth. Sibling platforms for other fields may follow, perhaps on a shared architecture, and a standard for syncing a person's records across platforms is extracted from them later. A read-only view of "today across all platforms" is cheap; recommendations that trade off across fields are far harder.

## Proposed by Claude, not yet ruled on

These are hypotheses too, with less standing than those above. Older proposals are listed in the 27 November record.

- There are no points, streaks, leagues or leaderboards, and nothing compares one learner with another.
- After the entrance examination the profile is drawn only from the learner's ordinary work, and it shows where it does not know.
- AI is spent when a unit is made, not each time a learner acts, so an ordinary sitting needs no live AI.
- Content has three visible states: draft, machine-checked, and reviewed by a human.
- A unit is one thing of exactly one kind. Explanations, worked examples and exercises are attached to units, and a lesson is computed for each learner from what is within their reach.
- Every connection carries a specific reason that can be checked, and the library can say "no connection is known".
- The estimated hours between a learner and a theorem are used to choose routes and to judge the library, and are kept out of the learner's daily view.
- Alternative proofs that are formalised live in Archē's own Lean project, since the upstream libraries keep one proof per result.
- Gaps on learners' routes to their targets set the order in which the library is built.

## What happens next

Research comes before building. The first deliverables are research reports for the people and agents who build Archē, not for learners.

- **Destination.** One final report, "The fundamental approach", states each principle Archē will be built on, with its evidence and the confidence held in it, and lists what only a prototype can settle. Design of the product starts from that report.
- **Inclusion test.** A report is in scope only if its answer could change the fundamental approach of the mathematics platform: what is taught, in what units, how it is practised, how understanding is measured, or how the library is made and trusted.
- **Out of scope for now.** The application stack and sync, an MCP server, the cross-platform standard, sibling platforms, funding and governance, and law.
- **Kinds of report.** A field survey, a teardown of one existing system, a design question, and a case study that designs the teaching of one topic from end to end.
- **First case study.** "A finite product of compact spaces is compact", attempted with what is known today, to list every decision that could not be made.

### How the research runs

1. **First, two reports.** A scouting report amends the list of fields below, and says what it added and what it considered and rejected. The first case study produces a list of questions. Both finish before anything else starts, and they show what a report costs.
2. **Then one report per field,** all at once, together with two design questions the owner marked critical: how written proofs can be judged reliably, and how to make effective exercises at every level, starting with forms that need no judging. Each report is produced by an unattended cloud session that runs several agents and includes verification, correction and follow-up.
3. **Then a loop.** One synthesis per round reads every report and issues follow-up questions, each aimed at one field and using the findings of the others. Each follow-up question is recorded on the ticket of the field it is aimed at. The follow-ups run at once, and another synthesis follows.
4. **The loop stops** when a synthesis changes the verdict on no hypothesis in this file and raises no follow-up that passes the inclusion test. The synthesis session judges this, and a separate critic agent looks for what is missing. The loop also stops after three follow-up rounds, and the final synthesis then lists what was still moving.
5. **The final synthesis ends the first wave.** Only then does a second wave begin: existing systems taken apart, further design questions, further case studies, and an assessment of structures other than a graph. The second wave is planned separately, and "The fundamental approach" is written after it.

An orchestrating session drives the loop once the owner says go. It starts the report sessions, merges each report into the research branch, runs each synthesis and applies the stopping test.

### Where reports live

- **One research branch for the wave,** `research/wave-1`, with one standing pull request to `main`.
- **One file per report.** Each report session owns exactly one file, `docs/research/<field>.md`, and revises it in later rounds. Git keeps every round.
- **One writer for shared files.** Only the orchestrating session writes the index, each `docs/research/synthesis/round-N.md`, and the merges into the research branch.
- **One page for the owner.** The pull request's description is rewritten after every round: the current synthesis summary and one line per report. No round waits on the owner. They merge once, at the end, and steer by commenting on the pull request.
- **Added fields.** A field the scouting report adds gets a report in the first round if it passes the inclusion test. The orchestrating session files the ticket for each added field. Additions are listed on the pull request for the owner's veto.

### What the platform allows

Checked on 29 November 2026 against tool descriptions and the Claude Code documentation. Items under "Pilot" are settled by the first two reports.

- **Multi-agent mode in report sessions.** A session started by another session cannot be opted into the multi-agent workflow mode ("ultracode") by its prompt. The owner has agreed to commit the `ultracode` setting in `.claude/settings.json` on `research/wave-1` only, and to have it removed before that branch merges to `main`. If the setting does not take effect, each session does its verification, correction and follow-up with ordinary subagents.
- **Starting sessions.** The orchestrating session names each report session's repository, starting revision, push branch and model. Each report session gets its own branch.
- **Waiting.** Nothing wakes the orchestrating session when a report session finishes cleanly. It wakes itself on a timer and polls.
- **Files survive only if pushed.** A session's machine pauses when idle and can be reclaimed.
- **Pull requests.** A session can open one if its first prompt asks. An unattended agent may not merge one that no person has approved.
- **Tickets.** Sub-issues can be created with the tools at hand. Labels cannot, so the owner creates them. "Blocked by" links are written as a line in each ticket.
- **Pilot.** Whether the committed setting works, whether the orchestrating session may push to the research branch, whether a session's first workflow launch stalls for approval, and how many sessions can run at once.

### Fields in scope (draft)

A first scouting report amends this list.

- **A.** The science of learning and memory.
- **B.** Research on how proof-based mathematics is learned at university level.
- **C.** Mathematicians' own accounts of understanding, and the teaching traditions that formed them.
- **D.** Philosophy of mathematical practice: explanation, understanding, and when two proofs are the same.
- **E.** Formal and structured mathematical knowledge: proof assistants and their libraries, databases of mathematics, and structures other than a graph.
- **F.** Existing learning systems taken apart.
- **G.** Measuring understanding: learner models, exercise design at every level, and judging written proofs.
- **H.** AI in learning: what it helps and harms, and how reliable its explanations and grading are.
- **I.** Motivation, habit and disciplined study without rewards.
- **J.** Neighbouring crafts that train technique apart from repertoire, or train people beside stronger machines.
- **K.** Engineering that constrains the approach: how a learner writes mathematics on a screen, pipelines for AI-written and machine-checked content at scale, and what AI costs at authoring and at use.
- **L.** The owner's own experience of earlier projects and of Math Academy.
- **M.** Turning formalised proofs back into explanations for people.
- **N.** How artists, other creative workers and researchers in the humanities are best taught, and what of that applies to mathematics.
- **O.** Abstraction and concreteness: how steeply a learner should climb from examples to generalisations, whether understanding needs a base of examples, and whether abstraction in turn deepens understanding of the concrete.
- **P.** Individual differences: whether a learner's cognitive or psychological profile should change what "optimal" means, so that different learners have different best paths through the same library.

O and P pull against each other: if profiles matter, the steepness of the climb may have no single answer.

### What every report must meet

1. A summary of at most one page for the owner: the findings, what each means for Archē, the confidence held, what stays unknown, and ideas that had not been considered.
2. Every claim tied to a source, with a note of what was read in full and what only as an abstract or summary.
3. Evidence graded by kind (controlled study, observation, expert testimony, our own inference) and by who was studied (school pupils, undergraduates, mathematicians).
4. A second agent has tried to show each finding wrong, overstated or unsupported, and the report answers its objections.

Findings also name the hypotheses they bear on by number, so that a synthesis can collect them.

## Vocabulary

No term in this file is settled, and `GLOSSARY.md` still defines the older model. "Unit" is used here as a neutral word for one thing in the library.
