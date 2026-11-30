<!-- STATE
Milestone: plan written (30 November 2026); sweep and re-read workflow launched.
Next: when the sweep returns, fold its notes into a first draft, push; then the attack; then answers and corrections; then the final commit.
Workflow run ids: sweep+reread wf_f59def71-2f2 (script field-k-sweep; resume with resumeFromRunId in the same session only; a fresh session reruns it).
-->

# Field K report

*Engineering that constrains the approach: how a learner writes mathematics on a screen, pipelines for AI-written and machine-checked content at scale, and what AI costs at authoring and at use.*

This file is in progress. The plan below is replaced by the report.

## Plan

**Scope.** Only engineering facts that limit or enable what can be taught, practised and measured, or how the library is made and trusted (the inclusion test). The application stack, sync into a database, an MCP server and a cross-platform standard are out of scope. Where a neighbouring report owns a question (judging learners' written proofs: design question #12; reliability of AI explanations and grading for learners: H; formal libraries as knowledge structures: E), this report takes only the engineering side: entry format, what a check certifies, cost, and the ruling on what each content state may claim, which the scouting report gives to K.

**Five streams**, each swept by one agent, then re-read by a second:

1. *Writing mathematics on a screen.* Typed notation, structured editors, handwriting and photographs, speech; proof entry in a controlled language close to prose or in a proof assistant by learners; checking a typed formula or set without a judge; accessibility (reading aloud, braille, diagrams, entry by a learner without sight). Case-study questions Q76, Q96, Q127, Q148, Q158, Q66.
2. *What a formal check certifies.* What a passing Lean build guarantees; how a formal statement is shown to match the prose (autoformalisation fidelity, back-translation, audits of benchmarks); tying a formal proof step by step to a taught proof (blueprints); following an upstream library that changes; restricting what a proof may use. Q98, Q99, Q101, Q102, Q103, Q107, Q125, Q131.
3. *What AI checks and human review catch.* Measured catch and miss rates of AI judges and of human graders on machine-written mathematics, agreement when a sample is double-graded, error rates in machine-written exercises, keys and hints, independent work against verification; what this allows each content state to claim. Q25, Q71, Q93, Q95, Q100, Q123, Q126, Q136, Q137, Q143, Q164.
4. *What AI costs.* Prices and token counts for authoring a unit, judging a proof and tagging a submission; how prices have moved; formal-check compute; human review time. Q118, Q165, and the cost side of Q93 and Q95.
5. *Keeping a library of units.* Stable identifiers, splitting and merging, what goes stale when a unit changes, references to things not yet written, structured facts about objects and properties, notation contracts across pieces, as existing libraries do them. Q06, Q11, Q13, Q24, Q42, Q104, Q105, Q106, Q110, Q120, Q121, Q122, Q124, Q133, Q135, Q144, Q153.

**Phases.** Sweep (five agents, three at once) → deep re-read of the sources that carry findings (five agents) → draft → attack by second agents who did not write it (four or five) → corrections and answers → check that the corrections appear. About twenty agent runs.
