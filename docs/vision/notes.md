# The owner's notes

This is the running record of what the owner says about Archē, kept so that nothing he says is lost between sessions or lives only in a chat.

**How it is kept.** When the owner gives notes, the agent in the conversation writes them here first, in its own words, under the date. It then carries each into [the vision](vision.md), [the strategy](strategy.md), the glossary or a working document, records here where it went and with what label, and shows the owner the changes. An agent may go further than the note; anything it adds is marked as the agent's. The vision remains the authority: this file explains where its wording came from and does not override it.

Labels are those of the vision: Ruled, Held, Proposed, Open.

## 21 December 2026

| Note | Carried to |
|---|---|
| With the level-0 atoms of the first inquiry written, the developments they make ready are to be ticketed and written, by Fable, using what iteration 2 of the trial taught. | Tracker issue 535 with the common brief; tickets 536 to 542. Seven of the eleven mapped developments are ready; the three that touch linear algebra are not. The agent's choices: the spine (four) first and the tangents (three) after, to keep to four writers at once; developments do not edit atoms but file atom requests; check certificates may again be written by Sonnet subagents under the writer's verification. |
| The three tangents (tickets 540 to 542) may be written in cloud sessions under a second account. | Tracker 535, section "Cloud sessions" |
| Codex is available again. Major Lean done on the local machine goes to it; the very simple certificates of checks stay with Sonnet subagents. A cloud session cannot reach Codex. | Tracker 535, item 5 of the common brief. This settles, for now, the question left open on 20 December: checks have a standing exception to the rule that the verifier writes certificates. `AGENTS.md` is not yet changed to say so. |
| Running the full Python test suite locally is a bottleneck. Asked whether it is the right approach, whether it has ever failed, and whether it can be granular or periodic. | Measured: about 23 minutes in CI, 2 failures in the last 200 runs, and it tests the tools, not content. Decided by the owner: development sessions stop waiting on it and rely on CI (tracker 535, item 9). A separate session is making the suite faster and targeted and will propose the standing rule for `AGENTS.md`. |
| All work is to be committed and on GitHub; unfinished work is hosted by an umbrella PR. | Draft PR 534. The agent also made an integration branch, `claude/inquiry-uniform-fibres`, holding this branch, iteration 2, the map and the four atom branches together, as the base the developments are written on. No session branch was changed by it. |
| Astra reviews every development PR independently; the writers fix from the review and answer each item on the PR. Cloud sessions are reached by comments on their PRs. | Seven reviews and seven responses, on pull requests 547, 549, 550, 551, 553, 555, 557 |
| The atom requests of the seven developments are triaged by Astra before anything is written. Codex then writes the atoms from the triage, and Fable reviews them for style, pedagogy and the mathematics. | `docs/commissions/uniform-fibres-atoms-round-2.md` on the integration branch |
| The schema is extended to hold the contract's fields. The contract itself stays Proposed. | `schema/atom.schema.json`, `library/CONTRACT.md` on the integration branch |
| The seven development PRs are merged into the integration branch. The test-suite PRs are merged to main, and main into the integration branch. | Branch `claude/inquiry-uniform-fibres`; pull requests 558, 559 |
| The Books folder is available to Fable and Codex for writing atoms. | The Codex prompt; nothing in the repo names where the folder is |

## 20 December 2026, second set

| Note | Carried to |
|---|---|
| An atom should show its shape: lists set as lists, a heading or descriptive first sentence on each step or part, and longer atoms divided into parts with a clear motivation. Judged case by case. | Vision section 5 (Held); contract items 3 and 4 |
| Levels may be called "level-$n$ unit", or the agent may choose names drawn from everything Archē teaches. | Vision section 5: *inquiry* (level 2), *treatise* (level 3), Proposed and the agent's choice; higher levels left unnamed until one exists |
| Whoever writes a development or a level-2 unit can ticket new atoms or edits to existing ones. This is the $n-1$, $n-2$ principle in practice. | Vision section 5 (Held); strategy, "Building by levels", rule 2 |
| A capable model should review such requests: whether the change is appropriate, and whether an addition is redundant. Most important after backfilling, when the library is mature. | Same places; mechanics commissioned from the level-2 map session |
| The checks are simple enough for a cheaper model to certify in Lean. | Practice for this iteration only: Sonnet subagents certify the checks, under an Opus session that verifies their statements. The standing rule in `AGENTS.md` (the verifier writes certificates) is unchanged. Whether checks get a standing exception is Open. |
| The inquiry around the trial development should be mapped before anything is written: spine and tangents (torsors, for one), and the atoms each development would need. | Commissioned; to appear as `level-2-map.md` |
| Notes are to be saved to the project in the agent's words, and the changes presented. | This file |

## 20 December 2026, first set

| Note | Carried to |
|---|---|
| The trial development is a good first step, not a model for thousands. Any reference example holds only for the next few iterations of a long descent. | Vision section 5 (Held); strategy, rule 1 of "Building by levels" |
| The capabilities need exact meanings. | Vision open question 6; proposal in [the gluing trial](gluing-trial.md#the-capabilities-defined) |
| No pointers to a page that no longer surrounds the atom; atoms refer to each other by proper tags. | Contract item 2 |
| Consistency of form; trivially, every proof ends with a square. | Contract item 4 |
| Checks are formally verified. They are dependent atoms with their own Lean certificates, living only in reference to a lesson, like a temporary definition. | Vision section 5 (Held); contract items 11 to 13 |
| A check that does not ask for a proof has a determinate answer in an interactive form: number, free input with a small keyboard, multiple choice, dropdown blanks, ordering, or better ideas. | Vision section 5 (Held); contract item 14, where the agent added matching, locating a step, and a small table |
| "Technique" is an umbrella word (setup, strategy, tactic, move, chain). It may label a line, a part, or a chain of parts; techniques nest. | Vision section 3 (Held); contract items 8 and 9 |
| The value is in the network, not the leaf. Atoms compose into things with properties of their own, and those compose again, as in chemistry up to living things. A development is barely one level above an atom. | Vision R13 (Ruled) and section 5 |
| The sciences stand on par with the humanities. Any subordination is in the timing of what is built, never inherent. | Vision R3 (Ruled) |
| A way to work: level 0 atoms, level 1 developments, level 2 a small cluster thought through with its design, level 3 clusters of clusters, and up. Findings at level $n$ revise $n-1$ and, less, $n-2$. Not a linear order: a spine may be suggested and tangents marked; partial orders suit the display. | Vision section 5 (Held, since offered as "a way we may work"); strategy, "Building by levels" |
| A connection may merit its own development, which lives only in relation to that connection. | Vision section 5 (Held) |
| "The way Archē is is also the way we'll build it." | Vision section 5 (Held) |

## 19 December 2026

| Note | Carried to |
|---|---|
| The core is authored by us or provided by the server. MCP is a supplement for what is hard to do otherwise. Study happens in Archē's own site or app. | Vision R9, R10 (Ruled) |
| The connections between atoms can always be viewed, in a beautiful, even breathtaking design. | Vision R11 (Ruled) |
| Placement could begin with questions chosen for information gain (degree, level reached, courses, books), then an optional specialised test. Nothing ruled. | Vision section 7 (Proposed) |
| A missing prerequisite blocks progression; exploration is free. Kinds of prerequisite and levels of mastery complicate this. Mildly held. | Vision section 7 (Held); open question 2 |
| Density of activity probably depends on the inferred mastery of the prerequisites. | Open question 3 |
| The student may manage a configuration, outside the lesson and never forced before each one; for example depth and breadth against speed, per cluster. | Vision R7 and section 7 (Held) |
| A good day mixes kinds of work according to the time each demands. | Vision section 7 (Held) |
| Work done in the platform always feeds the profile; the student can ask for a placement or quiz. Archē's AI is mostly not used live. | Vision section 7 (Held); R9 |
| Three content states are fine; whether they are visible is unsettled and not blocking. Route times are probably not shown. | Vision section 7 (Held); open question 5 |
| What is open can receive proposals and be settled by iteration and experiment. | Vision section 9 |
