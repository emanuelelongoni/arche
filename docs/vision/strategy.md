# Archē: the strategy

**Status: proposal of 19 December 2026, revised 20 December after the owner read the stage 1 trial, with its facts brought up to date on 23 December; written from [vision.md](vision.md).** The vision says what Archē is. This file says how to get there from the repository as it stands, and in what order. It is a proposal throughout: the owner rules on it stage by stage, and each stage is tested on the owner's real study before the next is multiplied.

## Where things stand

*As of 23 December 2026, counted on the integration branch `claude/inquiry-uniform-fibres`.*

- **The library is large and still growing.** 28,880 atoms in 331 clusters, all of them drafts. By kind: about 5,200 problems with as many solutions, 5,800 proofs, 5,300 statements, 1,900 refuted claims with about as many witnesses, 1,300 examples, 980 comparisons, 850 definitions, 280 techniques.
- **It is about half ready to be glued.** 14,754 atoms carry an explicit prerequisite and 3,626 carry a relation. A missing prerequisite means "unassessed", so the other half cannot yet be unlocked, ordered or connected by any engine.
- **There is a first teaching layer.** 35 readings (developments) stand in `library/developments/`, 32 in group theory and 3 in ring theory. Two of the group theory readings have the new form, and iteration 1 converts others.
- **There is a prototype of the place.** The web app in `web/` shows readings, theorem pages and whiteboards. It keeps a student's work in the browser and nowhere else. Issue 738 lists what it needs to become solid.
- **Reading books into atoms is suspended** (R5 of the vision). New atoms come from tickets (tracker: issue 740) and from what the readings need.
- **The work grows by iterations.** How is proposed in [the course of our work](../proposals/course-of-work.md), and what to build in [the atlas](../proposals/mathematics/README.md).

## The central decision: how a lesson is made without live AI

The core is authored (R9), so the gluing happens in two places and neither is a model writing at reading time.

**Offline, by authors.** Agents and people write **developments**: sustained expositions that cite atoms and carry their own prose. This is where the textbook virtues live: a current question, a memory of what came earlier, a definition withheld until it is wanted.

**At reading time, by the server, deterministically.** A lesson is a development instantiated for one student. A development is an ordered list of blocks:

| Block | Content | Who wrote it |
|---|---|---|
| Atom | A statement, a chosen proof, an example, a comparison, shown from the library | Atom author |
| Prose | Motivation, transition, retrospect | Development author |
| Activity | A quick check or an exercise (a problem atom), placed where the mathematics calls for it | Development author chooses, atom author wrote |
| Slot | A place the server fills: a refresher for a weak prerequisite capability, an example from a subject this student knows, a due review item | Server, from atoms |

Blocks and whole openings may carry **conditions on the student's record**: has attempted this exercise, has this capability on that atom, studies with a categorical perspective. The server picks the variant whose conditions hold, fills the slots, attaches the training that follows, and stores the lesson as read, so that later lessons can refer back to what this student actually saw.

Three consequences follow.

1. **With one student, personalisation can be commissioned ahead of time.** The server knows the owner's route. Developments for the clusters a few weeks ahead are commissioned for the owner's actual state, written and reviewed offline, and are waiting when he arrives. This is AI spent at authoring, as intended, and it needs no variant machinery to begin with. Variants become necessary only when a second kind of student appears.
2. **There is always a fallback.** If no development fits, the server assembles a plain lesson from atoms in prerequisite order, using each atom's own explanation. It is honest and unadorned, and it logs a gap. Gaps on the student's route set the order in which developments are written.
3. **Every atom must be readable alone.** Free exploration (the atom page, the map of connections) and the fallback both show atoms without a development around them.

## What atoms must carry to be glued

This is the urgent part, because it is cheap when an atom is written and expensive afterwards. The list is a hypothesis until stage 1 tests it.

- **A capability and a reason on every prerequisite**, from a small fixed vocabulary whose words are defined by how each is tested ([proposal](gluing-trial.md#the-capabilities-defined)).
- **Where each hypothesis enters**, for every proof.
- **The idea of the proof in a sentence or two**, apart from its packaging.
- **Material for checks** on definitions and statements: instances, non-instances, near misses, "which hypothesis is used here". The checks themselves belong to developments, not to the catalogue.
- **Tags on every problem**: the capability it exercises and on which atom, the kind of difficulty (notation, length, idea, coordination), and whether the technique is named.
- **Distance on technique occurrences**, so that practice can climb from near to far.
- **Perspective** (classical, categorical, both) on definitions, examples and proofs.
- **Failed transfers and deficient definitions as records**, each with the exact obstruction.
- **Declared notation**, checked against a registry, so that atoms by different authors can stand on one page.
- **A display title and a one-line gist**, for lists, links and the map.

## Building by levels

The vision holds that composition has levels and that Archē is built the way it is. As a method:

| Level | Work | Done when |
|---|---|---|
| 0 | Write the few hundred atoms that a small cluster of developments needs, to the gluing contract. | The developments can be written without inventing mathematics. |
| 1 | Write those developments, with their checks. Each check has a Lean certificate and, unless it asks for a proof, an interactive form with a determinate answer. | The owner would want hours of each. |
| 2 (inquiry) | Write the interconnections between the developments, including developments that exist only for a connection. Design the reading and the map. Think the whole cluster through as teaching: its partial order, a suggested spine, what is marked as tangent. | The owner studies the cluster in Archē and the format seems right. |
| 3 (treatise) | Several inquiries: find how to present them together, then produce each in the way level 2 found. | Production is routine and still good. |
| 4 and up | The same, one level higher. | |

Three rules go with it.

1. **Nothing is a paradigm early.** The contract, the development format and any reference example are the current iterate. Each is expected to change for several rounds, and the skills say so where they point to an example.
2. **Findings flow down.** Work at level $n$ may revise level $n-1$ and, less often, level $n-2$. A level-2 finding that atoms need a new field is normal and is budgeted for, which is a reason to keep level 0 small until level 2 has been reached once.

   The channel is a **change request**: the author of a development or an inquiry tickets the atom to be written or edited, with the place that needs it and the capability it must support. A capable model that did not make the request reviews it before any writing: is the change appropriate to the atom, not only to this one development; does a requested atom already exist under another name; do other open requests ask for the same thing; which developments already show the atom and would be altered by the edit. Early on, while the library is being backfilled anyway, review can be light. It becomes strict once atoms are reviewed and many developments depend on each. The mechanics are being proposed in the level-2 map.
3. **Go up only when the level below is well oiled.**

The first inquiry is *uniform fibres*: why a quotient in a counting formula means that something was counted the same number of times over every point. It was mapped on 20 December ([level-2-map.md](level-2-map.md)), and its readings are written. The current work is iteration 1: seven readings in group theory, ring theory and linear algebra on the same number over every point. The owner approved their titles on 22 December ([map](maps/iteration-1.md)).

## Five tracks

Each has its own brief and its own standard. A contributor works on one.

| Track | Makes | State today |
|---|---|---|
| **Library** | Atoms, relations, techniques, evidence | In full production, on tickets. New and edited atoms follow [the contract](../../library/CONTRACT.md); many older ones do not yet |
| **Teaching** | Developments, practice ladders, review items, the editorial reference collection | 35 readings written; iteration 1 under way. Practice ladders and review items not started |
| **The student** | Record of events, capabilities, placement, readiness and blocking, review, the composer of a day | Not started, apart from work kept in the browser |
| **The place** | Reader, atom page, map of connections, today, settings outside the lesson | A prototype of the reader, the theorem page and the whiteboards (`web/`, issue 738) |
| **Supplement** | MCP server over the same library and record: reading the student's own proofs, unplanned questions, detours | After the core |

## Stages

No stage is scaled before its exit test passes. The exit test is always the owner studying. Stages 1 to 3 together are the first pass through levels 0 to 2 on one small cluster; stage 5 is level 3.

**Stage 0. One account of the project.** Done: the vision, this strategy, pointers from the older documents, a glossary for the new terms, and the retirement of `library/study/`.

**Stage 1. The gluing trial.** Write one development by hand for the owner, in the neighbourhood of the subgroup product formula, using only what the library holds, and log everything that had to be invented or was missing. Outcome: the gluing contract, as a schema change and an amendment to the writing skills, before most of the incoming atoms land. *Exit: the owner reads the development and would want hours of such writing; the contract is merged.* The development is written and its findings are in [gluing-trial.md](gluing-trial.md). The owner read it on 20 December: a good first step, not yet a model, and the contract is to be revised as that file now records. Stage 1 therefore continues as iterations: the next one brings the development and its atoms to the revised contract, with certified, interactive checks.

**Stage 2. A place to read, and the map.** A reader for developments and atom pages, and a first map of connections, built statically from the repository with no database. Design iteration starts here, on real content. The map also shows where the graph is thin. *Exit: the owner studies the stage 1 slice in a browser and prefers it to a PDF.*

**Stage 3. The record and the first engines.** A schema for developments and blocks. The student's record as an append-only log of events (encountered, attempted, was told, did alone). Readiness per capability; blocking that stops progression and leaves reading free; a review queue; a practice ladder for the slice. Forms of work that need no judging come first; judging written proofs stays out of the core. *Exit: a fortnight of real study on the slice, with the record driving what is blocked and what is reviewed.*

**Stage 4. A day, and a route.** The composer of a day, mixing kinds of work by the time each demands. Per-cluster settings for depth against speed. The placement interview and test. Developments commissioned ahead along the owner's route: algebra read both classically and categorically, then topology. *Exit: the owner opens Archē in the morning and works from its proposal for a month.*

**Stage 5. Teaching at scale.** Development authoring by many agents under a tested brief, with independent review of each development as a whole and not only block by block.

**Stage 6. The supplement.** The MCP server, beginning with the reading of a submitted proof against the library's techniques, comparisons and failed transfers.

**Later.** Other disciplines, each with its own objects and practices; a second kind of student and the variant machinery; public release and what it shows about content states.

## Rules of method

1. **Different documents, different authority.** Vision; strategy; glossary; editorial principles with annotated examples; production briefs; individual specifications. A specification never restates the vision in its own words.
2. **A testing boundary is not a unit of production.** No ticket for an atom asks for a study experience.
3. **Test the brief before multiplying it.** One agent works from the brief alone, an independent reviewer judges the result against the reference collection, and the owner recognises it as wanted. Then it scales.
4. **Build the reference collection from reactions.** Passages the owner admires and passages he rejected, each with the reason. Adjectives in a brief are replaced by pointers to it.
5. **Content before machinery.** No engine is built for content that does not exist. Each engine starts as the simplest rule that could work on the slice.

## Risks

- **Prose at scale is flat or wrong in tone.** Guarded by rules 3 and 4, and by reviewing developments whole.
- **Atoms keep landing without what gluing needs.** Guarded by doing stage 1 first and quickly.
- **Mastery cannot be measured for proofs without a judge.** The core starts with work that needs no judging and with comparison against a model solution; proof reading goes to the supplement.
- **The graph is too sparse for the map and the engines.** Stage 2 makes this visible; curation tickets follow the gaps.
- **The engines outrun the evidence.** Rule 5, and no numerical mastery scores until their meaning is known.
