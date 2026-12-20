# Archē: the strategy

**Status: proposal of 19 December 2026, written from [vision.md](vision.md).** The vision says what Archē is. This file says how to get there from the repository as it stands, and in what order. It is a proposal throughout: the owner rules on it stage by stage, and each stage is tested on the owner's real study before the next is multiplied.

## Where things stand

- **The library is large and growing fast.** 20,798 draft atoms in 122 clusters, with thousands more due in the coming weeks. By kind: about 4,600 problems with as many solutions, 2,900 proofs, 2,700 statements, 1,500 refuted claims with as many witnesses, 1,100 examples, 780 comparisons, 590 definitions, 270 techniques.
- **It is not yet ready to be glued.** About 6,200 atoms carry an explicit prerequisite and about 2,300 carry a relation. A missing prerequisite means "unassessed", so most of the catalogue cannot yet be unlocked, ordered or connected by any engine.
- **There is no teaching layer.** The schema has no place for a development, a pedagogical decision, a learner record or a capability vocabulary. The 94 study pages in `library/study/` are the model the owner rejected, and the README still points readers to them.
- **The documents disagree.** `GLOSSARY.md` defines the frozen node model, and the 29 November statement describes a research plan that ended on 4 December.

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

- **A capability and a reason on every prerequisite**, from a small fixed vocabulary (state, recognise, apply, reconstruct, select, explain).
- **Where each hypothesis enters**, for every proof.
- **The idea of the proof in a sentence or two**, apart from its packaging.
- **Two to five low-load checks** per definition and statement: instances, non-instances, near misses, "which hypothesis is used here".
- **Tags on every problem**: the capability it exercises and on which atom, the kind of difficulty (notation, length, idea, coordination), and whether the technique is named.
- **Distance on technique occurrences**, so that practice can climb from near to far.
- **Perspective** (classical, categorical, both) on definitions, examples and proofs.
- **Failed transfers and deficient definitions as records**, each with the exact obstruction.
- **Declared notation**, checked against a registry, so that atoms by different authors can stand on one page.
- **A display title and a one-line gist**, for lists, links and the map.

## Five tracks

Each has its own brief and its own standard. A contributor works on one.

| Track | Makes | State today |
|---|---|---|
| **Library** | Atoms, relations, techniques, evidence | In full production; needs the gluing contract above |
| **Teaching** | Developments, practice ladders, review items, the editorial reference collection | Not started |
| **The student** | Record of events, capabilities, placement, readiness and blocking, review, the composer of a day | Not started |
| **The place** | Reader, atom page, map of connections, today, settings outside the lesson | Not started; old study pages to retire |
| **Supplement** | MCP server over the same library and record: reading the student's own proofs, unplanned questions, detours | After the core |

## Stages

No stage is scaled before its exit test passes. The exit test is always the owner studying.

**Stage 0. One account of the project.** The vision, this strategy, pointers from the older documents. Then a rewritten glossary for the new terms (atom, capability, development, block, lesson, session, record) and the retirement of `library/study/` once the validator and the atoms that cite those pages are untangled.

**Stage 1. The gluing trial.** Write one development by hand for the owner, in the neighbourhood of the subgroup product formula, using only what the library holds, and log everything that had to be invented or was missing. Outcome: the gluing contract, as a schema change and an amendment to the writing skills, before most of the incoming atoms land. *Exit: the owner reads the development and would want hours of such writing; the contract is merged.* The development is written and its findings are in [gluing-trial.md](gluing-trial.md); the owner's reading and ruling are outstanding.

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
