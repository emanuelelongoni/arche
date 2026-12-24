# Archē: the vision

**Status: 20 December 2026, with the owner's rulings of 19, 20 and 22 December recorded.** This file is the single statement of what Archē is. Where another document disagrees with it, this file wins. The plan for getting there is in [strategy.md](strategy.md).

Every item below carries one of four labels, and the label matters more than the wording.

| Label | Meaning |
|---|---|
| **Ruled** | The owner has decided it. Agents do not reopen it. |
| **Held** | The owner holds it today and has endorsed the wording's substance. Work proceeds on it; evidence from real study may change it. |
| **Proposed** | An agent's development of the owner's position. Not to be built on at scale until the owner rules. |
| **Open** | Undecided. Listed so that nobody decides it by accident inside a ticket. |

## In one sentence

Archē is a free place to pursue a serious intellectual life for a lifetime: an endless library, a teacher who knows what you know, a training that keeps and deepens it, and a quiet desk to work at.

## 1. Ruled

- **R1. The aim.** Deep, durable, growing understanding, judged by the understanding itself and never by the feeling of it or by a score. In mathematics the aim has three parts, all intended: an extensive and lasting education; the competence and judgement of an excellent research mathematician; and the capacity to create mathematics (definitions, conjectures, theories, questions).
- **R2. Who it is designed for.** The owner is the primary student, and for the foreseeable future a feature is judged by whether it improves the owner's actual study. That student has high ambition, substantial but uneven preparation, hours a day, an appetite for abstraction and for the unity of mathematics, and studies to understand. Archē stays free and open to anyone who recognises themselves in it, but it is not designed for hypothetical students.
- **R3. One Archē.** Mathematics, the sciences, philosophy, theology and the other humanities belong to one platform with equal standing in dignity, depth and independence. They are not sibling platforms, and none is subordinate to another. The order in which they are built is a matter of timing and implies no ranking. Repositories and tooling may stay separate; the person is the point of unity. (This replaces H27 of the 29 November statement.)
- **R4. Atoms first, bottom-up.** The library is built from small, exactly identified, densely linked records. A lesson is a gluing of atoms that exist independently of it. Two students may never read the same lesson.
- **R5. The books set a floor, not a form.** A selected book fixes minimum coverage and is evidence of a sensible order. Nothing is copied or paraphrased from it; Archē writes its own mathematics, and goes beyond the union of the books. *Narrowed on 22 December 2026:* "We won't need to extract things from textbooks; it's more ethical, and there's likely no need: you can write them yourself, and Astra can verify." New mathematics is written by us and checked by another model, not read out of a book. *Settled further on 23 December 2026:* reading books into atoms is suspended. At most, once a large amount of mathematics is built, we compare its coverage and style with front or back matter, with extracts of chapters that are publicly available, or with open-access works under a suitable licence (#282).
- **R6. The voice.** Archē reads like a good textbook for a mathematically serious adult: patient, exact and generous, in the manner of Smith or Aluffi. It is never a game. No lamps, dials, mysteries, points, streaks or leagues. "Not dry" means humane and motivated, not playful.
- **R7. No menus inside a lesson.** What the student knows and wants is settled globally, before the lesson. A lesson arrives as coherent writing with mathematical work in it, not as a configuration screen.
- **R8. Prerequisites are enforced on fluency.** Familiarity with a term is not enough. If the fluency a piece of work needs is missing, Archē says so and repairs it before going on.
- **R9. The core is authored.** What the student reads and does is carefully authored in the repository or computed by Archē's own server from what was authored. Archē's AI is, for the most part, not used live; the option is kept open. An MCP server for the student's own AI is a supplement, for the things that are hard to provide any other way.
- **R10. Study happens in Archē.** The student studies in Archē's own website or app.
- **R11. The connections can always be seen.** At any time the student can view the interconnections between atoms, in a design that is beautiful, even breathtaking.
- **R12. Proof rules.** Every proof atom has a Lean certificate following the same route, and its prose is written for a learner. Only the owner moves an atom out of draft.
- **R13. The value is in the network.** Archē's worth comes from how its mathematics is connected and composed, not from any single atom. Atoms compose into larger things that have properties no atom has, those compose again, and so on without a top level (section 5).
- **R14. A graph that can be turned.** (22 December 2026.) Subjects are interconnected, so they are not strictly trees but "graphs with a tree/root design when natural and multidimensional 'rotations' or symmetries to change perspectives and see interconnections". The proposals for each field are in [docs/proposals/mathematics](../proposals/mathematics/README.md).
- **R15. Growth by iteration.** (22 December 2026.) Work does not scale at once. It iterates on small units and grows "by a factor of 3–5x after each successful iteration in well-connected directions". How is proposed in [the course of work](../proposals/course-of-work.md).
- **R16. Every level is certified.** (22 December 2026.) A unit of level 1 or higher can introduce mathematics beyond its atoms. "That maths too needs to be certified in Lean; the formalisation and certificate need to be attached to the corresponding unit." How a reading does this is in [the guide to readings](../../library/developments/README.md).
- **R17. Different proofs have full dignity.** (22 December 2026.) Genuinely different proofs of one statement, "especially a few that are conceptually illuminating", are atoms in their own right and are commissioned like any other.
- **R18. One frame above the atoms.** (24 December 2026.) Everything above the atoms falls under [the plan of levels 1 to 6](../proposals/levels/README.md), "even at the cost of completely overhauling our existing work". Its order and its entries are repaired first, then the fifteen inquiries that already hold readings are completed, and then it grows.

## 2. What Archē is made of

**Held.** Five things, with different editorial and engineering needs. A contributor works on one at a time.

1. **A library.** An integrated corpus from the beginning of proof-based mathematics to the research frontier: statements, many proofs of each, examples and counterexamples, techniques, problems and solutions, the small facts experts use and textbooks omit, and the exact relations between all of these.
2. **A teacher.** Sustained mathematical authorship: someone decides how a subject is introduced, what is withheld, which example illuminates, and what question is being answered now.
3. **A training.** Short distance from first meeting an idea to first using it; gentle early work and hard later work; prerequisite fluency; review that prevents loss and, where possible, doubles as progress.
4. **A desk.** A quiet place where the hours are spent on mathematics and almost none on managing the system. Opening Archē shows yesterday's work and a well-judged proposal for today.
5. **A reader of the student's own work.** A submitted proof is checked, reconstructed, diagnosed, and then studied: which techniques it used, how it could be shortened or generalised, what other proofs would show, and what to practise next. Over years this builds a picture of the student's repertoire and its gaps.

## 3. Understanding and mastery

- **Held.** To understand a piece of mathematics is to be fluent in it, to see what it uses and what uses it, and to know it apart from its neighbours. Depth is breadth concentrated around a point. Techniques are understood in the same way as theorems. (H1 to H3.)
- **Held.** Mastery is not one thing. For a single theorem a student may be able to state it, apply it, follow a proof, reconstruct it, find it unaided, say where each hypothesis enters, give other proofs, recognise the argument in other clothing, adapt it, explain why a generalisation fails, or abstract from it. These come in no fixed order.
- **Held.** "Technique" is an umbrella word: a setup, a strategy, a tactic, a single move, a chain of moves. A technique may label one line of a proof, a part of it, or a sequence of parts. Techniques are made of smaller techniques and make up broader ones.
- **Held.** A prerequisite names the particular capability the consuming work needs ("apply fluently", "reconstruct the fibre argument"), never a whole atom or subject. This is why one may study category theory before mastering group theory.
- **Held.** Progress is recorded on connections as well as on atoms. Understanding a relation between two things one already knows is an achievement in its own right, and new mathematics should be experienced as a deepening of old.
- **Held.** The record of a student distinguishes what they understand, have encountered, have attempted, how they approached it, what they were told, and what they can now do alone.
- **Proposed.** Nine dimensions of mastery (familiarity, fluency, reconstruction, explanation, discrimination, strategic command, transfer, integration, creation), each with its own durability. No numerical scores until it is known what a score would mean.

## 4. The library

- **Held.** Be generous about what deserves to exist and discriminating about what deserves a student's attention today. Mathematical value and curricular importance are different; importance is computed relative to a student's goals.
- **Held.** The library deliberately exceeds its sources: it completes implicit mathematics, compares proofs, varies hypotheses, extracts techniques, generalises, transfers arguments to other subjects, records obstructions and failed transfers, and returns to the elementary fact with what was learned.
- **Held.** An atom is not a bare record. A proof atom contains a good explanation; a technique atom is a small essay; a comparison says exactly how two arguments correspond. The craft of the best textbooks applies from the first atom.
- **Held.** Content lives in git, is validated, is checked in Lean where possible and is reviewed by an agent who did not write it. Four things are kept apart: validators pass; a formal or computational check passed for a stated scope; another agent reviewed; the owner accepted.
- **Held.** Sources include the chosen textbooks, Mathlib and other formal libraries, Groupprops, the nLab, the Stacks project and Kerodon. There is no drafted canon.

## 5. Glue

**Held.** "Glue" has been used for five different things. They are authored differently and are not one data type.

| Kind | Example | What it is |
|---|---|---|
| Mathematical connection | The product test for groups reduces to a test on the integers. | A statement with a proof: an atom. |
| Explanatory connection | Evaluating at 1 is why the integers suffice. | An explanation or comparison: an atom. |
| Pedagogical decision | Return to the exercise and ask whether changing tactics was needed. | A recorded proposal about teaching this material to a reader in a given state. |
| Authored prose | The paragraphs that carry the reader through. | Writing that belongs to its surrounding development. |
| Composition | Which passages, proofs and exercises this reader gets. | Editorial constraints applied to knowledge of the reader. |

- **Held.** The grain at which mathematics is stored is not the grain at which thought unfolds. A textbook has a memory and a current question; a graph does not. So there is authorship at several scales: inside a proof, between atoms, across a sustained development, between developments, and across years.
- **Held.** An atom shows its own shape. A step or part opens with a small heading or a sentence that says what it does; a list is set as a list; a longer atom is divided into parts, each with a clear reason for coming where it does. How far to divide is judged case by case.
- **Held.** Fine grain serves identity, reuse, verification and tracking. It does not make every atom separately schedulable, and no atom reads like a miniature lesson.
- **Held.** Composition has levels, as atoms make compounds and compounds make larger compounds, up to living things.

  | Level | What it is |
  |---|---|
  | 0 | Atoms. |
  | 1 | A **reading** (called a development until 22 December 2026, and in most of this document): a sustained piece of exposition with its own prose and checks, made of atoms. It is barely one level above an atom. |
  | 2 | An **inquiry**: a small cluster of readings around one question, with the interconnections between them written, and its design and experience thought through as a whole. |
  | 3 | A **treatise**: a cluster of inquiries. |
  | 4 and up | The same again; a "level-$n$ unit" until one exists to be named. |

  The names for levels 2 and 3 are **Proposed**, chosen by an agent at the owner's invitation; "level-$n$ unit" is always acceptable. *Inquiry* is the word the disciplines share: it is what *historia* first meant, it is the scientist's word and the philosopher's, and it is the *quaestio* of the scholastic theologians. *Treatise* is their *tractatus*, the gathering of questions on one matter, and the name mathematics, philosophy and the sciences have all given to a sustained and connected account.

- **Held.** Archē is built the way it is. Work proceeds level by level, a format is multiplied only after it has been found good one level down, and what is learned at level $n$ revises level $n-1$ and, less, level $n-2$. The owner offered this as a way to work, not as a fixed procedure; the strategy sets it out.
- **Held.** A level is not a linear order. Above level 1 the material is a partial order: the student is free to follow tangents, Archē may suggest a spine, and it marks clearly what is spine and what is tangent. Partial orders also suit the visual display of R11.
- **Held.** A connection between two things may deserve a development of its own, which exists only in relation to that connection.
- **Held.** Whoever writes at one level may ask for changes below it: the author of a development or an inquiry can request a new atom or an edit to an existing one. Each request is examined by a capable model before it is acted on, for whether the change is appropriate and whether an addition would duplicate what the library already holds. This matters most once the library is mature.
- **Held.** A development contains **checks**: short pieces of work placed where the mathematics calls for them. A check is an atom with its own Lean certificate, but a dependent one: it lives only in reference to its development, as a temporary definition lives inside one argument. A check that does not ask the student to find a proof has a determinate answer, given through an interactive form (a number, a typed expression such as $A_3$ with a small keyboard for symbols, a choice, blanks with dropdowns, an ordering, or whatever better form is found).
- **Held.** The trial development of 20 December is a good first step and not yet a model. No development is a paradigm for thousands until the levels above it have been worked through; any "reference example" is the reference only for the next few iterations.
- **Proposed.** A development is a few pages to a chapter, with a purpose, a stated assumed background, its own prose, and references to the atoms it uses. Several developments may treat the same mathematics for different readers. A development offers marked places where it may vary (an opening for a reader who solved a given exercise, another for one who did not).
- **Proposed.** Neither extreme is right: a model writing a personal textbook from bare atoms at reading time, or every combination written in advance.

## 6. Study

- **Held.** Nothing is ever completed and there are no courses. Any curriculum is a computed view for a chosen depth, breadth and time.
- **Held.** Personalisation happens at three places, none of them inside the lesson: the order and choice of whole developments and clusters (not of adjacent atoms); how far a topic is deepened, which may turn one elementary theorem into a long undertaking; and the training that follows reading (exercises, review, which neglected technique to exercise).
- **Held.** Difficulty is chosen, not incidental. Early work on a new idea is low in load; hard problems come once the idea is familiar; an exercise should make the student struggle with the thing it is for.
- **Held.** Techniques are trained by increasing variation and distance, and eventually without naming the technique, since choosing a technique and executing it are different abilities.
- **Held.** A related later problem is only an opportunity for review. How the student actually solved it decides whether review happened.
- **Open.** Who or what decides the path: the student, a mentor, an algorithm, a decision model, a general model, or a mixture.

## 7. How it reaches the student

- **Ruled** by R9 to R11: an authored core, served by Archē, studied in Archē, with the connections always in view.
- **Held.** A missing prerequisite blocks progression, not reading. Exploration is free. Prerequisites differ in kind and in the level of mastery they ask for, and the rule must respect that.
- **Held.** Preferences are set outside the lesson, somewhere else in the interface. For example, the student says for a given cluster how far they want depth and lateral connection against speed and vertical progress, and the recommendations adapt.
- **Held.** A good day mixes kinds of work in proportion to the time each demands. If one proof needs hours, that is the day. Otherwise the day is a healthy mix: theory-building, beautiful or powerful results, concrete examples, fairly simple exercises, the many kinds of review, and brand-new topics.
- **Held.** The profile is drawn from all work done in Archē, and the student can ask at any time for a placement test or a quiz that refines it.
- **Held.** Estimated route times are not shown to the student.
- **Held.** Content has three states (draft, machine-checked, reviewed by a human). Whether and how they are shown is not settled and does not block anything before public release.
- **Proposed.** Placement starts with a short interview chosen for information gain (degree, highest level reached, courses taken, books read), after which the student may ask for, or is offered, a specialised placement test.
- **Proposed.** The MCP supplement is for reading the student's own proofs, following unplanned questions and detours, and other work that needs a responsive interlocutor. It draws on the same library and record as the core.

## 8. Beyond mathematics

- **Ruled** by R3; the rest of this section is **Proposed** (from the conversation on the wider vision, whose replies the owner has not expressly endorsed).
- Each discipline keeps its own objects, evidence and practices. A theorem, a historical claim, a passage, an argument, a doctrine, a poem and a musical work are not forced into the shapes mathematics needs.
- Understanding a relation across disciplines is itself an achievement to be taught and returned to.
- Academic scholarship never depends on apologetics. Private reflection is never scored.
- The allocation of a life among worthwhile goods stays a human judgement. Archē explains its recommendations and says when the alternatives cannot be compared.
- Mathematics is built first because its precision makes the machinery tractable, not because it ranks first. The same holds for whatever is built second and third (R3).

## 9. Open questions

Anything open may receive proposals and is settled by iteration and experiment with real study.

1. What evidence shows readiness for a given piece of work, beyond placement.
2. How the kinds of prerequisite and levels of mastery enter the blocking rule.
3. How dense the activity in ordinary exposition should be. It probably depends on the inferred mastery of the prerequisites.
4. Who or what decides the path (section 6).
5. Whether and how the content states are shown.
6. What each capability means exactly, and how each is tested. A proposal is in [the gluing trial](gluing-trial.md).

## 10. Records

These are history. They explain how the vision was reached and do not override this file.

- [The owner's notes](notes.md): each note he gives, recorded in an agent's words with its date and where it was carried into this file or the strategy. New notes go there first.

- [The 27 November conversation](2026-11-27-conversation.md).
- [The 29 November vision statement](vision-statement.md): its fixed points are carried into R1 and R2; H27 is replaced by R3; its research plan ended on 4 December when the owner stopped the loop after the second synthesis.
- [The research reports](../research/README.md) and [second synthesis](../research/synthesis/round-2.md).
- The December conversations with Codex and the worked study conversation on the subgroup product formula, from which sections 2 to 6 are drawn.
