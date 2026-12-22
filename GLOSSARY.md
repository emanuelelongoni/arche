# Archē glossary

Two vocabularies live in this file. **Part 1 is current**: the atom library and the teaching built on it, as set out in [the vision](docs/vision/vision.md) and [the strategy](docs/vision/strategy.md). **Part 2 is the frozen graph** and is kept only so that the frozen files stay readable. Where a word appears in both, Part 1 wins everywhere outside `graph/`, `spec/` and `jobs/`.

Terms marked *(proposed)* come from the strategy and are not yet ruled on by the owner.

## Part 1: the library and its teaching

**Atom**:
One exactly identified piece of mathematics, in one file with a stable ID: a definition, statement, proof, example, refuted claim, witness, problem, solution, comparison, technique, object, construction, representation or explanation. An atom is written to be read on its own. It is the unit of identity, reuse, verification and tracking.
_Avoid_: node, unit, card, lesson

**Cluster**:
A named neighbourhood of atoms with a stated scope. Personalisation chooses and orders clusters and readings, not adjacent atoms.

**Relation**:
A typed link from one atom to another with a reason that can be checked. An atom owns its outgoing relations.

**Technique**:
A reusable way of arguing, written as an atom, with the places it occurs. An umbrella word: a setup, a strategy, a tactic, a single move or a chain of moves. It may cover one line of a proof, a part, or a sequence of parts, and techniques are made of smaller techniques. Choosing a technique and executing it are different abilities.

**Capability**:
One thing a student can do with one atom: read it, state it, recognise where it applies, apply it, select it unprompted, reconstruct its proof, explain it. Each is defined by the task that shows it; the definitions are proposed in [the gluing trial](docs/vision/gluing-trial.md#the-capabilities-defined). Capabilities, not atoms, are what a student has or lacks.
_Avoid_: mastery level, score

**Prerequisite**:
A named capability on a named atom that a piece of work needs, with the reason. Never a whole subject. A missing prerequisite blocks progression and leaves reading free.

**Glue**:
A loose word for five different things, which are never one data type: a mathematical connection (an atom), an explanatory connection (an atom), a pedagogical decision, authored prose, and composition. Say which is meant.

**Reading**:
A sustained piece of exposition, from a few pages to a chapter, with a purpose, a stated assumed background and its own prose, citing the atoms it uses. The unit of teaching. Several readings may treat the same mathematics for different readers.
_Avoid_: development (the older word, kept in the IDs `dev.*`, the folder `library/developments` and older documents), lesson (that is the instance), study page, route

**Block** *(proposed)*:
One item in a reading: an atom shown from the library, a passage of prose, an activity, or a slot the server fills.

**Activity** *(proposed)*:
Mathematical work placed inside a reading: a check or an exercise (a problem atom).

**Check**:
A short piece of work placed in a reading where the mathematics calls for it. A dependent atom: it has its own Lean certificate and lives only in reference to its reading. Unless it asks for a proof it has a determinate answer, given through an interactive form.

**Inquiry** *(name proposed)*:
The level-2 unit: a small cluster of readings around one question, with the interconnections between them written and the whole thought through as teaching.
_Avoid_: cluster (that is an inventory of atoms), course, module

**Treatise** *(name proposed)*:
The level-3 unit: a cluster of inquiries.

**Change request** *(proposed)*:
A ticket from the author of a reading or inquiry asking for a new atom or an edit to an existing one, reviewed for appropriateness and redundancy before it is acted on.

**Level**:
A scale of composition. Level 0 is atoms, level 1 readings, level 2 inquiries, level 3 treatises, and so on; "level-$n$ unit" is always acceptable. Above level 1 the material is a partial order with a suggested spine and marked tangents, not a sequence.

**Lesson**:
A reading as one student actually receives it: variants chosen, slots filled, stored as read. Two students may never read the same lesson. A lesson has no fixed length and may span several sessions.

**Session**:
What a student happens to do in one sitting. It may end one lesson, review older work and begin another.

**Record**:
The private history of one student's work, kept as events: what they encountered, attempted, were told, and did alone. The **profile** is the present picture of capabilities read off the record.

**Curriculum**:
A computed view of the library for a chosen depth, breadth and time. Nothing is ever completed.

**Draft / machine-checked / reviewed**:
The three states of content. Four facts are kept apart and none implies the next: validators pass; a formal or computational check passed for a stated scope; another agent reviewed the mathematics; the owner accepted it.

---

# Part 2: the frozen knowledge graph

The vocabulary of the Archē knowledge graph: the topics a learner meets, the relations between them, and the routes and checks built on them. `spec/SCHEMA.md` is the authority; this file only names things, and where the two disagree the schema wins.

## Language

### Nodes

**Node**:
One schedulable topic that a learner can be taught, practise and review in a single sitting of 15–45 minutes. The node is the unit of gating.
_Avoid_: lesson, concept, card

**Knowledge point** (KP):
One move a learner can make inside a node (state a result and recognise its hypotheses, carry out a standard argument, produce or refute an example), taught as one worked example followed by practice. KPs are the unit of spaced repetition; a node has 2–5 of them.
_Avoid_: step, skill, learning objective

**Stub**:
A placeholder node that needs only an id, title, course, kind and status, so that edges can point at it before it is written. A stub is work still to do.

**Draft**:
A node written by an agent that passes the validator but that no human has signed off yet.

**Reviewed**:
A node a human has signed off. Agents change it only through a job that names it.

### Edges

**Requires**:
The gating relation: A requires B when a learner must have mastered B before starting A, under the viewpoint in force. Every requires edge carries a reason naming the specific use, and only the transitive reduction is stored.
_Avoid_: depends on (that is for jobs), related to

**Encompasses**:
The review-credit relation: A encompasses B with weight w in (0, 1] when a successful review of A also counts as w of a review of B, because practising A exercises B. B should be an ancestor of A.
_Avoid_: subsumes, includes

**Illuminates**:
A non-gating cross-link: learning A sheds light on B, typically by reinterpreting it (often categorically). It never affects gating or scheduling.
_Avoid_: see also, related to

### Routes

**Choice group**:
A named alternative inside a node's requires: a set of options, each a (possibly empty) list of requires edges, plus a default; a learner needs all the edges of one option. The group id is global, so every node that uses it gives the same option names and default.
_Avoid_: branch, alternative prerequisite

**Viewpoint**:
A choice of one option in every choice group (a group it doesn't mention takes its default), which turns the requires graph into a plain DAG. The current viewpoints are `classical` and `npov`.
_Avoid_: track, curriculum, perspective

**Active node**:
A node that exists under a given viewpoint: it has no `only_in`, or its `only_in` names that viewpoint. Only active nodes are part of that viewpoint's DAG, and an active node may not require an inactive one.

### Coverage and checking

**Coverage item**:
One item of a course's syllabus, named `<course-id>#<item-id>`, which some draft or reviewed node must cover. Courses say what must be covered, never in what order.
_Avoid_: requirement, objective

**Anchor**:
A fully qualified Lean name in the pinned Mathlib (or in Lean core) for the main statement or definition of a knowledge point. Lean, not the validator, decides whether an anchor exists.
_Avoid_: reference, citation

**Verification tier**:
How far Lean can check a node: `formal` (the key statements of every KP are anchored), `partial` (some are) or `informal` (none can be, for example univalent content).

### Work

**Job**:
One small unit of agent work that ends in one pull request a human can review in 20–30 minutes. It moves through open, claimed, in-review and done.
_Avoid_: task, ticket (those are GitHub issues)
