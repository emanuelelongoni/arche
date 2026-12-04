# Format of a test lesson (v0)

Read this file in full before writing or checking anything under `lessons/`.

Test lessons are prototypes. On 4 December 2026 the owner stopped the research loop and ruled that the next step is to design and test new approaches directly, starting with many test lessons written in depth. This format is a first attempt, built from the second research synthesis (`docs/research/synthesis/round-2.md`). Every choice below is **assumed**, not ruled: it is a default taken so that writing can start, and the lessons are the test of it.

## 1. What the library is made of

The library is made of small **units**. A **lesson** is an authored route through a handful of units, with connecting text, written to be studied in one or two sittings. Units are stored inside lesson files and carry stable ids, so that they can later be cut out and recombined.

| Kind | What it is |
|---|---|
| `definition` | One definition. A concept with several equivalent definitions gets one unit, with each formulation named. |
| `theorem` | One statement that is proved: theorems, propositions, lemmas and corollaries alike. |
| `proof` | One proof of one statement. A statement may have many proofs. Each proof records what it uses. |
| `example` | A worked instance, or a non-example. |
| `false-statement` | A plausible statement that is false, with a witness. These are how a result is told apart from its near neighbours. |
| `pair` | Two instances set side by side, with a prompt asking what they share. |
| `exercise` | A task for the learner, with a full solution. |

Techniques are units too, but they live in their own files (section 7), because they cut across lessons.

## 2. Where things live

```
lessons/
  FORMAT.md                     this file
  README.md                     state of the library, cluster by cluster
  blueprint/clusters.yaml       every cluster: scope, order, anchor ids
  blueprint/<cluster>.yaml      planned lessons and units of one cluster
  techniques/registry.yaml      every technique: id, name, the move in one line
  techniques/<slug>.md          technique lessons
  groups/<cluster>/             one directory per cluster, owned by one session
    README.md                   the cluster's default route and status
    NN-<lesson-slug>.md         lessons, numbered in the order of the default route
    checks/*.py                 scripts that check concrete claims
    proposals.yaml              new techniques, cross-cluster links, disputed items
```

**Ownership.** A session writes only inside its own cluster directory. Shared files (`FORMAT.md`, `README.md`, `blueprint/`, `techniques/`) are written only by the orchestrating session. If you need a new technique, a change to another cluster or a change to this format, record it in your cluster's `proposals.yaml`.

## 3. Ids

Ids are lower case, with dots between parts and hyphens inside a part.

| Thing | Id | Example |
|---|---|---|
| Cluster | `grp.<cluster>` | `grp.actions` |
| Definition or theorem | `grp.<cluster>.<slug>` | `grp.actions.orbit-stabiliser` |
| Proof | `<statement id>.proof-<slug>` | `grp.actions.orbit-stabiliser.proof-coset-bijection` |
| Example | `grp.<cluster>.eg-<slug>` | `grp.actions.eg-cube-rotations` |
| False statement | `grp.<cluster>.false-<slug>` | `grp.cosets.false-converse-of-lagrange` |
| Pair | `grp.<cluster>.pair-<slug>` | `grp.actions.pair-cube-and-square` |
| Lesson | `lesson.grp.<cluster>.<slug>` | `lesson.grp.actions.orbit-stabiliser` |
| Exercise | `x.grp.<cluster>.<lesson-slug>.<nn>` | `x.grp.actions.orbit-stabiliser.07` |
| Technique | `tech.<slug>` | `tech.let-the-group-act` |
| A standard group | `grp.zoo.<group>` | `grp.zoo.d4` |

- The slug of a proof names its idea, not its number: `proof-coset-bijection`, never `proof-2`.
- Use the id the blueprint gives a statement. Add ids freely inside your own cluster for anything the blueprint did not plan.
- You may write a proof of a statement that another cluster owns. Its id still extends the statement's id. List it in `proposals.yaml` under `cross_cluster_proofs`.
- **Refer to any unit, lesson or technique by id in double square brackets:** `[[grp.cosets.lagrange]]`. Do not write relative links between lessons. The gate checks that every reference resolves to something written, something planned in the blueprint, or a technique in the registry or in your proposals.

## 4. A lesson file

A lesson is one Markdown file with YAML front matter.

```yaml
---
id: lesson.grp.actions.orbit-stabiliser
title: Orbits, stabilisers and the orbit–stabiliser theorem
cluster: grp.actions
state: draft
assumes:
  - id: grp.cosets.lagrange
    reason: Proof A counts the cosets of the stabiliser and uses the formula for the index.
techniques: [tech.let-the-group-act, tech.fibres-are-cosets]
connections:
  - from: grp.actions.orbit-stabiliser
    rel: generalises
    to: grp.cosets.lagrange
    reason: Lagrange's theorem is the case of a group acting on itself by left multiplication.
checks:
  scripts: [checks/orbit_stabiliser.py]
  attack: {date: 2026-12-04, objections: 5, open: 0}
---
```

- `state` is always `draft`. Never write `reviewed`: only a person may, and no person has read these.
- `assumes` lists what the lesson's default route takes as known. Every entry needs a specific reason: say which proof or statement uses it, and for what.
- `techniques` lists the techniques the lesson's proofs and solutions use.
- `connections` holds relations between units, each with a reason that could be checked. `rel` is one of `uses`, `generalises`, `specialises`, `equivalent-to`, `same-idea-as`, `contrasts-with`, `illuminates`. If you looked for a connection and found none, say so in the Connections section; do not invent one.
- `checks` records what was done to this lesson (section 8).

### Unit markers

Each unit starts with an HTML comment on its own line, directly above the unit's heading or bold label. A unit ends at the next marker or the next `##` heading.

```
<!-- unit: kind=theorem id=grp.actions.orbit-stabiliser check=attacked -->
<!-- unit: kind=proof id=grp.actions.orbit-stabiliser.proof-coset-bijection of=grp.actions.orbit-stabiliser check=attacked -->
<!-- unit: kind=exercise id=x.grp.actions.orbit-stabiliser.07 form=prove marking=judged level=2 check=attacked,script -->
```

| Attribute | On | Values |
|---|---|---|
| `kind` | all | the kinds of section 1 |
| `id` | all | section 3 |
| `of` | `proof` | the id of the statement proved |
| `form` | `exercise` | `compute`, `true-false`, `example-hunt`, `order-lines`, `find-flaw`, `fill-step`, `prove`, `explore` |
| `marking` | `exercise` | `rule` if the answer can be marked by a fixed rule; `judged` if marking needs someone to read a proof |
| `level` | `exercise` | `1` routine, `2` standard, `3` hard, `4` a challenge |
| `check` | all | comma-separated: `none`, `attacked`, `script`, `disputed` (section 8) |

### Sections, in this order

Every lesson has these eight `##` sections, with exactly these headings.

**`## Two cases first`.** A `pair` unit: two concrete instances worked far enough that the reader can see the phenomenon, then a prompt asking what the two share, with the answer inside `<details>`. This comes before any general statement. If no honest pair exists for a lesson, write one sentence saying why, in place of the pair.

**`## Statements`.** The definitions and theorems, stated exactly, each as its own unit. Give every hypothesis. Say which hypotheses are used where, if that is short.

**`## Proofs`.** Each proof is its own unit, in this shape:

- *Idea.* One or two sentences giving the idea of the proof, before the proof.
- The proof, as **plain linear prose**. Every step states its warrant. Cite what is used by id.
- *Uses.* The units the proof uses, after the proof. Prerequisites belong to proofs, not to statements.
- *Packaging.* Direct, contrapositive, contradiction, induction (say on what), minimal counterexample, and so on.

Give at least two proofs with different ideas wherever the mathematics offers them, and after them a short paragraph comparing them: what each uses, what each shows that the other hides, and which generalises. Two proofs with the same idea in different packaging count as one idea; say so.

**`## Examples and false neighbours`.** Worked examples and non-examples, then `false-statement` units. For each false statement give the statement, why it is tempting, a witness, and the exact step at which the tempting argument fails. Drop each hypothesis of the main theorems in turn and show what goes wrong, wherever a witness exists.

**`## Exercises`.** See section 5.

**`## Techniques in this lesson`.** For each technique used: its id, the move in a sentence, where in this lesson it was used, and **where else it appears**, with ids. This section comes after the exercises on purpose (section 6).

**`## Connections`.** A paragraph or a list in prose, matching the `connections` in the front matter: what the lesson's results use, what uses them, what they generalise or specialise, and what they are easily confused with.

**`## Check record`.** What was checked and how (section 8), with every objection the attacker raised and how it was answered.

## 5. Exercises

A lesson goes in depth through its exercises. Write **at least twelve** per lesson, across **at least five forms**, and at every level from 1 to 3; add level 4 where the mathematics has a good one.

- Every exercise has a **full solution** inside `<details><summary>Solution</summary> ... </details>`, written to the same standard as a proof in the Proofs section. Leave a blank line after the `<summary>` line and before `</details>`, or the mathematics will not render.
- **The statement of an exercise never names the technique** it needs, and never says "use the previous theorem". After the solution, still inside `<details>`, give `**Techniques.**` with ids and `**Where else.**` with one to three other places the same move appears, by id. Tag a technique only if the solution makes the move the registry records for it. A solution that only reads off a definition or applies a statement directly says `**Techniques.** None from the registry.` and then, in one sentence, what it does instead.
- Exercises must not all be cued by the lesson they sit in. In every lesson include at least three whose solution uses a result or technique from another lesson or cluster, without saying which.
- Forms that a fixed rule can mark (`marking=rule`):
  - `compute`: a definite answer (a number, a list, a subgroup).
  - `true-false`: a statement to settle, with a proof or a witness. The verdict is rule-marked; the reason is in the solution.
  - `example-hunt`: produce an object with stated properties, or show none exists.
  - `order-lines`: the lines of a proof, shuffled and lettered; the answer is the order. Add one or two lines that do not belong.
  - `find-flaw`: a proof with exactly one wrong step; the answer is the step and the reason.
  - `fill-step`: a proof with one step missing; supply it.
- Forms that need a reader (`marking=judged`):
  - `prove`: a proof to write.
  - `explore`: an open task with several parts: find a pattern, state a conjecture, test it, prove or refute it. The solution gives one good line of development and says what else a reader might find.
- Cover the standard exercises of the subject: any fact a thorough textbook would set as an exercise on this topic belongs here or in a neighbouring lesson, in our own words.
- The last lesson of every cluster is a **mixed sheet**: at least twenty exercises that draw on the whole cluster and on earlier clusters, in no order that cues the method.

## 6. Techniques are named after the attempt

The research found that crafts teach with a technique's name and test its choice without it, and that naming the technique before an attempt goes against the evidence. So:

- Proofs in the Proofs section may name techniques, since the reader is being shown.
- Exercise statements never do. The name appears only inside the solution's `<details>`.
- The "where else it appears" lists sit after the exercises.

## 7. Techniques

`lessons/techniques/registry.yaml` lists every technique with an id, a name and the move in one line. Use those ids. If a proof or solution turns on a move that is not in the registry, add it to your `proposals.yaml`:

```yaml
techniques:
  - id: tech.count-fixed-points-mod-p
    name: Count fixed points modulo p
    move: When a p-group acts on a finite set, the number of fixed points is congruent to the size of the set modulo p.
    instances: [grp.pgroups.centre-nontrivial.proof-class-equation, x.grp.sylow.existence.04]
    near: [tech.count-two-ways]
```

A move earns a technique unit when it is used in at least three places that are not copies of one another, and when a reader could fail to think of it. A theorem can also be a technique: record the theorem as a unit and the habit of reaching for it as a technique.

### Technique lessons

A technique that is used across several clusters gets a lesson of its own, at `lessons/techniques/<slug>.md`, where `<slug>` is the technique id without `tech.`. A lesson on a statement asks "why is this true?"; a technique lesson asks "how would I have thought of that, and when should I reach for it?". Its exercises practise the choice of a technique, which a lesson on one statement cannot do.

Front matter: `id: lesson.tech.<slug>`, `title`, `technique: tech.<slug>`, `state: draft`, `near` (the technique ids it is contrasted with) and `checks` as in section 4.

The `##` sections, in this order:

1. `Three problems first`. Three problems from three different clusters that the one move solves, stated without naming it, each with its solution behind `<details>`. Then the prompt: what did the three solutions share?
2. `The move`. What you do, what you need for it and what it gives, in a few sentences.
3. `The cue`. What in a problem suggests the move, and what looks like the cue but is not.
4. `Worked instances`. Four to six short complete arguments from at least three clusters, in order of increasing disguise, each an `example` unit with id `tech.<slug>.eg-<name>` that names the statement it serves by `[[id]]`.
5. `Where it fails`. Two or three situations where the move looks available and breaks, each a `false-statement` unit with id `tech.<slug>.false-<name>` and a witness.
6. `Near techniques`. For each technique in `near`: one problem where both work, compared, or one problem where this move works and the near one does not, or the reverse.
7. `Choose the technique`. At least twelve exercises with ids `x.tech.<slug>.<nn>`, drawn from at least four clusters. No statement names a technique. About half are solved by this move; the others need a near technique or a different idea, so the reader must decide. Each has a full solution in `<details><summary>Solution</summary>` that starts by saying how the choice could have been made, then `**Techniques.**` and `**Where else.**` as in section 5.
8. `Where it lives`. Every place the move is used, by id.
9. `Check record`, as in section 8.

## 8. Checking, and what may be claimed

Agents erred at every stage of the first case study. Nothing here has been read by a mathematician, and every unit says how it was checked.

- `check=none`: written and not checked.
- `check=attacked`: a second agent, given only the text, re-derived the proof or solution independently and tried to break it; every objection is answered in the Check record.
- `check=script`: every concrete claim in the unit (an order, a count, a list of subgroups, a class equation) is asserted by a script in `checks/`. The script names the unit id beside each assertion.
- `check=disputed`: the attacker and the writer did not agree, or an error is suspected and not yet fixed. **Mark it; never delete it.** Put a visible line under the unit: `> **Disputed.** ...` saying what is in doubt.

Rules for check scripts: plain Python with `assert`, using `sympy` where it helps (`pip install sympy`; `sympy.combinatorics` has permutation groups); one script may serve several lessons; each must finish within a minute and print one line per unit checked.

Nothing is ever marked reviewed, proved or machine-checked. Lean is not used in this version.

## 9. Writing

- **Everything is written in Archē's own words.** Write from the mathematics. Do not copy or closely paraphrase any book, set of notes or website, and do not reproduce a source's exercise sets or their order. Standard names of theorems are fine. Never commit a book, a PDF or an extract from one.
- English, British spelling (neighbourhood, generalise, centre, normaliser, stabiliser).
- Plain words. Do not write "clearly", "obviously", "trivially", "it is easy to see" or "the reader may check": give the reason, or set it as an exercise with a solution.
- Say what each symbol is when it first appears in a unit. A unit should be readable on its own once its `Uses` are known.
- Give the reason before the formula where that is short.
- Do not address or describe the learner's feelings. No praise, no points, no "well done".

### Mathematics in Markdown

- Inline mathematics in `$...$`, displayed mathematics in `$$...$$` on lines of their own, with a blank line before and after.
- Write standard LaTeX that KaTeX accepts. The gate renders every formula.
- So that formulas also display on GitHub: write `\lbrace` and `\rbrace` for set braces, not `\{` and `\}`; write `\ast` for an asterisk; do not put `|` characters of a formula inside a Markdown table; inside `$$...$$` use `\begin{aligned}...\end{aligned}` for more than one line.
- Notation: $H \le G$ for a subgroup, $N \trianglelefteq G$ for a normal subgroup, $[G:H]$ for the index, $\langle S \rangle$ for the subgroup generated by $S$, $|g|$ for the order of an element, $Z(G)$ for the centre, $C_G(x)$ and $N_G(H)$ for centraliser and normaliser, $g \cdot x$ for an action, $G_x$ for a stabiliser, $G \cdot x$ for an orbit, $C_n$ for the cyclic group of order $n$, $D_n$ for the dihedral group **of order $2n$**, $S_n$ and $A_n$, $Q_8$, $V_4$. Groups are written multiplicatively with identity $e$ unless a lesson says otherwise. Permutations compose right to left: $(\sigma\tau)(i) = \sigma(\tau(i))$. Actions are left actions.

## 10. Before every commit

```sh
python3 tools/check_lessons.py                 # the gate; must exit 0
python3 tools/check_lessons.py --run-checks    # also runs every script in checks/
python3 tools/validate.py && python3 -m pytest -q tests
```

Commit and push after every finished lesson. A session's machine can be reclaimed, and unpushed work is lost.
