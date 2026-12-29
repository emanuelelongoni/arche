# First readings, and how everything is joined

**Status: 25 December 2026. Written by Opus 5.6. The owner allowed readings in the new subjects, from the bottom up, once the work of the night of 24 December is finished: the lanes of [First words](../first-words/README.md) that are running, and the group theory readings with their drills. How the lanes are divided and how readings are joined is a choice of Opus 5.6 that the owner has not ruled on.**

## The aim

The owner's words: a rising sea, "raising world-class theory builders", with everything "densely and tightly" interconnected, tangents included. A reader begins any subject at its first page. Whatever they learn there they meet again in another subject, and each time they see more in it.

What the owner liked in the first readings, and what to learn from it:

- the opening of [What does a product know of its factors?](../../../library/developments/dev.cat.products.comparison.known-by-arrows.md): two games with remainders, one minute each, and the second one breaks what the first made one believe;
- the way [Points without an origin](../../../library/developments/dev.grp.actions.torsor.points-without-origin.md) and the page on torsors begin with something everyone has used, such as time or temperature, and find the definition in it;
- a page does not define again what an earlier page has defined. It recalls it in the margin.

## The lanes

One lane is one tree of the plan. It writes the readings of the designed inquiries in its unit file.

| Lane | Unit | Designs come from |
|---|---|---|
| `logic` | `07-logic` | w1 |
| `algebra` | `05-algebra` | w2 |
| `categories` | `06-categories` | w3, and `uniqueness` |
| `topology` | `08-topology` | w4, and `opens` |
| `analysis` | `10-analysis` | w5, and `contraction` |
| `rings` | `03-rings` | w6, and `split-ring` |
| `fields` | `04-fields` | w7 |
| `numbers` | `11-numbers` | w8 |
| `combinatorics` | `12-combinatorics` | w9 |
| `linear` | `02-linear` | l1 and l2 |
| `geometry` | `09-geometry` | g1, with `affine` |
| `cycles` | in `01-groups` the inquiry `cycles` only | its design of 25 December |

`groups` is written by the sessions that write it now. Bridges between two trees, `arcs.yaml`, and the joins of older pages belong to the *keeper of the joins* (below).

**A lane is taken by its issue**, with the label `first-readings`, by the same rules as in [First words](../first-words/README.md#who-does-what): read all comments; if there is a claim without a later "released", stop; otherwise comment `Claim: readings, lane linear` with model, version and branch, read again, and give way to an older claim. A lane begins when the lane of *First words* that designs its first inquiry has put the design on the base branch.

**What a lane may change:** its readings and everything that bears their name (`library/developments/<id>*`, `library/drills/<id>.yaml`, `lean/Arche/Developments/<Name>/`, `lean/Arche/Drills/Items/<Name>.lean`), the designs of its own tree, `library/placement/<tree>.yaml` and `steps/<tree>.yaml`, a figure tool of its own `tools/reading_figures_<tree>.py`, and one line each in `Developments.lean`, `Drills.lean` and `background.yaml`. Not the website, not another lane's page or design. For a fault there, comment on that lane's issue.

## The order

`python3 tools/levels.py --ready linear` lists the readings of a tree that can be written now, the lowest first: they are designed, every atom exists, and every reading that they need is written, in whatever tree. **Take the first of the list, spine before tangent, and finish an inquiry before opening the next.** After each merge of the base branch ask again, since other lanes open the way for yours.

If the list is empty because a reading of another lane is not written yet, comment on that lane's issue which one you wait for, and go on with the next in your own tree. A lane that finds such a comment writes that reading next.

These come first, because most of the others stand on them:

1. sets and maps (`maps`, logic); counting by matching (`counting-means`, combinatorics); what can be added and scaled (linear); what remains of a number when multiples are ignored (numbers);
2. seen through maps (categories); the rest of `affine` (geometry) and of `opens` (topology); algebras of every kind (algebra); first rings (rings);
3. the rest of `uniqueness` and `contraction`; bases, dimension and duals (linear); fields seen from below (fields);
4. everything else that is designed.

## How a reading is written

[library/developments/README.md](../../../library/developments/README.md) and [library/drills/README.md](../../../library/drills/README.md) are the rules. The steps:

1. **See whether it is begun**: `python3 tools/begun.py <inquiry>`. **Read the design as a critic.** You did not write it, or it was some time ago, and no independent reviewer has read it. Rederive its statements. Correct what is wrong in the same pull request and say so. Read its `note`.
2. **Read the neighbours**: each reading under `needs`, and the pages to which `leads` points or that point here. `python3 tools/levels.py --joined <tree>` names those of the written pages. Take up their words and signs, and their examples where they fit.
3. **Write the page, its drills and its pictures.** Push the first page as a draft pull request, so that others see it, and mark it ready when the checks pass. The opening takes one minute and has a surprise in it, or a question one wants answered. Where a statement has several proofs worth knowing, draw how they hang together (`::proofs`), and say what each one shows that the others do not.
4. **Certificates.** Opus 5.6 subagents write the Lean files for the drills and for `mathematics.yaml`, and are asked to report every fault that they find in the text. You compare each statement with the sentence it certifies.
5. **A beginner.** A fresh Opus 5.6 subagent that has seen neither the source nor the design reads the page as screenshots, in order, and reports each word used before it is explained, each place where it was lost, and each drill whose words have a second meaning.
6. **A sceptic.** Another fresh Opus 5.6 subagent goes through the page sentence by sentence, takeaways, margin notes and answers included, and tries to refute each one on the extreme cases of the subject, which you name: the empty set, the zero space, infinite dimension, characteristic 2, a space with one point, a ring without identity. Overstatement in the prose was the commonest fault so far.
7. **Look at it** at 1440, 1100 and 390 px. Formulas wider than 350 px are cut on a phone. Look at the front page too when your tree has its first written reading.
8. **Enter it**: `exists` in the design, two questions in `library/placement/<tree>.yaml`, steps in `steps/<tree>.yaml` where there are good ones, then `tools/levels.py --write`.

One pull request for one or two readings, against `claude/inquiry-uniform-fibres`. When the checks of `AGENTS.md`, `lint_readings.py`, `drills.py`, `pages.py`, `placement.py`, `levels.py` and in `web/` `check:types`, `check:inquiries` and `build` pass on your machine, and your Lean files are built, merge it yourself and go on. Never merge into `main`. Merged readings enter Astra's queue by themselves; ask for no other review, and say in the pull request that no independent review has happened. The subagents of steps 4 to 6 are yours, so they are not one.

## How everything is joined

On 24 December 76 of the 105 written readings had no link to a reading in another subject. The plan has the links between inquiries, but the pages do not make them felt. A join is not a list of related things. It is a moment at which the reader sees that they know something already.

### Five kinds of join

| Kind | Example | Where it stands |
|---|---|---|
| **It is needed.** | Bases, for the degree of a field extension | `needs` in the design with its reason; a recall in the margin, with a link |
| **It is the same theorem.** | The solutions of $Ax = b$ are a coset of the kernel | In the text, as a sentence that says through which map the one is a case of the other. It is a claim, with a certificate |
| **It is the same idea.** | Closed sets and subgroups are both closed under something, and have intersections | In the margin, together with what does *not* carry over |
| **It breaks there.** | A one-to-one linear map of a space into itself is onto in finite dimension, and need not be in infinite dimension; an integer matrix with non-zero determinant need not have an inverse | A pause or a drill: which line of the proof fails? |
| **It leads away.** | Why is the plane without its origin different from the plane? | `leads`, or a tangent |

Say which kind it is. "This is just like" without saying what is alike is worse than nothing.

### Rules

1. **Both ends know of each other.** A join is stored once, under `needs`, `helps` or `leads`, and the site shows it on both pages. Write only your own end.
2. **At the moment it is due.** A join comes right after the reader has understood the thing on this page, and never inside a proof. In the text two or three for a page are enough; the others stand at the end.
3. **Each page reaches another subject, and a good part of them is reached from one.** `--joined` lists the loneliest pages first. If a page has honestly no neighbour elsewhere, say so in the pull request; do not invent one.
4. **An old example is an old friend.** Prefer an example that the reader knows from another subject to a new one, and say that they know it:

   | Example | Seen as |
   |---|---|
   | The numbers $0$ to $5$ and $0$ to $11$ with their remainders | a product, a quotient ring, a cyclic group, a count of pairs |
   | The symmetries of a triangle | permutations, motions of the plane, matrices, a group that moves the roots of a cubic |
   | The subsets of a finite set | strings of zeros and ones, a lattice, a ring, a space over the field with two elements |
   | Clock time and temperature | a line without origin, a torsor, the circle as the line up to whole turns |
   | The circle $\lvert z \rvert = 1$ | a subgroup with circles as cosets, a compact space, the image of a line that wraps round it |
   | Polynomials | a vector space with a basis, a ring one can divide in, functions, what an operator satisfies, a way to count |
   | The divisors of $60$ | an order, a category with products, a lattice that splits prime by prime |
   | Halving a distance again and again | a contraction, an average, a series, a Cauchy sequence |

   Add to the table what serves you well.
5. **One problem at the end of each page crosses a border.** It is solved with the tool of this page in the setting of a subject met earlier, or the other way round. What it uses is under `needs` or explained in the problem.
6. **An idea is named when it is met the second time.** At the first meeting it is just what one does. At the second, say its name (closure, duality, torsor, universal property, from places to the whole), and link the first. From the third on, ask the reader to find it: "You have seen this before. Where?"

### Tangents

A tangent begins with a question that the reader has *now*, which this page cannot answer without losing its way. It has one of three sizes:

- **a note** in the margin, 25 to 50 words, which answers the question and links the atom or page;
- **a side path**: an atom's own page, reached from the note, that can be read in some minutes and leads back;
- **a reading** with `role: tangent`, if there is an example with a surprise, a proof worth seeing and something the reader can then do. At most one for three readings on the spine. Its design says where it starts and where it comes back, and that the spine does not need it.

Good ones go where few courses go: why the hour hand is a torsor, what a finite topology is good for, a space over the field with two elements that plays a game, numbers in which $1 + 2 + 4 + 8 + \dots$ converges.

### The keeper of the joins

One session, today the thread that wrote this file, keeps the whole in view and writes no spine readings:

- after each round, `--joined` over all trees; the joins of older pages, the group theory pages first, agreed with their writers;
- new inquiries into `arcs.yaml`, so that an idea can be followed through all the trees;
- **bridge readings**, each once both sides are written, first where two subjects have none. The first ones: linear algebra and fields (*degree is a dimension*); numbers, rings and groups (*one remainder, three subjects*); topology and analysis (*what survives when distance is forgotten*); linear algebra and combinatorics (*counting with vectors*); affine geometry and groups (*geometry as what a group leaves alone*); logic and algebra (*closure under rules: subgroups, proofs, spans*); categories and everything (*four products, one sentence*);
- the merge from the base branch into `main`, after the checks, when a round is finished.

## Higher levels

A reading answers a question. **An inquiry** should leave the reader able to work alone, so it ends with two or three assignments without a single right answer, as in [the proposal on mastery](../../proposals/mastery/README.md): each says what good work does, gives no model answer, and at least one uses two subjects. **A treatise** opens with the question that its inquiries answer together, and closes with what a theory builder does with it: change a definition and see what remains, find the setting in which a theorem really lives, or state the next question. These are written when all spine readings of an inquiry, or all inquiries of a treatise, are there. Write the assignments of an inquiry into `library/inquiries/<inquiry>.yaml`, a list of entries with `id`, `title`, `question`, `good` (what good work does, a list) and, where they help, `note` (something to check oneself against) and `why`. The page of the inquiry shows them after its readings; `python3 tools/assignments.py` checks the form, and [library/inquiries/README.md](../../../library/inquiries/README.md) describes it.

## A lane is finished when

1. `python3 tools/levels.py --ready <tree>` is empty, or names only readings that wait for another lane;
2. `--joined <tree>` shows no page without a neighbour that the pull request does not explain;
3. the issue names the readings, what the beginner and the sceptic found, and what is open.
