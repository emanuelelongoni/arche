# Record of the runs

Newest first. Each entry says what was asked, what would have counted against the idea, what was found, and what comes next. Everything here is by the model named in the entry. No other agent has reviewed it.

## Run 1, 25 December 2026 (Opus 5.6)

### Measurements

33,496 atoms, 6,684 proved statements, 613 with several proofs, 94 of these without a comparison. 11 atoms cannot be reached from nothing with one proof each. 44 links between readings left out because of circles. Commutators: 21 atoms against 54, 2 clashes. Needs carried along a likeness: 12 of 66. Links between trees: 722 of 2,686.

### 1. Should a theorem open with the proof its reader is ready for?

**Against the idea:** the first proof is seldom out of reach while another is not. No threshold was fixed beforehand, which was a mistake.

**Test.** `python3 tools/shape.py ready`. 458 theorems have several proofs with recorded needs and a place in the plan. 150 invented readers know a random part of the plan's 1,336 readings, closed under what each reading needs, with a tenth forgotten. Each theorem is met when its reading is the reader's next one. A proof is ready if the reader has every reading that shows something it needs directly.

**Found.** The first proof is not ready in 33.7% of the meetings. In 19.9% no proof is. So in 13.8% another proof would have been readable at once, which is two fifths of all the failures. With a second kind of invented reader, who has read further in the easier parts of the plan, the numbers were 28.0% and 16.6%.

Changing the order for everybody hardly helps. In a second draw the first proof was not ready in 34.4% with today's order, 33.1% with the proof that needs least placed first, 37.4% with a random order, and 20.3% when the order was fitted to the reader. (These came from a script that was not kept.)

Today's order is an accident: `web/lib/repo.ts` sorts the ids, so the proofs of a theorem stand in alphabetical order of their names.

**Limits.** The readers are invented. Only needs that were written down and have a place in the plan are counted. It concerns theorems with several proofs, about one in eleven.

**Proposal for the site.** Where a theorem has several proofs, mark those whose needs the reader has, and put one of them first. Everyone still sees all of them. A reader about whom nothing is known sees today's page.

**Ruled on by the owner the same day: yes, for the pages of theorems.** Visitors see a page that is the same for everybody, with a list before each proof of what one needs to follow it. Somebody who is signed in, and of whom enough is known, gets the proofs in the order in which they can follow them. Nobody ticks anything. It is built so (`web/components/study/Routes.tsx`; the rules are in `web/DESIGN.md`, "A theorem").

The order uses what `/next` knows, on this day 91 readings on groups. 94 of the 613 theorems with several proofs have a proof all of whose needs lie in those readings. For an invented reader who has the first 30 of the 91 readings, 81 of the 94 have a proof marked as ready, and in 34 it is not the one listed first. This grows by itself when `/next` learns about more subjects. The list before a proof stands on every theorem, in every subject, wherever the proof records something beyond the needs of its statement: in 5,795 of 7,510 proofs.

### 2. Can the circles between readings be cut?

**Against the idea:** three of the first five circles resist a new cut that keeps both pages sensible.

**Test.** `python3 tools/shape.py cuts` looks at the two readings of each circle and tries every way to divide their statements into two pages of at least two statements, so that the first needs nothing of the second. Each statement may use any of its proofs. It looks only inside the pair. The first five were then read by hand.

**Found.** All 44 can be opened: 5 without moving anything, by another choice of proofs, 32 by moving one statement, 7 by moving two. None of the pages concerned is written yet, so a new cut costs nothing now.

| Circle | A cut that keeps both pages sensible |
|---|---|
| Why is a cube not a square? / How does dimension add? | `closed` goes to the first page, `invariance` to the second. The first still answers its question, by the dimension of a cube |
| How many zeros can a bounded function have? / How does a function in the disc factor? | `poisson` goes to the first page, `outer` to the second, where the outer functions belong anyway |
| Where do all bundles come from? / What does a clutching map glue? | `cocycles` first, `classifying` later. The first page then needs a new question, because it loses its answer |
| What does the group of an equation know modulo a prime? / What is the Frobenius element of a prime? | The two share three statements. One page on the element and its cycles, then one on `cyclotomic`, `density` and `quadratic` |
| What are the relations between crossings? / How does a braid act on loops? | `greatest`, a lemma used for the relations, goes to the page on the relations |

None of the five resists. For the first two I had at first seen only the cuts that take away a page's answer, and called them resistant. The list of all smallest cuts showed the better ones. These are judgments on titles, statements and links. No page was written to try them.

A first test had been too kind. The plan counts a link only if a quarter of a reading's statements use it, and with that threshold one statement was always enough, partly because moving a statement changed the quarter. The test above has no threshold.

**Proposal for the plan, not made.** Whoever writes one of these pages looks at `tools/shape.py cuts` first.

### 3. What should a dictionary between two subjects be?

**Against the idea:** a dictionary written by hand, between subgroups of a group and intermediate fields, shows no link and no question that the library lacks.

**Found.** It shows both. First, the likeness is not recorded: `fld.galois.correspondence`, `fld.galois.normal-subgroups`, `fld.fixing.degree-index`, `top.coverings.classification` and `top.coverings.deck` name no relation to any other atom. Second, these facts have a side on groups and no statement on fields:

| On groups | On fields, for a finite Galois extension with group $G$, where $M$ belongs to $H$ | In the library |
|---|---|---|
| The automorphisms of $G/H$ are $N_G(H)/H$ | $\operatorname{Aut}(M/K)\cong N_G(H)/H$, also when $M/K$ is not Galois | On coset spaces and on coverings (`top.coverings.deck`). On fields only for normal $H$ |
| $G/H\times G/H'$ falls into orbits, one for each double coset | $M\otimes_KM'$ is a product of fields, one for each double coset in $H\backslash G/H'$ | Not found. The word "double coset" occurs in no atom on fields, numbers, rings, topology or geometry |
| $H$ is maximal in $G$ exactly if $G$ acts primitively on $G/H$ (for $H\ne G$) | For $M\ne K$: there is no field strictly between $K$ and $M$ | Not found |
| The Frattini subgroup is the intersection of the maximal subgroups | It belongs to the field generated by the minimal fields above $K$ (for $L\ne K$) | Not found |
| Sylow: a subgroup whose index is prime to $p$, of order a power of $p$ | A field $M$ whose degree over $K$ is prime to $p$, with $[L:M]$ a power of $p$ | Used inside proofs, not found as a statement |
| Subgroups of coprime indices $m,n$ meet in index $mn$ | Fields of coprime degrees $m,n$ generate one of degree $mn$. On fields this holds without Galois | Not found as a statement |

The search was by words and by reading the atoms nearest to each entry, so "not found" is weaker than "missing". The statements on fields are standard, are written here from memory, and need their proofs and a review before they become atoms.

**What this says about dictionaries.** The pairs are not the right thing to store. Both sides describe the transitive actions of one group, and the library already has both translations as theorems: `fld.descent.split-algebras` for fields (finite actions, with arrows reversed) and `top.coverings.equivalence` for coverings. A fact about actions, carried through them, gives the statement on fields and the one on coverings at once. So a likeness should name the theorem that makes it, and the facts on the common side form the list of questions.

**Proposal.** A ticket for the entries above ([issue 1566](https://github.com/emanuelelongoni/arche/issues/1566)), and a relation from the Galois correspondence and the classification of coverings to those two theorems.

### Also tried

**Choosing problems that review several theorems at once** (a set cover, as in the repetition of Math Academy). It saved nothing: 19.1 problems against 19.2 for twenty theorems that were due. The test is too thin to decide, because it rests on one invented reader and because the solutions that list what they use name only 19% of the theorems this reader knew. Not to be tried again before the solutions list more.

### For the next run

1. Which other theorems of the library say that two kinds of thing are the same (an equivalence or a full correspondence), and what does each carry across that has not been written? Against it: for three such theorems, nothing worth a statement appears.
2. Do real readers open the proof that is marked? This needs a way to know it that the owner agrees to.
3. Conventions other than commutators: the order of composition, whether $0$ is a natural number, the names of the dihedral groups. Against it: no atom requires another with a different choice.
