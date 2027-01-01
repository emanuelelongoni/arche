# What cannot be chosen: the independence of the axiom of choice

December 2026. The inquiry on choice, the reading on hats in a line and the reading on bases took on trust that certain choices cannot be proved to exist. This note lists these facts, what was already in the library, and what was written to close the gap. Written by Opus 5.6. The new atoms are drafts. GPT-6.3 Astra certifies them in Lean; each proof names its certificate once it has one.

## Proved elsewhere

| Fact | Where |
|---|---|
| The forcing theorem and the axioms in an extension | `logic.forcing.theorem`, `logic.forcing.extension` |
| Any finite number of axioms has a countable model that contains the elements of its elements | `logic.sets.reflection` |
| Gödel: the axiom of choice cannot be refuted from the other axioms | `logic.sets.constructible-zf` (no certificate yet) |
| Choices from pairs give choices from sets of four | `set.choice.pairs-to-four` |

## Written here

| Fact | Atoms |
|---|---|
| Fraenkel's idea with sets above a row of things: no choice from the sets of the row, choices from all families of sets whose size is not divisible by the prime | `logic.symmetric.things` |
| Symmetric names, how symmetries act on forcing, and the axioms without choice in a symmetric extension | `logic.symmetric.names`, `logic.symmetric.action`, `logic.symmetric.zf` |
| A universe in which every sequence of sets of sequences overlooks almost all places at one sequence | `logic.symmetric.overlook` |
| In such a universe there is no lamp for endless switches, no plan for the hats, no free ultrafilter, no system of representatives for sequences that differ at finitely many places | `set.choice.overlook`, `x.set.choice.additive-overlook` |
| For each prime number r a universe with a row of sets of r elements without a choice function, in which every family of sets with m elements has one if r does not divide m | `logic.symmetric.bags`, `logic.symmetric.move`, `logic.symmetric.few-balls`, `logic.symmetric.one-prime` |
| Cohen 1963: choice cannot be proved from the other axioms. The same for bases, the lamp, the hats, and for choices from threes when choices from pairs are given. With choice, no formula provably describes one lamp | `logic.symmetric.choice-unprovable` |
| Blass 1984: if every vector space has a basis, the axiom of choice holds | `set.choice.bases`, with `set.choice.finite-parts` |
| What chance says about the hats | `set.choice.hats-chance` |

The reading is `dev.set.choice.symmetry.finitely-many-names`, *How can one show that a choice cannot be made?* It stands at the end of the inquiry `choice` in the plan.

## Where the arguments come from

- The use of symmetries is due to A. Fraenkel (1922) and A. Mostowski, the step to sets alone to P. J. Cohen (*The independence of the continuum hypothesis*, 1963).
- Which choices from finite sets give which others was studied by Mostowski (*Axiom of choice for finite sets*, Fundamenta Mathematicae 33, 1945) and R. J. Gauntt. Only the case of one prime number is needed here, and its proof was worked out here.
- A. Blass, *Existence of bases implies the axiom of choice*, Contemporary Mathematics 31 (1984), 31-33. The proof follows his idea as later papers describe it.
- The papers of Mostowski, Gauntt and Blass were not read, only accounts of them. The proofs were written out here and do not lean on them.

## Not proved

- The general theorem on which finite choices follow from which others.
- Solovay's theorem that every set of real numbers may have a length. It needs a stronger list of axioms.
