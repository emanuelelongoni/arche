# The gluing trial: findings and a proposed contract

**Status: 20 December 2026. Findings are facts about the repository at this commit. The contract in the last section is a proposal awaiting the owner's ruling.** This is stage 1 of [the strategy](strategy.md).

## What was done

One development was written by hand, for the owner as reader, in the neighbourhood of the subgroup product formula: [`dev.grp.cosets.product-formula.ambiguity`](../../library/developments/dev.grp.cosets.product-formula.ambiguity.md). It shows 23 atoms from the library exactly as they stand, joined by about 1,900 words of new prose and 7 quick checks. To read it with the atoms inlined and the mathematics typeset:

```sh
python3 tools/render_development.py library/developments/dev.grp.cosets.product-formula.ambiguity.md
```

Framed passages in the rendered page are library atoms, unedited. Everything unframed, and every shaded "Check", was written for the development. Read that way, the page tests two things separately: whether the atoms stand on a page they were not written for, and whether the prose between them is the kind of writing Archē wants.

Nothing here has been reviewed by another agent, and the new prose has no Lean certificate. The mathematics added in prose is listed below so that a reviewer knows where to look.

## What the library supplied

The neighbourhood is rich, and that is the first finding. Without leaving the catalogue the development found:

- the lemma on when two products agree, with a proof whose idea is stated first, and a sharper version giving the fibre as a copy of $H \cap K$ with explicit inverse maps;
- two proofs of the formula and a comparison of them;
- the count as an orbit–stabiliser argument, worked as an example of a technique;
- three refuted claims with witnesses, each saying where the tempting argument breaks;
- the double-coset generalisation, as a statement and as a refuted naive count;
- 19 problems with solutions, tagged by level, form and how they are marked.

The best atoms already have the craft the vision asks for. The proof of the lemma could be shown without a word changed.

## What had to be invented

Each item is something the development needed and the library did not hold.

1. **All seven checks.** The library has no quick, low-load questions attached to a definition, statement or proof step. Its easiest problems are full exercises. Every "do this before reading on" was written from nothing.
2. **Where the hypotheses are spent.** No proof records which line uses which hypothesis. The account of where closure, finiteness and "$HK$ is a subgroup" enter (or do not) was worked out by hand.
3. **The exact correspondence between two proofs.** The comparison atom asserts that the fibre proof "is the orbit–stabiliser count" and does not show it. The development supplies it: $\mu = \pi \circ J$ with $J(h,k) = (h, k^{-1})$, and $J$ carries a fibre of multiplication onto a coset of the diagonal stabiliser. This is new mathematics stated only in prose. It belongs in the library as a comparison with its own check.
4. **The general move.** `tech.count-by-fibres` is one sentence, and does not list this proof among its instances. The paragraph on counting a domain by its fibres was written in prose.
5. **The remark that a fibre has no preferred origin.** There is no atom on torsors or on sets with a free transitive action seen this way.
6. **A consequence found only by accident.** That the formula forces large subgroups to meet (`grp.cosets.intersection-lower-bound`) is not related to the formula by any link. It surfaced because a solution happened to cite it.

## Where atoms did not stand alone

These are quoted from atoms as shown in the development. Each one is a reference to a page that no longer surrounds the atom.

| Atom | Text |
|---|---|
| `grp.cosets.product-formula.proof-count-cosets-of-k-in-hk.comparison` | "as the Connections section explains" |
| `tech.count-two-ways.false-double-coset-size` | "It is the count of Problem 1" |
| `grp.cosets.false-product-is-subgroup.witness` | "as in the pair" |
| `grp.cosets.false-product-formula-for-subsets` | "The witness below" |
| `grp.cosets.false-order-of-product-divides` (not used for this reason) | "(Exercise 6)" |
| `tech.fibres-are-cosets.eg-a-product-set-in-a4` | "*Serves* …", "By the move", "The disguise" |
| both proofs of the formula | "Proof A of part 2", "Proof B of both parts" |

Other structural problems met:

- **Bundles.** `grp.cosets.product-set` is "Definition and proposition": a definition, three identities, the notion of permuting subgroups and the vocabulary of factorisations. The development wanted the first sentence and had to say so in prose.
- **Lesson fragments filed as mathematics.** `grp.cosets.pair-two-products-in-s3` has kind `comparison` but is a guided activity with a prompt and folded answers. It was not usable as a block.
- **Duplicates.** `grp.cosets.finite-subgroup-product-cardinality` restates part 2 of the formula in plain text, and the fibre proof names it, not the theorem, as its target.
- **Atoms that teach around themselves.** A refuted claim's witness carries its own "the step that breaks" paragraph. That is good in isolation, and it repeats what the development has just led the reader to find. A development needs to show part of an atom.
- **No titles.** Every atom opens with its own bold heading inside the body, and there is no title field. Links between atoms can only show an ID.
- **A dangling instance.** `tech.fibres-are-cosets` lists `grp.actions.orbit-stabiliser` as an instance; no atom has that ID.

## What a server could not have done

The development was assembled by reading about sixty files and searching by keyword. Nothing in the data would have let a program find the same material.

| Of the 23 atoms used | Count |
|---|---|
| with any prerequisite recorded | 6 |
| with any relation recorded | 2 |
| with a technique tagged on a proof or problem | 0 |
| with proof steps recorded | 0 |
| with a `lean` field | 0 |

- **The three views of the formula are not linked to each other.** The fibre proof is in `cosets`, the orbit view is an example in `techniques`, the double-coset statement is in `actions`. The formula itself has no outgoing relation.
- **Problems say nothing about what they exercise.** The five set as work were chosen by reading all nineteen. None names the atom or capability it trains, whether its method is announced, or what kind of difficulty it carries.
- **The capability vocabulary is two words.** Across the library, 12,300 prerequisites say `apply` and 7,022 say `read`; everything else together is under 700, with stray capitalised variants. `read` is not in the vision's vocabulary and nothing defines it.
- **Notation agreed by luck.** These atoms came from one source lesson. Even so, the orbit example uses $\pi(h,k) = hk^{-1}$ and $(h_0, k_0)$ where the lemma uses multiplication and $(h, k)$, and prose was needed to reconcile them.
- **Lean.** No atom used here carries a `lean` field. Across the library 781 of 2,901 proofs do.

## Mathematics the library lacks here

The owner's own study of this theorem went further than the library can follow.

- Grassmann's formula, and the proof-by-proof correspondence with the product formula.
- Why the first isomorphism theorem proves the linear case and not the group case, as a recorded failed transfer.
- Why extending a basis of the intersection has no subgroup counterpart, with the quaternion witness.
- Torsors, families of torsors, and lifting.

Each is a ticket for the library track. None was written here.

## A proposed gluing contract

Ordered by what the trial needed most. "Required" means the writing skills demand it of every new atom; the schema accepts it as optional so that the existing catalogue stays valid until it is backfilled.

**Required of every new atom**

1. **`title` and `gist`.** A plain title and one sentence. The body no longer opens with its own heading.
2. **A body that stands alone.** No reference to position or to a surrounding page: no "above", "below", "Exercise 6", "Proof A", "the Connections section". A validator lint catches the common phrases.
3. **Parts that can be shown separately.** For a proof: `idea`, then the argument, then `remarks`. For a refuted claim: the claim, why it tempts. For a witness: the object, then where the argument fails. A development shows the parts it wants.
4. **Prerequisites with a capability from a fixed list**, on statements, proofs and problems alike: `state`, `recognise`, `apply`, `reconstruct`, `select`, `explain`. `read` is retired or defined.

**Required of proofs**

5. **`hypotheses`**: each hypothesis of the statement, and where it is used or that it is not.
6. **Technique tags**, on the step where the move occurs.

**Required of problems**

7. **`exercises`**: the atoms and capabilities the problem trains. **`cue`**: whether the method is named. **`difficulty`**: notation, length, idea, or coordination.

**New kind**

8. **`check`**: a question answerable in a minute or two, with its answer, attached to one definition, statement or proof step. Two to five per definition and statement.

**Required of relations**

9. **A comparison shows the correspondence** it claims, exactly, and is itself checkable.
10. **A statement links to its direct consequences and generalisations**, and every ID named anywhere resolves. The validator already checks most targets; technique instance lists are an exception.

**Wanted, not yet required**

11. Perspective (classical, categorical, both).
12. Declared notation, checked against a registry.
13. Failed transfers as records with the exact obstruction.
14. Distance on technique occurrences.

## What happens next

1. **The owner reads the development.** Two questions: would he want hours of writing like the unframed prose, and which framed atoms read well enough as they are.
2. **The contract is ruled on**, then made into a schema change and amendments to the two writing skills in one pull request, since every writer is affected.
3. **This neighbourhood is backfilled to the contract** and becomes the reference example the skills point to.
4. **The missing mathematics is ticketed.**

## Stage 0, the part not done

Retiring `library/study/` is a job of its own. At this commit 378 atoms name one of 21 study pages as their source, `tools/validate_atoms.py` imports `study_evidence` and `study_revision`, and seven test files and nine tools depend on the pages. The directory holds 116 files. The atoms need new source records before the pages can go.
