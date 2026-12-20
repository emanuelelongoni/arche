# The gluing trial: findings and a proposed contract

**Status: 20 December 2026. Findings are facts about the repository at the commit of the trial. The owner has read the development; the contract is in its second draft and is still a proposal.** This is stage 1 of [the strategy](strategy.md).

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

## The owner's reading, 20 December

The owner read the development and the first draft of the contract. His rulings are in [the vision](vision.md) (R3, R13 and section 5); what bears on this file:

- The development is a good first step and not a model. The contract and any reference example are the current iterate of several.
- The capabilities need exact meanings.
- References to a page that no longer surrounds the atom go. Atoms refer to each other by tagged ID.
- Presentation is consistent. Trivially, every proof ends with a square.
- Checks are formally verified. They are dependent atoms: each has its own Lean certificate and lives only in reference to its development. A check that does not ask for a proof has a determinate answer in an interactive form.
- A technique is not always a move on one line. It may be a strategy over a part of a proof or a chain of parts, and techniques nest.

The contract below is the second draft, revised for these. It is still a proposal.

## The capabilities, defined

**Proposed.** A capability is one thing a student can do with one atom. Each is defined by the task that shows it, so that a prerequisite, a problem tag and a line in the student's record all mean the same thing. They are not rungs of one ladder: a student may apply a theorem fluently and be unable to reconstruct its proof, or the reverse.

| Capability | The student can | Shown by | Checked without a judge? |
|---|---|---|---|
| `read` | Parse the atom: knows what each term and symbol in it means. | Reading it and answering a question about what it literally says. | Yes |
| `state` | Write the definition or statement from memory, with every hypothesis and quantifier, given only its name. | Free recall; filling in or ordering the hypotheses and conclusion. | Mostly (blanks, ordering) |
| `recognise` | Decide whether it holds or applies in a given situation, including near misses, and spot it when it is not named. | Instances, non-instances, near misses; "which of these is a coset of $H$?" | Yes |
| `apply` | Use it as a step when it is known to be the tool: verify its hypotheses in the situation and draw its conclusion correctly. | A computation or short argument in which the atom is named or evident. | Yes when the result is a value |
| `select` | Choose it unprompted, among alternatives, in a problem that does not name it. | A problem with no cue, mixed with problems that call for other tools. | By the result; the route needs the student's report or a judge |
| `reconstruct` | Produce its proof or construction without the text, from the idea at most. | Writing the proof; ordering its steps; supplying a missing step. | Partly (ordering, missing step) |
| `explain` | Say why it is true and why it is shaped as it is: where each hypothesis is used, what fails without it, how it differs from its neighbours. | "Which hypothesis does this line use?"; choosing the witness that breaks a weakened statement; a written account. | Partly |

Notes on the proposal.

- `read` is kept and defined, because 7,022 existing prerequisites use it and what they mean by it is this weakest thing. It is what a page needs of an atom it merely mentions.
- A prerequisite on a proof atom most often asks `apply` of the statements it cites and `read` of the definitions; a problem with no cue asks `select`. Writers choose the weakest capability the work really needs.
- `reconstruct` applies to proofs, constructions and techniques. For a definition it coincides with `state` and is not used.
- The larger abilities in the vision (give other proofs, adapt, transfer, generalise, abstract) are not capabilities on one atom. They are evidenced by work on relations and comparisons, and are left out of this vocabulary.
- The validator accepts only these seven words, lower case.

## A proposed gluing contract, second draft

"Required" means the writing skills demand it of every new atom; the schema accepts it as optional so that the existing catalogue stays valid until it is backfilled.

**Required of every new atom**

1. **`title` and `gist`.** A plain title and one sentence. The body no longer opens with its own heading.
2. **A body that stands alone.** No reference to position or to a surrounding page: no "above", "below", "Exercise 6", "Proof A", "the Connections section". Every mention of another atom is a tagged reference, `[[atom-id]]`, which the reader renders as the target's title and the validator resolves. A lint catches the common positional phrases.
3. **Parts that can be shown separately, and that announce themselves.** For a proof: `idea`, then the argument, then `remarks`. For a refuted claim: the claim, why it tempts. For a witness: the object, then where the argument fails. A development shows the parts it wants. Each step or part opens with a small heading or a sentence saying what it does. A longer atom is divided into such parts, each with its reason for coming where it does; how far to divide is judged case by case.
4. **House form.** One list of conventions, kept with the skills and enforced by lint where it can be: a proof ends with $\blacksquare$ and nothing after it; a list is set as a list, with each of (a), (b), (c) on its own line; a statement names its hypotheses before its conclusion; displayed and inline mathematics use one delimiter each; the same letter is not reused for two things in one atom. The list grows as developments expose inconsistencies.
5. **Prerequisites with a capability from the defined list**, on statements, proofs and problems alike.

**Required of proofs**

6. **`hypotheses`**: each hypothesis of the statement, and the steps where it is used, or that it is not used.
7. **`steps`** recorded, so that hypotheses, techniques and checks have something to point at.
8. **Technique tags with a span.** A tag names a technique atom and what it covers: one step, a range of steps, or the whole proof. Spans may nest and overlap, since the strategy of a proof and the move on one line are both techniques.

**Required of techniques**

9. **`grain`**: setup, strategy, tactic, move or chain. **`parts`**: the smaller techniques it is made of, in order where order matters. The broader techniques it belongs to follow from other atoms' `parts` and are not written twice. Every instance listed resolves.

**Required of problems**

10. **`exercises`**: the atoms and capabilities the problem trains. **`cue`**: whether the method is named. **`difficulty`**: notation, length, idea, or coordination.

**Checks**

11. A check is a dependent atom. It is stored with its development, its ID extends the development's (`dev.<…>.check-03`), and it is never listed in a cluster or scheduled on its own. If the development goes, its checks go.
12. It records what it is `about` (an atom, or a step of a proof), the capability it tests, the question, the answer, and a short explanation shown after answering.
13. It has a **Lean certificate** of its answer: the theorem that the stated answer is correct and, for a choice, that each other option is wrong.
14. Unless it asks for a proof, it has a **form** with a determinate answer:

    | Form | Answer | Example from the trial |
    |---|---|---|
    | `number` | An integer or rational. | "How many pairs $(h,k)$ have product $e$?" |
    | `expression` | A typed expression from a declared small grammar, compared after normalisation; a small keyboard supplies the symbols. | "$H \cap K = {}$?" answered `A_3` |
    | `choice` | One or several of the listed options. | "Which hypothesis does this line use?" |
    | `blanks` | Dropdowns inside a sentence or formula. | "The fibre over $hk$ is a ⟨left/right⟩ coset of ⟨…⟩." |
    | `order` | A sequence. | Put the steps of the fibre count in order. |
    | `match` | A pairing between two lists. | Each element of $HK$ with its list of addresses. |
    | `locate` | A step of a displayed proof, picked by clicking it. | "Where is finiteness used?" |
    | `table` | A small grid filled in. | The multiplication $H \times K \to HK$ for the $S_3$ pair. |

    The answer key is data, so the server marks it with no model. The list of forms is open; new ones are added when a development needs them.
15. A check that does ask for a proof is marked as such. It is shown with a model answer for self-comparison, and its marking by a reader of proofs belongs to the supplement.

Statements and definitions no longer carry "two to five checks" of their own, as the first draft asked. What they should carry is the raw material: instances, non-instances and near misses as example and witness atoms, from which a development's author builds checks.

**Required of relations**

16. **A comparison shows the correspondence** it claims, exactly, and is itself checkable.
17. **A statement links to its direct consequences and generalisations**, and every ID named anywhere resolves.

**Wanted, not yet required**

18. Perspective (classical, categorical, both).
19. Declared notation, checked against a registry.
20. Failed transfers as records with the exact obstruction.
21. Distance on technique occurrences.

## What happens next

The trial is iteration 1. Proposed for iteration 2, still on this one development:

1. **Bring the development to the second draft.** Its seven checks become dependent atoms with forms and answer keys, and the renderer makes them interactive. Positional references in the 23 atoms it shows become tagged references, and the proofs get steps, hypotheses and spans.
2. **Certify the checks in Lean**, through the verifier, as the delegation skill describes.
3. **The owner reads it again**, this time answering the checks in the page.
4. **Then** the contract goes into the schema and the two writing skills in one pull request, marked as the current iterate, and the missing mathematics is ticketed.

After that the work moves to level 2 on the surrounding cluster, as [the strategy](strategy.md#building-by-levels) sets out.

## Stage 0, the part not done

*Since done: `library/study/` was retired on `main` on 20 December. The paragraph below is kept as the record of what stood in the way.*

Retiring `library/study/` is a job of its own. At this commit 378 atoms name one of 21 study pages as their source, `tools/validate_atoms.py` imports `study_evidence` and `study_revision`, and seven test files and nine tools depend on the pages. The directory holds 116 files. The atoms need new source records before the pages can go.
