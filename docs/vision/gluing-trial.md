# The gluing trial: findings and a proposed contract

**Status: 20 December 2026. Findings are facts about the repository at the commit of the trial. The owner has read the development; the contract is in its second draft and is still a proposal. Iteration 2, which brings the development to that draft, is reported below and has not yet been read by the owner.** This is stage 1 of [the strategy](strategy.md).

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
| with a `lean` field | 0 (2 proofs and 6 solutions linked in iteration 2) |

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

Since 21 December 2026 the schema holds the fields of items 1, 3 and 6 to 10, and the validator checks them where they are recorded. The working form, with an example, is [library/CONTRACT.md](../../library/CONTRACT.md). Not yet built: the lint for positional phrases (item 2), the capability list as a schema rule for `requires` (inherited atoms use other words), and checks as records the validator reads.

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

9. **`grain`**: setup, strategy, tactic, move or chain. **`components`** (first drafted as `parts`, renamed on 21 December because `parts` also names the parts of a body): the smaller techniques it is made of, in order where order matters. The broader techniques it belongs to follow from other atoms' `parts` and are not written twice. Every instance listed resolves.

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

## Iteration 2, 20 December

**Status: done on its own branch, not pushed, not reviewed by another agent, not read by the owner.** Iteration 2 brings the one development to the second-draft contract, as proposed under "What happens next". The contract is still a proposal, so the schema and the writing skills are unchanged; where the schema has no field, the data is in a file beside the development.

### What was done

**Checks.** The seven checks are now dependent records, one file each, in `library/developments/dev.grp.cosets.product-formula.ambiguity/checks/`. Their IDs extend the development's (`….check-01` to `….check-07`), they are in no cluster inventory, and the development cites them with `::check check-NN`. Each records `about`, `capability`, `form`, the question, the answer key, an explanation shown after answering, and its Lean certificate.

| Check | About | Capability | Form | What changed from iteration 1 |
|---|---|---|---|---|
| 01 | `grp.cosets.product-set` | apply | table | Two counts in prose became a 2 × 2 table of numbers. |
| 02 | step 1 of the proof of `grp.cosets.product-fibres` | reconstruct | expression | "Produce an element of $H \cap K$" now accepts four spellings: $h^{-1}h'$, $h'^{-1}h$, $kk'^{-1}$, $k'k^{-1}$. |
| 03 | `grp.cosets.product-fibres` | apply | match | "Write down the other two expressions" became: match each $x \in A_3$ with the pair it produces. |
| 04 | the proof of `grp.cosets.product-fibres` | explain | locate | Three questions became one: select the steps that use closure (steps 1, 3, 5). Finiteness and "$HK$ is a subgroup" moved to the explanation and are no longer asked. |
| 05 | step 3 of the coset proof of the product formula | reconstruct | blanks | Two dropdowns: $hK = h'K$ iff $h^{-1}h' \in H \cap K$, so there are $[H : H \cap K]$ slabs. |
| 06 | `tech.fibres-are-cosets.eg-a-product-set-in-a4` | recognise | choice | "Check $\mu = \pi \circ J$, apply $J$, recognise the result": the first part is now given, and the reader picks the image of a fibre among four cosets. |
| 07 | `tech.count-two-ways.false-double-coset-size` | explain | expression | "In which two subgroups?" became "type the subgroup $H \cap \ldots$"; the answer is $H \cap gKg^{-1}$. |

Six forms are used. None of the seven asks for a proof, so none is marked as one.

**Lean.** Each check has a certificate in `lean/Arche/Developments/ProductFormulaAmbiguity/CheckNN.lean`, declaration `Arche.Developments.ProductFormulaAmbiguity.CheckNN.certificate`, imported through the new `lean/Arche/Developments.lean`. As the owner asked, Sonnet subagents in the writing session wrote them, one per check and at most four at once. Each was briefed with the exact claim and told not to weaken it. None reported a claim it could not prove. I read each `certificate` statement against its check. None contains `sorry`, `native_decide` or a new axiom: `#print axioms` lists only `propext` (check 02) or `propext`, `Classical.choice` and `Quot.sound` (the others). `lake exe cache get && lake build` passed with the seven new modules. What each certificate covers is in the check's `lean.scope`:

- Correct answers are proved in general wherever the claim is general (02, 04, 05, 06, 07), and by `decide` in `Equiv.Perm (Fin 3)` where the claim is about $S_3$ (01, 03).
- Every wrong option of a choice, a blank or a match is refuted by an explicit instance in $S_3$ (05, 06); for 03 the certificate shows the three pairs are distinct and are the whole fibre, so the matching is unique.
- For 07 the tempting answer $H \cap K$ is refuted by an instance with $h^{-1}h' \notin K$.

**The 23 atoms**, and the solutions of the seven problems, which the page also shows (folded):

- Every positional reference listed in "Where atoms did not stand alone" is gone, and so are the ones found since: "the lemma" without a target, "Exercise 7" and "in $S_3$ above" in the solution of problem 19, "the first paragraph" and "what was just shown" inside the two proofs, and "the argument below". Each became a tagged reference or self-contained wording. References inside one atom to its own steps and parts ("by steps 1 to 6", "part 2") were kept.
- Item lists (a), (b), … start on their own lines, and the renderer shows them as lists.
- Every proof, and every solution of a problem marked `prove`, ends with $\blacksquare$ with nothing after it. The remark after the square in the solution of problem 10 became a first paragraph.
- The three proofs, the orbit example, and the solutions with several parts have a run-in heading on each step that says what the step does. `grp.cosets.product-set` is split into four headed parts, each opening with why it comes now. The comparison has three headed paragraphs, the double-coset theorem has headed items, and each witness opens with "*The object.*". The short atoms were left alone.
- The three proofs record `steps` in the field the schema accepts. A per-step `technique` is set where one applies, and the fibre proof carries a whole-proof `techniques` tag. Where each hypothesis is used, and technique spans over ranges of steps, are in `proof-structure.yaml` beside the development.

**Renderer.** `tools/render_development.py` now does the following:

- It reads the check records and makes each check interactive: the reader answers, presses "Check answer", reads "Right." or "Not right.", and sees the explanation.
- `expression` answers are normalised before comparison. The tool's docstring documents the rule; in short, spacing, `*` and `\cdot` go, `\cap` becomes ∩, the three spellings of an inverse agree, and braces and underscores go, so `A_3`, `A3` and `A_{3}` agree. Two small keyboards supply ∩, ⁻¹ and ′.
- `[[id]]` shows the target's title, taken from its opening bold heading, and links to it when it is on the page.
- Item labels become lists, and step and part headings render as run-in and small subheadings.
- With `--assets DIR` it inlines KaTeX and marked, fonts included, so the single file works with no network.

I opened the page in a browser:

- no console errors and no KaTeX errors;
- no unrendered `$`, `[[` or placeholder;
- each of the seven checks marked right for its key and wrong for a wrong answer;
- the alternative spellings of 02 and 07 accepted, and $k^{-1}k'$ and $H \cap K$ rejected.

### Certificates for the solutions of the problems

The owner then asked that the solutions of the problems carry Lean certificates too. Each of the six solutions the development shows (problems 04, 10, 12, 13, 17 and 19) now has a `lean` field pointing to `lean/Arche/Lessons/Cosets/ProductProblemNN.lean`, declaration `Arche.Lessons.Cosets.ProductProblemNN.solution`, with a scope sentence. The same session wrote them through subagents, as the owner directed: Sonnet for the easy ones (04, 10, 17) and Opus for the rest (12, 13, 19). Each was briefed to prove the solution's claims in full generality, by the solution's own route, without weakening them. None reported a claim it could not prove. I read each `solution` statement against its exercise. `lake build` passed with the six modules imported from `Arche/Lessons.lean`, and each `solution` depends only on `propext`, `Classical.choice` and `Quot.sound`.

Findings:

- **The mathematics was mostly already in Lean.** `lean/Arche/Lessons/Cosets/SubgroupProducts.lean` proves nearly every exercise of the source lesson (`exercise04…` to `exercise13…`, and 17 and 19 under other names), together with both proofs of the product formula. No atom links to any of it, which is why the trial counted no `lean` field among the 23 atoms. The new files cite those theorems where they state the claim (12, 17, 19, and the product formula in 13). Where an existing statement went through private definitions or Finset encodings, the new file restates the claim about the subgroups themselves. Problems 04 and 10 were re-proved without reuse, so the library now holds two proofs of each; the duplication is harmless and is noted for curation.
- **Two routes depart slightly from the prose.**
  - In 04, the index $[H : H \cap K]$ is computed from indices in $\mathbb{Z}$, not by listing cosets.
  - In 12, the elements of $H \cap A_4$ are found as the even permutations with $x^4 = 1$, by computation, where the prose argues from orders 1, 2 and 3.
  - The certificates of 19 compute by `decide` what the prose lists by hand.
- **Contract feedback.** Item 10 asks nothing formal of problems, and R12 speaks only of proof atoms. A solution is mathematics the student is shown, so it should carry a certificate on the same terms as a proof. For an exploration such as 19, the certificate must also fix what an open-ended answer means: "no formula exists" was stated as the non-existence of any function of the seven numbers.
- **The two proofs of the formula are now linked.** I read `productCountByMultiplicationFibres` and `productCountByCosets` against the two proofs the development shows, found that they follow the same routes, and added `lean` fields to both proof atoms. The fibre proof is certified as stated. The coset proof is certified for part 2 only: part 1's bijection exists in the file as the definition `cosetsInProductByIntersection` but not as a stated theorem, and its scope sentence says so.

### Judgement calls

1. **Layout.** Each check is one YAML file in `<development-id>/checks/`, mirroring one-atom-per-file. A check's form data sits under a key named by its form (`table:`, `blanks:`, …).
2. **Determinate rewrites.** Three checks lost part of what they asked:
   - Check 04 no longer asks about finiteness or about $HK$ being a subgroup.
   - Check 06 no longer asks the reader to verify $\mu = \pi \circ J$.
   - Check 02 no longer asks for the argument, only for the element.

   Each lost part is in the explanation.
3. **What "uses closure" means in Lean (check 04).** A step uses closure exactly when its inference holds for subgroups and fails for some subsets. Steps 1, 3 and 5 are proved for subgroups and refuted for subsets of $S_3$; steps 2, 4, 6 and 7 are proved for arbitrary elements. That the Lean steps are the prose steps is my reading.
4. **Wrong options of blanks and matches.** The contract asks for a refutation of each wrong option of a `choice`; I did the same for each dropdown option of `blanks` and for the uniqueness of the `match`.
5. **Expression certificates.** Lean certifies each accepted answer. That a spelling outside the list is wrong is not certified, and cannot be in general: the page judges spelling only.
6. **Capabilities.** Check 07 asks the reader to run a known argument on a new equation. The seven words have none for adapting an argument; I recorded `explain`, about the false claim whose failure it locates. Check 01 computes with a definition, recorded as `apply`.
7. **Hypotheses added to two statements.** `grp.cosets.product-fibres` and `grp.cosets.product-formula` now begin "Let $H$ and $K$ be subgroups of a group $G$". The first named $H$ and $K$ without saying what they were, and relied on the page around it. I count this as wording that makes the atom stand alone, but a reviewer should confirm.
8. **One computation replaced a citation.** In the solution of problem 19, "$HKL = S_3$ by Exercise 7" became "the eight products $hkl$ give all six elements", and the subgroups are now named ($H = \langle (1\,2) \rangle$, $K = \langle (1\,3) \rangle$, $L = \langle (2\,3) \rangle$). The closing claim, that $(1\,3\,2)$ arises twice and $(1\,2)$ once, holds for this labelling and not for every labelling; the old text did not say which. I checked the counts for all six labellings by direct enumeration (by script, not Lean).
9. **The heading of the fibre proof** now names what it proves, "the finite count $|HK| = |H||K|/|H \cap K|$ (part 2 of the product formula)", because the atom's `proves` is the duplicate statement `grp.cosets.finite-subgroup-product-cardinality`, not the theorem.
10. **The dangling instance is not fixed.** Replacing `grp.actions.orbit-stabiliser` with `grp.actions.orbit-stabiliser-bijection` in `tech.fibres-are-cosets` makes the validator fail, because the shared pending-technique ledger records the dangling link. That belongs to curation, not to this branch.
11. **Assets.** The page still loads KaTeX and marked from the CDN by default, as iteration 1 did. The offline build needs the files supplied with `--assets`; they are not committed.

### Where the contract proved awkward or wrong

This is the feedback to the level below.

1. **"Uses hypothesis X" has no formal meaning until one is chosen.** Contract items 6 and 13 together demand it for `locate` checks on hypotheses. The meaning that worked here is "the step's inference fails when X is weakened", and it needs every step stated as an inference precise enough to formalise. So `steps[].output` should be a statement, not a summary, and the contract should say what a step certificate is.
2. **Steps are written twice.** The heading of a step lives in the body, and its summary in `steps[].output`. One should be generated from the other, or the body should be stored by steps.
3. **"For a choice, each other option is wrong" needs extending.** It applies equally to `blanks` and `match`. For `expression` there are no options, so the contract should say what is certified: here, each accepted answer and one named tempting wrong answer.
4. **Expression answers are not determinate by normalisation alone.** Equal elements of a group have many spellings. The answer key must list them, and the list is fragile: $h'^{-1}h$ and $k'k^{-1}$ had to be added by hand, while $k^{-1}k'$, which looks similar, is wrong. Either the grammar is kept tiny (names of subgroups, as in 07) or answers are compared up to a declared rewriting system.
5. **`about` as one atom is too narrow.**
   - Check 06 concerns the correspondence between the fibre proof and the orbit example, which no atom states. The missing comparison of finding 3 is exactly what it is about.
   - Check 07 concerns a proof transferred to a new map.
   - `about` should allow a relation or a pair of atoms.
6. **The capability list has no word for adapting an argument.** The note deliberately leaves out "adapt", but development checks reach for it at once (07). And `apply` is unclear for a definition (01).
7. **Parts are not addressable.** The development wanted Part 1 of `grp.cosets.product-set` only. The parts now exist as headings, but `::atom` cannot name one. Contract item 3 needs part IDs, and the renderer a way to show one part.
8. **Titles from headings almost work.** Of the 20 distinct reference targets, 16 have an opening bold heading that serves as a title, and the two techniques use `details.name`. The other two, and one awkward case:
   - A target with no heading (`grp.cosets.double-coset`) shows its ID.
   - A witness has no heading, so it renders as "Witness for: False: …", which is long.
   - A proof whose heading contains a reference nests titles: "Proof of Theorem (the product formula), both parts, …".

   This confirms item 1 (`title`), and adds a rule: a title contains no tagged reference.
9. **The positional-reference lint must tell internal from external.** "By steps 1 to 6" and "part 2" refer within the atom and are fine; "Proof A" and "Exercise 6" refer outside it.
10. **"Every proof ends with a square" leaves solutions open.** I applied it to solutions of `prove` problems and not to computations (problems 04, 12, 19). The rule should say which.
11. **Hypotheses need a granularity.** Is "G is a group" a hypothesis whose use is recorded? I recorded it once, against the purely algebraic steps. The contract should say.
12. **Technique spans need a field.** The schema holds a technique on one step or on the whole proof. A range had to go in the sidecar. Two techniques used here have no atom ("sort the letters of an interleaved product" and "count blocks of a partition into equal blocks").
13. **Checks depend on their place.** "Run the argument of the lemma on this equation" reads correctly only after the lemma. This is consistent with checks being dependent, but it means a check cannot be reused elsewhere without rewriting, which the contract should state.
14. **Notation must be shared with Lean.** Every $S_3$ certificate needed the convention that cycles are one-based and that the right factor acts first, mapped to `Equiv.Perm (Fin 3)`. This is wanted item 19 (declared notation) becoming necessary.
15. **Dropdowns cannot show typeset mathematics.** Options in `blanks` and `match` are shown as plain-text approximations ($(1\,3\,2)$ as "(1 3 2)", $\cap$ as ∩). A form with mathematical options needs its own widget.

### Not done

- The schema and the writing skills are unchanged, as instructed. The new fields live in the check records and `proof-structure.yaml`.
- No positional-reference lint was written.
- The `order` and stand-alone `number` forms are implemented in the renderer but used by no check, and were not exercised in the browser.
- The development's own prose was not revised beyond one sentence pointing at Part 1.
- The missing mathematics listed above (the comparison through $J$, torsors, Grassmann) was not ticketed.
- The dangling technique instance was not fixed (judgement call 10).

### What happened, and what did not

- `python3 tools/validate_atoms.py`, `python3 tools/validate.py` and `python3 tools/gen_anchor_check.py --check` exit 0.
- `lake exe cache get && lake build` passed, including `Arche.Developments` and its seven `CheckNN` modules.
- After the solution certificates were added, `lake build` passed again with the six `ProductProblemNN` modules, and the three validators again exit 0.
- `python3 -m pytest -q tests`: 478 passed, exit 0. After the solution certificates, the full run had one failure: the generated book index (`library/index/RG`) was stale, because it counts Lean-backed solutions. Regenerating it with `python3 tools/book_index.py --write` fixed it, and `tests/test_book_index.py` then passed (37 tests). After the two proof atoms were also linked, the full suite was rerun: 478 passed, exit 0.
- The Lean statements were written by subagents briefed by the writer and read by the writer. Nothing in this iteration has been reviewed by an independent agent, and nothing has been accepted by the owner.

## Stage 0, the part not done

*Since done: `library/study/` was retired on `main` on 20 December. The paragraph below is kept as the record of what stood in the way.*

Retiring `library/study/` is a job of its own. At this commit 378 atoms name one of 21 study pages as their source, `tools/validate_atoms.py` imports `study_evidence` and `study_revision`, and seven test files and nine tools depend on the pages. The directory holds 116 files. The atoms need new source records before the pages can go.
