# How many folders?

[Try the ledger](../study/forks.html) before reading this guide. It includes
answers. M019 [#182](https://github.com/emanuelelongoni/arche/issues/182)
under [#170](https://github.com/emanuelelongoni/arche/issues/170).
Opening key `M019/S.p149-152/forks/closure`.

## Reading and blueprint

A single photograph can oblige two names to share a folder. What if
the names never occur on the same row? Find the forced matches, then put
a limit on them by staging a possible photograph collection. A function
that respects every row can be printed from the folders. The printer’s
discount tests whether that property alone entitles it to replace them.

* [Three photographs](../study/forks.html#list) need only matching letters.
  Read the old entry first, even though sharing a folder treats the
  two ends alike. The first hint suggests following a name, the second
  asks for a possible cast. Different consistent casts are allowed.
  Distinguish a possible identification from one the rows require.
* [Two constructions](../study/forks.html#maps) start afresh with
  functions. The guided reading supplies relations, equivalence and
  [the class test](../atoms/cat-quotients/cat.quotients.class-test.proof.yaml).
  The short reading states that test. The first hint calls on equality
  of outputs, the second on the defining laws of an equivalence relation
  and a fork. Write the triangle even if the answer seems obvious.
  Visit [Aluffi’s class test](../study/set-quotients.html#comparison)
  and return by closing that tab. In Aluffi the single function on A
  supplies an equivalence relation. Here the two maps **into** Y supply
  pairs. Only after closure can we use the same test and factorisation.
* [The print run](../study/forks.html#press) keeps the table available
  in text. The first hint uses row reading, the second uses composition.
  A printer that discards every distinction passes the cofork test.
  Recover the first order after repairing it to see why existence fails.
  Return to the archivist and name the failing row and the indirect pair.
* Notes remain in the tab until reload. No assessment is inferred.
  Native disclosures work without script but browser Find may open an
  answer. With the shared reader script a closed solution is outside
  Find. The tests exercise narrow displays, keyboard return, the alternate
  start, the reversible detour, progressive help and evidence downloads.

[Cluster inventory](../clusters/cat-forks.json) ·
[44 draft atoms](../atoms/cat-forks/). Each solution uses the proof
steps named below. The seven atoms on quotient schemes were added for #354
outside the study page, with [QuotientSchemes](../../lean/Arche/Lessons/Category/QuotientSchemes.lean).
The class argument starts by
[naming every class](../atoms/cat-quotients/cat.quotients.projection.yaml).
The class test then makes the proposed value independent of its name,
giving a [function](../atoms/cat-quotients/cat.quotients.maps.yaml).
[Claim 5.5](../atoms/cat-quotients/cat.quotients.class-law.proof.yaml)
in [M048](set-quotients.md) uses that same argument. The reader needs
no initial or final objects here. The test in [M017](pair-codes.md)
uses two projections and unrestricted pairs of maps. The entering
map for the equaliser is required to satisfy an equation. The product
argument is a comparison for readers, never an admission requirement.

The legacy [map on classes](../atoms/order/grp.order.well-defined-map.yaml)
starts with a given relation and also treats images and injectivity.
The [equaliser subgroup](../atoms/homomorphisms/grp.homs.determined-on-generators.proof-equaliser-subgroup.yaml)
works with group structure and generation. Neither its target nor the
[quotient group law](../atoms/homomorphisms/grp.homs.quotient-universal-property.yaml)
settles the Set tests here. The crosswalk, pending targets and claims
consulted for #182 produced no further exact match. All prior IDs and
migration ledgers stay in place.

## What to inspect

Open [Forks.lean](../../lean/Arche/Lessons/Category/Forks.lean) and
[the public import](../../tests/forks.lean). The namespace is `Arche.Forks`.
Set means types in any one fixed universe with functions as maps.
No nonemptiness or finiteness hypothesis enters the general theorems.
The three photos, four names, two colours and one discount colour
use enumerated types. No claim concerns minimality or learner outcomes.

| Argument | Lean route |
| --- | --- |
| [Least relation](../atoms/cat-forks/cat.forks.closure.yaml), [Theorem 63](../atoms/cat-forks/cat.forks.respects.proof.yaml) and [rows](../atoms/cat-forks/cat.forks.labels.proof.yaml) | `equivClosure` checks the three laws on the intersection. Its definition gives leastness. `contains` includes the given pairs. `respectsClosure` tests the kernel `SetQuotients.same`. `respectsRows` uses the common input to supply the raw-pair hypothesis. |
| [Ledger](../atoms/cat-forks/cat.forks.filing.solution.yaml) | `entries` gives the raw list both ways. `missing` checks the two links and excludes the third. `folders` uses transitivity and then the two-sitter test to compute both literal classes, all projection values and exhaustion. `conflict` checks both sampled rows, [a] = [c], opposite orders, impossibility and the missed row. `unchanged` isolates 3. `filing` assembles them. |
| [Universal quotient](../atoms/cat-forks/cat.forks.coequaliser.proof.yaml) and [criterion](../atoms/cat-forks/cat.forks.descent.proof.yaml) | `coequaliser` uses `atRow` and the class test, then applies `respectsRows` and [`classLaw`](../../lean/Arche/Lessons/Category/SetQuotients.lean). The latter uses `forced` before `formula`, giving the required output before independence. `descends` also applies a proposed factor to equal classes for necessity. |
| [Universal inclusion](../atoms/cat-forks/cat.forks.equaliser.proof.yaml) and [maps task](../atoms/cat-forks/cat.forks.maps.solution.yaml) | `equaliser` checks the fork by membership. `lands` supplies the membership proof for each value of `restrict`. Subtype equality gives uniqueness from the triangle. `bothTests` combines the universal results with `folders` and `unchanged`. |
| [Print run](../atoms/cat-forks/cat.forks.press.solution.yaml) and [discount](../atoms/cat-forks/cat.forks.discount.witness.yaml) | `repairOrder` forces the colour at c, checks all values and rows, obtains the unique factor and evaluates any factor at [a] and [d]. `discount` checks the one-colour map, descends it, then contradicts existence for the repaired order by comparing a and d. `press` combines both. |
| [Schemes](../atoms/cat-forks/cat.forks.scheme-law.proof.yaml), [pairs of a relation](../atoms/cat-forks/cat.forks.kernel-pair.proof.yaml) and [any coequaliser](../atoms/cat-forks/cat.forks.scheme-coequaliser.proof.yaml) | Added for #354 outside the study page, in [QuotientSchemes](../../lean/Arche/Lessons/Category/QuotientSchemes.lean) with the namespace `Arche.Lessons.Category.QuotientSchemes`. `schemeLaw` proves both directions of Theorem 64 against the set of classes and a two-element set. `kernelPair` starts from an equivalence relation and its two projections. `schemeCoequaliser` compares the schemes for the equivalence projection with the coequalisers of the two maps. |

The import checks exact types and key dependencies. The two
`#check_failure` commands intentionally reject the proposed row equality
by reflexivity and a reversed composite. Theorem 63 and the row implication
use no axioms. The equaliser uses `Quot.sound`, the raw witness `propext`.
The folder computation and failed order use both. Universal factorisation,
the criterion, printing and the combined maps task additionally use
`Classical.choice`. The class construction in M048 chooses the unique
output of a graph. No choice of representatives is a hypothesis.
These are formal checks by the writer. Small cases are proved in Lean.
There is no separate Sage replay.

## Smith in reading order and remaining work

Peter Smith, *Introducing Category Theory*, third edition 3.4a.
The supplied PDF matched edition S by SHA-256. The three public records
give the physical pages, printed pages and positions in points from the
top. The numbers below are physical, with print in parentheses. The
claims, examples and reader questions of these pages that the
[index of Chapters 1 to 26](../index/S/README.md) lists are held by atoms
since issue #466. The surveys under #182 of diagrams, notes and practice are not
recorded as done.

* [S.p149-152](../sources/S.p149-152.forks.json) (131–134).
  §16.1(a–c), Definitions 62–65, Theorem 63 with its kernel proof,
  and the implication from a commuting postcomposition to containment.
  Definition 63 gives the [same relation](../atoms/cat-quotients/cat.quotients.same.yaml)
  as Aluffi I.2.8 with k, Y and Z in place of f, A and B. Definition 65
  and Theorem 63 address respect for a relation. Archē supplies the
  intersection construction and photographs. The note after Definition 64
  on 149 is drafted in [the pairs of a relation](../atoms/cat-forks/cat.forks.kernel-pair.yaml)
  (#354): the projected relation is the given one, before and after closure.
  `M019/S.p149-152/projections/related-pairs` keeps only practice in
  recovering a relation, with the empty case and the contrast with the
  product of all pairs.
  [The scheme](../atoms/cat-forks/cat.forks.scheme.yaml) of Definition 5* and
  [both directions of Theorem 64](../atoms/cat-forks/cat.forks.scheme-law.yaml)
  are drafted (#354, [map](../sources/S.p149-152.schemes.json)). The
  unique bijection of Theorem 65 is a case of
  [the comparison of two quotients](../atoms/cat-quotients/cat.quotients.compare-initial.yaml). §16.1(c)’s kernel question and constant
  counterexample on 150 are settled in
  [the exact kernel](../atoms/cat-forks/cat.forks.exact-kernel.yaml) (#502).
  [Theorem 66](../atoms/cat-forks/cat.forks.scheme-coequaliser.yaml) on 152–153
  is drafted for sets with its converse (#354), and includes the step from
  respect for the closure back to commutation.
  `M019/S.p149-152/kernel/universal` keeps the reading that returns from
  §16.1(c)’s deferred question to this answer.
* [S.p153-156](../sources/S.p153-156.rows.json) (135–138).
  Backlink to Theorem 66, its diagram, proof and note 3 on 153.
  Here §§17.1–2, Definitions 66–68 and Example (1) are specialised to
  Set. General forks are in
  [`cat.pullback.equaliser`](../atoms/cat-pullback/cat.pullback.equaliser.yaml). Mon with
  its separation assumption, Top and the kernel in Grp are covered since #503 in
  [`cat-equaliser-examples`](../clusters/cat-equaliser-examples.json).
* **S.p157-160** (139–142) has no new source map.
  Backlink on 157 to the kernel. Theorem 67 by both routes is in
  [`cat.equalisers.unique`](../atoms/cat-equalisers/cat.equalisers.unique.yaml), the
  fork category of Definition 69 with its arrows as whole triangles in
  [`cat.limits.fork-category`](../atoms/cat-limits/cat.limits.fork-category.yaml), and
  Definition 67* in [`cat.limits.familiar`](../atoms/cat-limits/cat.limits.familiar.yaml).
  The challenge on idempotents and the two bonus tasks in note 4 are set in
  [a problem](../atoms/cat-equaliser-examples/x.cat.equaliser-examples.three-categories.yaml)
  (#503). The preorder, the one-object group, monic and epic
  equalisers and characteristic functions are drafted in
  [cat-equalisers](smith-equalisers.md) (#502).
* [S.p161-163](../sources/S.p161-163.labels.json) (143–145).
  Backlink to the stability of the agreement subset under the idempotent.
  The question on image containment is set in
  [a problem](../atoms/cat-equalisers/x.cat.equalisers.subset.yaml) (#502).
  §§17.5–6, Definitions 70–71 in Set, arrow direction, the converse
  following Theorem 72 and the existence claim of Theorem 73 are used.
  The detailed proof from the class law and both print questions are
  Archē’s. Theorem 72 for an arbitrary coequaliser is drafted with its
  converse in [the same comparison](../atoms/cat-forks/cat.forks.scheme-coequaliser.yaml)
  (#354). The construction on the study page supplies one universal choice.
  `M019/S.p161-163/dual/structured`
  is drafted in [cat-coequalisers](smith-equalisers.md) (#504): the general
  definitions, uniqueness, the epic argument, groups and spaces. An
  [example](../atoms/cat-coequalisers/cat.coequalisers.groups-and-sets.yaml)
  distinguishes set equivalence from compatibility with operations.

## Replay

From the repository root with the [preview setup](../study/README.md)
and the pinned Lake environment run

```sh
NODE_PATH="$PWD/build/study/node_modules" node --test --test-concurrency=1 tests/forks.test.cjs tests/set-quotients.test.cjs tests/pair-codes.test.cjs
python3 tools/source.py S.p149-152.kernel
python3 tools/source.py cat.quotients.same
python3 tools/source.py cat.forks.equaliser.proof
python3 tools/source.py cat.forks.coequaliser.proof
python3 tools/work.py coverage --edition S --unit S.p161-163
python3 tools/validate_atoms.py --report
python3 tools/validate.py
python3 tools/gen_anchor_check.py --check
python3 -m pytest -q tests
cd lean
export LEAN_NUM_THREADS=2
lake build Arche TauCeti.CategoryTheory.ActionAsFunctor.Basic TauCeti.CategoryTheory.Yoneda
lake env lean ../tests/forks.lean
```

Writer checks used Lean 4.37.0-rc1 and a private copy of pinned dependencies.
Coverage records scope the six proof imports. The additional solutions and
witnesses are checked in the same import. Independent mathematical, source
and assembled teaching review of changes remain open, as does owner
acceptance. Keep every atom draft.

The first independent reading found the misplaced Definition 63 citation,
an unnecessary initial object prerequisite and a misdescription of
Smith’s notes 2–3. The repair updates the two affected import digests.
The certificates, public Lean test and dependency pins are unchanged
from the writer’s run at `3942865c`. No new formal run is claimed.
