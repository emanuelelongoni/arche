# Reading two lamps through one dial

M017 · [Study the question](../study/pair-codes.html) · [Cluster](../clusters/cat-products.json) · [Certificate](../../lean/Arche/Lessons/Category/PairCodes.lean) · [Import tests](../../tests/pair_codes.lean)

## What this route needs

Start with two on/off readings in a fixed order. The table defines the dial
without requiring group theory. The wiring hints ask the reader to select rows,
then copy a column. The guided route introduces functions, pointwise equality and
composition. Choosing the short route assumes those skills. Both routes give
the arrow directions and the product equations before the comparison.
The comparison hints use the product test first at P as source, then with the
same source and target. The last challenge uses only the product definition.
Its hints select the uniqueness clause and then ask the reader to name a request.
Neither challenge presupposes a previous answer. Learner readiness is unassessed.

The [group comparison](../atoms/products/grp.products.product-unique-with-projections.yaml)
and its [two-map proof](../atoms/products/grp.products.product-universal-property.proof-uniqueness-by-two-maps.yaml)
supply an optional return for someone who knows homomorphisms. Locate the step
that constructs a map into an ordinary direct product using elements. Here
both arrows are obtained directly from the product equations. The group proof
has different premises and a specified target. Its archived parent
`grp.products.product-universal-property`, crosswalk and the pending reference
ledgers supply no duplicate general result. The group technique
`tech.map-into-a-product-by-components` also discusses kernels. No kernel argument,
frozen node, or theorem about groups enters the proof here. Keep the candidate
test in M005, the integer probe in M084 and the assembled return in M091 distinct.

## How to inspect the arguments

All names below live in `Arche.PairCodes`. The table uses false for off and true
for on. Functions are arrows in Mathlib's category of small types, promoted by
`↾`. In the general comparison the object and arrow universes vary independently.
In Lean `u ≫ p` means p ∘ u. The diagram asks for exactly the two equations of
`Binary`. The arrow rules and equality of functions on inputs are background
laws supplied by `Category` and the category of types.

| Study passage and draft atoms | What to check in Lean |
| --- | --- |
| [Dial](../atoms/cat-products/cat.products.dial.yaml), [first cue](../atoms/cat-products/cat.products.right-only.yaml), [both directions](../atoms/cat-products/cat.products.table.yaml) | `rightOnly` first keeps the two dark-left rows, then checks the right lamp. `table` checks the rows and both inverse equations by cases. |
| [Changed wire](../atoms/cat-products/cat.products.wiring.yaml), [solution](../atoms/cat-products/cat.products.wiring.solution.yaml), [size test](../atoms/cat-products/cat.products.size-test.yaml), [witness](../atoms/cat-products/cat.products.size-test.witness.yaml) | `rewired` keeps the left reading. `dark`, `missing`, `bothOff` separate the failures. `count` exhibits the original bijection, still available for counting. The source of all switch settings forces a value at (off, on), contradicting `missing`. Restoration reuses `table`. |
| [Arrow conventions](../atoms/cat-products/cat.products.arrows.yaml), [binary test](../atoms/cat-products/cat.products.binary.yaml), [switches](../atoms/cat-products/cat.products.switches.yaml), [dial product](../atoms/cat-products/cat.products.dial-product.yaml) | `switches` pairs pointwise and compares entries. `lookup` and `dial` use the two directions of `table` respectively. The common source may be empty or infinite. |
| [Empty test](../atoms/cat-products/cat.products.empty.yaml), [statement](../atoms/cat-products/cat.products.empty-terminal.yaml), [proof](../atoms/cat-products/cat.products.empty-terminal.proof.yaml), [singleton](../atoms/cat-products/cat.products.singleton.yaml) | `emptyTest` eliminates the empty index in both directions. The terminal condition is an explicit unique arrow with no constraints. `singletonTerminal` uses Unit and pointwise equality. |
| [Comparison](../atoms/cat-products/cat.products.comparison.yaml) and [direct proof](../atoms/cat-products/cat.products.comparison.proof-equations.yaml) | `stay` compares a self-map with the identity. In `comparison`, each product supplies a unique arrow, `homeP` and `homeQ` establish the two inverse laws by projection. `only` fixes the forward map. Mathlib's `Iso.ext` identifies bundled isomorphisms with equal forward maps. |
| [Return to the dial](../atoms/cat-products/cat.products.theatre.yaml) | `theatre` applies `comparison`. The steps `forward` and `back` recover both functions from the two uniqueness clauses. |
| [Challenge](../atoms/cat-products/cat.products.readings.yaml) and [solution](../atoms/cat-products/cat.products.readings.solution.yaml) | `sameReadings` chooses the composites of the first arrow, tests the rival with both hypotheses and uses uniqueness at their common source. |

The tests check the types and guard the printed axiom sets. The general
comparison and its theatre application report `propext`, `Classical.choice` and
`Quot.sound`. The remaining declarations report either no axioms or just
`propext` and `Quot.sound`. These are formal dependencies. The
[Sage replay](replays/cat.products.dial.sage.json) separately lists the matching
stops for all four requests in each wiring. It only checks the finite example.

## Source boundaries and continuation

Peter Smith, *Introducing Category Theory*, third edition 3.4a, physical pages
108–142, printed pages 90–124. Edition S and SHA-256 are in the
[challenge map](../sources/S.p132-135.q01.json). This is an original teaching route.
Smith's pairing discussion motivates the lamps. His first proof of Theorem 39
determines the order of the four proof steps. The projection notation uses
P, Q and a subscript on the pairing in place of Smith's O, O′ and doubled
brackets. We introduce that notation before using the theorem.

The principal work key is `M017/S.p120-123/comparison/equations`. The table
below maps this opening contribution onto the continuing assignment.
The claims, examples and reader questions of these pages that the
[index of Chapters 1 to 26](../index/S/README.md) lists are held by atoms
since issue #466. The last cell says where. Its keys, prefixed by `M017/<unit>/`,
are kept as names of places. The surveys of diagrams and commentary are not
recorded as done.

| Unit | Located contribution, in source order | What was left, and where it is now |
| --- | --- | --- |
| S.p108-111 | §11.2(b), Def. 3* on 110 (92), motivates the two inverse checks in `table`. The dial is an original instance. | `coding/arithmetic` is covered: the two number codes and the set codes in §11.1, both scheme laws and Thms 34–35, with the conventions on empty collections, in [`cat-pairing`](../clusters/cat-pairing.json). Since #527 the set codes are compared, with a correction, in [What is inside a Kuratowski pair](../atoms/cat-pairing/cat.pairing.kuratowski.yaml). |
| S.p112-115 | §11.3, Def. 46 on 114 (96) motivates the single-row test. | `schemes/recovery` is covered: Thms 36–38, Def. 46 and the remark that arrows have one source, in [`cat-pairing`](../clusters/cat-pairing.json). |
| S.p116-119 | §12.1(b–c), Def. 47 on 116 (98) gives `binary` and its diagram. §12.2(1) on 117 (99) is illustrated for two lamps only. | `examples/all-sources` is covered. The group counterexample is [M005's](../atoms/products/grp.products.terminal-probe.yaml), and examples (1), (3) and (4) are in [Chapter 12](../index/S/chapter-12.md). Since #498 examples (2) and (5) to (8) are covered in the cluster `cat.product-examples`. |
| S.p120-123 | §12.4(a), Thm 39 on 122–123 (104–105), first proof (i)–(vi), maps to `comparison.proof-equations`. | `comparison/wedges` is covered: Defs 48–50 in [`cat-limits`](../clusters/cat-limits.json), and the second proof via terminal objects in [a proof of Thm 39](../atoms/cat-products/cat.products.comparison.proof-terminal.yaml). [Thm 40](product-swap.md) is now a separate draft. The preorder example and the warning about other isomorphisms are covered since #498 in the cluster `cat.product-examples`. |
| S.p124-127 | §12.5, Def. 51 on 124 (106), adapted in `binary`. | `transport/wedges` is covered: Thm 41 in [`cat.products.copy`](../atoms/cat-products/cat.products.copy.yaml), Thm 42 and the diagonal in [`cat-pairing`](../clusters/cat-pairing.json), the remark of §12.6 in [`cat.limits.universal-property`](../atoms/cat-limits/cat.limits.universal-property.yaml), and the free product in [`grp.free.free-product`](../atoms/free/grp.free.free-product.yaml). Since #498 examples (1) to (4) are covered in the cluster `cat.product-examples`. |
| S.p128-131 | §13.2 on 129–130 (111–112), nullary paragraph only, maps to `empty-terminal.proof`. | `ternary/iteration` is covered: infinite products since #497, the rest since #496, in [`cat-families`](../clusters/cat-families.json). |
| S.p132-135 | §14.1 challenge and §14.2(a) answer on 132–133 (114–115), Thm 47, tracked as `S.p132-135.q01` and `.answer`. [The next reading](product-swap.md) takes up 48 as q02. | `terminal/both-orders` is covered: Thms 49–51 and the remarks since #495 in [`cat-terminal`](../clusters/cat-terminal.json) and [`cat-families`](../clusters/cat-families.json), Thm 52 since #494 in [`cat-pairing`](../clusters/cat-pairing.json). |
| S.p136-139 | Backlink to the answer for q06 on 136 (118). | `arrow-products/components` is covered: Def. 60 and Thms 53–57 since #494 in [`cat-pairing`](../clusters/cat-pairing.json), Thm 58 and the remark on f × 1 since #495 in [`cat-terminal`](../clusters/cat-terminal.json). |
| S.p140-142 | Backlink to Thm 56 on 139 (121). | `arrow-products/composition` Thms 56–58 are covered as in the row above. Both constructions of Thm 59 are covered since #498 in the cluster `cat.product-examples`. The closing remark on the tensor product is in [`cat.product-examples.box-product`](../atoms/cat-product-examples/cat.product-examples.box-product.yaml). |

[Which wire goes where?](../study/product-swap.html) takes up
`M017/S.p132-135/swap/triangles` under [#272](https://github.com/emanuelelongoni/arche/issues/272).
The [handoff](product-swap.md) named
`M017/S.p132-135/terminal/both-orders` as the next place. It is covered since #495.

## Replay

From the repository root use the [study preview setup](../study/README.md)
and the [shared TauCeti pins](two-point-action.md). The root build imports the
action and Yoneda examples alongside this module.

```sh
NODE_PATH="$PWD/build/study/node_modules" node --test tests/pair-codes.test.cjs
python3 tools/source.py S.p132-135.q01
python3 tools/source.py cat.products.readings.solution
python3 tools/validate_atoms.py --report
mkdir -p build/dot_sage
DOT_SAGE="$PWD/build/dot_sage" timeout 60 sage -python library/evidence/replays/cat.products.dial.sage.py
python3 tools/validate_atoms.py --lean-checks > build/atom-declarations.lean
cd lean
export LEAN_NUM_THREADS=2
lake exe cache get
lake build
lake env lean --stdin < ../tests/pair_codes.lean
lake env lean --stdin < ../build/atom-declarations.lean
```

All atoms are drafts. Independent mathematical review, assembled reading
review and owner acceptance require separate decisions on the revision.
