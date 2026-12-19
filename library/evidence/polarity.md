# Which keys came back?

[M027 · #190](https://github.com/emanuelelongoni/arche/issues/190)
· [Try the keys](../study/polarity.html)
· [Blueprint](../clusters/cat-polarity.json)
· [Drafts](../atoms/cat-polarity/)
· [Certificates](../../lean/Arche/Lessons/Category/Polarity.lean)
· [Public import](../../tests/polarity.lean)

Opening key `M027/S.p396-399/closure/rectangle`. This guide contains answers.

## Entrances and return points

* Start with the [key chart](../study/polarity.html#keys). Use membership and the word “every”. A single key should be easy to remember. The porter’s receipt forgets the difference between Red alone and Red with Master. The surprise on the second visit is that the forgetting stops. To find every possible return, work from the receipts.
* Enter at the [relation](../study/polarity.html#comparison) to work from sets or jump straight to posets. The two rectangle readings explain what the receipt can guarantee. The [monotone map definition](../atoms/order/grp.order.order-preserving-map.yaml) supplies the comparison test for the dual order and for mapping arrows. Stop after the two fixed families or open the optional category reading. Only the latter needs arrows, functors and natural transformations. The triangles and multiplication use these same functors.
* Enter at the [book club](../study/polarity.html#return) with no assumed earlier attempt. The names serve on both sides. Test the veto, including an empty pile. Split on membership of any name in the list. Neither case needs a witness. This uses classical logic for the double complement. Compare with the [keys](../study/polarity.html#keys). A first return can enlarge a set even if a second one adds nothing.
* A hint can be taken independently of the others. All three questions, notes and solutions work without scripts. Browser Find may expose native disclosures in that mode. With scripts enabled the reader detaches hidden answers. The learner judges their own argument. Notes can be edited in the open lesson tab. Nothing here saves them across a reload or awards credit. Evidence opens in another tab or downloads. Close the other tab and follow the link back to the same attempt.

## The group proof in ordinary inclusion order

The [group argument](../atoms/order/grp.order.galois-closure.proof-apply-the-maps-three-times.yaml)
targets [grp.order.galois-closed-elements-correspond](../atoms/order/grp.order.galois-closed-elements-correspond.yaml).
Here is its first route on the two powersets. Take f = F and g = G.
In the [group definition](../atoms/order/grp.order.galois-connection.yaml)
the same maps on subsets are called ρ and λ.

1. For B ⊆ F(A) ⇔ A ⊆ G(B), substitute F(A) for B on the left and G(B) for A on the right. Reflexivity gives A ⊆ GF(A) and B ⊆ FG(B). Chain A ⊆ A′ with A′ ⊆ GF(A′), then read backwards to reverse the comparison. Exchange sides for G.
2. Apply F to A ⊆ GF(A). Reversal gives FGF(A) ⊆ F(A). The second bound at F(A) gives F(A) ⊆ FGF(A). Use antisymmetry. Exchange sides for GFG(B) = G(B). This is the existing [three-map technique](../atoms/techniques/tech.apply-a-galois-map-three-times.yaml).
3. Two reversals preserve order. Applying G to the first triple equality proves idempotence of GF. Applying F to the second gives idempotence of FG. The two bounds complete the closure checks.
4. A fixed A comes from F(A) under G. Every G(B) is fixed by the second triple equality. Similarly the fixed column sets are exactly outputs of F. The fixed equations undo each map on its image partner. Applying G to F(A′) ⊆ F(A) recovers A ⊆ A′ when both inputs are fixed. Forward reversal needs neither condition.

This is the relation specialisation of statements 1–4. The order lemmas
come from [M093](../../lean/Arche/Lessons/TowerReturn.lean).
No new certification is claimed for the entire inherited record, its
covariant part on arbitrary posets or the separate
[bound-preservation argument](../atoms/order/grp.order.galois-closure.proof-compare-the-upper-bounds.yaml).
The earlier [ordering task](../atoms/order/x.grp.order.closure-operator.10.yaml)
assumes reversal. Here one derives it. The
[centraliser task](../atoms/order/x.grp.order.closure-operator.13.yaml)
asks further group questions. Neither task is a prerequisite.

For [M044](../study/fixing.html#order), the [checklist](../atoms/fixing/fld.fixing.checklist.proof.yaml)
gives the comparison for actual subgroups and intermediate fields.
The [new witness](../atoms/cat-polarity/cat.polarity.lost.yaml)
refutes the same [shortcut](../atoms/fixing/fld.fixing.shortcut.yaml)
as the older constant-map witness, this time preserving every input on
one side. Recovering all partners in the finite extension needs the extra
field argument. For [M093](../study/tower-return.html#question), open
the doubling solution and find “What does the fixed field remember?”.
The [order calculation](../atoms/tower-return/fld.return.triple.proof.yaml)
stops before the [topological identification](../atoms/tower-return/fld.return.krull.proof.yaml).
These visits require their own field and topology background. No field
or topology theorem is inferred from the key chart.

The live IDs, crosswalk, pending ledgers and local integration work were
checked for competing claims. The earlier bundled definition already
contains the relation and comparison. Its construction and the two
implications now have separate addresses and a reusable checked proof.
The closures, images and reflection here are explicitly restricted to
powersets with this relation. No old record or pending entry changes.

## Proof map

Use namespace `Arche.Polarity`. The two sets may lie in different universes.
`cols` is F, `rows` is G. Composition in the Lean arrow formulas reads
left to right. The original source and the opening tasks are distinguished
in the linked occurrence records below.

| Passage or practice | What to check in Lean |
| --- | --- |
| [Keys](../atoms/cat-polarity/x.cat.polarity.keys.solution.yaml) | `Key`, `Door` and `opens` are the actual table. `chart` checks both equalities per line by membership. `lost` uses East and the extra member Master, then checks the next receipt and bunch. `counterexample` couples the comparison for every input with failure at Red. `receipts` splits on East and West. `closedLists` uses each line both ways and exhausts a closed bunch by its own receipt. |
| [Relation](../atoms/cat-polarity/x.cat.polarity.relation.solution.yaml) | `rectangle` exchanges the universal tests on one cell. `bounds` and `reversing` specialise `TowerReturn.extensive` and `TowerReturn.reverse` in both orientations. `halfway` uses `TowerReturn.triples`. `closures` uses `TowerReturn.roundTrip` twice, checking all three clauses in each order. |
| [Images](../atoms/cat-polarity/cat.polarity.images.proof.yaml) and [reflection](../atoms/cat-polarity/cat.polarity.reflect.proof.yaml) | The two equivalences of `images` exhibit the opposite outputs as witnesses and apply the two triples. Their left sides are the inverse equations. `reflectClosed` needs closedness only after applying G backwards. |
| [Opposite order](../atoms/cat-polarity/cat.polarity.dual.proof.yaml) | `left` and `right` use the order dual only on columns. `increasing` translates the reversal of each map. `covariant` is the actual GaloisConnection. `interior` transports all three laws of FG. |
| [Arrows](../atoms/cat-polarity/cat.polarity.adjunction.proof.yaml) | Mathlib’s `Preorder.smallCategory` uses reflexivity and transitivity, and `Monotone.functor` maps comparisons. `toAdjunction` supplies both functions on arrows. Both inverse equations and the two naturality checks compare parallel arrows. |
| [Triangles](../atoms/cat-polarity/cat.polarity.triangles.proof.yaml) and [monad](../atoms/cat-polarity/cat.polarity.monad.proof.yaml) | `triangles` identifies both components with the bounds and proves both paths equal identities. `unitNaturality` compares the two arrows A → TA′ by uniqueness. `tripMonad` keeps the adjunction unit components and uses that lemma for their naturality. It applies G to the counit at F(A) and checks the parallel paths TTA → TA′ for multiplication naturality. Both unit laws and associativity use the same uniqueness. Endpoint equality is the row clause of `closures`. |
| [Books](../atoms/cat-polarity/x.cat.polarity.books.solution.yaml) | `books` proves both complement identities from the condition of unequal names, then splits membership to return both sets unchanged. |

## Continuing assignment

Peter Smith, *Introducing Category Theory*, third edition 3.4a.
Each row names one original survey, still open under #190. The linked
records give disambiguators in points from the top of the one-based PDF
page. Prefix the next keys with `M027/`. Printed pages are shown separately.

| PDF allocation | Print | Disposition and next demand |
| --- | --- | --- |
| [S.p388-391](../sources/S.p388-391.halfway.json) | 370–373 | Extract the triple comparison and convention. `S.p388-391/extrema/uniqueness` takes Definition 143 and 209. Retain the size note, syntax and semantics example with its order, original order of the triple argument, terminology and attribution. |
| [S.p392-395](../sources/S.p392-395.inequalities.json) | 374–377 | Necessary direction of 210 on our sets. `S.p392-395/comparison/converse` proves sufficiency on arbitrary posets. Keep examples G1–G7 from §41.3, the variant condition, uniqueness in 211 and its qualification into 396. |
| [S.p396-399](../sources/S.p396-399.rectangle.json) | 378–381 | 218, closure calculation and relation cases of image reflection. `S.p396-399/closure/image` builds the converse in 217. Retain 212–214, full 215–216 with Smith’s proofs, the return to models and the local qualifications. |
| [S.p400-403](../sources/S.p400-403.arrows.json) | 382–385 | Poset reading of Definition 147. `S.p400-403/diagonal/product` treats the diagonal functor question. Preserve motivation, general formulation, statements 219–220, examples and unfinished dual questions. |
| S.p404-407 | 386–389 | `S.p404-407/diagonal/dual` follows the dual exercise. Include the examples using topology, monoids, forgetful functors and powersets and the naturality demands on them. |
| S.p408-411 | 390–393 | `S.p408-411/squares/both` verifies naturality in each input explicitly. Keep Definition 148, 221 and the unit and counit construction, with each diagram. |
| S.p412-415 | 394–397 | `S.p412-415/triangles/hom` gives Smith’s proof of the general direction from Definition 149 to hom-set bijections in 222. The result is already proved in steps 5 and 6 of [`x.cat.adjoint.two-definitions.solution`](../atoms/cat-adjoint/x.cat.adjoint.two-definitions.solution.yaml), with the same two formulas (PDF 414–415). Smith proves one inverse identity by the counit square and a triangle, and naturality in B. The solution also writes out the two checks he leaves as exercises, the other inverse identity and naturality in A. Its steps 7 and 8 add that each construction recovers the data it started from, the bijections in one case and the unit and counit in the other. Theorem 222 does not state this. Retain the comparison with isomorphism and equivalence, 223 and all naturality checks. |
| [S.p416-419](../sources/S.p416-419.triangles.json) | 398–401 | The two triangles for the relation, and the naturality of the unit in general. `S.p416-419/hom/triangles` gives Smith’s transposition for the general triangles. They are already proved in step 4 of the same solution by another argument, substitution in formulas for the bijection and its inverse. Smith transposes for one triangle and obtains the other dually (PDF 416). Keep 224, the remaining example and uniqueness and composition proofs across 420. |
| S.p420-423 | 402–405 | `S.p420-423/equivalence/unit` revisits 223. Finish the composition proof from 419, preserve the intervening comparisons and diagrams, then 226–227 and comma-category uniqueness. |
| S.p424-427 | 406–409 | `S.p424-427/faithful/counit` takes 228. Include the preceding bookkeeping and dual exercise, the remaining half, 229 and its converse question. |
| [S.p428-431](../sources/S.p428-431.monad.json) | 410–413 | Monadic construction in the relation case only. `S.p428-431/limits/cones` proves 230–231 with size and dual qualifications. Keep examples of preservation and failure, plus the general start of §44.6. |
| S.p432-435 | 414–417 | Backlink to the preceding map for Definition 150 and 232. `S.p432-435/monad/whiskering` checks the general laws. Keep both worked monads, diagram equations, history and further questions. |
| [S.p436-437](../sources/S.p436-437.pause.json) | 418–419 | Editorial pause. `S.p436-437/foundations/structures` traces the original argument, historical references and the question leading to toposes and ETCS. Coordinate the transition with M028. |

Next independent unit `M027/S.p396-399/closure/image`. Start with a
closure on a poset and make its image the other poset. Prove each
direction against inclusion of that image. Check current claims before
opening the successor. Independent mathematical, source and assembled
readings of the actual revision and owner acceptance remain pending.
All drafts retain their original status.

## Reproduce the writer checks

Use the [study preview setup](../study/README.md) for Playwright. From the repository root run

```sh
NODE_PATH="$PWD/build/study/node_modules" node --test tests/polarity.test.cjs
python3 tools/source.py cat.polarity.rectangle.proof
python3 tools/source.py cat.polarity.lost
python3 tools/work.py coverage --edition S --passage S.p396-399 --unit S.p396-399
python3 tools/validate.py
python3 tools/gen_anchor_check.py --check
python3 tools/validate_atoms.py --report
python3 -m pytest -q tests/test_polarity.py
mkdir -p build
python3 tools/validate_atoms.py --lean-checks > build/polarity-imports.lean
cd lean
export LEAN_NUM_THREADS=2
lake exe cache get
lake build Arche TauCeti.CategoryTheory.ActionAsFunctor.Basic TauCeti.CategoryTheory.Yoneda
lake env lean ../tests/polarity.lean
lake env lean --stdin < ../build/polarity-imports.lean
```

At `1569897a` with integration base `12c39fac`, the project and both TauCeti
targets built with a separate copy of the pinned Lake cache, Lean 4.37.0-rc1,
Mathlib `6ebcce37335b` and TauCeti `1ecb9b509a56`. The public import passed
with 19 axiom inspections. Only `propext`, `Quot.sound` and `Classical.choice`
appeared. The rectangle itself needed none. The witness and the finite
exhaustion are Lean proofs. There was no separate finite replay.

The proof records earlier fingerprinted 15 proof imports at `1569897a`. They now
refer to `f3b4ac90`, where the import test was repeated (#282). The generated
declaration list passed. All seven source maps matched the supplied edition
by digest, with 25 printed positions checked against the text. The catalogue
and frozen graph passed, as did the anchor check. The cluster has 45 drafts
with explicit requirements, 15 proofs with exact targets and 13 reasoned
links. Six focused Python tests and eight narrow offline browser tests
exercise the public route, the three direct entries, both scripting modes,
graduated hints, the order and field detours and keyboard visits to the
evidence with notes intact. Integration handles the full Python suite.

Independent review of `ce086ee0` identified missing prerequisites, copied
reasons, a missing definition and a hint that could presume the existence
of a reader. The revised task states the fixed-set test and splits on
membership, including when there are no readers. The unit naturality
proof now uses uniqueness of parallel arrows directly in the monad,
matching the proof on the page. A fresh independent review of these
repairs and human acceptance are pending.
