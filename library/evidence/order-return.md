# When can a label carry a bound?

M095 · [Study](../study/order-return.html) · [Cluster](../clusters/order-transport.json) · [Lean](../../lean/Arche/Lessons/OrderTransport.lean) · [Import checks](../../tests/order_return.lean)

## A reading in both directions

Try the bags, then seek the least of all rivals. In a quotient, look for a
rival upstairs by taking a preimage. Start instead at [the field lattice](../study/order-return.html?practice=F.x5.13#fixing)
and ask which of the two orderings to reverse. A direct entry assumes the
finite Galois correspondence. Exercise 5.13 needs only ordered sets. The
pair question needs no earlier experience of a quotient or field.

The three appendix questions have the same two binary demands, in the same
order, for arbitrary lattices. The two definitions of order isomorphism
agree by [reflection](../atoms/order-transport/order.transport.embedding.proof.yaml).
The shared problem and shared solution each have one ID. Every exercise
start, local setting, voluntary report and saved aid remains separate.
The fourth question uses an arbitrary family and reverses the order.
Treat it as a new task with a potentially familiar method. The method is
to take an arbitrary competing bound back to the source before comparing.
No completion or independent credit follows. The comparison covers only
explicitly saved local encounters. Without JavaScript, the questions and
solutions remain available and browser Find can open answers.

## Printed route and editorial decisions

All page pairs below give physical PDF then printed page. The maps preserve
edition digests, one-based pages, disambiguating heights and local readings.
The four headings and the supplied answer were inspected in the supplied
editions, including the operator glyphs in the two disputed displays.

| Work and assignment | Occurrences and consumers |
| --- | --- |
| [Roman I, 2.2.0](../sources/L.xB.9.json) · M029 | Appendix B opens with a nonempty poset 443/443. Order isomorphism and example B.11, 449–450/449–450, use a bijection. Exercise B.9, 453/453, asks for join then meet. See M030, theorem 3.34 at 165/154 for the subspace correspondence. |
| [Roman III, 2.0.0](../sources/R.xB.9.json) · M041 | Appendix B, 206/197, 212–214/203–205. Compare the onto embedding and example B.8 with I. B.9 on 213/204 is a theorem. The exercise B.9 is at 217/208. The ring with identity in M039, theorem 3.7 at 77–78/67–68, has separate correspondences for subrings and ideals. |
| [Roman IV, 2.0.0](../sources/F.xA.9.json) · M044 | Appendix A, 216/223 and 222–224/229–231. The embedding convention and example A.11 lead to exercise A.9 at 227/234. |
| [Roman IV 5.13](../sources/F.x5.13.json) · M044 | Theorem 5.14 at 107/110 works with closed lattices. Use the finite Galois case of 5.24(3) at 113/116 to take all intermediate fields and subgroups. The question and blue answer both occur at 136/139. |

III B.11(2) and IV A.14(2) display a join on the right of the second
identity. A genuine reversing bijection already refutes that display.
Replace just that operation with meet. Separately, both reversing definitions
give the comparison test without saying onto. Read the exercise with the
onto condition implicit in the blue inverse step. This is a sufficient
repair. The four-bit witness refutes the unrestricted implication.
It makes no minimality or necessity claim about individual maps.

## Proof and capability map

Every declaration below is in `Arche.OrderTransport`. Each draft in
[order-transport](../atoms/order-transport/) names its immediate uses.
The two hints for the pair use the upper bound test and then surjectivity.
For the family, reversing one comparison precedes lifting a rival. Neither
short path presupposes that the reader did the other question.

| Reading | Lean route, scope and inputs |
| --- | --- |
| [Bags](../atoms/order-transport/order.transport.table.yaml) | `bag` reads false as a and true as b. `membership` checks inclusion against the product order. `table` checks the labels, both comparison directions, unique common bounds and operations at 10 and 01. The target consists of the four listed labels ordered by divisibility. |
| [Three conventions](../atoms/order-transport/order.transport.embedding.yaml) | `embedding` reflects equal images and uses antisymmetry. The converse takes the onto component. It works for arbitrary posets. |
| [Exercise 9](../atoms/order-transport/x.order.transport.pair.solution.yaml) | `pair` takes an order isomorphism. The forward comparisons give bounds. The two rival tests explicitly use surjectivity and reflection. The dual test is written out. |
| [Quotient](../atoms/order-transport/x.order.transport.quotient.solution.yaml) | `quotient` applies `pair` to the inverse of `QuotientGroup.comapMk'OrderIso`. The interval is `Set.Ici N`. Its binary operations are the ones in the theorem. Normality gives the quotient group. |
| [Printed argument](../atoms/order-transport/order.transport.printed.yaml) | `printed` uses a given source meet, given image join and a right inverse. Bound the join, take its preimage, bound that by the meet and reverse. Only the first equality is supplied. |
| [Exercise 5.13](../atoms/order-transport/x.order.transport.reverse.solution.yaml) | `reverseFamily` constructs both target extrema independently. Test any bound as the image of t or s and use the reflected comparison member by member. `IsGLB` and `IsLUB` on ranges include empty and infinite families. No existence of the other extremum is assumed. |
| [Displayed operation](../atoms/order-transport/order.transport.flip.yaml) | `flipTest` checks the involution, its bijectivity and reversal, and the failed join equality for the middle pair. |
| [Missing rivals](../atoms/order-transport/order.transport.weak.witness.yaml) | `extra` appends min and max after complementing. `rivals` checks the four outputs and the target extrema outside the image. `extraBits` checks every comparison, non-surjectivity and both failures. |
| [Field lattice](../atoms/order-transport/x.order.transport.fields.solution.yaml) | `fieldInput` quotes Mathlib’s finite `IsGalois.intermediateFieldEquivSubgroup`. `fields` applies `pair` in the dual order and exchanges the two conclusions. Meet and join on subgroups are intersection and generated join. No infinite Galois theorem follows. |

Follow [the inherited transport proof](../atoms/order/grp.order.isomorphism-invariants.proof-transport-the-defining-property.yaml)
at statement 1, then [the interval proof](../atoms/order/grp.order.correspondence-lattice-isomorphism.proof-an-order-isomorphism-keeps-all-bounds.yaml)
at statement 2. The former also transports existence backwards and treats
other invariants. The latter covers arbitrary families, indices and
normality. The new binary lesson takes the correspondence as input.
The two-bit-to-four-bit failure differs from the inherited monotone
bijection witness, which lacks reflection. No legacy ID, pending name,
finite tower solution (#210) or cofinality proof (#238) is replaced.

## Reproduction and limits

From the repository root with the [preview dependencies](../study/README.md) installed, run

```sh
python3 tools/source.py x.order.transport.pair
python3 tools/source.py F.x5.13
python3 tools/work.py coverage --edition F --unit F.x5.13
python3 tools/validate_atoms.py --report
python3 tools/validate.py
python3 tools/gen_anchor_check.py --check
python3 -m pytest -q tests
NODE_PATH="$PWD/build/study/node_modules" node --test --test-concurrency=1 tests/*.test.cjs
mkdir -p build/dot_sage
DOT_SAGE="$PWD/build/dot_sage" timeout 60 sage -python library/evidence/replays/order.transport.sage.py
(cd lean && lake build Arche && lake env lean ../tests/order_return.lean)
```

All four private copy lookups matched. On the integrated Lean revision
`f5932348`, Lake built Arche with the pinned dependencies and the import
file checked both TauCeti modules. A cloned local dependency cache was
used. The Lean 4.37.0-rc1 axiom checks gave none for `embedding`,
`membership`, `reverseFamily` and `printed`, only `Quot.sound` for
`pair`, and `propext`, `Classical.choice`, `Quot.sound` for the five
remaining printed declarations. These report the implementation’s
dependencies, without attributing choice principles to the books.
The [Sage 10.10 record](replays/order.transport.sage.json) covers the
finite inputs only. The new records are drafts. Independent proof,
source and teaching readings on the final revision and owner acceptance
are open.

## Relay for #267 under #170

Keep every baseline unit of M095, including all 87 order batches
G.order.001–087 (1,043 IDs) and M095.q01–q04. The [inventory](../../commission/README.md)
retains the exact partitions. This reading engages individual entries,
leaving their full surveys open.

| Stable demand | Next check |
| --- | --- |
| M095/G.order.005/empty-family/interval | Continue at statement 1 of the interval proof. Compare the bottom of the interval with the bottom of the whole subgroup lattice before transporting the empty join. |
| M095/G.order.035/existence/inverse | Check both implications for unordered subsets in statement 1, then the remaining invariants. |
| M095/G.order.040/automorphisms/composition | Continue past embedding injectivity to inverses and composition. G.order.024 retains the separate failed reflection test. |
| M095/M095.q01/chain-bound/zorn | Compare Zorn and the treatment of empty chains in the three appendices. |
| M095/M095.q02/extend/bases | Compare given bases with maximal independent families and locate proof-specific choice. |
| M095/M095.q03/closure/existence | Identify each choice input in constructing algebraic closures. |
| M095/M095.q04/comparison/topology | Compare choice in topology and categories with the preceding constructions. |

Next claimable demand is the interval empty-family calculation.
For the book owners, preserve L.p447-450 and L.p451-454 in M029,
R.p211-214 and R.p215-218 in M041, and F.p104-107, F.p112-115,
F.p136-138, F.p220-223 and F.p224-227 in M044. The four exercise
starts have routes here. The other exercises, full correspondence
proofs, arbitrary closed families, and the rest of each passage stay
with their source assignments.
