# Which subgroup did I mean?

M090.q01 and M090.q02 · [#252](https://github.com/emanuelelongoni/arche/issues/252)
· [Reading](../study/labels.html#labels) · [Draft catalogue](../atoms/labels)
· [Inventory](../clusters/labels.json) · **Answers below**

## Three ways in

1. [Two labels](../study/labels.html#labels). Start with a faded mark.
   Ask for a rival first, then for a legal renaming. Open the vocabulary
   if needed. Bring elementary group arithmetic, cancellation and small
   finite sets. Compare the search with the [technique](../atoms/techniques/tech.search-the-small-groups-first.yaml)
   and the [table](../atoms/zoo/grp.zoo.v4.yaml) only after attempting.
   Stop when you can identify the extra evidence for the second failure.
2. [How small?](../study/labels.html#minimum). This is a new demand on
   the same example. Use the divisibility part of Lagrange. Exclude missing
   subgroup sizes as well as repeated ones. No classification or search
   result is assumed. The example repeats the first task, so recognition
   after the first solution provides no independent evidence of discovery.
3. [The larger panel](../study/labels.html#extension). Enter with residue
   addition, injectivity, the homomorphism rule and composition. The optional
   [lamp controller](../study/forget.html) distinguishes a set map from
   an operation-preserving one. Returning to the square, the two proposed
   short cuts already respect addition on the smaller panel. The new demand
   is extension along an injection, on every input. An old answer naming
   two rival subgroups cannot solve this. Compare both routes, then use
   the double obstruction to revisit the faded mark.

The three tasks and their hints are original. Read directly from a checkout.
Enter opens a hint or a proof, Space changes the panel reminder. Without
scripts the whole page is present, so scrolling into the last task or using
Find can give away a candidate. Evidence may open as text or download. Keep
the original tab open. Close a visitor and use the resume link to refocus
the same attempt. There is no storage after reload or automatic judgement.

## Proof map

[Labels.lean](../../lean/Arche/Lessons/Labels.lean) uses namespace
`Arche.Labels`. [Seven import checks](../../tests/labels.lean) restate the
claims with both TauCeti modules loaded. The additive group V is the direct
product of two copies of ZMod 2. In [the inherited notation](../atoms/zoo/grp.zoo.v4.yaml)
e, a, b and ab correspond to 00, 10, 01 and 11. The product becomes
coordinate addition. W has moduli 4 and 2 in that order. The sum of an
element with itself is its double. A mark is a subgroup, with membership
tested on its underlying set. Use the forward-inclusion definition of
characteristic via `AddSubgroup.characteristic_iff_le_comap`.

| Passage | Certificate and scope |
| --- | --- |
| [Keep the miss](../atoms/labels/grp.labels.dial.yaml) | `cancels` extracts two distinct entries, locates zero, applies closure and cancels. `doubles` tests all four residues. `dialMiss` rules out any rival pair on that table. |
| [Change the table](../atoms/labels/grp.labels.rivals.yaml) | `pair` checks closure under sums and negatives. `rivals` checks the two carriers, sizes and difference at 10 and contradicts `BySize` at the positive divisor 2. The group is abelian by the two coordinate instances. |
| [Make a move](../atoms/labels/grp.labels.move.yaml) | `swap` is the coordinate exchange as an additive equivalence with itself as inverse. `moveMark` checks the whole image and the escaping element, contradicting invariance of A. The [first solution](../atoms/labels/x.grp.labels.ink.solution.yaml) uses these three declarations in that order. |
| [Below four](../atoms/labels/grp.labels.bound.proof.yaml) | `belowFour` allows any finite group, written additively. The local step `ends` splits 1, 2 and 3. `card_bot`, `eq_bot_of_card_eq`, `card_top` and `eq_top_of_card_eq` give both existence and uniqueness at the endpoints. Only then does `card_addSubgroup_dvd_card` put every subgroup at an endpoint. Check zero with `map_zero` and the whole set by membership. |
| [Both minima](../atoms/labels/x.grp.labels.minimum.solution.yaml) | `bothMinima` combines the two failures in V with both universal lower bounds in the stated abelian scope. No recognition of groups by a software catalogue enters this proof. |
| [Two shortcuts](../atoms/labels/x.grp.labels.extension.solution.yaml) | `h` checks the bit sums, `install` maps pairs and `faithful` checks injectivity. `swap` and `toggle` are additive equivalences. `obstruction` tracks the double of (1, 0) in W. `offset` checks commutative rearrangement of the coordinate sums and cancellation by applying the offset twice, shared by `toggle` and `turn`. `square` uses additivity of h on arbitrary inputs. `shortcuts` gives the formulas, both nonexistence claims and the successful extension. |
| [Return](../atoms/labels/grp.labels.return.yaml) | `returnToMarks` uses the image subgroup and `card_map_of_injective` for both orders. Pull a proposed hit on (0, 1) back to zero or (2, 0), using preservation of zero or `obstruction`. The identity would suffice if the images were equal. |

## Source and overlap

Each new atom locates its own occurrence in the public HTML. The inherited
paths below are relative to `lessons/groups/` at [the archived revision](../migration/revision.json)
`376511c977fee306c899b705f2258dd47a11c44e` except for the registry.
The writer checked all 13 archived file hashes. Batch keys follow
[the original twelve-ID partition](../../commission/groups.csv).

| Source | Bounded return |
| --- | --- |
| `zoo/01-cyclic-groups-and-integers.md` 124–140, 501–509 · G.zoo.006, .021 | Use the additive residues and the first two pairs in [the divisor witness](../atoms/zoo/grp.zoo.false-abelian-one-subgroup-per-divisor.witness.yaml). The archived passage also lists a third subgroup, quotes cyclicity below four and sketches a converse by counting. Our endpoint argument is a different proof. |
| `zoo/02-klein-four-and-elementary-abelian.md` 108–135, 174–180, 468–476 · G.zoo.049, .032 | [The second witness](../atoms/zoo/grp.zoo.false-subgroups-of-abelian-groups-are-characteristic.witness.yaml) uses the automorphism interchanging a and b. Here we verify the swap on coordinates directly. The classification of all characteristic subgroups and the full automorphism group are separate. |
| `lessons/techniques/registry.yaml` 772–777 and `zoo/01-cyclic-groups-and-integers.md` 607–626 · G.techniques.037, G.zoo.057 | A nomination of V in the registry is distinct from a proof step. In [exercise 5](../atoms/zoo/x.grp.zoo.cyclic-groups-and-integers.05.solution.yaml) the actual candidate and smaller odd cases occur at 617 and 619, with the technique named at 621. In the new solution the step **search** takes the miss on C₄ and changes to the other table. This search alone provides no exclusion by order. |
| `zoo/01-cyclic-groups-and-integers.md` 461–473, `homomorphisms/11-characteristic-subgroups.md` 612–631, `homomorphisms/proposals.yaml` 3–8 · G.zoo.027, G.homomorphisms.048, G.techniques.021 | The [quotient witness](../atoms/zoo/grp.zoo.false-isomorphic-subgroups-give-isomorphic-quotients.witness.yaml) detects the double. In [exercise 4](../atoms/homomorphisms/x.grp.homs.characteristic-subgroups.04.solution.yaml) the factors are reversed. Its second moving map sends the order-two generator to its product with the square of the order-four generator. This is our turn in reversed coordinates. We ask about two specified extensions and give an explicit inverse. The [invariant-property technique](../atoms/techniques/tech.describe-by-an-invariant-property.yaml) motivates the obstruction. The lesson does not classify fully invariant subgroups. |
| `homomorphisms/11-characteristic-subgroups.md` 188–197, 837–864 and `pgroups/06-elementary-abelian.md` 754–775 · G.homomorphisms.004, .049 and G.pgroups.060 | Keep the stated quantifier over all automorphisms. [Exercise 14](../atoms/homomorphisms/x.grp.homs.characteristic-subgroups.14.solution.yaml) asks instead about normal versus characteristic and fully invariant. [Exercise 9](../atoms/pgroups/x.grp.pgroups.elementary-abelian.09.solution.yaml) describes pA. Neither is required to solve the extension task. |
| `foundations/02-group-axioms.md` 88–120, `03-first-consequences.md` 113–118, `07-subgroups.md` 157–189 · G.foundations.036, .001, .044, .049, .050 | Use the group and order definitions, commutativity, left cancellation, common identity and the sum-and-negative test. |
| `homomorphisms/01-homomorphisms.md` 108–142, 146–151, `04-kernels-and-projections.md` 118–128 · G.homomorphisms.026, .025, .030, .029, .027 | Use additive maps, rightmost-first composition, preservation of zero, injectivity and automorphisms. The return also uses the image of a subset and the subgroup image assertion in part 2. |
| `products/01-direct-product.md` 158–172, `cosets/02-lagrange.md` 129–137 · G.products.010, G.cosets.032 | Apply coordinate operations. Quote only divisibility in the lower-bound step. |

[Blueprint](../migration/source/blueprint/clusters.yaml) 471, 473 and
[zoo plan](../migration/source/groups/zoo/plan.yaml) 17, 58, 669 locate
the groups and [index](../atoms/zoo/grp.zoo.counterexamples.yaml) (G.zoo.007).
The [crosswalk](../migration/crosswalk.json) at 33881–33883 and 34052–34054
splits each original marker into claim and witness. Reuse those claims
as targets. The new witnesses are scoped to this route. No pending target
gets a new exact resolution.

The local #120 and #167 snapshot `965f6f91` and #169 snapshot `96bcf7e5`
retain both claim/witness pairs. Their index adds a cyclicity argument
and an orders 1–4 search for the characteristic row. In those revisions
`library/evidence/replays/grp.zoo.counterexamples.sage.py` 203–208,
439 tests abelian groups using automorphism generators. The corresponding
JSON line 97 records five groups. This is historical evidence, not rerun
here. Their Lagrange additions assess equivalence relations and the larger
statement. Our proof quotes only the divisibility clause. Leave #168
proof-route work, independent review and held work with their owners.
