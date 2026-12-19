# Two ways to start a round trip

M013 · [Study the question](../study/round-trips.html) · [Cluster](../clusters/cat-arrows.json) · [Lean source](../../lean/Arche/Lessons/Category/RoundTrips.lean) · [Import checks](../../tests/round_trips.lean)

## What changes as you go

Start with arithmetic on integers, ordered pairs and ordinary functions.
No earlier slip, proof or topology exercise is assumed. The first challenge
uses only substitution. *Trace 4* works one input, leaving the universal
claim and the other starting point to the reader. A reader who knows
homomorphisms may skip the group reminder. Both entries specify how to
add slips and how to read a composite. Take the additive group structures
of the integers and of their coordinate pairs as given.

| Consumer | Capability and exact use |
| --- | --- |
| [Slips](../atoms/cat-arrows/cat.arrows.slips.solution.yaml) | Use [the additive rule](../atoms/homomorphisms/grp.homs.homomorphism.yaml) first on integers and then on arbitrary pairs. Reorder integer terms in the second calculation. |
| [Arrow laws](../atoms/cat-arrows/cat.arrows.laws.proof.yaml) | Use that same rule in multiplicative notation without reordering. Use [pointwise equality](../atoms/cat-products/cat.products.arrows.yaml) to compare the two bracketings and the idle stages. |
| [Group inverse](../atoms/cat-arrows/cat.arrows.reversible.proof.yaml) | The first hint uses the two halves of bijectivity. The second uses the equation in the target to expose the product rule. The equation in the source finishes it. The converse uses both equations separately. |
| [Spaces](../atoms/cat-arrows/cat.arrows.spaces.solution.yaml) | The first hint uses [inverse images](../atoms/top-limits/top.limits.continuity.yaml). The second uses a left inverse on two points. Compare with the middle line of the group proof after trying the example. Take the category of spaces and continuous maps as given. |
| [Retain one entry](../atoms/cat-arrows/cat.arrows.repair.solution.yaml) | The hints name the received pair and suggest an addition. Recheck both operations and both composites. The subtraction calculation is supplied again, so skipping the first disclosure loses no premise. |

The two-point example is a change of category. The last exercise reuses
the first difference in a new rule, so it is related practice. Neither
interaction earns credit. Entry readiness is unassessed. The page uses
the existing reader's native disclosures. With scripts enabled the closed
answers stay outside browser Find. Without them Find can open disclosures.
Notes live only in the open page. The detour to [M063](../study/topology.html#open-sets)
opens the inverse image reminder in a new tab. Close it and use *Resume my
test on the spaces* to focus the same attempt.

## What to inspect

The declarations are in `Arche.RoundTrips`. We write the condition on a
group arrow as the single product equation on a function, just as in
Smith’s Definition 9. Composition is Lean function composition, read right
to left. We make no assertion about a set containing every group.

| Result | Argument in the certificate |
| --- | --- |
| [Only one round trip](../atoms/cat-arrows/cat.arrows.one-way.witness.yaml) | `write` and `readSlip` are the displayed formulas. `slips` gives the trace, reduces the first round trip to 2n − n and tests the second equality at (4, 7). The two additivity checks are `writerAdds` and `readerAdds`. The value of the difference on (3, 6) also appears in `repair`. |
| [Composition and identities](../atoms/cat-arrows/cat.arrows.laws.yaml) | `composite` moves the inner rule through g and then uses the outer one. `regroup` and `idle` compare the pointwise evaluations. The middle groups are shared by type. The associativity clause is stated for arbitrary functions. [Definition 12](../atoms/cat-arrows/cat.arrows.categories.yaml) also asks that the arrows actually be present in a selected family. |
| [Theorem 4](../atoms/cat-arrows/cat.arrows.reversible.yaml) | `reversible` chooses preimages by surjectivity and obtains the other equation by injectivity. `inverseRule` inserts f after r on x and y, combines the two outputs in one application of f and removes r after f on the product. This calculation needs only two binary operations. The converse uses the left and right equations in that order. |
| [Translation](../atoms/cat-arrows/cat.arrows.bare.witness.yaml) | `shift` subtracts one to recover inputs and supply preimages. The additive rule fails on two zeros. |
| [Two topologies](../atoms/cat-arrows/cat.arrows.continuous.witness.yaml) | `spaces` uses Bool with false for 0. Lean’s ⊥ here is discrete and ⊤ indiscrete. List both opens in the target, then force both return values. [M063’s cannotSeparate](../../lean/Arche/Lessons/TopologyTests.lean) tests {false} in the reverse direction. Even a continuous left inverse is impossible. The conclusion excludes every continuous two-sided inverse. |
| [New slip](../atoms/cat-arrows/cat.arrows.repair.yaml) | `repair` uses `readerAdds` and separately checks addition for `restore`. Both first coordinates are fixed. Recover y and d by the two integer identities in the solution and compare the retained entries at the original collision. |

[The joint certificate](../../lean/Arche/Lessons/Category/ArrowLaws.lean)
assembles [closure](../atoms/cat-arrows/cat.arrows.composite.proof.yaml),
[associativity](../atoms/cat-arrows/cat.arrows.regroup.proof.yaml) and
[the identities](../atoms/cat-arrows/cat.arrows.idle.proof.yaml) in `laws`.
The [typed examples](../../tests/arrow_laws.lean) check the individual
hypotheses and the whole conjunction through the public import.

The two imported [group records](../atoms/homomorphisms/grp.homs.composite-of-homomorphisms.yaml)
and [inverse statement](../atoms/homomorphisms/grp.homs.inverse-of-isomorphism.yaml)
retain their IDs and crosswalks. The closure calculation is shared with
[the earlier proof](../atoms/homomorphisms/grp.homs.composite-of-homomorphisms.proof-apply-the-rule-twice.yaml),
whose [certificate](../../lean/Arche/Lessons/Homomorphisms/Homomorphisms.lean)
starts with bundled maps and also treats three special kinds of maps.
Here the other obligations are the arrow laws. In part 1 of
[the earlier inverse proof](../atoms/homomorphisms/grp.homs.inverse-of-isomorphism.proof-pull-back-through-f.yaml),
[`inverseByPullback`](../../lean/Arche/Lessons/Homomorphisms/Isomorphisms.lean)
compares images by injectivity. M084's
[`inverseMap`](../../lean/Arche/Lessons/Products/OneProbe.lean)
uses unique product entries. Neither replaces Smith's insertion step.
The earlier image subgroup theorem, the order example and the identity-fixing
four-element bijection are outside this result. The translation here moves
zero. No pending name was resolved. The comparison with M017 uses
[its inverse convention](../atoms/cat-products/cat.products.arrows.yaml),
without any product hypothesis.

## Source and residuals

Peter Smith, *Introducing Category Theory*, third edition 3.4a.
See [families](../sources/S.p017-020.families.json) and
[arrows](../sources/S.p029-032.arrows.json) for the edition digest, physical
and printed locators, local labels and reading order. Both maps have been
checked against the supplied copy. Only the located claims below are used.
The slip tasks, shift and topology experiment are Archē contributions.
Smith motivates the comparison of families in §1.1 and postpones the
topological development in §2.9. The lesson brings the family conditions
forward to the point where composition is needed.

Principal key `M013/S.p033-036/inverse/round-trips`, linked to
`M013/S.p029-032/arrows/pointwise`. The
claims, examples and reader questions of Chapters 1 and 2 that the
[index of Chapters 1 to 26](../index/S/README.md) lists are held by atoms
since issue #466. The keys below, prefixed by `M013/<unit>/`, are kept as names of
places. The surveys of the front matter, diagrams and footnotes are not recorded
as done.

| Unit | Located contribution, and where the rest is |
| --- | --- |
| S.p001-004 | `edition/front` Check cover, blank, title, edition and publication notes against the fingerprint. |
| S.p005-008 | `contents/early` Align the early chapter headings, preliminary definitions and interludes with the contents. |
| S.p009-012 | `contents/later` Continue the section alignment and check the transition to the later chapters. |
| S.p013-016 | `preface/reading` Finish the contents and recover the preface's route and exercise guidance. |
| S.p017-020 | §1.1(a) examples 1–2 on 19–20 (1–2) motivate [families](../atoms/cat-arrows/cat.arrows.families.yaml). `families/orders` Finish the preface, epigraphs, blank-page disposition, ordered structures and the transition to functors. |
| S.p021-024 | Chapter 2 opening on 24 (6) returns to groups. `levels/objects` Definition 1 is in [`grp.foundations.group`](../atoms/foundations/grp.foundations.group.yaml). §§1.2–1.3 state no claim that the index lists. |
| S.p025-028 | `pairing/products` The group examples, the remark on objects and Definitions 2–7 with quotient schemes are covered, see [Chapter 2](../index/S/chapter-2.md). |
| S.p029-032 | Definition 9 on 30 (12), Theorem 2 with §2.4(d) on 31–32 (13–14) and the first clause of Definition 10 on 32 (14). `hom/identity-right` The identity and inverse calculations, normality, Theorem 1, the examples, the automorphisms and the table on 33 are covered, see [Chapter 2](../index/S/chapter-2.md). |
| S.p033-036 | Theorem 4 on 33–34 (15–16), both implications. `injection/no-retraction` is covered by [`cat.cancel.integers-in-reals`](../atoms/cat-cancel/cat.cancel.integers-in-reals.yaml), and Theorem 5, whose proof is deferred to §8.1, by [`cat.cancel.monic-groups`](../atoms/cat-cancel/cat.cancel.monic-groups.yaml). Definition 11, Theorem 3 and Theorems 6–9 are in [Chapter 2](../index/S/chapter-2.md). |
| S.p037-039 | Definition 12 on 38–39 (20–21). `families/selection` §2.8 is in [`cat.iso.the-klein-group`](../atoms/cat-iso/cat.iso.the-klein-group.yaml), the examples of §2.9 are in [Chapter 2](../index/S/chapter-2.md), and the closing question on size is set in [a problem](../atoms/cat-size/x.cat.size.all-groups.yaml). |

The slice `M013/S.p029-032/hom/identity-right`, once named here as the next one,
is Smith's right-hand calculation on printed page 12. It is held by
[the proof that cancels in the target](../atoms/homomorphisms/grp.homs.hom-preserves-structure.proof-cancel-in-the-target.yaml).
An inverse element and an inverse function are different things there.

## Replay

Use the [preview setup](../study/README.md) for Playwright. From the root run

```sh
NODE_PATH="$PWD/build/study/node_modules" node --test tests/round-trips.test.cjs
python3 tools/source.py S.p017-020.families
python3 tools/source.py S.p033-036.inverse
python3 tools/source.py cat.arrows.reversible.proof
python3 tools/work.py coverage --edition S --unit S.p029-032 --passage S.p029-032
python3 tools/validate_atoms.py --report
python3 tools/validate.py
python3 tools/gen_anchor_check.py --check
python3 -m pytest -q tests
cd lean
export LEAN_NUM_THREADS=2
lake build Arche TauCeti.CategoryTheory.ActionAsFunctor.Basic TauCeti.CategoryTheory.Yoneda
lake env lean ../tests/round_trips.lean
lake env lean ../tests/arrow_laws.lean
```

Append `--copy "$PDF"` to either source lookup to check private locators.
The public study route works without a copy. The pinned v4.37.0-rc1 import
reported no axioms for `composite` and `inverseRule`, only `Quot.sound`
for `regroup` and `idle`, and additionally `Classical.choice` for
`reversible`. The concrete example declarations also report `propext`.
The Lean checks used a local copy of matching cached dependencies.
There is no separate computational replay. All atoms remain draft.
Independent mathematics and teaching reviews, and owner acceptance, are open.
