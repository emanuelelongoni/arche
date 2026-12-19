# Which choices were fixed?

M014 · [Read the question](../study/size.html) · [Cluster](../clusters/cat-size.json)
· [Source map](../sources/S.p040-043.plurals.json)
· [Certificates](../../lean/Arche/Lessons/Category/GroupSize.lean)
· [Public import](../../tests/group_size.lean)

## What is being compared?

Smith first leaves room to talk about many groups without turning them
into a single set. Separately, his initial convention restricts “all” to
implementations in an ambient universe of pure sets. See
[the reading of the passages](../atoms/cat-size/cat.size.setting.yaml).
Our two-level exercise is an application. It neither interprets the plural
logic in Lean nor identifies Lean types with Smith's pure sets.

Fix U = `Type 0` and V = `Type 1`. Every level below is a level at
which the indicated data are presented. “Has a small copy” means
`Small.{0}`, admitting a bijection with a type in U. No inference of
non-smallness follows just from writing a record at V.

| Family | Objects | Arrows with both ends fixed | All triples with their ends |
| --- | --- | --- | --- |
| T and ℤ | U, two labels | U | U |
| Lifted T and ℤ | U, same labels | V, with a small copy | V, with a small copy |
| Grp(U) | V, no small copy | U | V, no small copy |
| Cat(U) | V, no small copy | U | V, no small copy |

The second row keeps labels at U and supplies **carriers** at V.
It has new group implementations. No equality of a group with its
lift is claimed. In the third row a group is missed even up to
bijection of carriers, hence also up to group isomorphism. In the
last row the comparison concerns bijections of **object types**.
Equivalence of categories uses a different test and is outside this proof.
There is no claim here quantifying over every universe.

## Follow the proofs

Names below are public in `Arche.GroupSize`. The table follows the reading
order, including the hints. Ordinary functions, injectivity, bijectivity,
integer arithmetic and the usual groups on integers, a singleton and
pointwise integer functions are assumed. In particular we use Mathlib's
existing pointwise and lifted groups and its categories of groups,
discrete objects and categories with functors. These are inputs. Records
do not assert readiness or confer credit.

The [drawing](../atoms/cat-size/cat.size.dots.yaml),
[index](../atoms/cat-size/cat.size.index.yaml) and
[transfer](../atoms/cat-size/cat.size.practice.yaml) tasks record
what each optional hint uses. Either index hint can be taken first.
The first uses tagged pairs. The second defines X again and uses
[functions into a group](../atoms/products/grp.products.eg-functions-into-a-group.yaml)
with target ℤ, including the empty domain case. This is also the input
at the group proof’s `build` step. Only the pointwise group structure
is used, as in [the product definition, part 2](../atoms/products/grp.products.infinite-direct-product.yaml).

| Consumer | Move and exact declaration |
| --- | --- |
| [Two loops](../atoms/cat-size/cat.size.one.witness.yaml) | Use [the operation rule](../atoms/homomorphisms/grp.homs.homomorphism.yaml) on a sum. `loops` constructs both arrows, states their behaviour on every input and separates them at 1. `PUnit` represents T and `Multiplicative ℤ` writes addition as multiplication with the old zero as unit. |
| [Full selection](../atoms/cat-size/cat.size.dots.solution.yaml) | [M013](round-trips.md) establishes the group arrow laws. Here `differentDots` separates the two groups by their elements. `Dots` uses the category induced along `dot`. `keepAll` takes the field out of the arrow wrapper and puts it back. `inherited` checks identity and composition in this representation. The associativity and unit equations are inherited from the induced category. |
| [Transport](../atoms/cat-size/cat.size.lift.proof.yaml) | `differentCopies` repeats the element test on wrapped groups. `liftArrow` and `lowerArrow` carry the product and unit equations. `transport` checks the two trips pointwise. `liftIdle` and `liftComposite` compare the lifted actions. Lean writes f followed by g as `f ≫ g`, the page as g ∘ f. `liftBox` includes the arrow wrapper. `liftTriples` applies these bijections under two fixed tags. |
| [Change a value](../atoms/cat-size/cat.size.diagonal.proof.yaml) | `diagonal` uses classical cases to set the value at every address, including unused ones. Zero supplies its own contrary witness. A nonzero value rules out any witness by injectivity. There is no nonempty-domain hypothesis. |
| [Pool the carriers](../atoms/cat-size/cat.size.pool.proof.yaml) | `escapes` composes a proposed carrier bijection with the fixed-tag injection `sigma_mk_injective` before applying `diagonal`. |
| [Group index](../atoms/cat-size/cat.size.groups.proof.yaml) | `missingGroup` supplies the pointwise group on the integer functions, using `Multiplicative.ofAdd` to identify its carrier. `missingIso` forgets the multiplication requirement on an alleged group isomorphism. `groupSizes` uses an actual object match to produce a carrier bijection. This is also the [index solution](../atoms/cat-size/cat.size.index.solution.yaml). |
| [Sources of identities](../atoms/cat-size/cat.size.sources.proof.yaml) | `noLists` takes absence of every small surjection onto the objects as a hypothesis. Invert a small copy of the object type. For arrows invert the copy and project the source, then test the index of the identity triple. Both applications discharge the hypothesis. |
| [Proposed self-inclusion](../atoms/cat-size/cat.size.all.witness.yaml) | The import checks type each fixed functor box at U. `onlyIdentities` extracts equality of labels from a discrete arrow. `missingCategory` uses `Discrete` on all integer functions and `discreteEquiv` to remove its wrapper before applying `escapes`. `categorySizes` excludes small copies. The [repair](../atoms/cat-size/cat.size.practice.solution.yaml) is `bounded`, packaging `Cat.{0,0}` as an object of `Cat.{0,1}`. The first parameter sets the Hom level. |
| [Return](../atoms/cat-size/cat.size.return.solution.yaml) | `collect` uses the small dependent sum result twice, with a type of labels in U and individual boxes at V admitting small copies. This invokes classical choice of copies. `liftTriples` gives explicit bijections in the example and `groupSizes` excludes the proposed index for Grp(U). |

The detour returns to [group homomorphisms](../study/round-trips.html).
The product test from [Definition 9](../sources/S.p029-032.arrows.json)
suffices for the bundled maps in `GrpCat`. The additional unit field
comes from `fromRule`. Apply the rule to e · e and cancel on the left
in the target. Compare part 1 of
[the earlier cancellation proof](../atoms/homomorphisms/grp.homs.hom-preserves-structure.proof-cancel-in-the-target.yaml).
The earlier atom also treats inverses and powers. No such conclusions
are required here. We use [the existing arrow convention](../atoms/cat-products/cat.products.arrows.yaml)
and [selection criterion](../atoms/cat-arrows/cat.arrows.categories.yaml).
No group IDs, pending targets, frozen graph records or inherited statuses change.

## Source order and continuation

Peter Smith, *Introducing Category Theory*, third edition 3.4a.
The passage map gives the SHA-256, page pairs and headings in points
from the top of each page. The opening question on PDF 44 is Smith's
return to §2.9, a discussion prompt in the running text. The four tasks
here are original. No printed exercise or supplied answer is credited
by them. The category self-inclusion argument is our proposed failure,
not an error attributed to Smith.

Main key `M014/S.p040-043/size/groups`, continuing
[M013](round-trips.md) and its final question on PDF 39.
The reading borrows the example C5 later in Chapter 5 for the transfer.
The [source map](../sources/S.p040-043.plurals.json) records the source
order separately. The labels below give physical PDF pages followed by
printed ones in parentheses. Prefix each continuation with
`M014/<unit>/`. They are kept as names of places: the claims, examples and
reader questions of Chapters 3 to 5 that the
[index of Chapters 1 to 26](../index/S/README.md) lists are held by atoms
since issue #466. The surveys of attributions, footnotes and diagrams are not
recorded as done.

| Unit | Used here, and where the rest is |
| --- | --- |
| S.p040-043 | §3.1 opening on 40 (22), §3.3 on 43 (25). `classes/usage` The claims of §§3.1–3.3 on sets, classes and plurals are in [Chapter 3](../index/S/chapter-3.md). |
| S.p044-047 | Chapter 4 opening on 44 (26). `arena/rectangle` What §4.1 asks of a universe of sets is in [`cat.size.toolkit`](../atoms/cat-size/cat.size.toolkit.yaml). |
| S.p048-051 | `functions/graph` Definition 13, the coding of pairs, the role of the codomain and functions without a graph are covered, see [Chapter 4](../index/S/chapter-4.md). |
| S.p052-055 | §4.3(a) on 52 (34) and the provisional policy in (d) on 53–54 (35–36). `alternatives/etcs` Other settings are the subject of [`cat.size.other-settings`](../atoms/cat-size/cat.size.other-settings.yaml). Coordinate later foundational comparisons with M091. |
| S.p056-059 | Definition 14 and plural discussion on 56–57 (38–39). `identity/both-ways` Both clauses of Theorem 10 are in [`cat.iso.identity-unique`](../atoms/cat-iso/cat.iso.identity-unique.yaml), the arrow-only variation in [`cat.iso.arrows-only`](../atoms/cat-iso/cat.iso.arrows-only.yaml), Definition 15 in [`grp.foundations.monoid`](../atoms/foundations/grp.foundations.monoid.yaml). |
| S.p060-063 | Example C5 on 62 (44), used only for the discrete construction. Example C3 for groups is drafted in the [one-object map](../sources/S.p060-063.one-object.json) for #349. Since #481 C3 for monoids in general and its converse are covered by [`cat.group.monoid`](../atoms/cat-group/cat.group.monoid.yaml), and C1 by [`cat.group.monoids`](../atoms/cat-group/cat.group.monoids.yaml). Definition 17 and example C4, a preorder as a category, are drafted in [`cat.order.thin`](../atoms/cat-order/cat.order.thin.yaml) (#350, [map](../sources/S.p060-063.preorder.json)). `monoids/one-object` Definition 16 and C2 are in [`cat.examples.monotone-maps`](../atoms/cat-examples/cat.examples.monotone-maps.yaml) and [`cat.examples.orders`](../atoms/cat-examples/cat.examples.orders.yaml), and C6 to C8 in [Chapter 5](../index/S/chapter-5.md). |
| S.p064-067 | `sets/singleton` C9 through C20, the functions from the empty set and the question on 66 (48) are covered, see [Chapter 5](../index/S/chapter-5.md). |
| S.p068-070 | `actions/special-case` C21 to C25 are in [`cat-graphs`](../clusters/cat-graphs.json) and [`cat-examples`](../clusters/cat-examples.json). Compare the action representation in [M004](two-point-action.md). |

The slice `M014/S.p056-059/identity/both-ways`, once named here as the next
one, is covered by [the atom on Theorem 10](../atoms/cat-iso/cat.iso.identity-unique.yaml).
The proof in this lesson only needs an identity at each object.

## Replay

Open [the study page](../study/size.html) directly. Choose either entry,
write a prediction, then use Tab and Enter to request help. The link to
[the category challenge](../study/size.html#transfer) skips the calculation
for someone familiar with the diagonal argument. The group detour opens a
separate tab. After closing it use *Resume my objection*. All attempts are
local to the open page. The cold route has no required prior interaction.
Native disclosures work offline. Browser Find may open them without scripts.

Use the [preview setup](../study/README.md) for Playwright. From the root run

```sh
NODE_PATH="$PWD/build/study/node_modules" node --test tests/size.test.cjs
python3 tools/source.py S.p040-043.plurals
python3 tools/source.py cat.size.discrete
python3 tools/work.py coverage --edition S --unit S.p040-043
python3 tools/work.py coverage --edition S --passage S.p060-063
python3 tools/validate_atoms.py --report
python3 tools/validate.py
python3 tools/gen_anchor_check.py --check
python3 -m pytest -q tests
cd lean
export LEAN_NUM_THREADS=2
lake build Arche TauCeti.CategoryTheory.ActionAsFunctor.Basic TauCeti.CategoryTheory.Yoneda
lake env lean ../tests/group_size.lean
```

Append `--copy "$PDF"` to a source lookup to check the private edition.
The public reading needs no book. The Lean 4.37.0-rc1 import tests expose
the axioms of the checked declarations. Only `propext`, `Quot.sound`
and `Classical.choice` occur. The latter appears in the diagonal argument,
the small sum construction and certain imported infrastructure, including
the total lift equivalence. There is no finite enumeration or computational
search. The checks are the writer's. Independent mathematical and teaching
review and owner acceptance remain separate and unassessed here.
