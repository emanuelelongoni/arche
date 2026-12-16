# Which stamp goes on the ticket?

[M048 · #211](https://github.com/emanuelelongoni/arche/issues/211) · [Study](../study/set-quotients.html) · [Cluster](../clusters/cat-quotients.json) · [Certificate](../../lean/Arche/Lessons/Category/SetQuotients.lean) · [Import checks](../../tests/set_quotients.lean)

Opening demand `M048/A.p057-060/comparison/initial`. This guide includes solutions.

## Three starts

* [The gate](../study/set-quotients.html#gate) assumes you can match two
  lists. The guided start supplies sets, functions, bijections and composition.
  First count the stamps, then trace one ticket. A correct count and a wrong
  destination can coexist. Test the repair against every pile. The
  [repair](../atoms/cat-quotients/x.cat.quotients.tickets.solution.yaml)
  needs the two supplied piles, composition and bijectivity. Reuse
  the failed triangle [after proving initiality](../atoms/cat-quotients/cat.quotients.any.witness.yaml).
* [The comparison](../study/set-quotients.html#comparison) introduces A, B,
  Q, I, π, r and ι again. The class test gives both directions, on demand.
  Element hints take a representative, then reverse the equality test.
  The arrow hints use the quantifier over all targets, first to travel to
  the other object and then to recognise the identity. Follow either proof
  independently. For the arrow proof we quote the inverse criterion from
  I.2, Corollary 2.2 (PDF 36, print 13). Only the implication from having a
  two-sided inverse to bijectivity is used. It needs no nonempty source.
* [The exercise](../study/set-quotients.html#practice) supplies the objects,
  arrows and direction again. The first hint suggests forgetting distinctions.
  The second selects a test object. A solution must establish sufficiency
  and necessity, including the existence of a target member even for empty A.
  Revisit the clerk with the direction restored. The optional
  [product comparison](../study/pair-codes.html#translation) assumes the
  binary product test taught there. The links open a new tab in either
  direction so that closing the detour preserves the original notes.

The reader can compare another answer manually. No readiness assessment or
automatic marking is implied. With scripts enabled, Find cannot open closed
answers. Without scripts native disclosures still work but Find can open them.
Notes last in the open tab until reload. No previous attempt is required.

## Source and reuse

Paolo Aluffi, *Algebra, Chapter 0*, supplied corrected reprint. The eight
public records contain the edition fingerprint, ordering, physical pages,
print pages and within-page locators. The private copy matched the digest.
The lesson starts with an original problem. The book’s order is as follows.

| Public record | PDF / print | What is used |
| --- | --- | --- |
| [Sets](../sources/A.p021-024.sets.json) and [symbols](../sources/A.p025-028.symbols.json) | 24–26 / 1–3 | I.1.1–2. Naive sets, membership, repetition, quantifiers and inclusion. |
| [Classes and maps](../sources/A.p029-032.classes.json) | 30–32 / 7–9 | I.1.5 Definitions 1.1–2, class test after Example 1.3, I.2.1 and footnote 6. Keep the target with the graph. The proof of the class test is ours. |
| [Triangles and bijections](../sources/A.p033-036.bijection.json) | 33–34 / 10–11 | I.2.3 composition and commuting diagrams. I.2.4 defines injection, surjection and bijection. Footnote 9 supplies the equal-output test. |
| [Decomposition](../sources/A.p037-040.decomposition.json) | 38–39 / 15–16 | Example 2.6 and Theorem 2.7. Preserve the representative check and separate injection and surjection. Archē spells out uniqueness and adds the tickets. |
| [Initial objects](../sources/A.p053-056.initial.json) | 54–57 / 31–34 | Definition 5.1, initial half of Proposition 5.4 and start of §5.3. The next batch continues the category with its arrows. |
| [Quotients](../sources/A.p057-060.claim.json) | 57–58 / 34–35 | Claim 5.5 and return to 2.7. Keep the sorting map in the object. Supply the invited proof for the image. |
| [I.5.5](../sources/A.xI.5.5.json) | 61 / 38 | The text on 58 points to this exercise. Its triangle mark and bracket name that consumer. The argument for Claim 5.5 never needs this classification. The solution is Archē’s. |

At integration revision `ef0dae42`, the crosswalk and pending ledgers have
no exact target for the comparison with its two proofs. Existing
[quotient sets](../atoms/order/grp.order.quotient-set.yaml) and
[equivalence relations](../atoms/order/grp.order.equivalence-relation.yaml)
use the same subsets by symmetry. The source-specific classes use b ∼ a.
[Maps on classes](../atoms/order/grp.order.well-defined-map.yaml)
adds a converse, image and injectivity tests. Its graph and section proofs
remain distinct. [Canonical factorisation](../atoms/order/grp.order.canonical-factorisation.yaml)
also covers fibres and a finite sum. Its kernel proof invokes the maps-on-classes
theorem and its other proof sends a value back to a fibre. Neither supplies
Aluffi’s initial-object comparison. These new certificates do not certify
those full records. The [group quotient](../atoms/homomorphisms/grp.homs.quotient-universal-property.yaml)
additionally asks for a homomorphism, and the [product proof](../atoms/cat-products/cat.products.comparison.proof-equations.yaml)
keeps two outgoing projections. These comparisons are non-gating.
M084 and M091 keep their separate group and product scopes.

## What to inspect in Lean

Use namespace `Arche.SetQuotients`. Sets in one arbitrary universe are
represented by types. Classes are literally subsets in the range of
`block`. Image points are subtypes of the original target. The ambient
universe is fixed for the category of eligible maps, with no bound on
cardinality. The general isomorphism proof allows independent object
and arrow universes. There is no foundational claim about an absolute
universe of sets. Lean uses classical choice to package the unique graph
output in `formula`. No transversal is a premise.

| Step | Declaration and scope |
| --- | --- |
| [Class test](../atoms/cat-quotients/cat.quotients.class-test.proof.yaml) | `classTest` uses membership of a itself and then both inclusions. `classOnto` and `imageOnto` expose the defining witnesses. `same` checks the three laws on values. |
| [Category](../atoms/cat-quotients/cat.quotients.category.yaml) | `Candidate` retains eligibility. The category instance composes triangle witnesses by associating and rewriting twice. `initialTest` converts both ways between arrows and unique functions satisfying the equation. |
| [Classes](../atoms/cat-quotients/cat.quotients.class-law.proof.yaml) and [values](../atoms/cat-quotients/cat.quotients.image-law.proof.yaml) | `classLaw` and `imageLaw` each use `forced` before `formula`. The first uses class equality for independence, the second equality of outputs. `pilesInitial` and `valuesInitial` apply the category test. |
| [Initial comparison](../atoms/cat-quotients/cat.quotients.initial-iso.proof.yaml) | `selfMap` fixes endomorphisms. `initialIso` obtains both arrows and uses this twice. `compareInitial` reads the inverse equations on functions and invokes `bijective_iff_has_inverse`. |
| [Arrows](../atoms/cat-quotients/cat.quotients.comparison.proof-arrows.yaml) and [elements](../atoms/cat-quotients/cat.quotients.comparison.proof-elements.yaml) | `byArrows` uses the two initial pairs. `byElements` checks the graph, then injection and surjection directly. Both end with `recover` including the outer maps and uniqueness among **all** compatible functions. `twoRoutes` assembles these and `agree` evaluates both candidates on every class. |
| [Tickets](../atoms/cat-quotients/cat.quotients.any.witness.yaml) | `ticketData` computes all piles and both reached stops. `bothInitial` uses the image proof on all stops. `countStamps` separates the piles. `failedTriangle` and `repair` check both assignments, the unequal routes at a and the forced values on each pile. See `ticketWitness` and `ticketSolution` for the whole demands. |
| [Final objects](../atoms/cat-quotients/x.cat.quotients.final.solution.yaml) | `onePoint` builds the unique arrow. `returnPoint` uses a map from the one-point object to produce w and the return composite to prove every member equals w. `finalObjects` assembles the classification. The import test rejects the empty quotient as final for empty A. |

## Reproduce

Use the [study setup](../study/README.md) for Playwright. From the repository root run

```sh
NODE_PATH="$PWD/build/study/node_modules" node --test tests/set-quotients.test.cjs tests/pair-codes.test.cjs tests/product-return.test.cjs
python3 tools/source.py A.p057-060.claim
python3 tools/source.py cat.quotients.comparison.proof-elements
python3 tools/source.py A.xI.5.5
python3 tools/validate.py
python3 tools/gen_anchor_check.py --check
python3 -m pytest -q tests
python3 tools/validate_atoms.py --report
mkdir -p build
python3 tools/validate_atoms.py --lean-checks > build/atom-declarations.lean
cd lean
export LEAN_NUM_THREADS=2
lake exe cache get
lake build Arche TauCeti.CategoryTheory.ActionAsFunctor.Basic TauCeti.CategoryTheory.Yoneda
lake env lean ../tests/set_quotients.lean
lake env lean --stdin < ../build/atom-declarations.lean
```

## Writing checks

The M048 study and certificate revision `1a549d00` includes the local
integration through `16a154db`. Using an isolated clone of the pinned
dependency cache, Lean 4.37.0-rc1, Mathlib `6ebcce37` and TauCeti
`1ecb9b50`, the project and both TauCeti targets built. The dedicated
import and the generated catalogue checks passed, including 17 distinct
M048 declaration links. The tests inspect named dependencies and allow
only `propext`, `Quot.sound` and `Classical.choice` as axioms.
These checks do not determine whether the exposition teaches each argument
faithfully. The ticket calculation is proved by cases in Lean. No separate
finite replay is claimed.

The catalogue reported 34 drafts, seven proofs with exact targets,
32 records with named prerequisites and seven reasoned links. The graph
and anchor checks passed. The integrated suites passed 197 Python and
227 browser tests. After adding the combined certificate links the 25
affected browser tests passed again. The seven source reports resolved
21 printed locators against the matching edition.

## Repair after the independent reading of 53125414

The opening now uses the supplied piles. The categorical witness follows
later. The product detour names all three tickets at the comparison, and
the exercise link opens the gate question with its data. The definitions
in I.2.3–4 have a separate source record. The eight public reports resolve
23 printed locators in the supplied edition.

After integrating `36cf921e`, the graph and anchor checks passed. The
catalogue now has 36 drafts in this cluster, seven proofs with exact
targets, 34 records with named prerequisites and eight reasoned links.
The 22 source tests and 27 affected browser tests passed. The repaired
entries were checked offline at 320 × 680 with and without scripts.
The repair changed no Lean source, certificate or import. The formal
checks above retain their recorded revision. The repaired reading awaits
a fresh independent check. Owner acceptance remains open.

The subsequent reading of `b4016321` found a missing composition
prerequisite at the standalone comparison. The statement and problem
now require reading the triangle, and the element argument requires
applying it. Direct entry explains π first, then u, before the challenge.
The graph, anchors, catalogue, 22 source tests and 28 affected browser
tests passed on this repair over `57a43e2e`. No Lean files changed.

## Remaining assignment

All 16 passage surveys remain open. The 45 exercise starts are retained.
Only I.5.5 has a draft solution here. None is claimed accepted.
Each row gives a next bounded demand. Prefix the last column by
`M048/<unit>/`. Continue under [#211](https://github.com/emanuelelongoni/arche/issues/211)
and check intervening claims before reusing a key.

| Passage unit | Unfinished work, including related exercise starts | Next demand |
| --- | --- | --- |
| A.p001-004 | Classify opening leaves and titles | front/edition |
| A.p005-008 | Check imprint and contents against chapter starts | contents/opening |
| A.p009-012 | Continue the contents alignment | contents/middle |
| A.p013-016 | End of contents and corrected reprint preface | preface/revisions |
| A.p017-020 | Introduction and audience | introduction/order |
| A.p021-024 | Reading advice, marks and opening assumptions | conventions/marks |
| A.p025-028 | Quantifier examples, operations and copies | quantifiers/swap |
| A.p029-032 | Relation and partition correspondence, parity, I.1.1–6, functions | partition/classes |
| A.p033-036 | Multisets and families, identity and associativity diagrams, isomorphisms, inverse criteria and choice | inverse/empty-source |
| A.p037-040 | Mono and epi tests, products with empty factors, I.2.1–10 | projections/empty-factor |
| A.p041-044 | I.2.11, categories and examples | categories/typing |
| A.p045-048 | Auxiliary categories and diagrams | triangles/example-3-7 |
| A.p049-052 | I.3.1–11 and morphisms | inverse/uniqueness |
| A.p053-056 | I.4.1–5, final half of Proposition 5.4, terminology | final/dual |
| A.p057-060 | Backlink to §5.3 on 56, products and coproducts | products/equations |
| A.p061-063 | I.5.1–4 and 6–12, including both pages of 5.11. Review I.5.5 separately | quotient-product/two-maps |

The next independent problem is `M048/A.xI.1.2/partition/classes`.
Compare the three required partition clauses with the existing group
records before writing. A separate continuation
`M048/A.xI.5.11/quotient-product/two-maps` should preserve the whole
question across PDF 61–62, use Claim 5.5 for the two maps and finish the
product test in its own right. The worksheet here gives no credit for
either continuation.
