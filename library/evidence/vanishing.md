# What can two dots remember?

M080 · [#242](https://github.com/emanuelelongoni/arche/issues/242) ·
[First drawing](../study/vanishing.html#dots) ·
[Both directions](../study/vanishing.html#both) ·
[Change fields](../study/vanishing.html#field) ·
[Draft blueprint](../clusters/vanishing.json)

Start with polynomial arithmetic and evaluation. On the first visit
the reader builds the notation or takes the shorter route for readers
who know ideals. Try using the same dot twice. The crucial move in
the [first solution](../atoms/vanishing/x.geo.vanish.dots.solution.yaml)
is the cancellation after testing at a **different** dot.
The two hints ask first about evaluation, then about the quotient.
The finite construction extends the idea of designing a test. It
asks for one polynomial per outsider. It makes no demand that a
single polynomial detect every outsider.

The [second task](../atoms/vanishing/x.geo.vanish.field.yaml)
can stand alone. It distinguishes changing inputs from changing
coefficients. The first hint suggests a bound and a quantifier check.
The second gives a route through irreducibility and conjugation.
The quadratic is familiar on a return visit. Its factorisation is
repeated practice. The new demand is to find a test that can separate
two roots and say where its coefficients must live.

The lesson works offline with native disclosures. Without scripts
browser Find can open answers. Keep the original tab open for notes
and close any detour tab to come back. No grades, saved history or
claim of learner readiness.

## Sources and scope

Both edition digests matched. Each location below gives physical PDF
page, printed page and height in points from the top. The public
maps carry original summaries and distinguish Archē questions from
printed claims.

| [Aluffi, Algebra, Chapter 0](../sources/A.p432-435.vanishing.json) | Treatment |
| --- | --- |
| V.5.1, 304 / 281, 103.4 | Quote the linear factor criterion in the field case. Keep the general proof with M052. |
| VII.2.3, 430 / 407, 224.2 and 338.5 | Substitution as a homomorphism, then the two operations I and V. Tuples are field-valued throughout. |
| 431 / 408, 118.3 | Added for #340 outside the study page. The inclusion reversal is asserted there without proof. The [equivalence](../atoms/vanishing/geo.vanish.galois.yaml) behind it and its proof by evaluation are ours. |
| 432 / 409, 122.2 and 255.4 | Definition 2.13 permits exponent zero. Use the prime ideal observation in Example 2.14 as a quotation. |
| 432 / 409, 286.3 and 321.4 | Lemma 2.15, including the pointwise argument for arbitrary sets. |
| 432 / 409, 556.7 | Aluffi uses maximality of the real quadratic ideal. Our argument uses irreducibility to get primality directly. This proves the needed radicality and properness. It does not reconstruct his maximality step. |
| 433 / 410, 311.0 and 407.7 | Proposition 2.17 and the first inclusion in its proof. The reverse general inclusion is quoted. The construction adjoining an inverse remains open. |

| [Roman IV, 2.0.0](../sources/F.p021-024.conjugates.json) | Treatment |
| --- | --- |
| 24 / 25, 289.0 | Theorem 1.23(1) identifies the minimal polynomial by monicity and irreducibility. The [tower quotation](../atoms/tower-basis/fld.tower.polynomial.yaml) concerns divisibility over ℚ from another part. |
| 24 / 25, 449.3 and 547.9 | Conjugates share a minimal polynomial. Theorem 1.24 concerns vanishing over the base field. This reading supplies its own proof in the two-root case, exhibiting the automorphism and a complex separator. |

The drawings, two-stage change of field, finite construction and
questions are Archē contributions. No numbered task is discharged.
Keep the source passages with M042 and M054 and the earlier factor
criterion with M052.

## Reuse decisions

Compared the integrated library at `b2eba18a` with the local topic
branches. Searches of the live catalogue, archived crosswalk and
pending ledgers for a vanishing ideal, zero locus or Nullstellensatz
did not yield an existing target. No legacy ID changes.

* [M044](fixing.md), `1f06c57e`, offers
  [changing the base to ℚ(i)](../study/fixing.html#base).
  That is a different field and a different ambient extension.
  [M045](cube-routes.md), `67a405dc`, permutes the roots of a
  cubic over ℚ. The linked base problem and permutation statement
  agree with integration. Neither determines the real automorphism
  needed here.
* [M052](reduction.md), `ee2262f7`, supplies
  [evaluation](../atoms/ring-reduction/ring.reduction.root.yaml)
  and the [quadratic criterion](../atoms/ring-reduction/ring.reduction.quadratic.yaml).
  Use the no-root direction only, in ℝ[X]. The reduction of
  integer coefficients modulo a prime is a separate argument.
* [M093](tower-return.md), `2b2e958c`, compares closure of a subgroup
  and finite restrictions. The two polynomials and point sets here
  require neither a tower nor a topology on its group. Preserve that
  comparison under M093.q01. The [spectrum](ring-spectrum.md) also uses V.
  Its points are prime ideals. In this reading the points have
  coordinates in the chosen field.
* [M040](content.md) supplies polynomial domains and coefficient
  maps. [M043](root-choices.md) supplies minimal polynomial and
  embedding vocabulary. [The quarter turn](quarter-turn.md)
  supplies the arithmetic of ℝ and ℂ. Its eigenvector conclusions
  are unnecessary for either problem.

## Check the routes

Compare [the public tests](../../tests/vanishing.lean) with
[the certificate](../../lean/Arche/Lessons/Vanishing.lean)
in namespace `Arche.Vanishing`. The polynomial variable X is formal.
Lean's C embeds a coefficient as a constant polynomial. On the line
we use ordinary polynomials and elements of the field. For several
variables use `MvPolynomial` and functions from the coordinate index
type to the field. The line and tuple arguments are separate proofs.
No step transports an ideal through a tacit identification of rings.

| Reading | Lean route |
| --- | --- |
| [Two operations](../atoms/vanishing/geo.vanish.dictionary.yaml) | `vanish` checks zero, addition and absorption at each point. `points` quantifies over the ideal. `generator` tests the generator and evaluates a multiple for the converse. `idealLaws` performs the three ideal checks on tuples. |
| [Two factors](../atoms/vanishing/geo.vanish.pair.proof.yaml) | `splitInk` expands the product, and `roots` checks every complex input. `removeFirst` extracts X − i by the quoted factor theorem. It records the product at −i and cancels −2i. `twoDots` extracts X + i and combines the divisibilities. |
| [First solution](../atoms/vanishing/x.geo.vanish.dots.solution.yaml) | `draw` compares the two generators and their full common loci. `easy` evaluates the witnessing power. `powerTest` uses that direction and squares each multiple for the converse. `missing` tests at zero, cancels and evaluates at i. `comparison` supplies the exact polynomial witnessing strict inclusion. |
| [Finite sets](../atoms/vanishing/geo.vanish.finite.proof.yaml) | `separator` starts with 1 and inserts points by a coordinate difference. `finiteReturn` proves both inclusions. The finite hypothesis concerns the marked set only. |
| [Radicality](../atoms/vanishing/geo.vanish.radical.proof.yaml) and [the general inclusion](../atoms/vanishing/geo.vanish.forward.proof.yaml) | `pointTest` evaluates powers pointwise and uses exponent one. `forward` takes radicals of the initial containment and applies `pointTest`. The index type can be arbitrary in both arguments. `strong` requires a finite index and algebraic closedness, and takes the opposite inclusion from Mathlib's Nullstellensatz. |
| [Equivalence](../atoms/vanishing/geo.vanish.galois.proof.yaml) and [reversal](../atoms/vanishing/geo.vanish.reversal.proof.yaml) | Added for #340 in [Reversal](../../lean/Arche/Lessons/Vanishing/Reversal.lean). `equivalence` evaluates one polynomial at one point in each direction, and `extremes` covers the empty set, the zero ideal and the whole ring. `reversal` obtains all four inclusions by crossing that equivalence. Neither uses the Galois connection or the Nullstellensatz in Mathlib. |
| [Real witness](../atoms/vanishing/geo.vanish.recovery.witness.yaml) | `lower` and `noRoot` use the order on ℝ. `realFailure` first rules out every point and obtains the whole ring by vacuity. `irreducibleInk` applies the quoted quadratic test at degree two. The principal prime criterion and radicality of primes give the stated antecedent and strict failure. |
| [Exchange](../atoms/vanishing/geo.vanish.exchange.proof.yaml) and [field solution](../atoms/vanishing/x.geo.vanish.field.solution.yaml) | `changeInk` includes the coefficients. `roots` tests the transported polynomial. `orbit` obtains both minimal polynomials from the quoted characterisation. `Complex.conjAe` fixes ℝ by its type. `sameTests` commutes evaluation with it and reflects zero by injectivity. `orbit` computes the two values of X − i. `fieldAnswer` assembles all three parts. |

The [factor theorem](../atoms/vanishing/geo.vanish.factor.yaml) was quoted when this
page was written, and the certificates above still take it from Mathlib. A
[proof](../atoms/vanishing/geo.vanish.factor.proof.yaml) was added for
[#403](https://github.com/emanuelelongoni/arche/issues/403), outside the study page.
It factors each difference Xᵏ − aᵏ, which is also the argument printed in Roman's
*Group Theory* (unit `RG.n7.factor-theorem` of the [index](../index/RG/README.md)).
Its own [certificate](../../lean/Arche/Lessons/Vanishing/FactorTheorem.lean) follows the
same steps and does not use Mathlib's factor theorem.

## Continuing keys

Keep the nine [commissioned investigations](../../commission/inquiries.csv)
under M080. The first omitted mathematical step is the passage from
a proper ideal to an actual common zero. Check for an existing issue
under the same key before commissioning it.

| Demand | Residual |
| --- | --- |
| M080/M080.q01/survey/investigation | Next bounded task. Prove the weak form in VII.2.16 at 432–433 using containment in a maximal ideal and the point description in Corollary 2.10. Isolate that corollary, its field lemma and the precise uncountability restriction on Aluffi’s proof of Theorem 2.9. |
| M080/M080.q02/survey/investigation | Prove the missing reverse inclusion on 433–434 by adjoining an inverse, proving emptiness, applying the weak form and clearing denominators. Treat the zero polynomial separately. |
| M080/M080.q03/survey/investigation | Review the finite case, radicality and easy inclusion here. Finish the general order-reversing correspondence with algebraic sets and its topology, including VII.2.7–9 exercises under M054. |
| M080/M080.q04/survey/investigation | Review the two-root instance here. Extend to arbitrary field embeddings with explicit transport and explain the role of separability in counting distinct conjugates. |
| M080/M080.q05/survey/investigation | Extend an operator and prove the general comparison with the quarter turn as a return. |
| M080/M080.q06/survey/investigation | Construct rational and Jordan forms from polynomial modules. State the splitting hypothesis where used. |
| M080/M080.q07/survey/investigation | Compare Smith reduction over a PID with abelian invariants, preserving the original presentations and coordinating with M053. |
| M080/M080.q08/survey/investigation | Construct exterior powers and identify the determinant on the top power, including dimension zero. |
| M080/M080.q09/survey/investigation | Construct the trace by duality and recover its basis computation. Compare the earlier fixed-point calculations. |

## Reproduction and limits

Use the [browser setup](../study/README.md#reproduce-the-checks)
and run from the project root. With a matching copy, add
`--copy "$PDF"` to the corresponding source command.

```sh
python3 tools/source.py A.p432-435.vanishing
python3 tools/source.py F.p021-024.conjugates
python3 tools/source.py geo.vanish.recovery
python3 tools/validate.py
python3 tools/gen_anchor_check.py --check
python3 tools/validate_atoms.py --report
python3 -m pytest -q tests/test_vanishing.py tests/test_fixing.py tests/test_cube_routes.py tests/test_reduction.py
NODE_PATH="$PWD/build/study/node_modules" node --test tests/vanishing.test.cjs
ARCHE_EVIDENCE_READING=vanishing NODE_PATH="$PWD/build/study/node_modules" node --test tests/evidence-notes.test.cjs
mkdir -p build
python3 tools/validate_atoms.py --lean-checks > build/vanishing-atoms.lean
cd lean
export LEAN_NUM_THREADS=2
lake exe cache get
lake build Arche TauCeti.CategoryTheory.ActionAsFunctor.Basic TauCeti.CategoryTheory.Yoneda
lake env lean ../tests/vanishing.lean
lake env lean --stdin < ../build/vanishing-atoms.lean
```

Author checks on the content at `abe2ac3d` with integration
`b2eba18a` used a local copy of the pinned dependency cache.
Lean 4.37.0-rc1, Mathlib `6ebcce37` and TauCeti `1ecb9b50` built
the project and both indicated TauCeti targets. The public import
and generated declaration checks passed. All 14 axiom reports
listed only `propext`, `Classical.choice` and `Quot.sound`.
In a disposable copy of the import test, putting P in J instead of
outside it gave a type mismatch. Omitting algebraic closedness
left the required instance unsatisfied. No finite replay was used.

The graph, anchors and atom validator passed. The new cluster has
32 drafts, five proofs and five exact targets. The entry assumption
for finite induction and equality of tuples has an explicitly empty
prerequisite list. With the import records added, 23 focused Python
tests passed. The seven offline browser cases at 320 pixels cover
direct task entry, staged hints, skipping the introduction and
keyboard returns. The additional evidence check visited all three
public files each way, preserving both notes with and without scripts.

Independent proof and teaching review remain open. Check in
particular the two directions of the point correspondence, the
strict witness and the change of coefficient field. Owner acceptance
and learner outcomes remain separate.
