# Where should the hook stop? · M032 · #195

[Try the question](../study/rail.html) before reading on. This guide
contains answers. The [47 records](../atoms/rail/) are drafts.

## Five ways in

1. [Hook](../study/rail.html#rail). Begin with the coordinate formula
   for squared length and the order of the reals. Completing a square
   produces the penalty before there is any mention of a projection.
   The picture and the residual reading sit inside the solution.
2. [Any line](../study/rail.html#line). Bring the vector space laws.
   Skip the reminder if the bracket is familiar. Either route fixes its
   linear slot. The two disclosures separate finding the point from
   proving it wins. Stop at the first to try the other half. The
   ordinary two-vector Pythagorean theorem is quoted only at the sum
   of the two legs. The argument works in arbitrary ambient dimension.
3. [Complex pair](../study/rail.html#phase). The first hint locates a
   conjugation. The second gives away the test. The answer applies
   the line result. The [M031 direction](../atoms/quarter-turn/lin.turn.families.yaml)
   occurs at λ = i and first entry 1. Its eigenvector equation plays
   no part here. The question is whether changing the numerator alone
   preserves a reading with a fixed convention.
4. [Exercise 6.14](../study/rail.html#adjoint). Start with a given
   projection operator. The two hypotheses on its values say exactly
   where to test a residual. One hint identifies the subspace members,
   the next suggests a common middle term. The extra question then
   projects the output a second time. Open the last disclosure
   for a separate application to the line formula.
5. [Meter](../study/rail.html#meter). Use the same target and rail as
   in the first problem, both restated. Check the form before using
   the failure. The lost division and vanished penalty diagnose two
   uses of definiteness. Restore distance in a separate disclosure
   and return to the first calculation. That return reuses a known
   example. It supplies no evidence of an independent discovery.

These are ungraded questions. The page retains editable attempts in
the open tab. Reloading can lose them. Open the linked detours in a
second tab and close it to return. Native disclosures remain available
offline with scripts disabled. Browser search can then reveal closed
answers. Use the named links for a cold start.

The [M029 mixer](../atoms/coordinates/lin.coords.basis.yaml) gives the
one-slider interpretation of a span. It is an optional comparison.
The general arguments use [M030 vector laws](../atoms/linear-maps/lin.maps.vector-laws.yaml)
and the [linearity definition](../atoms/linear-maps/lin.maps.linear.yaml).
For complex arithmetic use [M031](../atoms/quarter-turn/lin.turn.fields.yaml)
with the stated conjugation rules. The real hook has its own entry.
The existing [isometry atom](../atoms/linear/grp.linear.plane-isometry.yaml)
uses Euclidean distance but concerns maps that preserve it. No such
argument is needed here. A check of the archive and pending ledgers
found no matching projection proof to replace. The clock and basis
links are non-gating.

## Which claims are Roman’s?

Steven Roman, *Abstract Algebra, Volume 1, Linear Algebra* 2.2.0.
The L fingerprint matched the supplied 496-page edition. The locators
are physical PDF page, printed page and vertical position in points.

| Occurrence | PDF / print / y | Use |
| --- | --- | --- |
| [Definition and scaling](../sources/L.p202-205.slots.json) | 204 / 196 / 119.4 and 494.7 | Linear in the first slot. Conjugate scaling follows by swapping twice. |
| [Example 5.2](../sources/L.p202-205.slots.json) | 205 / 197 / 387.3 | Two-coordinate conventions from parts 1 and 2. |
| [Length](../sources/L.p210-213.length.json) | 213 / 205 / 507.7 | Norm from the self-pairing. |
| [Distance and orthogonality](../sources/L.p214-217.right.json) | 216 / 208 / 200.8 and 585.5 | (5.25) and parts 1–2 of the orthogonality definition. |
| [Theorem 5.33](../sources/L.p218-221.projection.json) | 219 / 211 / 72.9 | Quote the forward implication only. No complex converse. |
| [Projection](../sources/L.p218-221.projection.json) | 221 / 213 / 263.4 | First part of the definition. The picture in the hook solution is an original diagram of a numerical case. |
| [Theorem 5.39](../sources/L.p222-225.rail.json) | 222 / 214 / 159.5 | Roman uses a finite orthonormal basis. We solve with one unnormalised direction, then use his comparison with a rival in part 3. |
| [Theorem 6.5](../sources/L.p262-265.adjoint.json) | 263 / 256 / 478.0 | Take the defining equation. The only candidate needed here is constructed directly. |
| [Exercise 6.14](../sources/L.x6.14.json) | 274 / 267 / 146.1 | One intact prompt. The selected answers on PDF 472 go from 13 to 15 at y = 494.3 and 546.9. The solution here is independent. Example 6.14 on PDF 267 concerns different bases. |

## Matching the proofs

[Rail.lean](../../lean/Arche/Lessons/Linear/Rail.lean) uses namespace
`Arche.Rail`. Read Roman’s ⟨x, y⟩ as `inner K y x`. The hypotheses
use `RCLike` and an inner product space, without completeness or a finite
basis. The real and complex planes use `EuclideanSpace` on two indices.
The meter deliberately uses ordinary pairs and its own cost function.
The [public import](../../tests/rail.lean) checks the declarations after
importing the whole project with both TauCeti examples.

| Consumer | Route and scope |
| --- | --- |
| [Opening solution](../atoms/rail/x.lin.rail.hook.solution.yaml) | `floorCost` completes the square and proves strict excess for all t ≠ 2. `hook` supplies the point, residual, dot product and squared length drawn in the solution. |
| [Scalar conventions](../atoms/rail/lin.rail.slots.proof.yaml) | `slots` swaps, scales and conjugates the product. `realSlot` checks the real case. |
| [Zero equation](../atoms/rail/lin.rail.coefficient.proof.yaml) and [line test](../atoms/rail/lin.rail.probes.proof.yaml) | `coefficient` uses nonvanishing of the self-pairing for reversible division. `probes` scales the second slot and takes t = 1 for the reverse. |
| [Comparison](../atoms/rail/lin.rail.closest.proof.yaml) and [solution](../atoms/rail/x.lin.rail.line.solution.yaml) | `residual` supplies the zero reading. `penalty` turns the gap into one multiple, then applies Mathlib’s `norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero` to the two legs. `strict` uses the nonzero gap and `sq_lt_sq₀`. `closest` handles both directions. `uniquePoint` concludes with the point itself and every probe. |
| [Reverse proposal](../atoms/rail/lin.rail.swapped.proof.yaml) and [complex solution](../atoms/rail/x.lin.rail.phase.solution.yaml) | `phase` computes −2i / 2 and the unique closest point. `swapped` gives i, and `phase` shows that this candidate leaves the nonzero reading −4i. |
| [Exercise proof](../atoms/rail/lin.rail.move.proof.yaml) and [solution](../atoms/rail/x.lin.rail.exercise.solution.yaml) | `adjoint` assumes a linear endomorphism, membership and orthogonal residuals, removes each residual against the other image and gives both intermediate equalities. |
| [Second projection](../atoms/rail/lin.rail.twice.proof.yaml) | `twice` puts the new residual in S, tests it against itself and uses positive definiteness to get P² = P. It then applies `adjoint` to Px and y and uses the identity. This is a separate Archē application. |
| [Application](../atoms/rail/lin.rail.slide.proof.yaml) | In `project` addition and scaling pass through a fixed denominator. In `slide` both projection conditions hold for the span of u, so `adjoint` applies. Only this application needs the line. |
| [Form](../atoms/rail/lin.rail.form.proof.yaml), [witness](../atoms/rail/lin.rail.unique.witness.yaml) and [solution](../atoms/rail/x.lin.rail.meter.solution.yaml) | `form` verifies symmetry, both linearity laws and diagonal nonnegativity. `hidden` gives the readings and costs, `blind` the radical direction, every zero test and every minimum including two distinct ones. |
| [Return](../atoms/rail/lin.rail.return.proof.yaml) | `hook` computes the ratio 10 / 5 and applies the strict comparison over the whole rail. This reuses the point reached by completing the square. |
| [One Gram–Schmidt step](../atoms/rail/lin.rail.next.proof.yaml) | Added for #288 outside the study page. `next_direction` in [NextDirection](../../lean/Arche/Lessons/Linear/NextDirection.lean) tests the residual against one earlier direction, then against a finite combination of them. It covers an empty list of earlier vectors and normalising before or after the step. |
| [Uniqueness of the Riesz vector](../atoms/rail/lin.rail.represent.proof.yaml) | Added for #289 outside the study page. `representing_vector_unique` in [RepresentingVector](../../lean/Arche/Lessons/Linear/RepresentingVector.lean) tests the difference of two representing vectors against itself, in any dimension. |

## Continuing assignment

The opening demands are `M032/L.p222-225/line/residual` and
`M032/L.x6.14/self-adjoint/residuals`. Both await independent reading.
All 19 passage surveys stay open under `M032/<unit>/survey/source`.
This map names outstanding work and leaves the full survey of each
block, including figures, examples, joins and informal prompts, in place.

| Unit | Outstanding demand |
| --- | --- |
| L.p202-205 | Part heading, matrix adjoint identities, full two-slot expansion and Example 5.2. |
| L.p206-209 | Examples 5.5–9, isometries, Gram matrices and positivity conditions. |
| L.p210-213 | Complete 5.13–21, positive matrices, inequalities and the diagram of spaces. |
| L.p214-217 | Triangle inequality, polarisation, metric properties, 5.27 and 5.28. |
| L.p218-221 | Orthonormal coefficients, 5.33 proof and real converse, complements, 5.37 and Figure 5.3. |
| L.p222-225 | Full finite Fourier construction, basis independence, Bessel, 5.41–43 and least squares. |
| L.p226-229 | Least-squares lines. Of the Gram–Schmidt construction, [one step](../atoms/rail/lin.rail.next.yaml) for nonzero orthogonal earlier vectors is drafted. The recursion as a whole and the dependent input with zero vectors are open. |
| L.p230-233 | Orthogonalisation theorem, corollary and examples through 5.63. |
| L.p234-237 | Characterisations, unitary matrices, basis change and existence. |
| L.p238-241 | 5.71, metric convergence, closures, density and separability. |
| L.p242-245 | Countability, Cauchy sequences, completeness and the Hilbert subspace case. |
| L.p246-249 | Countable Fourier sums and unordered convergence. |
| L.p250-253 | General projection theorem, Hilbert bases and dimension. |
| L.p254-257 | Finish the dimension discussion and reconcile all chapter 5 exercises. |
| L.p258-261 | Riesz representation theorem and Example 6.3. The [uniqueness](../atoms/rail/lin.rail.represent.yaml) of the representing vector is drafted. Existence, both formulas and the conjugate isomorphism are open. |
| L.p262-265 | Example 6.4, general adjoint existence and uniqueness, 6.6–8 and the matrix calculation. |
| L.p266-269 | Adjoint matrices, Examples 6.13–14, isometries, unitaries and QR. |
| L.p270-273 | Finish QR including 6.21, inspect exercise 12 across the page break. |
| L.p274-276 | Complete exercise 12, inspect exercises 13–28 and the Part III transition. |

The 58 starts are `L.x5.1` through `L.x5.30` and `L.x6.1` through
`L.x6.28`. Only 6.14 has a draft solution here. Keep 5.1–30, 6.1–13 and
6.15–28 open with all subparts under their original M032 exercise keys.
The selected answers on physical 469–473 belong to M033. Check actual
correspondence before mapping them.

**Next independent task** · `M032/L.x6.13/matrix/adapted-basis`,
PDF 274, print 267, y = 120.6. Exhibit a matrix for the projection
in an adapted basis in finite dimension. Explain both blocks, including
the zero and full subspaces. Compare the answer on PDF 472.
A second start is `M032/L.x5.19/coset/residual`, PDF 256, print 248,
y = 339.0. Give existence and uniqueness for the orthogonal representative
of every coset and compare the selected argument on PDF 471.
Check claims and successors before assigning either.

## Reproduction

From the repository root with PyYAML, jsonschema, pytest, Playwright
and its Chromium installed, run the commands below. The study page
also opens directly from the checkout. The optional argument
`--copy "$PDF"` checks a supplied local edition with a source query.

```sh
node --test tests/rail.test.cjs
python3 tools/source.py L.x6.14
python3 tools/source.py lin.rail.closest.proof
python3 tools/source.py lin.rail.unique.witness
python3 tools/work.py coverage --edition L --passage L.p202-205 --unit L.p202-205
python3 tools/work.py coverage --edition L --passage L.p222-225 --unit L.p222-225
python3 tools/work.py coverage --edition L --passage L.p274-276 --unit L.x6.14
python3 tools/validate_atoms.py --report
python3 tools/validate.py
python3 tools/gen_anchor_check.py --check
python3 -m pytest -q tests
cd lean
export LEAN_NUM_THREADS=2
lake build Arche TauCeti.CategoryTheory.ActionAsFunctor.Basic TauCeti.CategoryTheory.Yoneda
lake env lean ../tests/rail.lean
```

Writer checks used Lean 4.37.0-rc1 and an isolated copy of the pinned
cache. At `5875fe25`, including integration `a16290ef`, the aggregate
build, both TauCeti targets and the public import passed. All twenty
axiom reports list only `propext`, `Classical.choice` and `Quot.sound`.
The [scalar](../../commission/coverage/L.p202-205.slots.json),
[line](../../commission/coverage/L.p222-225.rail.json) and
[exercise](../../commission/coverage/L.x6.14.json) fingerprints cover the
ten proof atoms. The tests also exercise the solutions and witness.
No separate finite replay was needed.

The writer checked all seven maps with the matching private edition.
The full Python run passed 284 tests while the final application was
being added. The four M032 public coverage and provenance tests were
then run again with the extra application and final fingerprints.
The atom validator reported 43 drafts and 10 exact proof targets.
The frozen graph and anchor checks passed. Eight 320-pixel Chromium
tests cover all five direct entries, including navigation without
scripts, retention of notes and local evidence links.

Independent mathematical, source and teaching review of this revision
and owner acceptance remain open. No learner outcomes have been measured.

## Prerequisites after review of `124271b8`

The [return statement](../atoms/rail/lin.rail.return.yaml) now requires
the definition of projection, which in turn supplies orthogonality.
The [line solution](../atoms/rail/x.lin.rail.line.solution.yaml) now
requires applying Pythagoras when adding the squared gap. The unaided
hook, line and meter problems still require neither result.

Only the return proof’s fingerprint changed because it includes its
target record. The statement text, proof, Lean module, public import
and pins match the run at `5875fe25`. The updated fingerprint retains
that build revision. No fresh Lean run or independent verdict is claimed.
