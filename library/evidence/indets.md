# How much can a pair tell you?

M046/F.p180-183/independence/substitution · #209 · Roman IV, Chapters 9–10 · Draft

[Open the question](../study/indets.html#pairs) in a browser. The
[coefficient change](../study/indets.html#base) and the
[sum and product problem](../study/indets.html#product)
each give their own data. Keep the tab open for scratch work. Revisit
an answer using the link back to its text box. Other readings and evidence
open separately. A reader can also take these questions on paper.
No script, PDF, account or network is needed for study.

The [source record](../sources/F.p180-183.indets.json) separates Roman’s
definitions from the three Archē questions and their solutions. The
[cluster](../clusters/indets.json) names the intact tasks. The
[atoms](../atoms/indets/) give the prerequisites of the statements,
arguments, tasks and individual hints. No refuted claim gates a task.

## Why cover a slot?

If a pair passes the test only because we lack imagination, the entire
example collapses. To make the negative answer convincing we must undo the
substitution for an arbitrary polynomial. To make the positive answer for
the triple convincing we only need one polynomial and a way of seeing it
is nonzero. Swapping the two burdens of proof is the diagnostic error.
The next question moves a letter into the coefficients. The last asks
what happens when the information consists of two symmetric expressions.
Stop at a common equation. We have yet to ask whether either hidden entry
actually belongs to the field of the clues.

## Where the reading comes from

The public record gives the SHA-256 of Roman, *Field and Galois Theory*
2.0.0, with one-based PDF and printed page numbers and offsets in
points. Use the chapter headings for orientation. The running heads
often say something else.

* On PDF 177–178 (printed 182–183), the definition across the page
  specifies independence and generation for a base. Use PDF 180
  (185) for the element and set versions of algebraic dependence.
  It matters exactly which coefficients one may use.
* On PDF 182 (187) the definition of a polynomial relationship
  precedes Theorem 9.9 on 182–183 (187–188). Roman uses distinct
  members of a set. Our variables label ordered slots. No conversion
  between a set and a list with repetitions is presumed. We quote only
  the two-entry implication about adjoining the first entry. The source
  direction uses clearing of denominators. A reconstruction of the
  full two directions is still owed.
* On PDF 183 (188), read the basis definition at 317.7 pt together
  with 9.10. The first clause retains the dependence base. Its later
  description by the individual entries could invite a weaker reading.
  The counterexample to that reading is our own. Keep the joint test.
  The remark about pure transcendence on PDF 185 (190) motivates
  separating a sufficient generation test from the definition.
* On PDF 189 (195) at 580.8 pt Roman attributes the numerical
  sum and product problem to Babylonian mathematics. At 197.0 pt
  on PDF 190 (196) he gives the quadratic in modern notation.
  This accounts for both the historical prompt and the displayed
  quadratic. Our two field questions about those clues are a new
  exercise, with their own proof. We do not date or authenticate the
  ancient procedure, or ascribe our argument to a historical author.

## What to bring, and where to go back

Take field arithmetic as given. Use the field inclusions of
`fld.tower.extension`, the one-slot polynomial language of
`ring.content.polynomials`, and the fraction conventions in
`ring.forced.arithmetic`. In the [ring detour](../study/forced-maps.html#fractions)
read D as k[X,Y]. Return to the first pair and ask why the evaluation
there can lose no polynomial. Take the domain instance for a polynomial
ring over a field as given. No finite search is used.

The [group example](../atoms/foundations/grp.foundations.eg-polynomials-and-rational-functions.yaml)
uses one variable over the reals and discusses invertibility. It supplies
a comparison only. The power basis in M043’s
[`fld.choices.substitute`](../atoms/root-choices/fld.choices.substitute.yaml)
needs an algebraic generator. Its rational function example
`fld.choices.fractions` fixes a specific characteristic, variable count
and algebraic closure. M044’s
[change of base](../atoms/fixing/x.fld.fixing.base.yaml)
asks about automorphisms in a cyclotomic field. This reading asks
which polynomial coefficients become available. Neither route is
needed to solve any question here. I found no equivalent proof for these three entries in the integrated
catalogue, migration crosswalk or pending references. M043 and M044
are integrated here. The other active local branches concern different
questions.

Use the first hint to choose an operation and the second to find
where it acts. In question 2 the quoted criterion is needed in the
second hint and in the argument for the two surviving singletons.
One needs neither the criterion nor the result of question 1 to try
the first hint. In question 3 the historical note is optional.
After solving it, go back to (x, s) and decide which of the three slots
you could have filled before p was disclosed.

## What the proof checks cover

Use the [Lean module](../../lean/Arche/Lessons/Indets.lean) and
[public import checks](../../tests/indets.lean). In `Arche.Indets`
the field k is arbitrary. E is the fraction field of
`MvPolynomial (Fin 2) k`. X and Y correspond to indices 0 and 1.
For three slots U, V, W use 0, 1, 2. K and D are intermediate fields
inside that same E. The slot lists appear exactly in the order used
in the reading. No separability, finiteness, algebraic closure or
restriction on characteristic is required. The import test includes
the case k = 𝔽₂.

| Target or use | Route and named declarations |
| --- | --- |
| Read back | `readBack` identifies evaluation on the generators. `original` applies injectivity of the fraction embedding. |
| Undo both substitutions | `undo` takes the polynomial identity back through a left inverse. `keepFirst` and `keepSecond` supply the two actual substitutions and check each composite on generators. |
| Uncover and refute | `relation` evaluates `difference` at (0,0,1) and on the ordered triple. `counterexample` asserts every pair and denies joint independence. |
| Choose a basis | `fractions` takes arbitrary numerators and denominators through the evaluation range. `basisOfGeneration` uses algebraicity of each base element and Mathlib’s equivalence between the basis characterisation and the algebraic upper step. `basis` uses these and restricts independent pairs to single slots. `pairs` assembles the answer. |
| Read the definition | `separate` retains transcendence of all three entries and their field generation by monotonicity. It refutes the proposed basis via the three-slot relation. |
| Use x as a coefficient | `paid` gives T − x in K[T]. `newEquation` tests `shift` at (0,1+x) and at (y,s). `contrast` excludes x from the image of k by its original transcendence and retains the old pair test. |
| Check the survivors | `oneLeft` implements the quoted criterion with `AlgebraicIndependent.transcendental_adjoin` then `IntermediateField.transcendental_adjoin_iff`. `remaining` applies it to (x,y) and (x,s). |
| Generate again | `tower` uses `adjoin_simple_adjoin_simple` and `fractions`. `changeBase` assembles all tests and applies `basisOfGeneration` to the singleton. |
| Eliminate and freeze | `eliminateY` substitutes s − x into the product. `firstRoot` rearranges x(s − x) = p. `constraintTest` applies that identity to the three slots and tests nonvanishing at (0,0,1). `rootIdentities` reuses `firstRoot` and expands directly at y. `quadraticTest` checks the quadratic coefficient and both roots over D. `sumProduct` uses the very same polynomial for both witnesses. |

## Continuing assignment

The [seven ranges and nine starts](../../commission/assignments.csv)
remain assigned to M046 under #170 after #209. Only the parts above
are drafted. All [numbered starts](../../commission/starts.csv)
still need intact prompts, supplied-answer checks, complete solutions,
Lean and independent readings. Retain the following work even where a
source backlink exists.

| Unit | Remaining demands |
| --- | --- |
| F.p176-179 | Recover the extension plan, dependence axioms, restriction, omitted Lemma 9.1, augmentation and Zorn, base characterisations and the removal lemma. Give both the finite and infinite arguments of 9.6 with their cardinal assumptions. |
| F.p180-183 | Partial. Keep the two dependence definitions, notation and warning about the base. The exchange property in 9.8 is drafted in [`fld.indets.exchange`](../atoms/indets/fld.indets.exchange.yaml). Prove the other properties of 9.8. Rebuild the three-entry denominator example in both directions. Check both directions of 9.9 and its apparent leading-coefficient issue. Compare the tower wording with the joint test. Recover 9.10–11, the degree bound and finite-generation consequence. |
| F.p184-187 | Reconstruct the union and additivity proof of 9.12 and check its final field order. Give scalar extension, degree lifting, pure transcendence and finite-generation arguments through 9.16. Track the choice of generating basis in 9.15. Preserve 9.1–8 and the page break in 9.8. |
| F.p188-191 | The depressed cubic is drafted in [`fld.cubic.depress`](../atoms/cubic-shift/fld.cubic.depress.yaml). Finish 9.8 and all three parts of 9.9. Check the real order and continuity step and distinguish extensions to ℝ and ℂ. Keep the historical opening, the half-sum algorithm and its limits, the cubic attribution, root conventions and resolvent. |
| F.p192-195 | Recover the matched cube roots and exceptional cases, 10.5 including the remaining proof, and both worked examples 10.6–7. |
| F.p196-199 | Continue the difficulty with real radicals. Reconstruct the quadratic analogy, roots of unity and the separate cubic arguments of Vandermonde and Lagrange. Track the root labelling, symmetric expressions, printed equation numbering and attribution. |
| F.p200-203 | Address the quartic and quintic discussion, Gauss 10.9, Galois resolvents and the primitive element input. Rebuild 10.10–11 with hypotheses and the real-root argument. Source the historical sketches independently. |

* **M046/F.p180-183/criterion/minimal-support** is the next passage.
  Check the leading coefficient on 183/188 against minimality of the
  chosen finite support. Resolve the apparent equality to zero before
  carrying the converse over to arbitrary sets. Keep the forward
  direction’s nonzero common denominator explicit.
* **M046/F.x9.1/bases/proper-subfield** is the next independent exercise,
  187/192 at 114.5 pt with the answer at 138.5 pt. Prove both basis
  assertions and strictness, including characteristic two. Continue
  with F.x9.2–4 on degree inequalities, F.x9.5–6 on rationality
  (check the two parameter formulae and the radical typography),
  F.x9.7 on lifting, F.x9.8 on cardinality and F.x9.9 on automorphisms.
* **M046/F.p188-191/half-sum/reconstruction** keeps the numerical
  procedure separate from the equation just proved. Name the domain
  and the operations allowed, then check the historical attribution
  independently. Reconcile current claims before opening successors.

## Reproduce

Use the [study setup](../study/README.md) for Chromium and Playwright.
The following public checks need no private files. To check a personal
copy, add `--copy "$PDF"` to the first source lookup.

```sh
NODE_PATH="$PWD/build/study/node_modules" node --test --test-concurrency=1 tests/indets.test.cjs
python3 tools/source.py F.p180-183.indets
python3 tools/source.py fld.indets.quadratic
python3 tools/work.py coverage --edition F --passage F.p180-183 --unit F.p180-183
python3 tools/validate.py
python3 tools/gen_anchor_check.py --check
python3 tools/validate_atoms.py --report
python3 -m pytest -q tests/test_indets.py tests/test_coverage.py tests/test_source.py tests/test_atom_sources.py
mkdir -p build
python3 tools/validate_atoms.py --lean-checks > build/indets-catalogue.lean
cd lean
export LEAN_NUM_THREADS=1
lake exe cache get
lake build Arche TauCeti.CategoryTheory.ActionAsFunctor.Basic TauCeti.CategoryTheory.Yoneda
lake env lean ../tests/indets.lean
lake env lean --stdin < ../build/indets-catalogue.lean
```

Writer checks use Lean 4.37.0-rc1, Mathlib `6ebcce37335b` and
TauCeti `1ecb9b509a56`. A private clone of pinned dependencies replaces
a fresh download for the local run. The public import checks cover types,
selected named dependencies and the axiom footprint. No finite replay
is used. The draft still needs independent mathematical and teaching
review of the proposed revision. No learning outcome or owner acceptance
is inferred.

### Writer checkpoint

At `b6bb1b05`, including integration `569964db`, the graph and anchor
checks passed. The catalogue reports 52 draft atoms in this cluster,
13 proofs with exact targets, 51 nonempty prerequisite lists and
three reasoned links. The editorial history note has an explicitly
empty list. All ten printed locators resolved against the supplied
edition. The edition report gives 29 parts, 27 draft, one disputed
and one missing, with 11 of 61 passage ranges partial. No numbered
exercise start was consumed.

An initial build was interrupted by a host process limit. The complete
project and both named TauCeti targets subsequently built. The public
test and all 19 distinct catalogue declarations in this cluster passed.
The four printed axiom reports show only `propext`, `Classical.choice`
and `Quot.sound`. The [import records](../../commission/coverage/F.p180-183.indets.json)
cover 13 proof targets. The two witnesses and three solution declarations
are also exercised in the public test. No broader theorem about all
possible bases or all pairs is inferred from this example.

Eight focused Chromium checks passed offline at 320 pixels with scripts
enabled and disabled. They include direct entry to each exercise,
keyboard visits to the four evidence links and the ring detour, and
return to the three notes. The four focused Python suites passed
67 checks. Full-suite integration and independent review remain open.

### Writer recheck after review

Review of `4bee07df` found that direct expansion at both roots skipped
the elimination taught for x. At `f08117ce`, including integration
`b2eba18a`, the public test requires the exact identity x(s − x) = p,
the rearrangement, and use of that first root in both the constraint
and the quadratic check. Direct expansion is retained for y. The base
change now identifies −x as the constant term. The basis prerequisites
distinguish generation in the tower, choice of a generating basis and
exclusion of x as an old coefficient.

The project, both TauCeti targets, the public import test and all
19 local catalogue declarations passed. The four axiom reports were
unchanged. All 13 import records were refreshed. Graph, anchor and
catalogue checks passed, as did eight offline Chromium checks and
seven focused Python checks. Independent re-reading of these repairs
and full-suite integration remain open.
