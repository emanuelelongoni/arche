# Is zero a zero divisor?

M037 · [#200](https://github.com/emanuelelongoni/arche/issues/200) · [Study the sentence](../study/zero-divisors.html) · [Try the matrices](../study/zero-divisors.html?practice=matrix) · [Draft catalogue](../clusters/zero-divisors.json)

**Solutions follow.** The two questions are original. Neither consumes a numbered exercise.

## Reproduce the reading

Open the sentence in a fresh profile. Keep the two-sided identity, even when
it equals zero. The short introduction retains the notation. You need
ring arithmetic, additive cancellation and the ability to read an existential
claim. The matrix task separately uses row-by-column multiplication.
No group-theoretic result or prior encounter is assumed.

Write a sentence, open just one hint, and visit addition. Before looking at the
solution, check what the zero fibre misses for absolute value. Save at the detour
and reload. Choose **Resume saved attempt** and return to your writing.
Read the solution, save and try the matrix exercise. Compare saved encounters.
A visit to one question may suggest the method in the other. The comparison
cannot establish independence. Try a direct matrix visit too.

[Shared study controls](../study/README.md) keep explicit saves in the browser,
unencrypted. Use a private profile. Saving and history need scripts and
available storage. Browser policies for local files vary. With scripts off,
both intact tasks, solutions, notes and return links remain on the page,
and browser Find can open an answer. Links to the evidence open a separate
tab. Close it to keep your place.

## What the sources say

The supplied PDFs matched the SHA-256 values in the source maps. Pages below
are physical PDF / printed. The vertical positions in those maps are in points
from the top. They locate the start of each occurrence. A bare text extraction
can lose the slash in an inequality.

| Source | Reading and boundary |
| --- | --- |
| [Roman III, Ring Theory 2.0.0, definition](../sources/R.p009-012.ring.json), 12–13 / 1–2 and [identity convention](../sources/R.p013-016.zero.json), 13 / 2 | Finish the list across the batch boundary. Roman takes 1 by default and marks exceptions. In [1.6](../sources/R.x1.6.json), 37 / 26, he explicitly suspends it. In [Example 1.3](../sources/R.p013-016.zero.json), 16 / 5, he allows 1 = 0 and derives the collapse. |
| [Roman III, Zero Divisors in a Ring, items 1–2](../sources/R.p021-024.divisors.json), 22 / 11 | The candidate and witness must both be nonzero. The left candidate stands on the left. The silent switch in the exercise is our proposed inference. Roman does not make that inference here. |
| [Aluffi, Algebra, Chapter 0, corrected reprint, III.1.1](../sources/A.p142-145.divisors.json), 142–143 / 119–120 and [III.1.3](../sources/A.p142-145.zero-ring.json), 144 / 121 | His rings always have 1 and he allows the singleton. The first occurrence shares the unital ring laws with Roman. The earlier [zero-ring example](../atoms/wedderburn/ring.witt.zero.yaml) supplies a model. |
| [Aluffi III.1.8 and Proposition 1.9](../sources/A.p142-145.divisors.json), 145 / 122 | The nonzero condition applies to the witness. The book states both cancellation tests and gives the left proof. We spell out the indicated right argument. The observation about zero is used here on the left. |

Both authors agree on the order of factors. Their predicates agree away
from zero. The extra candidate condition rules out even asking whether
zero has a witness in Roman’s predicate. In particular, changing books
affects the inference from “not a left zero divisor” to cancellation.
Retaining the witness condition explicitly also gives a correct sentence.

## Check the argument

Read the [Lean file](../../lean/Arche/Lessons/Rings/ZeroDivisors.lean) in
`Arche.ZeroDivisors` and the [public tests](../../tests/zero_divisors.lean).
The general statements use `Ring R` in an arbitrary universe. Finiteness and
commutativity are absent. The elementary [input laws](../atoms/zero-divisors/ring.divisors.laws.yaml)
are quoted as `mul_zero`, `zero_mul`, `mul_sub`, `sub_mul` and `sub_eq_zero`.
The unit enters at the test with 1 and the singleton argument. No extension
to rings lacking an identity is claimed.

| Study move | Formal route |
| --- | --- |
| [Sentence](../atoms/zero-divisors/ring.divisors.sentence.yaml) and [left test](../atoms/zero-divisors/ring.divisors.left.proof.yaml) | `aluffiLeft` fixes a and quantifies x. `romanLeft` adds a ≠ 0. For the second hint and the forward direction, `subtractLeft` keeps a on the left of b − c. For the first hint and the reverse direction, `collideLeft` compares x and 0. `leftTest` packages both. The [group kernel argument](../atoms/homomorphisms/grp.homs.injective-iff-trivial-kernel.proof-kernel-test.yaml) is a non-gating parallel. Only the additive move is used. |
| [Failed implication](../atoms/zero-divisors/ring.divisors.silent.witness.yaml), [collapse](../atoms/zero-divisors/ring.divisors.collapse.proof.yaml) and [singleton](../atoms/zero-divisors/ring.divisors.single.proof.yaml) | `nonzeroCase` takes 1 ≠ 0 and gives the witness 1, Roman’s exclusion and noninjectivity. `collapse` multiplies by 1, replaces it by 0, and returns by testing 1. `singletonCase` gives all four conclusions for arbitrary a. [`aluffiZero`](../atoms/zero-divisors/ring.divisors.zero.proof.yaml) extracts the exact condition at zero. |
| [Repairs](../atoms/zero-divisors/ring.divisors.repair.proof.yaml) and [solution](../atoms/zero-divisors/ring.divisors.sentence.solution.yaml) | `sameWitness` and `restrictedTest` transport both directions at nonzero a. `nonzeroTest` separates zero in a nonzero ring. `romanTest` checks the singleton first and applies the nonzero-ring criterion otherwise. |
| [Addition detour](../atoms/zero-divisors/ring.divisors.absolute.witness.yaml) | `absolute` uses `abs_eq_zero`, the collision of 1 and −1 and the two different values from changing the order of summation and absolute value. It tests a proposed rule for arbitrary functions. |
| [Matrix task](../atoms/zero-divisors/ring.divisors.matrix.yaml), [reversed product](../atoms/zero-divisors/ring.divisors.reverse.witness.yaml) and [solution](../atoms/zero-divisors/ring.divisors.matrix.solution.yaml) | `entries` evaluates one nonzero entry each. `forward` and `backward` expand the row-by-column products by `Matrix.mul_fin_two`. For the second hint, `projectRow` and `column` characterise XP = 0. `newWitness` tests Q. `matrices` keeps NP nonzero, proves all four classifications of P and exhibits both failures of injectivity. This concerns individual witnesses in two-by-two integer matrices. |
| [Right test](../atoms/zero-divisors/ring.divisors.right.proof.yaml) | `aluffiRight` and `romanRight` use xa. `rightTest` applies `subtractRight` to (b − c)a and `collideRight` to xa = 0 · a. It returns to an arbitrary ring. |

The tests guard named dependencies and exclude axioms beyond `propext`,
`Classical.choice` and `Quot.sound`. They cannot judge the explanation.
The example uses exact integer arithmetic in Lean. No separate Sage replay,
finite search or empirical evidence of teaching efficacy is claimed.

## Replay

From the repository root with the [browser setup](../study/README.md)
and the pinned Lake project, run

```sh
python3 tools/source.py ring.divisors.ring
python3 tools/source.py A.p142-145.subtract
python3 tools/source.py ring.divisors.silent.witness
python3 tools/work.py coverage --edition R --passage R.p021-024 --unit R.p021-024 --part R.p021-024.divisors/matrix
python3 tools/validate_atoms.py --report
python3 -m pytest -q tests/test_zero_divisors.py
NODE_PATH="$PWD/build/study/node_modules" node --test tests/zero-divisors.test.cjs
cd lean
lake build Arche TauCeti.CategoryTheory.ActionAsFunctor.Basic TauCeti.CategoryTheory.Yoneda
lake env lean ../tests/zero_divisors.lean
```

## Writer checks

At `97474913`, with the pinned dependency cache cloned locally, the project
build of Arche and both TauCeti targets passed, followed by the public
Lean import. The six scoped proof records cover
[three Aluffi arguments](../../commission/coverage/A.p142-145.divisors.json),
[the collapse](../../commission/coverage/R.p013-016.zero.json) and
[two Roman translations](../../commission/coverage/R.p021-024.divisors.json).
See the proof map above for the witnesses, hints, detour and solutions
outside the proof count. No dependency pins changed.

The catalogue reported 29 drafts in this cluster, including six proofs
with six live statement targets. The graph and anchor checks passed.
The Python suite passed 189 tests. The
[browser checks](../../tests/zero-divisors.test.cjs) cover five local file
visits at 320 pixels, including a script-free visit, and a public origin
served from these files in the browser test. The latter follows real
links to both books’ occurrence maps, the Lean file and Roman 1.6.
There is no deployment step. All four new source maps also matched
their supplied editions using the private lookup.

## First rings that are not fields

Added for [#403](https://github.com/emanuelelongoni/arche/issues/403), outside the
study page. These atoms close the units `RG.n1.function-ring`, `RG.n1.matrix-ring`
and `RG.n1.not-fields` of the [index of Roman's *Group Theory*](../index/RG/README.md).
The statements and proofs about functions and matrices are Archē's. The book gives
those examples without proof, on PDF 20 and 21. The fact about fields is unit
`RG.n7.field-no-zero-divisors`. The book prints it on PDF 136 with the same argument,
multiplying by the inverse of the nonzero factor.

| Atoms | Scope |
| --- | --- |
| [Functions](../atoms/zero-divisors/ring.divisors.functions.yaml) | All functions from ℝ to ℝ with pointwise operations. The identity is the constant 1. The book names the function x ↦ x instead, and the second part says why that cannot be right. |
| [Matrices](../atoms/zero-divisors/ring.divisors.matrices.yaml) | Every size n ≥ 1. Associativity is proved by exchanging two finite sums. The [older example](../atoms/foundations/grp.foundations.eg-invertible-matrices.yaml) quotes it from the composition of linear maps. |
| [Not fields](../atoms/zero-divisors/ring.divisors.not-fields.yaml) | One explicit nonzero element without an inverse in each ring. On PDF 21 the book omits the condition n ≥ 2 for matrices. It states that condition on PDF 136, for zero divisors. The third part treats n = 1. |
| [Fields](../atoms/zero-divisors/ring.divisors.field.yaml) | No zero divisors, by cancelling a nonzero factor. Several atoms use this fact without a proof. |

The factor theorem of the same ticket is [proved](../atoms/vanishing/geo.vanish.factor.proof.yaml)
at its existing statement. See the [guide to vanishing](vanishing.md).

The [Lean file](../../lean/Arche/Lessons/Rings/FirstExamples.lean) has one declaration
for each of these four proofs. It checks the ring laws one by one and uses no ring
instance on functions or on matrices.

## Continue without duplicating an exercise

M037 spans 11 passage batches and 27 exercise starts. The surveys stay
partial. The mapped parts above count once, with Aluffi cross-links under
[M050](https://github.com/emanuelelongoni/arche/issues/213).

| Key | Disposition and next work |
| --- | --- |
| `M037/R.p009-012/ring/source` and `M037/R.p013-016/zero/source` | Read through the end of the definition on PDF 13. The unit convention and collapse are included. Keep the surrounding examples and one-sided identity discussion open. |
| `M037/R.p021-024/divisors/left` and `M050/A.p142-145/divisors/injectivity` | This opening. Keep the full passage surveys open. Continue with the remaining terminology and Example 1.28. For `M037/R.p021-024/shift/direct` check the infinite shift and its annihilator in both orders. Then audit the candidate-zero condition in the singularity display of Example 1.29 on 23 / 12. The integer exercise here cannot substitute for that real-matrix proof. Trace later uses in both books. |
| `M037/R.x1.6/identity/direct` and `M037/R.x1.6/pairing/source` | [#174](unique-left-identity.md) already handles the single prompt and blue answer labelled 7. Keep both keys there. The next black heading, `M037/R.x1.8/subrings/direct`, has its own [#273](https://github.com/emanuelelongoni/arche/issues/273) for all three sequence classes. |
| Remaining [starts](../../commission/starts.csv) and [blocks](../../commission/editions.json) | Leave 1.1–5 and 1.9–28 to their own units. Include the split answer to 1.5 and trace 1.14–15 on sidedness. Survey 1–8, 17–20, 25–36 and 37–41, including page 41 as its own short batch. Keep the unaddressed portions of all three partially mapped batches. |

All new atoms are drafts. Independent mathematical and teaching readings
on this revision and owner acceptance remain separate open judgements.
