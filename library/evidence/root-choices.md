# Where can the cube root go?

M043/F.p065-068/simple/root-choices · #206 · Roman IV, 2.0.0 · drafts

[Start with the three fields](../study/root-choices.html) ·
[Start with σ](../study/root-choices.html#maps) ·
[Try the square](../study/root-choices.html#square) ·
[Compare counts](../study/root-choices.html#return)

## What changes when the target changes?

An equation that identifies the source field also tells us what we can
ask a copy of the generator to do. The point that needs a proof is that
a solution of just that equation really lets us copy every calculation.
The exercise with a rational function tests whether a generous choice
of target can ever be enough on its own.

The [source map](../sources/F.p065-068.choices.json) distinguishes the
printed argument, our completion of the ring laws and four new questions.
Printed pp. 68–69 correspond to physical PDF 66–67. Chapter 2 has a
misleading running head. Use the chapter heading and theorem numbers
to locate the passage. Equation (2.10) gives the rule on short
expressions. We keep that starting point. Roman works in an algebraically
closed target, asks for the ring check, then gives a low-degree injectivity
argument. Our proof gives multiplication by taking remainders and invokes
injectivity of a unital map of fields. The printed injectivity argument
remains a separate route to reconstruct. Keep σ on the coefficients
even if it differs from an inclusion.

## Entry and joins

The opening assumes elementary field arithmetic, ordinary polynomial
evaluation, and the inclusions ℚ ⊆ ℝ ⊆ ℂ. The first hint calls for the
equation on a cube. The second uses division with remainder. The general
question introduces an algebraic generator. The guided route names the
coordinate convention. The short route assumes it. To constrain the
image, use the generator equation and the laws of an embedding. The
power basis enters when building the map. Division enters when extending
the formula to a long expression. The optional
[ring detour](../study/forced-maps.html#classes) rehearses the danger of
different representatives. No ideal theorem gates this argument. Return
to the proposed image with the original tab open.

The square question uses the fraction field of 𝔽₂[t]. Its own terminology
panel defines separability and normality before either hint, on both
routes. Hint 1 supplies the degree difference law. Hint 2 needs the
characteristic-two square law. The witness chooses b in Ω, applies the
identity in Ω[X] and uses the zero-square implication in Ω.
The solution quotes the prime-exponent irreducibility test, then two
specific results about purely inseparable extensions. The last question
restates both fields to allow direct entry. All copying is relative to the
specified base. Notes belong to the open tab, can be erased and carry no
claim of assessment. Each disclosure can be opened by keyboard. Closing an
answer leaves the neighbouring attempt intact.

### Adjacent work

- M042 supplies `fld.tower.extension` and `fld.tower.degree-notation`.
  Its `fld.tower.simple` concerns complex numbers over ℚ. The unrestricted
  power basis is a separate quote here. Compare [two quadratic subfields](../study/tower-basis.html#return).
- M047 uses `fld.finite.quoted-root-count` in a fixed closure of a finite
  field. Here the base can be infinite. A count of embeddings gives no
  identification of two prescribed subfields. Return to [11.19](../study/finite-towers.html).
- M074's [swap](../study/swap-field.html#question) tests
  `lin.swap.separable` over the finite base. For the square problem the
  base changes to a rational function field in the same characteristic.
  The swap itself and equivariant complements play no role in the count.
- M075 uses `fld.frobenius.finite` on actual finite stages. An embedding
  into an arbitrary target has no such claim to be an automorphism.
  [Restriction and powers](../study/frobenius.html#comparison) is a
  continuation. The cubic here concerns real numbers, not a cube root
  of an automorphism.

## Read the evidence

[Lean source](../../lean/Arche/Lessons/RootChoices.lean) ·
[public import and proof steps](../../tests/root_choices.lean) ·
[atoms](../atoms/root-choices/) · [inventory](../clusters/root-choices.json)

In `Arche.RootChoices` the base, ambient field and target have independent
universes. A chosen embedding σ is exactly the K-algebra structure on L.
For a ring embedding use its `toAlgebra`. An algebra map into this L
agrees with σ by its commutation law. `aeval b p` evaluates at b after
applying that map on coefficients. Over a field integrality expresses
algebraicity. The actual generated field is `K⟮a⟯`, and its distinguished
element is `AdjoinSimple.gen K a`. Cardinality in the general theorem is
accompanied by finiteness. The zero case uses an empty type.

| Question or step | Declaration and what to inspect |
| --- | --- |
| Forced image | `forced` transports evaluation by `aeval_algHom_apply` at the minimal polynomial. |
| Coordinates and long products | `substitute` uses `adjoin.powerBasis` and linear extension. `longWord` discards the multiple at both roots and hands the remainder to `shortWord`, which expands it in the powers below the degree and uses only linearity and the prescribed images. `product` takes polynomial representatives for both inputs. |
| The whole map | `extendOnce` checks constants and 1, uses `product`, evaluates X, invokes field-map injectivity and proves uniqueness by agreement on all polynomial expressions. `extendUniquely`, in [RootChoicesUnique.lean](../../lean/Arche/Lessons/RootChoicesUnique.lean), states uniqueness among all maps over σ with the prescribed image. `competitor` first derives the substitution rule for such a map. The input is any permitted root. The formula covers every polynomial. |
| Count | `choices` reads the generator and chooses the unique extension. One inverse law is the prescribed image. The other applies `competitor` to the given map and compares it with the rebuilt map on all polynomial expressions. `count` states the equivalence with both directions evaluated, and transports finiteness and cardinality from the root set. |
| Split and closed | `splitCount` uses the quoted split-root test in both directions and invariance of the distinct count. `closedCount` obtains a root from positive degree, constructs a map and removes the target from the count. No tower argument enters. |
| Three targets | `cubeValue`, `oneReal`, `noFraction` and `cubeMinimum` use the real power law, injectivity of an odd power, the irrationality check and the prime-exponent test. `threeTargets` excludes ℚ, counts in ℝ and ℂ and maps any proposed splitting in the real subfield into ℝ. Normality fails at the generator. |
| Repeated root | `noSquare` doubles the integer degree of a nonzero fraction. `squareMinimum` proves minimality and degree. `doubleFactor` squares a difference and `singleImage` tests every possible root. `squareCase` rules out separability by the split count and applies the simple extension criterion with one squaring, followed by pure inseparability implying normality. `repeated` supplies the root in the specified algebraic closure. |
| Return | `diagnose` combines the two counts for the real generator and the single count for any b squaring to t in the fixed closure. The guarantee in the last sentence is `splitCount`. |

The prime-exponent criterion used here is
`irreducible_X_pow_sub_C_of_prime`. The two uses are at 3 and 2.
In Lean t is `RatFunc.X` over `ZMod 2` and X is the outer polynomial variable.
The formalisation uses a fixed model `AlgebraicClosure Base`. No uniqueness
of the closure as a subfield is asserted. The type and step tests check
chosen dependencies, including the inverse fields of the equivalence.
They do not establish the editorial match of an entire proof.

## Relay for the continuing assignment

Consult the [commissioned starts](../../commission/starts.csv) and
[assignment totals](../../commission/assignments.csv) before claiming a continuation.
The issue covers one part of one passage. Eleven printed occurrences
include the power basis and definitions read at the point of use.
A backlink does not finish its source range. Four Archē tasks add
no numbered starts. All 21 of `F.x2.1` through `F.x2.21` still need
their intact prompts, supplied-answer checks, reconstructions and review.

| Unit | What remains, including named follow-ups |
| --- | --- |
| F.p061-064 | Survey the embedding conventions, Dedekind independence, extension diagram and algebraic self-embeddings. Only the extension definition is borrowed. |
| F.p065-068 | Partial. Keep 2.8 and the tower count, Roman's own injectivity chain after (2.10), the radical exponent and divisibility in 2.11(2), tower part (3), degreewise separability and the arguments for 2.12–13 open. |
| F.p069-072 | Complete 2.13 and the closure, independence of separable degree and separability arguments through 2.21. |
| F.p073-076 | Splitting and normality conventions are cited. Rebuild the splitting field arguments, all implications of 2.24, quadratic normality, counterexamples and tower rules. |
| F.p077-080 | Lower steps, normal closure, Galois extensions and the start of the exercises. Keep the 2.1–2.9 starts separate. |
| F.p081-083 | Keep 2.10–2.21 and their answers separate, including the page turn in 2.14 and the definition before 2.18. |

Next exercise **M043/F.x2.20/pure/transcendental** starts on PDF 83,
printed 85, heading y 170.1 pt in the commissioned index. It takes an
arbitrary field of characteristic two and a transcendental variable u,
then asks about u over the subfield generated by u². Our test starts
with a rational function field over 𝔽₂ and adjoins a root in a chosen
closure. To transfer, prove the change of parameter in the specified
subfield and the missing degree argument in the supplied answer. Keep
the two tasks related for practice history. The narrower witness here
does not discharge that exercise.

Next passage **M043/F.p065-068/injectivity/short-polynomials** starts
at PDF 66, printed 68, y 472.9 pt. Compare the printed low-degree
vanishing argument to the field-map route. Explain the use of any
already constructed extension before referring to its image. Build a
separate proof and a comparison, without relabelling the present proof.

A worthwhile change of hypothesis is **M043/F.x2.14/tower/compatible-roots**.
What goes wrong if the second root is picked before transporting the
intermediate coefficients? Preserve the whole task, identify the
hypotheses of the indicated induction and check the printed base case
reference to 1.11 against 2.11. This needs one finite two-step example
and a separate induction. Check live claims and any new source record
before opening work.

## Reproduce

From the repository root, install the browser dependencies as in
[the study setup](../study/README.md). Private book files are optional.
Use the exact edition with `--copy` to resolve PDF locations locally.

```sh
NODE_PATH="$PWD/build/study/node_modules" node --test --test-concurrency=1 tests/root-choices.test.cjs tests/forced-maps.test.cjs tests/swap-field.test.cjs
python3 tools/source.py F.p065-068.choices
python3 tools/source.py fld.choices.shortcut.witness
python3 tools/work.py coverage --edition F --passage F.p065-068
python3 tools/validate.py
python3 tools/gen_anchor_check.py --check
python3 tools/validate_atoms.py --report
python3 -m pytest -q tests
mkdir -p build
python3 tools/validate_atoms.py --lean-checks > build/choices-import.lean
cd lean
export LEAN_NUM_THREADS=2
lake exe cache get
lake build Arche TauCeti.CategoryTheory.ActionAsFunctor.Basic TauCeti.CategoryTheory.Yoneda
lake env lean ../tests/root_choices.lean
lake env lean ../tests/root_choices_unique.lean
lake env lean --stdin < ../build/choices-import.lean
```

Writer checks used the isolated pinned dependency cache, Lean 4.37.0-rc1,
Mathlib `6ebcce37335b`, TauCeti `1ecb9b509a56`. The project and both
TauCeti targets built through integration `3daf8321`. The generated
catalogue import checked 13 distinct declarations in this module.
The [nine proof imports](../../commission/coverage/F.p065-068.choices.json)
first referred to the checks at `24144aee`. They now refer to `f3b4ac90`,
where the short evaluation, uniqueness and the recovery of a map from its
root are proved on polynomial expressions (see the last section). The separate tests include the witness,
practice and changed-target comparison. All eight printed axiom reports
list only `propext`, `Classical.choice` and `Quot.sound`. No separate
finite replay was used. Merging M022 at `511db51e` preserved these files.
The newer combined project build remains for the integration check.

The source resolver matched the supplied digest and located all eleven
printed occurrences. The public route also passed without it. The frozen
graph and anchor checks passed. The catalogue reports 44 drafts, nine
proofs with nine exact targets, 44 explicit prerequisite lists and five
reasoned links. The four tasks have solutions. All 22 browser checks
passed across the three affected readings, including direct entry, a
narrow viewport, keyboard operation and offline returns without scripts.
Independent mathematical review of this revision, a fresh reading of
the assembled route and owner acceptance remain open.

The first Python suite run passed 257 tests. Five saw an unquoted colon
in a prerequisite while the task was being revised. After the repair,
all 41 tests in the affected groups passed, including the new check
that a reader can try the shortcut without already knowing its verdict.
The four M043 tests and catalogue were checked again after aligning the
last question with its answer. A fresh complete run on the review head
is still needed.

### Review repair

Review of the opening route identified two unnecessary prerequisite
chains and a missing definition at the square entry. The prerequisite
repair at `3b407da8` updates the fingerprint for `fld.choices.forced.proof`.
Its mathematical text and target, Lean module, import test and pins match
the earlier checked versions. No Lean build was repeated for this edit.
All nine fingerprints still resolve. The graph, anchors and atom validator
passed. All 43 scoped Python tests and 26 browser tests passed. The four
new browser cases use both entry choices with scripts on and off, looking
up separability while the answers stay closed. Independent re-reading of
the changes remains open.

### Certificate repair for #320

The independent review of `721521a2` found two steps that Lean took from
general results on power bases. At `f3b4ac90`, `shortWord` proves the
evaluation of a short polynomial from the values on the basis powers, and
`extendOnce` and `choices` compare maps on polynomial expressions. The
[import test](../../tests/root_choices.lean) rejects the two former shortcuts.
`count` now states the bijection as well as finiteness and the number.
It was certified by Astra on the writer's brief. This is not an independent
review. The import tests of the modules that build on this one passed again
at that revision, and their coverage records were refreshed.
