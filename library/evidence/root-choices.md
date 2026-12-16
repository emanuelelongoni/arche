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
coordinate convention. The short route assumes it. Both use the power
basis theorem at the construction, before multiplication. The optional
[ring detour](../study/forced-maps.html#classes) rehearses the danger of
different representatives. No ideal theorem gates this argument. Return
to the proposed image with the original tab open.

The square question uses the fraction field of 𝔽₂[t]. Hint 1 supplies the
degree difference law. Hint 2 needs the characteristic-two square law.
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
| Coordinates and long products | `substitute` uses `adjoin.powerBasis` and linear extension. `longWord` discards the multiple at both roots and applies the power basis coordinate lemma to the remainder. `product` takes polynomial representatives for both inputs. |
| The whole map | `extendOnce` checks constants and 1, uses `product`, evaluates X, invokes field-map injectivity and uses agreement on the generator. The input is any permitted root. The formula covers every polynomial. |
| Count | `choices` reads the generator and chooses the unique extension. Its inverse laws use the prescribed image and power basis extensionality. `count` transports finiteness and cardinality from the root set. |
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
