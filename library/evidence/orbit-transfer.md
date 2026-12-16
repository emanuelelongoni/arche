# A change of words or a change of problem?

Start at [Who else gets there?](../study/orbit-stabiliser.html).
The two alternatives below are original Archē practice for M010 (#262).
Try either before reading the comparisons.

## Map

Let G act on X on the left. Fix x in X and h in G. The orbit consists of
the points g · x with g in G. Let H be the subgroup fixing x. Write
p(g) = g · x for the map to the orbit.

1. Find the full preimage of p(h).
2. Use p to pair the left cosets of H with the points of the orbit.
   Explain why the choice of representative makes no difference.

You may use the group and action laws, the stabiliser subgroup and the left
coset equality criterion. Open the two hints and solution at
[the original question](../study/orbit-stabiliser.html). In that reading
y is p(h). A preimage here asks for all g reaching y. The pairing and
its representative check are unchanged. This translation just expands p.

## Fibre

Let f from G to H be a homomorphism of groups. Fix a in G. The kernel N
consists of those inputs whose output is 1, the identity in H.
Which b in G have f(b) = f(a)?

1. Find two reversible tests by multiplying on the left and on the right.
2. Describe this fibre as both a left and a right coset of N.

You may use group laws, preservation of products and inverses, the subgroup
property of the kernel and both coset membership criteria.

<details>
<summary>First hint</summary>

Which output do you already know how to recognise? Can you take the
given output there and get back?

</details>

<details>
<summary>Second hint</summary>

Compute f(a⁻¹b) and f(ba⁻¹). When is each product 1?

</details>

<details>
<summary>Solution and proof map</summary>

Move the known output to 1 in two ways. Keep both moves reversible.

1. Preservation of products and inverses gives f(a⁻¹b) = f(a)⁻¹f(b).
   Equal outputs give 1. Multiply that equation on the left by f(a) to
   recover f(b) = f(a). This is the test a⁻¹b ∈ N.
2. Now f(ba⁻¹) = f(b)f(a)⁻¹. Equal outputs again give 1. Multiply on
   the right by f(a) to recover f(b) = f(a). This gives ba⁻¹ ∈ N.
3. By the two coset membership criteria the first test says b ∈ aN
   and the second says b ∈ Na. Each describes every input in the fibre.
   Thus {b | f(b) = f(a)} = aN = Na.

Compare the [statement](../atoms/homomorphisms/grp.homs.fibres-of-homomorphism.yaml)
and [proof](../atoms/homomorphisms/grp.homs.fibres-of-homomorphism.proof-move-to-the-identity.yaml).
This route stops before the cardinality argument. The first hint targets
the identity in the kernel definition. The second asks for the calculations
in steps 1 and 2. Both assume the [inverse rule](../atoms/homomorphisms/grp.homs.hom-preserves-structure.yaml)
when calculating with inverses. The [kernel subgroup](../atoms/homomorphisms/grp.homs.kernel-image-subgroups.yaml)
and [cosets](../atoms/cosets/grp.cosets.coset.yaml) enter step 3.

In [Homomorphisms.lean](../../lean/Arche/Lessons/Homomorphisms/Homomorphisms.lean)
the corresponding declarations are `homEqualValueByLeftCancellation`,
`homEqualValueByRightCancellation` and `homFibreLeftAndRightCosets`.
The last uses `mem_leftCoset_iff` and `mem_rightCoset_iff`. The opposite
action of a is right multiplication. The [type check](../../tests/orbit_transfer.lean)
allows independent universes, arbitrary groups, a homomorphism and every a, b.
No commutativity, finiteness or surjectivity is assumed.

</details>

## What a saved visit can tell you

Both action formulations reuse the [M002 step map](../study/README.md#mathematical-scope)
and [type check](../../tests/orbit_stabiliser.lean). The shared demand with
Fibre is to recover every solution from one. The [fibre statement](../atoms/homomorphisms/grp.homs.fibres-of-homomorphism.yaml)
records the comparison with the transporter. Fibre changes both the setting
and the second demand. There is a second cancellation test in place of
building the orbit pairing. Recognising a shared strategy after a reveal
does not establish independence.

[Browser replay](../../tests/orbit-transfer.test.cjs) uses the real private
bookmark. A visit enters history only on an explicit save. The comparison
orders saves by browser time and lists undated older bookmarks first.
It recalculates from retained revisions. A missing save cannot rule out
prior exposure elsewhere. Edited prompts or inaccessible storage make
the comparison unavailable. No arbitrary prose is graded. Hints, solutions,
the optional lamp and a focussed coset detour are recorded separately
from voluntary reports. The private download contains all three saved
histories. The public download contains the chosen question only.

Use the [study checks](../study/README.md#reproduce-the-checks). Readiness,
unfamiliar arguments, independent review and owner acceptance remain open.
This demonstration covers these three formulations only. Future comparisons
need their own demand, tool and solution checks before sharing history.
