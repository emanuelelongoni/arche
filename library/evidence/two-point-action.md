# A switch as an action and a functor

The HTML reading described in this note has been retired. It remains in git history.

M003 · Open the draft study route in a browser from a checkout.
This original example takes the left-action convention from
[grp.actions.action](../atoms/actions/grp.actions.action.yaml) and the permutation notation from
[grp.actions.permutation-representation](../atoms/actions/grp.actions.permutation-representation.yaml).
[grp.actions.two-forms-agree](../atoms/actions/grp.actions.two-forms-agree.yaml)
compares actions and homomorphisms. Here we start with a left action and check what
its associated functor does, without claiming an equivalence of categories.

## One Lake environment

[Group integration #167](https://github.com/emanuelelongoni/arche/pull/167) at
`965f6f91` and [its revision #169](https://github.com/emanuelelongoni/arche/pull/169)
at `96bcf7e5` have identical Lake files from `18ee0548`. This branch reuses them
unchanged. All nine resolved revisions already present on `ca3c72a9` stay fixed,
including Mathlib `6ebcce37`. Its eight dependencies are direct pins to prevent
Hex's older versions from displacing them. The root lock takes precedence over
TauCeti's own upstream Mathlib revision. Use Lean 4.37.0-rc1, TauCeti `1ecb9b50`
and the checked-in manifest. No `lake update` or second project is needed.

**Separate Hex limitation.** The shared lock includes Hex v0.12.0. Its permutation
package targets Lean 4.35.0-rc3. The integration branch records build failures for
`HexPermGroup.Build.Bounded`, `HexPermGroupTheory.Search` and
`HexPermGroupTheory.Solvable` on this toolchain. This route imports no Hex modules.
A successful Archē build makes no assertion about those modules.

## Replay

From the repository root in a fresh checkout, use the normal pinned build.
The two TauCeti modules enter through the default Archē import tree.

```sh
python3 tools/validate_atoms.py --lean-checks > /tmp/atom-declarations.lean
cd lean
export LEAN_NUM_THREADS=2
lake exe cache get
lake build
lake env lean --stdin < /tmp/atom-declarations.lean
lake env lean --stdin < ../tests/two_point_action.lean
```

[Certificate](../../lean/Arche/Lessons/Actions/TwoPointAction.lean) ·
[Public import tests](../../tests/two_point_action.lean)

The certificate namespace is `Arche.TwoPointAction`. In `translation` the group
and the acted-on type may live in different universes. `arrow` treats a group
element as a loop. The step `read` applies TauCeti's
`CategoryTheory.actionAsFunctor_map_apply`. Mathlib's `MulAction.toPermHom`
uses this same action on points. The next steps use `SingleObj.id_as_one`
and `SingleObj.comp_as_mul`, then the two left-action laws `one_smul` and
`mul_smul`. The latter is where order matters.

## What the exercise checks

- [Toggle](../atoms/actions/grp.actions.two-point-action.yaml) uses `Switch`, the
  residues modulo two in multiplicative notation. `1 : Switch` is zero/off,
  and `press` is one/on. In `toggle`, `states` and `distinct` check the two labels.
  `twice`, `idle`, `off` and `lit` give the table. `combine` is associativity.
  `composite` uses the translation to read the double loop and `twoPresses`
  reduces its label to the identity.
- [Problem](../atoms/actions/grp.actions.stuck-switch.yaml) and
  [solution](../atoms/actions/grp.actions.stuck-switch.solution.yaml) reuse that
  calculation. In `stuckFails` the replacement rule still has `idle`. The two
  paths `product` and `successive` disagree at off. The attempted law for all
  triples implies equality there, contradicting distinctness.
- The [public Lean test](../../tests/two_point_action.lean) checks all three
  types and their axiom dependencies (only `propext`, `Classical.choice` and
  `Quot.sound`). In a separate order test on three points, the swaps (0 1)
  followed by (1 2) send 0 to 2. Reversing them sends 0 to 1. The test also
  specialises TauCeti’s covariant `Functor.CorepresentableBy.natTransEquiv`
  to the single object and evaluates the resulting transformation on the
  press loop. This exercises the Yoneda import without assuming Yoneda in
  the learner’s argument.
- A [Sage replay](replays/grp.actions.two-point-action.sage.json) records the
  script checksum, command, scope and output for the finite cases.

Independent mathematical and teaching review and owner acceptance are separate
decisions. A follow-up can compare this route with the inverse construction
from a functor. That converse is outside this calculation.
