# Ideals under inclusion

Original material for #428. The R index records physical pages and qualifications.
Run `lake env lean Arche/Lessons/Rings/IdealLattice.lean` inside the Lean project.

## Representation

The module uses sets inside a unital ring, so its order is ordinary inclusion.
`Closed l r` requires zero, addition and negation. The two flags select the
required left and right absorption laws. `Two` selects both. This representation
allows comparison of the three generation problems without converting between
Mathlib structures. `least` is the intersection of all candidates. Its name
does not assume minimality. The lemma `generated` proves that property.
`SumOf` generates finite lists of summands by starting at zero and adjoining
one term at a time. There is no restriction on repeating a term.

## Declarations in Arche.IdealLattice

| Atom after `ring.ideals.` | Declaration and scope |
|---|---|
| lattice | `lattice` proves both universal properties for arbitrary families and the two empty values. It uses `meet` and `generated` directly. |
| sum, join | `sumJoin` proves ideal closure and equality with the least upper ideal, including the empty sum. |
| binary-sum | `binary` regroups a list into a sum from each ideal. |
| chain | `chain` uses nonemptiness at zero and comparability at addition. |
| generated | `generated` gives the least ideal for any choice of absorption laws and any subset. `generatedAll` includes the explicit empty case. |
| elements, one-sided | `sandwiches`, `oneSided` prove the finite sum descriptions by both inclusions. `allTerms` also gives a positive length when X is nonempty. |
| repeated-generator | `repeated` exhibits the identity in the generated ideal and rules out a single product by comparing entries. |
| linear, principal, divides | `linear` moves the right coefficient, `principal` collects the coefficients, `divides` tests both inclusions. |
| principal-sum | `principalSum` works for arbitrary sets of generators. |
| three-lines | `axisClosed` checks the ideal laws on the zero scalar part cut out by a linear equation. Mathlib supplies the ring of triples as `TrivSqZeroExt ℤ (ℤ × ℤ)`. The matrix representation in the example explains the operations. |
| false-union | `unionFailure` tests closure at the two axis vectors. |
| meet-sum, sum-meet (exercises) | `meetSum` and `sumMeet` work with the binary sum formula proved in `binary`. The first requires only the ideal law on the common set, and the second uses just membership. |
| false-distributivity | `strict` checks both strict inclusions with the same three ideals. |

The older `ring.chains.union` and its proof keep their sequence-specific
meaning. The chain theorem here permits any nonempty inclusion chain.
The older integer membership certificate still invokes Mathlib's ordinary
singleton ideal formula. The general principal formula here is proved from
finite combinations independently of that call.

## Inherited coverage replay

For revision `a469db6e6`, editing the statements of `ring.chains.multiples`,
`ring.chains.union` and `ring.chains.capture` changed their input hashes.
The existing public import test passed unchanged. The replay used cached
project imports from `5d3a1a835` with the same toolchain, package manifest
and IdealChains source. The relevant module was recompiled locally before
running the import test. This replay covers the named declarations, without
claiming a fresh build of the project aggregate.

From the Lean project with the cached imports present, run

```sh
lake env lean -j2 -o .lake/build/lib/lean/Arche/Lessons/Rings/IdealChains.olean Arche/Lessons/Rings/IdealChains.lean
lake env lean -j2 ../tests/ideal_chains.lean
```
