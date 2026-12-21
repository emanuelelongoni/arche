# Subrings and generation

The [R index](../index/R/chapter-1.md) associates the thirteen units of
#417 with PDF pages 26–27, 37 and 40–41 of Roman, Ring Theory (2022).
The membership test and the two generation arguments supply details where
the book leaves an assertion or an exercise. The existing sequence problem
and its solution use the three conventions recorded in the source map.

Run `lake env lean -j2 Arche/Lessons/Rings/Subrings.lean` inside `lean`.
In the namespace `Arche.Subrings` the declarations cover these routes.

| Units | Declarations | Scope |
|---|---|---|
| R.n1.subring, R.t1.40 | test | Build a subring with precisely the given carrier by deriving zero, negation and addition. |
| R.e1.41 | cornerRing | The injective parametrisation preserves zero, differences and products. Its internal identity and exclusion of the ambient one are checked separately. |
| R.n1.subring-lattice, R.n1.generated-subring | lattice, generated | Meet membership, empty meet, greatest lower and least upper bounds, and the least overring of a set. |
| R.n1.words, R.n1.noncommutative-polynomials, R.t1.42 | Combo, product, words, empty | List products and finite addition and negation encode integer combinations. Distribution reduces multiplication to concatenation. The empty alphabet gives integer casts, without assuming these casts injective. |
| R.x1.23 | adjoinOne, collision | The evaluation range is compared both ways with the generated subring. Real polynomials agree at the imaginary unit but differ at zero. |
| R.x1.24 | integers | Integer multiples of the shared identity exhaust the integers. |

R.x1.8.a–c retain the existing sequence evidence. No new certificates are
claimed for inherited solutions or for the group-theory records.

## Sequence statement replay

Editing the axis, bounded closure and three identity statements changes five
formal input records. The following replay checks the same declaration types
through a direct import. The existing public umbrella test is unchanged.

```sh
cd lean
mkdir -p .lake/build/lib/lean/Arche/Lessons/Rings
lake env lean -j2 -o .lake/build/lib/lean/Arche/Lessons/Rings/SequenceRings.olean Arche/Lessons/Rings/SequenceRings.lean
lake env lean -j2 -DwarningAsError=true --stdin < ../tests/subring_sequence_targets.lean
```

Both commands passed. The five declarations report only propext,
Classical.choice and Quot.sound. The coverage record names this direct test
for these targets. No source proof or target conclusion was replaced.
