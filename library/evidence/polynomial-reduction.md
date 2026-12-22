# Polynomial reduction and finite factor search

Original exposition for #470. Roman, Ring Theory (2022), physical pages 172–173, 177–180 and the terminology on 152. The index distinguishes the book’s name for reduction from errors in the formulas.

ReductionTests.lean handles the coefficient maps, translations, monic lifting, examples, corrected identities and the worked factor search. CubicCount.lean counts reducible monic cubics by root multisets and products with an irreducible quadratic. KroneckerSearch.lean proves completeness of the interpolation search and degree descent, with a finite trace up to a nonzero scalar for rational inputs.

## Replay of the inherited reduction records

At revision 36034c2d7d482701033d204debce597d78e0a1c2, the statements for ring.reduction.test and ring.reduction.top changed. Both import checks passed again from lean/ with the following commands.

```sh
lake env lean -j2 -o .lake/build/lib/lean/Arche/Lessons/Rings/Reduction.olean Arche/Lessons/Rings/Reduction.lean
lake env lean -j2 ../tests/reduction.lean
```

These checks reused compiled dependencies from ad047f999. The Lake manifest, reduction file and test matched byte for byte. The full aggregate was not rebuilt.
