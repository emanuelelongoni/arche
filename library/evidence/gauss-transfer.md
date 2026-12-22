# Polynomial factorisation and transfer

Original exposition for #465. Roman, Ring Theory (2022), physical pages 150, 152, 156–159 and 180. The index records formula comparisons. The proof of existence uses strong induction on degree after removal of content. Primality uses relative contents for constants and descent for nonconstant polynomials.

GaussTransfer.lean states the preceding ticket’s fractional content results as explicit ContentData inputs. The separate composition check constructs these inputs using FractionContent.lean from #464. TransferExamples.lean contains the linear, quadratic and cubic checks over the integers and rationals. The cubic uses the same ContentData input to transfer irreducibility by criterion. The separate composition test applies both inheritance and cubic to the content data from #464.

## Replay of the inherited content records

At revision 78039a18bbd3d9ab64f69e66262ea8117cda75ae the changed statement files invalidated the digests for ring.content.linear.proof and ring.content.gauss.proof. Both commands passed from the lean directory.

```sh
lake env lean -j2 -o .lake/build/lib/lean/Arche/Lessons/Rings/Content.olean Arche/Lessons/Rings/Content.lean
lake env lean -j2 ../tests/content.lean
```

The cache for project imports came from #464, with matching manifest, inherited source and public test. This replay covers the two inherited scopes recorded in the ledger. It did not rebuild the whole project.
