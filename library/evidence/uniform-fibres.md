# Uniform fibres: new atoms in `order`, `cosets` and `products`

Original writing by Fable, 20 December 2026, for the level-0 part of a planning map of the first level-2 unit ("uniform fibres": Lagrange, orbit and stabiliser, the product formula, double cosets, torsors). The map is a proposal on its own branch and is not on `main`; it numbers the atoms it found missing N01 to N35. This note records which of those the atoms below are, and what was decided in writing them. Nothing here has been reviewed by another agent.

## The atoms

| Map | Atom | Kind |
|---|---|---|
| N01 | `grp.order.uniform-fibres` | statement |
| (added) | `grp.order.uniform-fibres.proof-pair-each-point-with-its-place` | proof |
| N04 | `grp.cosets.product-formula.proof-orbit-of-h-times-k` | proof |
| N05 | `grp.cosets.product-formula.proof-orbit-of-h-times-k.comparison` | comparison |
| N06 | `grp.cosets.double-coset-fibres` | statement |
| N06 | `grp.cosets.double-coset-fibres.proof-solve-for-the-overlap` | proof |
| N07 | `grp.cosets.false-double-coset-size-divides-order` | refuted claim |
| N08 | `grp.cosets.false-double-coset-size-divides-order.witness` | witness |
| N20 | `grp.products.multiplication-homomorphism-iff-commute` | statement |
| N20 | `grp.products.multiplication-homomorphism-iff-commute.proof-compare-the-two-products` | proof |
| N21 | `grp.products.multiplication-from-semidirect` | statement |
| N21 | `grp.products.multiplication-from-semidirect.proof-move-h-past-k` | proof |
| N22 | `grp.products.false-multiplication-is-homomorphism` | refuted claim |
| N23 | `grp.products.false-multiplication-is-homomorphism.witness` | witness |
| N25 | `grp.cosets.product-through-transversals` | statement |
| N26 | `grp.cosets.product-through-transversals.proof-factor-in-h` | proof |
| N27 | `grp.cosets.product-formula.proof-choose-representatives` | proof |

## Decisions

- **N01 is filed in `order`.** It is a statement about a map of sets and uses no group structure. Its neighbours there are `grp.order.kernel-of-a-map` and `grp.order.counting-by-classes`, whose equal-classes clause is the finite count for the projection onto a quotient set. What N01 adds is the bijection $X \to f(X) \times F$, which needs no finiteness and depends on choices. A short proof was added so that the statement can be cited by proofs (the double-coset proof uses it).
- **N04 and N27 prove `grp.cosets.finite-subgroup-product-cardinality`,** the finite count alone, which is the target of the existing fibre proof. Neither addresses the coset bijection of part 1 of `grp.cosets.product-formula`.
- **N22 is stated about the direct product.** The witness then adds that in $S_3$ no group structure on $H \times K$ at all makes multiplication a homomorphism, because $HK$ is not a subgroup. The claim is not stated for "some group structure", since when $HK$ is a subgroup that version is true for reasons unrelated to $H$ and $K$. A structure transported along an arbitrary bijection does not do it: for $H = C_2$ and $K = \lbrace e \rbrace$, transporting along the bijection $H \times K \to HK$ that swaps the two points relative to multiplication sends the transported identity to the non-identity. What works is a bijection that respects the fibres: the fibres of multiplication all have $|H \cap K|$ elements, so $H \times K$ can be identified with $HK \times A$ over $HK$, where $A$ is any group on a set of that size (a cyclic group when it is finite, a direct sum of copies of $C_2$ when it is infinite). Transported along this identification, the product structure makes multiplication the projection onto $HK$, a homomorphism.
- **N21 follows the conventions of `grp.products.semidirect-product`:** pairs $(k, h)$ with $(k_1, h_1)(k_2, h_2) = (k_1\,\varphi_{h_1}(k_2), h_1h_2)$ and $\varphi_h(k) = hkh^{-1}$. Under these, $(k, h) \mapsto kh$ is a homomorphism with kernel $\lbrace (x^{-1}, x) \rbrace$, as the map proposed.
- **N25:** the two-transversal form needs $S$ to be a right transversal of $H \cap K$ in $K$. With a left transversal it can fail: in $S_3$, with $H \cap K = \langle (1\,2) \rangle$ and $K = S_3$, the left transversal $\lbrace e, (1\,3), (1\,3\,2) \rbrace$ gives only four products $xs$.
- **N28 and N29 were not written.** For arbitrary subgroups the claim "$H \cap K$ has a complement in $H$" is equivalent, by taking $K \le H$, to "every subgroup has a complement", which the catalogue already refutes: `grp.abelian.false-every-subgroup-is-a-summand` (whose temptation is the complement of a subspace) with the witness $\lbrace 0, 2 \rbrace \le \mathbb{Z}/4$, and `grp.solvable.false-normal-subgroup-has-complement`. The $Q_8$ configuration $\langle i \rangle, \langle j \rangle$ reduces to the same $C_4$, and appears already in `grp.products.false-normal-and-product-suffice.witness`. The abelian configuration in $C_4 \times C_2$ was checked and is correct. N27 points to the existing witness in a remark.

## Evidence

Sol produced the evidence through the Codex plugin, in three runs briefed by the writer, and gave each atom a first mathematical read. That read is a pre-review; the independent review is still to come.

| Replay (SageMath 10.10, GAP 4.15.1) | Finite scope | Atoms |
|---|---|---|
| `replays/grp.order.uniform-fibres.sage.py` | every map from a set of size at most 6 to a set of size at most 4 | N01 |
| `replays/grp.cosets.double-coset-fibres.sage.py` | all 74 groups of order at most 24, every pair of subgroups, every g | N06, N07, N08 |
| `replays/grp.cosets.product-through-transversals.sage.py` | all 74 groups of order at most 24, every ordered pair of subgroups | N04, N05, N25, N26, N27 |
| `replays/grp.products.multiplication-homomorphism-iff-commute.sage.py` | all 74 groups of order at most 24, every ordered pair of subgroups | N20 to N23 |

| Lean certificate (Lean 4.37.0-rc1, pinned Mathlib) | Atoms |
|---|---|
| `Order/UniformFibres.lean` | N01 and its proof |
| `Cosets/DoubleCosetFibres.lean` | N06 and its proof, N07, N08 |
| `Cosets/ProductFormulaOrbit.lean` | N04, N05 |
| `Cosets/ProductThroughTransversals.lean` | N25, N26, N27 |
| `Products/MultiplicationHomomorphism.lean` | N20 to N23 |

The statements are general (arbitrary groups and subgroups); the witnesses are computed in `Equiv.Perm (Fin 3)`. Each atom's `lean.scope` says what its declaration covers. Not formalised, as each atom's `lean.scope` records: in N01, the remarks on how many families of bijections there are and on choice; in N04, the remark on the orbit and stabiliser of a general $g$; in N27, the remark on complements; in N21, the closing remark on internal semidirect products, and step 0 uses Mathlib's conjugation homomorphism instead of the prose calculation; in the N08 witness, the second double coset $HeK$; in the N23 witness, the size of $HK$; and the minimality paragraphs of the two $S_3$ witnesses, which rest on cited atoms and on the replays. In N06, `fibreCharacterisation`, `fibreThrough`, `fibreAt` and `finiteSize` together cover the three clauses of the lemma, and the count goes through Mathlib's sigma-fibre equivalence rather than through `pairEachPoint`. In the N08 witness, `swap13_doubleCoset` lists the four products as expressions without naming their cycles. The writer reran every replay (exit 0, output and script hash equal to the record) and compiled every certificate. After Astra's review, Sol added to `finiteCount` the clause that non-empty $X$ forces $m > 0$, and that file was recompiled on its own; the other certificates were not rebuilt.

Sol's read found no error in any conclusion. It found wording and prerequisite defects, all accepted and fixed: the orbit-proof remark claimed that only the orbit of $e$ has the displayed size; N01 stated $|X|/m$ without excluding $m = 0$; N06 was marked `equivalent-to` a statement whose size formula is only one of its parts; N07 said the overlap "changes" with $g$ where it only can; the semidirect proof and both $S_3$ witnesses omitted prerequisites their counting and minimality paragraphs use.

Astra's independent review of the branch found four errors of statement (the uniqueness of the family of bijections in N01, the overlap "changing" with $g$ in N07 and N06, the claim in N05 that $J$ never carries group structure, and the transport argument recorded above), two proof gaps (N01's proof stopped at the count; N04's remark asserted the stabiliser of a general $g$ without deriving it), missing prerequisites and links, and wording. All were fixed in the atoms and in this note; `validate_atoms.py` was rerun, and the replays and full Lean build were not, since no replay script changed and only `UniformFibres.lean` did.
