# order: findings

Cluster: `lessons/groups/order/`, lessons 01 to 13. The GAP code is `order.g` in this directory; run it with `timeout 900 gap -q order.g < /dev/null`. The last full run took 297 s of wall time (264 s of GAP CPU time) and exited with code 0. While GAP reads the file it prints a few "Unbound global variable" syntax warnings; they come from local helpers and lambdas whose names GAP cannot see at parse time, and they do no harm. Each output line ends with the cumulative CPU time in brackets.

**Summary.** No discrepancy was found in any of the thirteen lessons: no discrepancy found in 387 claims, spread over 274 units (379 further units are not CAS-checkable). No `checks/*.py` script disagrees with its lesson on any value compared. One observation that is not a discrepancy is recorded under lesson 13 (Exercise 11).

**How to read the counts.** Every unit whose kind is example, pair or false-statement, and every exercise of form compute, true-false or example-hunt, was listed from the unit markers and compared with the checked units; those without a check are named in their lesson's section with the reason.

- *Claims* is the number of check lines GAP prints for the lesson. Each line was compared with the text by hand. Many lines carry several values, so this is a lower bound on the values compared.
- *Units* counts the units with at least one value that GAP recomputed.
- *Not CAS-checkable* is the rest of the lesson's units: definitions; general theorems that were not swept, and all proofs; `prove` and most `explore` exercises; units about infinite objects ($\mathbb{Z}$, $\mathbb{Z}^2$, $\mathbb{Q}$, $\mathbb{R}$, $\mathbb{N}$, Prüfer groups, $D_\infty$, ordinals); Zorn's lemma, choice and well-ordering arguments; purely logical steps. Lesson 08 (equivalents of Zorn's lemma) is almost entirely of this kind.
- For an `explore` exercise, only its concrete values were recomputed.

**Unit ids.** In the tables, `eg-x`, `false-x` and `pair-x` stand for `grp.order.eg-x` etc.; `Ex n` stands for `x.grp.order.<lesson-slug>.n`.

**Conventions, as in `README.md`.**

- Lessons compose right to left, so the lesson's product $xy$ is GAP's `y*x`; the helper is `LP(x, y)`. The lesson's conjugate $gxg^{-1}$ of a permutation is GAP's `x^g`.
- The lesson's $D_n$ has order $2n$ and is GAP's `DihedralGroup(IsPermGroup, 2*n)` (helper `DnL(n)`); for $D_4$, $r = (1,2,3,4)$ and $s = (2,4)$, and the helper `nm` prints elements as `r^is`.
- Finite posets are 0/1 matrices (`PosetMat`); joins, meets, modularity and distributivity of an abstract lattice are computed by `JoinM`, `MeetM`, `IsModM`, `IsDistM`; for subgroup lattices by `IsModularList` and `IsDistributiveList` over `AllSubs`.
- $\mathrm{Sub}(G)$ is computed from `ConjugacyClassesSubgroups`; for the lesson's divisor lattice $D(n)$ the helper is `Dn`.

**Sweeps.** A sweep over `AllSmallGroups` is evidence for a general statement, not a proof of it. The range of each sweep is given in its lesson's table. Several were trimmed to keep the run under 10 minutes (see "Not checked").

**Script disagreements.** The 13 `checks/*.py` scripts were read only after the claims had been taken. All of them run (`python3 -I`) and exit 0. Their literal expected values were compared with the GAP output; no disagreement was found. Notably `mixed_sheet.py` asserts that the least odd $n$ with $d(n) + \sigma(n) > 2n$ is 315 (with 945 the next), which GAP's sweep repeats; and its Exercise 11 list is discussed under lesson 13.

**Not checked, with reasons.** No computation was dropped for failing to finish, but these sweeps were limited for run time:

- lesson 04, Ex 11 and Ex 13: orders $\le 48$;
- lesson 06, Ex 13(c): $D(p^a q^b)$ only for $a, b \le 3$;
- lesson 11, Ex 2: groups of order $\le 12$; Ex 16: pairs $G, H$ of order $\le 8$; Ex 12: $p$-groups of order $\le 81$ except order 64;
- lesson 12, Ex 8: order $\le 12$; Ex 14(b): order $\le 32$;
- lesson 13, Ex 6: order $\le 16$; Ex 7(c) and Ex 20(a) (cube-shaped lattices): order $\le 60$;
- lesson 08, Ex 3(c) and the right-invariant order claim beyond $C_2$, $C_3$, $S_3$: only the finite cases were computed.

## 01-sets-families-multisets.md

Checked: 44 claims in 23 units. Not CAS-checkable: 31 units (definitions, proofs, prove exercises, statements about arbitrary sets and $\mathbb{Z}$). Example and false-statement units among them: `eg-family-against-set` and `false-composite-bijective` (finite but trivial: one-line set facts), `false-injective-has-left-inverse` (the empty map), `false-injective-self-map-is-onto` ($\mathbb{Z}$, Prüfer group).

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| pair-cycle-type-and-composition-factors | cycle types $[2,2,1]$, $[2,1,1,1]$ not conjugate; prime-index chains of $C_{12}$ and their index multiset $\{2,2,3\}$ | recomputed | agrees |
| eg-cycle-types-of-s4 | class sizes 1, 6, 3, 8, 6 | same | agrees |
| eg-element-orders-c4-v4, eg-images-under-squaring-and-sign, eg-preimage-of-image-for-sign | order multisets; squares mod 12 and fibres; sign fibres in $S_3$; $f^{-1}(f(H)) = HA_3$ | same | agrees |
| eg-left-translation, eg-conjugacy-on-s3-not-a-map, eg-relation-monoid | only the identity translation is a homomorphism; conjugates of (1 2); 16/512 relations, 2/6 invertible | same | agrees |
| false-image-of-intersection, false-left-inverse-unique, false-set-of-cycle-lengths (and Ex 12), false-union-of-products | witnesses meet hypotheses and fail conclusions; first coincidence of part-sets at $n = 5$: $[2,1,1,1]$, $[2,2,1]$ | same | agrees |
| Ex 1, 2, 6, 7, 8, 10 | images and preimages mod 12; counts 64/24/0, 81/36; 512/64/64/8/216 relations; multisets 4, 15; $S_5$ class sizes; one-sided inverses | same | agrees |
| Ex 15 | converse of composite; which of R, S, A, T pass to converse, intersection, union, composite (swept over all relations on a 3-set) | same | agrees |
| Ex 18, 19 | $|H\cup K|$ vs $|HK|$ (3/4, 9/24); multiset ops on 84 and 30240 / 2520 / 12 | same | agrees |
| Ex 20 | order statistics of the groups of order 8; the coinciding classes at order 16 ($C_8\times C_2$ and $M_{16}$; $C_4\times C_4$, $C_4\rtimes C_4$, $C_2\times Q_8$; ...); abelian groups of order $\le 200$ determined by element-order multiset | same | agrees |

Discrepancies: none.

## 02-equivalence-and-partition.md

Checked: 41 claims in 25 units. Not CAS-checkable: 24 units (definitions, proofs, prove exercises). Every example, false-statement and compute or true-false exercise unit has a check.

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| pair-residues-and-conjugacy, eg-left-and-right-cosets-in-s3 | classes of $S_3$; lesson products $(1\,3)(1\,2) = (1\,2\,3)$ etc.; left and right cosets of $\langle(1\,2)\rangle$ | recomputed with `LP` | agrees |
| eg-rotations-of-the-square, eg-same-cyclic-subgroup-in-c12, eg-element-and-inverse, eg-cycles-as-classes, eg-relations-that-fail, eg-partitions-of-a-three-set | orbits; class sizes 1,4,2,2,2,1 $=\varphi(d)$; orbits of $\langle(1\,4\,2)(3\,6)\rangle$; 5 partitions vs subgroups of $S_3$ | same | agrees |
| false-* (6 units) | each witness meets the hypotheses and fails the conclusion; smallest non-abelian order 6 | same | agrees |
| Ex 1, 2, 5, 6 | R/S/T table for the listed relations; classes of $D_4$ and $Q_8$; smallest witnesses for each R/S/T pattern | same | agrees |
| Ex 7, 11, 13 | Bell numbers 1,2,5,15,52; three pairings; formula for shapes $n \le 7$; classes in $\mathbb{Z}/12$ | same | agrees |
| Ex 15, 17, 18, 19 | sweep order $\le 60$ (parity of involution count, $\varphi(d) \mid \#$); $C_4$ has 2 equal-block non-coset partitions; class sizes in $S_3$, $D_4$; transitivity criterion swept to order 24 | same | agrees |

Discrepancies: none.

## 03-well-defined-map.md

Checked: 30 claims in 25 units. Not CAS-checkable: 27 units (fractions in $\mathbb{Q}$ as such, general proofs). Among them `eg-roots-of-unity` (complex numbers) and Ex 16 (true-false about arbitrary quotient maps; its witness is $\mathbb{Z} \to \mathbb{Z}/2$).

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| pair-residues-and-transposition-cosets, eg-* (7 units) | residue maps between moduli; $|GL_2(\mathbb{F}_3)| = 48$; order of $2+N$ in $\mathbb{Z}/8 / \{0,4\}$ is 2; 8 left transversals in $S_3$, one a subgroup | recomputed | agrees |
| false-* (6 units) | witnesses; swept $m, n \le 12$: $[x]_m \mapsto [x]_n$ well defined iff $n \mid m$ | same | agrees |
| Ex 1, 2, 3, 5, 6, 7 | answers (a)–(g); fibres mod 8; sweep $m, n \le 15$; all parts of Ex 7 over groups of order $\le 16$ | same | agrees |
| Ex 11, 12, 17, 18, 19 | cosets of $\langle s\rangle$ in $D_4$, 16 left transversals; $k$ values $\{0,1\}$ and $\{0,1,6,7,\dots\}$ for $S_3\times C_5$; well-definedness of the listed operations | same | agrees |

Discrepancies: none.

## 04-poset.md

Checked: 35 claims in 23 units. Not CAS-checkable: 27 units. Among them `eg-number-orders`, `eg-maximal-subgroups-of-z`, `eg-rationals-no-covers`, `false-unique-maximal-is-greatest`, `false-divisibility-on-integers` (all about $\mathbb{Z}$, $\mathbb{Q}$ or $\mathbb{N}$), and Ex 4 (true-false statements about all posets; not swept).

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| pair-divisors-of-12-and-subgroups-of-c8, eg-* (7 units) | maximal vs greatest; Hasse covers of $D(12)$; the poset $P$ of eg-hasse-diagrams; minimal subgroups of $S_3$; interval $[Z, D_4]$ with $D_4/Z \cong V_4$ | recomputed | agrees |
| false-* (4 units) | $V_4$ witness; $\langle s\rangle \lhd K \lhd D_4$ but not in $D_4$, smallest order 8; no bounded pair without sup on $\le 3$ points, 4-point witness | same | agrees |
| Ex 1, 2, 3, 5, 10 | covers of $D(36)$ (12); sups and infs; $D_4$, $Q_8$, $A_4$ data; partial orders on 2, 3 points: 3, 19; up to iso 5, 16 | same | agrees |
| Ex 11, 13 | swept order $\le 48$ | true | agrees |
| Ex 14, 15, 16, 17 | self-duality of the listed subgroup posets; 5 linear extensions of $D(12)$; 5, 16, 10 down-sets; 4 and 11 classes of subgroups | same | agrees |

Discrepancies: none.

## 05-order-isomorphism.md

Checked: 33 claims in 25 units. Not CAS-checkable: 25 units. Among them `eg-divisors-as-exponent-vectors` (general $n$), `eg-doubling-is-an-embedding`, `eg-translations-of-z`, `false-monotone-self-bijection-infinite` (all on $\mathbb{Z}$).

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| pair-c12-and-two-subsets, eg-* (7 units) | $D(n)$ is a power set iff squarefree ($n \le 200$); $D(12) \cong D(18) \not\cong D(30)$; 24 isomorphisms $\mathrm{Sub}(S_3) \to \mathrm{Sub}(C_3\times C_3)$; correspondence in $D_4$; centraliser reverses order | recomputed | agrees |
| false-* (5 units) | $\mathrm{Sub}(C_8\times C_2) \cong \mathrm{Sub}(M_{16})$, $M_{16}$ = SmallGroup(16,6); $\langle b\rangle$ normal in one, not the other; image/intersection witness; normaliser not monotone (6, 2, 6) | same | agrees |
| Ex 1, 2, 4 | preserving/reversing/embedding table; rules swept over groups of order $\le 12$, including conjugation by every fixed $g$; 20 and 4 maps $3 \to 4$ | same | agrees |
| Ex 9, 10, 11, 12, 13, 14 | shapes; subgroup/atom/coatom counts of groups of order 8; only pair with isomorphic $\mathrm{Sub}$ among orders $\le 16$ is (16,5), (16,6); $D(m) \cong D(n)$ iff same exponent multiset ($m,n \le 100$); automorphism counts | same | agrees |
| Ex 15, 16, 17 | laws (a)–(e): T, T, F, F, T; down-set embedding; values of $n$ for $|G| \le 100$ and the rule $0,1,2,p+1$ | same | agrees |

Discrepancies: none.

## 06-chains-and-antichains.md

Checked: 21 claims in 14 units. Not CAS-checkable: 36 units (Dilworth/Mirsky-type theorems and proofs, infinite chains). Among them the pair `pair-z-and-prufer`, the examples on $\mathbb{N}$, $\mathbb{Z}$ and chain conditions, the four false-statement units whose witnesses are infinite (`false-conjugate-inside-is-equal`, `false-union-of-chain-of-proper`, `false-acc-implies-dcc`, `false-both-conditions-finite-height`), and true-false Ex 4 (arbitrary posets) and Ex 7 (ascending unions, witnesses in infinite groups).

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| eg-small-subgroup-posets, eg-height-and-width, eg-longest-chain-in-s4, eg-levels-of-a-p-group | heights and widths of $\mathrm{Sub}(S_3)$, $\mathrm{Sub}(D_4)$, $\mathrm{Sub}(C_2^3)$ (2/4, 3/5, 3/7); the 7 order-4 subgroups of $C_2^3$; chain 1, 2, 4, 8, 24 in $S_4$; levels | recomputed | agrees |
| false-all-maximal-chains-same-length, false-maximal-antichain-meets-chains | $A_4$ has maximal chains of lengths 2 and 3 and is the only group of order $\le 12$ that does; 4-point witness | same | agrees |
| Ex 1, 5, 6, 11, 12, 13, 14, 17 | chains and antichains of $D(12)$, $D(30)$; 5-point Ramsey claim; counts $1,2,6,24$; longest chain $= \Omega(n)$; $A_5$: 4; widths; chain iff cyclic $p$-group (order $\le 48$) | same | agrees |

Discrepancies: none.

## 07-zorn.md

Checked: 21 claims in 11 units. Not CAS-checkable: 38 units (Zorn's lemma, infinite groups, choice). This includes the pair, six examples and five false-statement units, all about $\mathbb{Z}$, $\mathbb{Q}$, the Prüfer group or vector spaces over $\mathbb{Q}$, and true-false Ex 2 (chains of subgroups of infinite groups).

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| eg-maximal-subgroups-of-z-squared | $p+1$ subgroups of index $p$ in $\mathbb{Z}^2$, computed as subgroups of order $p$ in $C_p\times C_p$, $p \le 7$ | 3, 4, 6, 8 | agrees |
| eg-maximal-abelian-subgroups | orders in $S_3$, $D_4$, $Q_8$; $C_{S_4}((1\,2\,3\,4))$ of order 4 | same | agrees |
| false-maximal-avoiding-unique, false-maximal-normal-is-maximal | $V_4$ smallest witness; $A_5$ simple, $\{e\}$ not maximal | same | agrees |
| Ex 1, 7, 9, 10, 11, 14, 16 | maximal subgroups of $C_{12}$, $S_3$, $Q_8$, $D_4$, $A_4$, $S_4$; avoiding subgroups; $n \le 40$ with one maximal subgroup; normal maximal has prime index (order $\le 60$); 4 complements; non-generators $=\Phi$ | same | agrees |

Discrepancies: none.

## 08-zorn-equivalents.md

Checked: 8 claims in 7 units. Not CAS-checkable: 52 units (well-ordering, Hausdorff, Tukey and their proofs; ordinals; infinite sets), including the pair, five examples, four false-statement units and Ex 1, 4, 16, 19, all about infinite sets.

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| eg-least-residues, Ex 2, 3, 5 | least-residue arithmetic; products, identity 0, inverses in the transported group; counts $n(n-1)/2$; first rationals in height order and 4h pairs | recomputed | agrees |
| false-translation-invariant-well-order, false-chain-unions-give-finite-character, false-fixed-point-monotone-suffices | no right-invariant total order on $C_2$, $C_3$, $S_3$; finite witnesses. In false-chain-unions-give-finite-character chains are non-empty (lesson 06 definition), so the witness meets the hypotheses | same | agrees |

Discrepancies: none.

## 09-lattice.md

Checked: 27 claims in 18 units. Not CAS-checkable: 28 units. Among them `eg-divisibility-complete`, `eg-empty-join`, `eg-two-tops-over-n`, `eg-signatures` and four false-statement units (infinite lattices or general signatures), and true-false Ex 2 and Ex 10 ($(\mathbb{N}, \mid)$, $\mathbb{Z}$, general lattices).

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| pair-gcd-lcm-and-subgroups-of-s3, eg-* (3 units) | gcd/lcm; which divisor sets are lattices; abelian subgroups of $S_3$ not a lattice | recomputed | agrees |
| false-* (5 units) | witnesses; no 2–4 element lattice with the property, 5-element witness; $|T_{12}T_{13}| = 4$ while the join has order 6 | same | agrees |
| Ex 1, 3, 4, 5, 6 | meets and joins in $D_4$; 63 posets on 5 points; no poset on $\le 6$ points with the property, the lesson's 7-point witness has it; distributive and modular laws in $V_4$, $S_3$, $D_4$ | same | agrees |
| Ex 11, 12, 15, 16 | fixed points; complements in $\mathrm{Sub}(S_3)$, $\mathrm{Sub}(V_4)$; lattices with 1–6 elements: 1, 1, 1, 2, 5, 15; two of the five 5-element lattices are subgroup lattices ($|G| \le 100$) | same | agrees |

Discrepancies: none.

## 10-closure-operator.md

Checked: 34 claims in 26 units. Not CAS-checkable: 27 units. Among them `eg-closed-families-in-a-group`, `eg-topological-closure`, `false-every-closure-is-finitary`, `false-finite-index-intersections` (infinite witnesses) and example-hunt Ex 8 (witness $\mathbb{Z}$).

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| pair-generated-subgroup-and-normal-closure, eg-* (7 units) | normal closures in $S_4$ (4, 24); cores; adjoint pairs in $S_3$, $D_4$, $S_4$; closed sets of the commuting relation 6/5/5; topologies and $\sigma$-algebras | recomputed | agrees |
| false-* (5 units) | witnesses in $V_4$, $C_3$, $C_2$, $S_3$ | same | agrees |
| Ex 1, 2, 3, 4, 5 | closure systems (a)–(j); generated subgroups and closures; stages; least cosets; table of C1–C3 over small groups | same | agrees |
| Ex 7, 11, 12, 16, 17 | closure operators on 1, 2, 3 points: 2, 7, 61; Galois-closed sets; centralisers; 16 order-preserving idempotent non-closure maps; perfect subgroups | same | agrees |
| Ex 18, 19, 20 | $S_3$ on $\{1,2,3,+,-\}$: all 6 subgroups closed; regular action: closed orders 1 and 6; topology and 8-set $\sigma$-algebra | same | agrees |

Discrepancies: none.

## 11-subgroup-lattice.md

Checked: 35 claims in 27 units. Not CAS-checkable: 24 units. Among them `eg-subgroups-of-z`, `false-finitely-many-normal-subgroups` and compute Ex 14 (meets and joins in $\mathrm{Sub}(\mathbb{Z})$, $\mathbb{Q}/\mathbb{Z}$, the Prüfer group, $\mathbb{Q}$).

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| pair-joins-in-v4-and-s3, eg-* (5 units) | subgroup and normal counts of $C_{12}$, $V_4$, $S_3$, $C_4\times C_2$, $D_4$, $Q_8$, $A_4$; correspondence $S_4/V_4 \cong S_3$; $D_n$ counts $d(n)+\sigma(n)$ | recomputed | agrees |
| false-* (7 units) | witnesses; for false-join-of-normal-abelian GAP also finds $Q_8$ at order 8 (the lesson does not claim $D_4$ is unique); smallest normal-chain witness $S_3$; $|HK| = |KH| = 24$ with neither normalising the other | same | agrees |
| Ex 1, 2, 4, 5, 6, 7 | join vs $HK$; sublattice table (groups of order $\le 12$); first witnesses up to order 16 | same | agrees |
| Ex 9, 10, 11, 12, 15, 16 | quotient intervals; Dedekind groups $Q_8$, $C_2\times Q_8$; Heisenberg group 19/7; $\#\mathrm{Sub} \equiv \#\mathrm{NSub} \pmod p$ for $p$-groups $\le 81$ except 64; groups with $\le 5$ subgroups (order $\le 100$) | same | agrees |
| Ex 17, 18 | $S_4$: 30 subgroups in 11 classes; $D_n$ formulas for $n = 3..16$ | same | agrees |

Discrepancies: none.

## 12-modular-lattice.md

Checked: 32 claims in 26 units. Not CAS-checkable: 27 units. Among them `false-distributive-means-cyclic` (witness $\mathbb{Q}$).

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| pair-q8-and-d4, eg-* (6 units) | modular triples in $Q_8$ and $D_4$; $N_5$, $M_n$; diamonds; $\mathrm{Sub}(S_4)$, $\mathrm{Sub}(A_4)$ not modular; 24 groups of order $\le 12$, non-modular ones $D_4$, $A_4$, $D_6$; $\mathrm{Dic}_3$ data | recomputed | agrees |
| false-* (7 units) | pentagon in $D_4$; $D_4$ the only non-modular group of order $\le 8$; $V_4$ smallest non-distributive; $S_3$ and $\mathrm{Dic}_3$ modular but not permutable | same | agrees |
| Ex 1, 2, 4, 8, 9, 10 | orders; first failures (Y, Y, N, N, Y) to order 12; interval isomorphisms; chain lengths and counts | same | agrees |
| Ex 12, 13, 14, 15, 17, 18 | $\mathrm{Sub}(C_n)$ complemented iff squarefree ($n \le 200$); median identity; NSub distributivity (sweep to 32); $\mathrm{Part}(4)$ not modular; $\mathrm{Sub}(D_n)$ modular iff $n$ prime ($n = 3..16$); complements in elementary abelian groups | same | agrees |

Discrepancies: none.

## 13-mixed-sheet.md

Checked: 26 claims in 24 units. Not CAS-checkable: 13 units. Among them `eg-lattice-properties-of-infinite-groups`, `false-one-maximal-subgroup-infinite`, `false-infinite-group-has-finite-index-subgroup`.

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| pair-c8-and-c30, eg-c8-c12-c30, eg-cores-by-conjugates-and-cosets | chains, maximal subgroups, complements; cores and coset-action kernels | recomputed | agrees |
| false-complemented-means-squarefree-cyclic, false-normal-subgroup-of-same-index | complement counts in $V_4$, $S_3$, $C_4$; witnesses | same | agrees |
| one-maximal-subgroup, boolean-subgroup-lattice, finite-index-sublattice | swept to order 48, 48 and 24 | true | agrees |
| Ex 1, 3, 4, 5, 6, 7 | true-false answers; well-definedness table; counterexample to (d) is $A_4$ (order $\le 16$); groups with 4 subgroups; cube-shaped $\mathrm{Sub}$: $C_{30}$, $C_{42}$ (order $\le 60$) | same | agrees |
| Ex 8, 9, 10, 11, 12 | 6, 3, 6, 6; 8, 4; 4, 3, 7, 3; union criteria; two maximal iff cyclic with $\omega = 2$; closure properties in $D_4$ | same | agrees |
| Ex 16, 17, 18, 19, 20 | table for $n = 8, 12, 30, 36, 60$; $\#\mathrm{Sub}(C_2^n)$ = 2, 5, 16, 67, 374, 2825; $d+\sigma > 2n$, least odd 315; core indices | same | agrees |

Observation (not a discrepancy). Exercise 11 lists the non-cyclic groups with exactly three maximal subgroups among "the groups of order at most 16 that the script builds": $V_4$, $C_4\times C_2$, $D_4$, $Q_8$, $C_4\times C_4$, $C_8\times C_2$ and $D_8$ of order 16 (GAP's `D16`). The list is correct for that qualified set. `mixed_sheet.py` builds none of the five groups below (its non-cyclic groups of order 16 are $C_2\times C_8$, $C_4\times C_4$ and $D_8$), and it asserts exactly the seven names, so the script and the lesson agree. Over all groups of order $\le 16$ GAP finds 12 such groups: the seven above plus (16,3) $(C_4\times C_2)\rtimes C_2$, (16,4) $C_4\rtimes C_4$, (16,6) $M_{16}$, (16,8) $QD_{16}$ and (16,9) $Q_{16}$; all are 2-groups with $G/\Phi(G) \cong V_4$. A reader could take the list as complete; the orchestrating session may want to say that it is not.

```gap
L := Filtered(Concatenation(List([1..16], AllSmallGroups)), G -> not IsCyclic(G)
       and Sum(MaximalSubgroupClassReps(G), M -> Index(G, Normalizer(G, M))) = 3);;
List(L, IdGroup);   # 12 groups: [4,2],[8,2],[8,3],[8,4],[16,2],[16,3],[16,4],[16,5],[16,6],[16,7],[16,8],[16,9]
```

Discrepancies: none.
