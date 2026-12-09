# abelian: findings

Cluster: `lessons/groups/abelian/`, lessons 01 to 10. The GAP code is `abelian.g` in this directory. Run it with `timeout 900 gap -q abelian.g < /dev/null`.

The last full run exited with code 0. It used about 387 s of CPU time and took 12 min 13 s of wall-clock time. The machine was shared with other GAP jobs at the time, which is why the wall-clock time is about twice the CPU time. While GAP reads the file it prints a few "Unbound global variable" syntax warnings, and it prints two `#I` notes from `AllHomomorphisms`. Neither does any harm.

**Summary.** No discrepancy was found in any of the ten lessons. No `checks/*.py` script was found to disagree with its lesson. Every value GAP printed agrees with the lesson text, once the lesson's own conventions are applied.

Four alarms came up during the work. All four were bugs in my own GAP code, and none was an error in a lesson. They are listed under "Own alarms" below.

**How to read the counts.**

- *Claims* is the number of check lines GAP prints for the lesson. Each line was compared with the text by hand.
  - Most lines carry several values, so this is a lower bound on the number of values compared.
- *Units* is the number of the lesson's units that have at least one value recomputed by GAP.
  - One check line can cover two units (for example `x.grp.abelian.free-abelian.03/04`), so in lesson 09 the units outnumber the claims.
- *Not CAS-checkable* counts these units:
  - definitions;
  - all proofs;
  - general theorems that were not swept;
  - `prove` exercises;
  - units about infinite groups, such as $\mathbb{Z}$, $\mathbb{Q}$, $\mathbb{Z}[\tfrac12]$, free groups and infinite dihedral groups, beyond their finite or integer-matrix parts;
  - `fill-step` and `order-lines` exercises whose point is logical rather than a computation.
- For an `explore` exercise, only its concrete values were recomputed.

**Unit ids.** Unit ids are shortened in the tables:

- `false-x` and `eg-x` stand for `grp.abelian.false-x` and `grp.abelian.eg-x`;
- `Ex n` stands for `x.grp.abelian.<lesson-slug>.n`;
- `pair` is the lesson's pair unit;
- other theorem ids drop the prefix `grp.abelian.`.

**Conventions, as in `README.md`.**

- Lessons compose permutations right to left, so the lesson's product $ab$ is GAP's `b*a`. The helper is `LP([a, b])`. Every product of permutations quoted in the lessons was recomputed this way and agrees.
- $D_n$ is `DihedralGroup(2*n)`.
- The lesson's conjugate $g x g^{-1}$ of a permutation $x$ is GAP's `x^g`.
- Abelian groups are built as `AbelianGroup([...])`. Invariant factors come from `AbelianInvariants`, collected by the helper `InvFactors`.
- Integer matrices are checked with GAP's own routines:
  - `SmithNormalFormIntegerMat`, `HermiteNormalFormIntegerMat`, `SolutionIntMat`, `NullspaceIntMat` and `DeterminantMat`;
  - for each quotient $\mathbb{Z}^n / R(A)$, independently, the abelian invariants of the finitely presented group with relators the rows of $A$ (helper `FpInv`, where $0$ stands for $\mathbb{Z}$).
- Characters are computed with `LinearCharacters`. The value of a character $\chi$ at $g$ is `g^chi`. $i$ is `E(4)`.

**Sweeps.** A sweep is evidence for a general statement, not a proof of it. Each sweep runs over `AllSmallGroups`, over abelian groups built from partitions, or over small integer matrices. Its range is given in the lesson's table.

**Script disagreements.** The ten `checks/*.py` scripts were read only after the claims had been taken from the lessons.

- All ten run and pass, in 0 to 14 s each.
- I compared the literal expected values in their `assert` lines with the GAP output and with the lesson text. This covered all numeric asserts of `invariant_factors.py`, `characters.py`, `free_abelian.py` and `smith_normal_form.py`, and the parts of the other six scripts that bear on the values in the tables below.
- No disagreement was found. Some examples:
  - lesson 07: the table of $N(n)$ for $n \le 32$, the value counts up to $100$, the order-72 and order-540 tables, and $\varphi(n) = 16$;
  - lesson 08: $n$ with a compatible isomorphism $C_n \to \widehat{C_n}$ are the divisors of $24$, and the solutions of $x^3 = 5$ modulo $13$ are $7, 8, 11$;
  - lesson 10: the matrices $P$ and $Q$ of the two worked examples, and $G_{n,a}$.

**Own alarms (bugs in my GAP code, not discrepancies).** Each was traced to my code, fixed, and rerun. The rerun agrees with the lesson.

1. Lesson 07, Exercise 15. The sweep of $N(n) \le 2^{\Omega(n) - \omega(n)}$ first returned `false`. The cause: GAP's `FactorsInt(1)` is `[1]`, so my $\Omega(1)$ came out as $1$. The only failing $n$ was $1$. With $\Omega(1) = 0$ the sweep holds for $n \le 2000$.
2. Lesson 06, `subgroup-and-quotient-types`. The sweep first returned `false`. The cause: my helper `Dominated` looped over lists of factors instead of primes, so it accepted every type. After the fix, subgroup types, quotient types and dominated types agree for every abelian group of order at most $64$.
3. Lesson 06, `eg-no-c4-x-c4-in-c8-x-c2-x-c2`. The count $|K^2 \cap K[2]|$ first came out as $0$. The cause: I compared with `One` of a second, freshly built copy of $C_4 \times C_4$. Recomputed in one group, it is $4$, as the lesson says.
4. Lesson 05, `p-groups.11` and lesson 08, Exercise 17. Both first stopped with errors. The causes were the same kind of slip: subgroups of two separately built copies of a group, and a renamed variable. Both were fixed before any value was compared.

**Not checked, with reasons.**

- **Run time.** No computation was dropped, but several sweeps were shortened to keep the run near ten minutes:
  - lesson 03: the remark in `clt-groups` (supersolvable ⇒ CLT ⇒ solvable, and $[G : Z] < 12$ ⇒ CLT) and Exercise 11 were swept over all groups of order at most $60$. A first run to order $80$ (without $64$) also passed, but was too slow to keep;
  - lesson 03: `intermediate-subgroups`, to abelian order $32$;
  - lesson 05: Exercise 10, over the abelian groups of orders 2, 3, 4, 5, 7, 8, 9, 16, 25, 27, 32, 49 and 81. Order 64 was left out because $C_2^6$ has 2825 subgroups and the run took too long;
  - lesson 05: Exercise 3(b), to order $32$;
  - lesson 08: Exercise 11, to abelian order $24$; Exercise 16, to order $8$.
- **Infinite groups.** Units about $\mathbb{Z}$, $\mathbb{Q}$, $\mathbb{Q}/\mathbb{Z}$, $\mathbb{Z}[\tfrac12]$, $\mathbb{Q}_{>0}$, free groups, $\mathrm{SL}_2(\mathbb{Z})$ and the infinite dihedral group were checked only in their finite or integer-matrix parts. Examples:
  - the matrix products in lesson 01, Exercise 6;
  - the rank-3 kernel of $F_2 \to C_2$, through its abelianization;
  - the maps $x \mapsto -x$ and $x \mapsto 1 - x$ evaluated on $[-5, 5]$.

## 01-exponent.md

Checked: 33 claims in 25 units. Not CAS-checkable: 12 units (definitions, proofs, `prove` exercises; `eg-infinite-exponent-no-largest-order`, `false-subgroup-of-field-cyclic-infinite`; the logical Exercises 3 and 8).

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| pair | element-order counts of $C_4 \times C_6$ (1,3,2,4,6,8 of orders 1,2,3,4,6,12); exponent 12; $S_3$ exponent 6, largest order 3; lesson products in $S_3$ | recomputed | agrees |
| element-of-lcm-order | $\lvert a^3 b^2 \rvert = 36$; lemma swept over all pairs in abelian groups of order $\le 64$ | holds | agrees |
| maximal-order-and-exponent, exponent | $m \mid \exp \mid \operatorname{lcm}(1..m)$, $\exp \mid \lvert G \rvert$, abelian ⇒ $m = \exp$; all groups of order $\le 100$ | holds | agrees |
| Ex 5, false-exponent-attained-without-commuting | smallest group with $m < \exp$ is $S_3$ | $[6, S_3]$ | agrees |
| finite-subgroup-of-field-cyclic | $(\mathbb{Z}/p)^\times$ cyclic, $p < 200$; $\mathrm{GF}(q)^\times$ cyclic for ten $q$ | holds | agrees |
| product-of-all-elements | swept over abelian groups of order $\le 128$ | holds | agrees |
| eg-units-mod-11 | powers of 2 and orders mod 11 | recomputed | agrees |
| false-order-of-product-is-lcm, false-finite-unit-group-of-ring-cyclic | witnesses; units mod 8, four roots of $X^2 - 1$ | recomputed | agrees |
| false-finite-subgroup-of-division-ring-cyclic, false-product-of-all-elements-nonabelian | quaternion products, $(j - i)(j + i) = -2k$, eight roots of $X^4 - 1$; the two products $-1$ and $1$ | recomputed | agrees |
| Ex 1, 2, 4, 7 | exponents and largest orders; products of units mod 9, 15, 8; possible $\lvert ab \rvert$ swept over abelian order $\le 96$: $\{12\}$, $\{3, 6\}$, $\{15, 30\}$ | recomputed | agrees |
| Ex 6 | $\mathrm{SL}_2(\mathbb{Z})$: $\lvert a \rvert = 4$, $\lvert b \rvert = 3$, $(ab)^5$ (matrix part) | recomputed | agrees |
| Ex 9, 10, 11, 15 | cyclic ⇔ $\exp = \lvert G \rvert$ (abelian $\le 100$); Wilson ($n \le 200$); Ex 11 (a), (c) hold to order 64, (b) fails first at $C_4$; Ex 15 to order 128 | holds | agrees |
| Ex 12, 13, 14 | orders mod 13 $[12, 3, 6, 4, 2]$, generators $2, 6, 7, 11$; tables $N_7$, $N_{13}$; product of generators $\equiv 1$ for $p > 3$ | recomputed | agrees |

### Discrepancies

None.

## 02-generators.md

Checked: 22 claims in 17 units. Not CAS-checkable: 18 units (definition, proofs, theorems `torsion-generators-finite` and `subgroups-of-n-generated`, `false-torsion-abelian-group-finite`, `prove` Exercises 10, 11, 12, 14, 15, the logical Exercises 6, 7 and 8).

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| pair | Case 1 lattice of index 2; Case 2 $\lvert K \rvert = 12$ | recomputed | agrees |
| eg-three-generators-two-suffice, eg-bound-attained | $\lvert H \rvert = 16$; $d(C_p^n) = n$ by brute force, $p^n \le 32$ | recomputed | agrees |
| false-torsion-generators-finite-nonabelian, product-of-cyclics-covers | affine maps $s$, $t$, $st$, $(st)^5$ | recomputed | agrees |
| false-subgroups-of-n-generated-nonabelian | $\lvert \langle u, v \rangle \rvert = 24$; lesson conjugation; $C_2^3$ inside; Baumslag–Solitar matrices | recomputed | agrees |
| false-subgroup-generated-by-multiples-of-generators, false-irredundant-generating-set-is-smallest | HNF; irredundant set sizes for groups of order $\le 6$ (only $C_6$ has sizes $\{1, 2\}$) | recomputed | agrees |
| Ex 1, 2, 3, 4, 5 | $\{12, 24\}$; $\langle c^4, c^6 \rangle = \langle c^2 \rangle$; orders $[6, 12, 18, 36]$; HNF $[[1,3],[0,4]]$, index 4, $(1,1) \notin H$, $(5,7) \in H$; kernel lattice | recomputed | agrees |
| Ex 9, 13 | $\{2, 4\}$; $D_n = \langle s, rs \rangle$; table of $d(C_m \times C_n)$ | recomputed | agrees |
| Ex 16 | smallest 2-generated group with a non-2-generated subgroup is order 16, `[16,3]`; the lesson's construction has the same Id | recomputed | agrees |
| order-divides-power-of-exponent | $\lvert G \rvert \mid \exp(G)^{d(G)}$, abelian order $\le 200$ | holds | agrees |

### Discrepancies

None.

## 03-converse-of-lagrange.md

Checked: 32 claims in 26 units. Not CAS-checkable: 7 units (definition, proofs, `false-converse-infinite`, the logical Exercise 9, `prove` exercises).

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| pair | subgroup counts of $C_2 \times C_6$ $[1,3,1,1,3,1]$ and $A_4$ $[1,3,4,1,0,1]$; $HK$ not a subgroup; lesson product $(123)(12)(34) = (134)$ | recomputed | agrees |
| eg-chain-in-c4xc6, eg-a4-not-clt, eg-s4-is-clt | elements of order 2, subgroup of order 8; $Z(A_4) = 1$, centralizers 3 and 4; subgroup orders of $S_4$ | recomputed | agrees |
| false-converse-of-lagrange-nonabelian, false-subgroup-of-given-order-unique, false-cyclic-subgroup-of-every-order, false-clt-passes-to-subgroups-and-quotients | conjugations $(13)(24)$, $(142)$; $V_4$ and $C_2 \times C_6$ counts; $A_4 \times C_2$ is CLT with quotient $A_4$ | recomputed | agrees |
| converse-of-lagrange, intermediate-subgroups, cauchy-abelian | abelian $\le 100$ CLT; intermediate subgroups, abelian $\le 32$; Cauchy, abelian $\le 200$ | holds | agrees |
| clt-groups (remark) | (i), (ii), (iii), all groups of order $\le 60$; first non-CLT groups $[12,3]$, $[24,3]$, … | holds | agrees |
| Ex 1, 2, 3, 5, 6 | subgroups of $C_2 \times C_4$; 7 and 7; T, T, F, T; smallest example $C_2 \times C_6$ with $d = 3, 4$; smallest non-CLT $A_4$ | recomputed | agrees |
| Ex 4 | (a) $A \times B$ CLT, 538 pairs with $\lvert A \rvert \lvert B \rvert \le 60$; (b) $A_4$; (c) order $2p$, $p \le 47$ | holds | agrees |
| Ex 7, 8, 10 | witnesses for the flawed step and the stray line; $A_4$, $H = \langle (123) \rangle$ | recomputed | agrees |
| Ex 11, 12, 13, 14, 15 | cyclic ⇔ ≤ 1 subgroup of each order (all groups $\le 60$); $G^p$ in an index-$p$ subgroup (abelian $\le 100$); $\mathrm{SL}(2,3)$ data; Ex 14 tables and conjecture (abelian $\le 100$); four subgroups of order 9 in $C_3 \times C_9$ | recomputed | agrees |

### Discrepancies

None.

## 04-primary-decomposition.md

Checked: 21 claims in 19 units. Not CAS-checkable: 19 units (definition, proofs, theorems `coprime-splitting`, `primary-decomposition` and `primary-decomposition-unique` beyond the sweep, `false-primary-decomposition-not-torsion` (infinite), the logical Exercises 4 and 5, Exercise 9, `prove` exercises).

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| pair, eg-units-mod-21, eg-cyclic-primary-parts, eg-q-mod-z-primary | sum table of $\mathbb{Z}/12$; table of $x$, order, $x^9$, $x^4$ mod 21; $3 \cdot 3 - 2 \cdot 4 = 1$; orders $[8, 9, 5]$; values in $\mathbb{Q}/\mathbb{Z}$ | recomputed | agrees |
| false-primary-parts-nonabelian, false-power-map-homomorphism-nonabelian | $S_3$: $G[2]$ and $G^3$ not subgroups, $G^2$ and $G[3]$ are; lesson product $(12)(13) = (132)$ | recomputed | agrees |
| false-pairwise-trivial-intersections, false-cyclic-decomposition-unique | product map onto $V_4$; 3 and 4 decompositions | recomputed | agrees |
| power-and-torsion-subgroups, primary-decomposition, coprime-splitting | $\lvert G[k] \rvert \lvert G^k \rvert = \lvert G \rvert$, $\lvert A_p \rvert = p^e$, $A[m] = A^n$; abelian $\le 100$ | holds | agrees |
| Ex 1, 2, 3, 6, 7, 8 | $A_2$, $A_3$ and their orders; $A_2$, $A_3$ in $(\mathbb{Z}/35)^\times$, $2 = 22 \cdot 16$; T, F, T, F (sweep to 200); $S_3$ products; 24 and 72; T, F, T | recomputed | agrees |
| Ex 12, 13, 14, 15 | 10 and 20 subgroups; $\lvert \mathrm{Aut} \rvert$ 12 and 4; $n \equiv 0, 1 \pmod 6$ for $S_3$; $Q_8$ with $n = 2$; squaring a homomorphism ⇒ abelian (all groups $\le 32$); nilpotent ⇔ every $G_p$ a subgroup (all groups $\le 100$) | recomputed | agrees |

### Discrepancies

None.

## 05-p-groups.md

Checked: 30 claims in 28 units. Not CAS-checkable: 16 units (proofs, theorems `roots-in-a-cyclic-subgroup-of-maximal-order`, `p-group-product-of-cyclics` and `order-p-squared` beyond the sweeps, the two infinite false statements, the logical Exercises 7 and 9, `prove` exercises).

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| pair, eg-units-mod-16 | $C_4 \times C_2$: orders, 3 + 3 subgroups, 2 complements of $\langle x \rangle$, none of $\langle x^2 \rangle$; units mod 16: powers of 3, complements $\{1,7\}$, $\{1,15\}$ | recomputed | agrees |
| eg-split-a-quotient, eg-decompositions-of-c4-x-c4 | $\lvert Q \rvert = 16$, invariants $[2, 8]$, two complements; 12 elements of order 4, 6 cyclic subgroups, 4 complements each, 12 decompositions | recomputed | agrees |
| six false statements (finite) | $C_4$; $C_8 \times C_2$ with $\lvert u \rvert = 4$; smallest such group (orders $\le 32$); greedy; complements not unique; $Q_8$ and $D_4$; $Q_8$ has one subgroup of order 2; $C_8 \times C_2$ | recomputed | agrees |
| cyclic-of-maximal-order-is-direct-factor, unique-subgroup-of-order-p-cyclic | complements of $\langle u \rangle$ number $[G : \langle u \rangle]$ (abelian $\le 64$); (a)⇔(b)⇔(c), abelian $p$-groups $\le 128$ | holds | agrees |
| Ex 1–6, 8 | 8 elements of order 8, complements $\langle y \rangle$, $\langle x^4 y \rangle$; 2 groups of order 49 with 1 and 8 subgroups of order 7; F, T, F; powers of 3 mod 32 and complements $\langle 15 \rangle$, $\langle 31 \rangle$; 8, 18; 3, 4, 4; $B/N \cong C_9 \times C_3$ | recomputed | agrees |
| Ex 10, 11, 12, 13 | T, T, F (abelian groups of orders 2, 3, 4, 5, 7, 8, 9, 16, 25, 27, 32, 49, 81); smallest order 8; $\lvert A[p] \rvert = p^m$; largest orders $p^3$, $p^2$, $p$ | recomputed | agrees |
| Ex 15, 16, 17 | order of 5 mod $2^k$ is $2^{k-2}$, $k = 3..14$, $-1 \notin \langle 5 \rangle$; complement table $2,2,2,4,2,4,8$ and $3,3,3,9$; complements $= \lvert \mathrm{Hom}(K, H) \rvert$ (abelian $\le 48$); $(\mathbb{Z}/p^k)^\times$ cyclic for odd $p^k$ in range; order of 3 mod $2^k$ | recomputed | agrees |

### Discrepancies

None.

## 06-finite-structure.md

Checked: 27 claims in 25 units. Not CAS-checkable: 13 units (definition, proofs, theorems `type-of-p-group-unique` and `finite-structure` beyond the sweeps, `false-killed-subgroups-determine-infinite`, the logical Exercises 3 and 8, `prove` Exercise 11 and others).

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| pair | table of $\lvert X[2^k] \rvert$, $k = 0..4$, for $A$, $B$, $C$, $D$ | recomputed | agrees |
| elementary-divisors, size-of-killed-subgroup, isomorphism-criterion | elementary divisors of $C_{12} \times C_{18} \times C_{30}$; $\gcd$ formulas ($n \le 60$); order statistics separate abelian groups of each order $\le 200$; type count matches SmallGroups to 100 | holds | agrees |
| subgroup-and-quotient-types | subgroup types = quotient types = dominated types, abelian order $\le 64$ | holds (after fixing own alarm 2) | agrees |
| eg-three-products-of-order-5400, eg-no-c4-x-c4-in-c8-x-c2-x-c2 | elementary divisors; $\lvert G_1[3] \rvert = 9$, $\lvert G_3[3] \rvert = 27$; $G_1 \cong C_{30} \times C_{180}$; no subgroup or quotient $\cong C_4 \times C_4$; $\lvert G^2 \cap G[2] \rvert = 2$, $\lvert K^2 \cap K[2] \rvert = 4$ | recomputed | agrees |
| six false statements (finite) | decomposition counts; least witness order 16; $C_3^3$ against Heisenberg, and $C_4 \times C_4$, $Q_8 \times C_2$, $C_4 \rtimes C_4$ = `[16,4]`; quotient types; $V_4$ witnesses | recomputed | agrees |
| Ex 1, 2, 4, 5, 6, 7, 9 | classes (a)(b)(e) and (c)(d)(f); 7, 24, 32, 7, 12; units mod 15, 32, 36; $C_{16} \times C_4$ and the two of order 72; F, F, T; both decompositions; No, No, Yes, No, Yes | recomputed | agrees |
| Ex 10, 12, 13, 14, 15 | $G[n] \cong G / G^n$ (abelian $\le 100$); subgroups of order $p$ = index $p$; $Q_8$ types; least witness order 128, $C_8 \times C_8 \times C_2$ and $C_8 \times C_4 \times C_4$; decomposition-count formula; unique decomposition ⇔ all $G_p$ cyclic (abelian $\le 48$) | recomputed | agrees |

### Discrepancies

None.

## 07-invariant-factors.md

Checked: 28 claims in 27 units. Not CAS-checkable: 15 units (proofs, theorems `invariant-factors`, `all-abelian-groups-of-order-n-cyclic` and `generators-and-invariant-factors` beyond the sweeps, the logical Exercise 3, `prove` exercises beyond their numbers).

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| pair | 3 groups of order 8 with 2, 4, 8 solutions of $x^2 = e$; 6 of order 72; $C_2 \times C_4 \times C_3 \times C_9 \cong C_6 \times C_{36} \cong C_{12} \times C_{18}$; $P(0..8)$ | recomputed | agrees |
| eg-order-72 | the full table (elementary divisors, invariant factors, exponent, $d$, $\#x^2 = e$, $\#x^3 = e$) | recomputed | agrees |
| eg-order-16 | $\varphi(n) = 16$ exactly for $n = 17, 32, 34, 40, 48, 60$ (searched to 2000); solutions of $x^2 \equiv 1$; groups; order of 3 mod 32 is 8 | recomputed | agrees |
| eg-order-540 | $G_1 \cong G_2 \cong C_6 \times C_{90}$, $G_3 \cong C_2 \times C_{270}$; $\lvert G_1[3] \rvert = 9$, $\lvert G_3[3] \rvert = 3$; 4 subgroups of order 3 | recomputed | agrees |
| five false statements | $C_4 \times C_6 \cong C_2 \times C_{12}$; $C_6$, $C_2 \times C_2$; least $n$ with more factorisations than groups is 6; $S_3$ products; least order with same (order, exponent, rank) is 128 (types to 256), $\lvert G[4] \rvert = 32$ against 64 | recomputed | agrees |
| lift-cosets-mod-exponent-element, number-of-abelian-groups | lifting lemma (abelian $\le 64$); $N(n) = \prod P(a_i)$ matches SmallGroups to 100; $N(n) = 1$ ⇔ squarefree to 200 | holds | agrees |
| Ex 1, 2, 4, 5, 6, 7 | five groups of order 16; $(6,36)$, $(30,30)$, $(3,6,180)$, $(2,2,3,4,9)$; T, F, F, T; order-540 table and the two answers; $C_4 \times C_3$ cyclic; units mod 63, 100, 105 | recomputed | agrees |
| Ex 8, 9, 10, 11, 12, 13 | no witness to order 400; $\gcd$/$\operatorname{lcm}$ ($m, n \le 30$); kernel $G^p \ne 1$; $N(n) = 4$ ⇔ $p^2 q^2 m$ (to 1000), least 36; $N(2m) = N(m)$ and the invariant factors of $G \times C_2$ (odd $m \le 199$); T, F, T, T | recomputed | agrees |
| Ex 14, 15, 16, 17 | divisibility for subgroups and quotients (abelian $\le 64$); $C_2 \times C_8$ has no $C_4 \times C_4$, $C_6 \times C_{36}$ has $C_3 \times C_{18}$; bound with equality (to 2000); $N(1..32)$, counts to 100 (61, 22, 7, 2, 4, 1, 2, 1), sum 185, least $n$ for $k = 1..8$; counts for 1000 and 72 | recomputed | agrees |

### Discrepancies

None.

## 08-characters.md

Checked: 24 claims in 22 units. Not CAS-checkable: 31 units (definition, 16 proofs, nine theorems not swept, `false-quotient-is-a-subgroup-infinite`, `false-dual-isomorphic-infinite`, the logical Exercises 3 and 8, `prove` Exercise 10).

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| pair | tables of $C_4$ and $V_4$ equal the lesson's; character orders; row sums and column sums | recomputed | agrees |
| eg-characters-of-c4, eg-characters-of-v4 | annihilators of orders 4, 2, 1; $\lvert \mathrm{Aut}(C_4) \rvert = 2$; $i^9 = i$; column products; three distinct annihilators | recomputed | agrees |
| five false statements (finite) | $Q_8 / Z \cong V_4$, no $V_4$ subgroup, 1 against 3 subgroups, 4 characters, $iji^{-1}j^{-1} = -1$; $S_3$ has 2 characters, sum 2 at a 3-cycle; 3 against 1; no extension $C_4 \to C_2$; $C_4$ has one subgroup of order 2 | recomputed | agrees |
| Ex 1, 2, 4, 5, 6, 7, 9 | orders and real-valued characters of $C_6$; T, F, (c) not computed, T, F; $(\mathbb{Z}/9)^\times$ and $(\mathbb{Z}/12)^\times$ tables; orders in $\widehat{C_2 \times C_4}$; 4, 8, not cyclic; extensions $\pm i$; 4 and 4 subgroups | recomputed | agrees |
| Ex 11, 12, 13 | both annihilator identities (abelian $\le 24$); cyclic ⇔ ≤ 1 subgroup of each prime index (abelian $\le 100$), $A_4$; least groups `[6,1]` $= S_3$ and `[8,4]` $= Q_8$ (all groups $\le 16$) | holds | agrees |
| Ex 14, 15, 16, 17 | (a) to abelian 48, $n \le 8$; (b) $C_2$; 10 is a square mod 13; count formula (abelian $\le 32$); solutions $7, 8, 11$, none for 2; $\lvert \mathrm{Hom} \rvert$ symmetric (abelian $\le 8$), 4 and 2; compatible $n \le 40$ are the divisors of 24 (brute force) | recomputed | agrees |

### Discrepancies

None.

## 09-free-abelian.md

Checked: 18 claims in 19 units. Not CAS-checkable: 22 units (definitions, proofs, five theorems, `false-full-rank-subgroup-is-whole`, the logical Exercises 7, 8 and 9, Exercise 15 (free groups), `prove` Exercises 10 and 16).

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| pair, eg-q-has-no-basis | determinants 1 and 2; $(1,0) = u - v$; $15 \cdot \tfrac23 - 8 \cdot \tfrac54 = 0$; $2 \cdot \tfrac23 - \tfrac54 = \tfrac1{12}$ | recomputed | agrees |
| eg-basis-of-a-subgroup-of-z3, eg-splitting-a-map-onto-z2 | determinant 2, quotient $C_2$, coordinate formula; kernel $\langle (1,1,-1) \rangle$, determinant $-1$, decomposition of $(0,1,0)$ | recomputed | agrees |
| five false statements (integer parts) | no partner for $(2,0)$; $\{2,3\}$ and $(2,0), (0,3), (1,1)$ with determinants $6, 2, -3$; $S_3$ products; kernel of $F_2 \to C_2$ has abelianization $\mathbb{Z}^3$; no $t$ with $2t = 0$ | recomputed | agrees |
| Ex 1, 2, 3/4, 5, 6 | determinants $1, -2, 1, 2$ and witnesses; all $v$ in $[-40, 40]^2$ are $\pm(2,3) + t(5,7)$; gcd criterion in $[-10, 10]^2$; basis with $(6,10,15)$; HNF, rank 2, membership T, F, F; index 4 | recomputed | agrees |
| Ex 11, 12, 13, 14, 17 | kernel basis $k_1$, $k_2$, determinant $-1$; 81, 4 and 3, 8 and 27; witnesses; kernel of rank 1 (entries in $[-2, 2]$); $\sigma(n)$ for $n \le 12$ | recomputed | agrees |

### Discrepancies

None.

## 10-smith-normal-form.md

Checked: 19 claims in 19 units. Not CAS-checkable: 41 units (definition, 19 proofs, nine theorems, `false-torsion-free-is-free`, the logical Exercises 7, 8, 9 and 17, Exercise 6, Exercise 19 (infinite groups), `prove` exercises).

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| pair, eg-two-relations-c2-x-c10, eg-one-relation-z-x-c2 | Smith forms $(2, 10)$ and $(2, 0)$; $PAQ$, $\det P$, $\det Q$, $Q^{-1}$; $\psi$ and its injectivity; $\psi(e_1) = (1, 8)$; $\Delta_1 = 2$, $\Delta_2 = 20$; classes of order 10, 10 and 2; complements | recomputed | agrees |
| eg-three-relations-rank-one, eg-diagonal-four-six | Smith form $(2, 6, 0)$, $P$, $Q$, the dependence of the rows, $\Delta_2 = 12$, $C_2 \times C_6 \times \mathbb{Z}$; each step from $\operatorname{diag}(4, 6)$ to $\operatorname{diag}(2, 12)$; equal order statistics | recomputed | agrees |
| five false statements (integer parts) | maps $s$, $t$; complements in $\mathbb{Z} \times C_2$; $\operatorname{diag}(2,3) \to \operatorname{diag}(1,6)$; no aligned form for $(2,0), (2,4)$; $\mathbb{Z}^2 / \langle (2,0) \rangle \cong \mathbb{Z}^2 / \langle (0,2) \rangle$ | recomputed | agrees |
| Ex 1, 2, 3, 4, 5 | $(3, 9)$; $C_2 \times C_{10} \times \mathbb{Z}$, minors, $Q$, $Q^{-1}$, orders 2, 10, $\infty$; index 16, $C_2 \times C_2 \times C_4$, 7; T, F, T; T, F, T (swept) | recomputed | agrees |
| Ex 11, 15, 16, 20 | 6 groups, 1 and 4; $G_{n,a}$ cyclic of order $\lvert 1 - (-a)^n \rvert$ with determinant $1 - (-a)^n$ ($n \le 6$, $\lvert a \rvert \le 3$), named cases; $\sigma(m)$ for $m \le 12$; $G_1 \cong G_4 \cong C_2 \times C_{10}$, $G_2 \cong G_3 \cong C_{20}$ | recomputed | agrees |

### Discrepancies

None.
