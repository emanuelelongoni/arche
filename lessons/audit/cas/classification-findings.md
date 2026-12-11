# classification: findings

Cluster: `lessons/groups/classification/`, lessons 01 to 11. The GAP code is `classification.g` in this directory. Run it from here with `timeout 900 gap -q classification.g < /dev/null`. The last full run took 232 s of wall time (102 s of CPU time; other GAP jobs shared the machine) and exited with code 0. While GAP reads the file it prints one "Unbound global variable" syntax warning, for line 107, in the lesson 02 section. It comes from a loop variable that is used inside a function, and it does no harm.

**Summary.** No discrepancy was found in any of the eleven lessons. Every value GAP printed agrees with the lesson text once the lesson's own conventions are applied: 380 check lines in total. All eleven `checks/*.py` scripts run and pass. No literal value that was compared disagrees with its lesson. Three units are marked `script` although no `done()` label in the scripts names them. Their concrete content is asserted under the parent theorem's label, so this is a bookkeeping note and not a discrepancy (see "Script disagreements").

**How to read the counts.**

- *Claims* is the number of check lines GAP prints for the lesson. Each line was compared with the text by hand.
  - Many lines carry several values, often a whole table row or a sweep, so this is a lower bound on the values compared.
- *Units* counts the units with at least one value that GAP recomputed.
- *Not CAS-checkable* counts these units:
  - definitions;
  - general theorems that were not swept, and all proofs;
  - `prove`, `fill-step`, `order-lines` and `find-flaw` exercises whose point is a logical step, not a computation.
  - Where such a unit contains numbers, they were usually recomputed under another unit's line. This is said where it matters.
- For an `explore` exercise, only its concrete values were recomputed.

**Unit ids.** Unit ids are shortened in the tables:

- `false-x` and `eg-x` stand for `grp.classification.false-x` and `grp.classification.eg-x`;
- `Ex n` stands for `x.grp.classification.<lesson-slug>.n`;
- `pair` is the lesson's pair unit.

**Conventions, as in `README.md`.**

- The lesson's $D_n$ has order $2n$, so it is GAP's `DihedralGroup(2*n)`.
- The lesson's $\mathrm{Dic}_n$ has order $4n$, so it is GAP's `DicyclicGroup(4*n)`.
- Permutations: the lessons compose right to left, so the lesson's $b a b^{-1}$ is GAP's `a^b`, and the lesson's $xy$ is GAP's `y*x`. Each line that depends on this says so.
- In finitely presented and pc groups, the lesson's $xy$ is GAP's `x*y`.
- Affine maps $x \mapsto ux + c$ of $\mathbb{Z}/q$ are permutations of the points $1, \dots, q$, built by `Aff(q, u, c)`; the lesson's point $x$ is GAP's point $x + 1$.
- A twist $t$ ($b a b^{-1} = a^t$) is read the same way in every group when $b$ is an involution, because then $b = b^{-1}$.

**Sweeps.** A sweep over `AllSmallGroups` is evidence for a general statement, not a proof of it. The range of each sweep is given in its lesson's table. Orders 512 and 768 are never swept.

**Script disagreements.** The 11 `checks/*.py` scripts were read only after the claims had been taken. All of them run and pass (`python3 -I`, longest 67 s for `orders_16_to_31.py`).

- Their literal expected values were compared with the GAP output. This covered every assertion in the eleven scripts against a literal list or set, or against a number of two or more digits. Single-digit comparisons were not all read. In `simple_up_to_200.py`, `list_up_to_15.py`, `invariants.py` and `orders_up_to_7.py`, every assertion with a literal was read. Examples:
  - the order-30 and order-42 tables in `order_30.py`;
  - the order statistics of the groups of order 20 in `order_12_complete.py` and `orders_4p_p2q.py`;
  - the counts $|\mathrm{Aut}(Q_8)| = 24$ and $|\mathrm{Aut}(D_4)| = 8$ in `order_8.py`;
  - the census and the corrected 1024 count in `invariants.py`;
  - the gnu values and the order-32 involution counts in `orders_16_to_31.py`.
- No disagreement was found.
  - In one place the script and the lesson differ in form only. In `orders_4p_p2q.py`, the check for Exercise 13 of lesson 08 asserts $[5, 13, 17, 29, 37, 41]$ for $p \ge 5$, and handles $p = 3$ separately through $A_4$. The lesson's answer $3, 5, 13, 17, 29, 37, 41$ is their union.
- Bookkeeping note, not a discrepancy. Three units carry `check=...script`, but no `done()` label in any script names them:
  - `grp.classification.order-4.proof-largest-order` (lesson 02);
  - `grp.classification.order-up-to-7.proof-assemble` (lesson 02);
  - `grp.classification.s4-index-two-is-a4.proof-three-cycles-are-squares` (lesson 06).
  - Their concrete content is asserted under the parent units' labels: the order-4 search, the order-up-to-7 search, and the squares of the 3-cycles of $S_4$ in `order_12_complete.py`.

**Not checked, with reasons.**

- **Lesson 01, the census beyond 1000.** The lesson gives the total number of groups of order at most 2000, as published (49,910,529,484) and as corrected (49,910,531,351). This SmallGrp install cannot count orders 512 and 768 or many orders above 1000, so the totals were not recomputed. What was checked:
  - `NrSmallGroups(1024)` returns 49,487,367,289, which is the corrected count the lesson gives;
  - the lesson's differences (423,164,062 and 1,867) and its percentage (99.2) are consistent.
- **Reported literature.** The Higman–Sims growth rate (lesson 10) and the history and dates (lesson 01) are not CAS-checkable.
- **Geometry.** In lesson 06, Exercise 11(c) (the rotations of the tetrahedron) was not modelled geometrically. The answer, $A_4$, rests on the lesson's argument; GAP checked only that $A_4$ is the one subgroup of order 12 in $S_4$.
- **Lesson 07, `false-relations-hold-so-isomorphic`: whether $\langle a, b \mid a^2, b^2 \rangle$ is infinite.** GAP's finiteness test did not terminate (coset enumeration of an infinite group), so that computation was dropped. What was checked instead is the lesson's own argument for $n = 3, \dots, 12$ only: the group maps onto $D_n$.
- **Run time.** No other computation was dropped. To keep the run short:
  - the sweep of lesson 01, Exercise 13(a), was limited to abelian groups of order at most 100;
  - the simple-group sweep of lesson 11 took the non-solvable groups of each order $\le 1000$ from the library's solvability filter.

## 01-what-classifying-means.md

Checked: 43 claims in 17 units. Not CAS-checkable: 14 units:

- 2 definitions;
- the theorems `order-complete-on-cyclic` and `standard-invariants`, and their 3 proofs;
- Exercise 6, about the infinite groups $\mathbb{Z}$ and $\mathbb{Q}$;
- Exercises 2, 7, 9, 10, 14 and 15, which are logical.

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| pair | $C_6 \cong C_2 \times C_3$; $C_4$ vs $V_4$ by solutions of $x^2 = e$; $C_9$ vs $C_3 \times C_3$ | [6,2] both; 2 vs 4; max orders 9, 3 | agrees |
| eg-invariant-table | rows for $C_6$, $S_3$, $C_4 \times C_2$, $D_4$ (order statistics, subgroups, centre) | recomputed | agrees |
| eg-a4-not-d6 (and Proof A) | subgroups of order 6, elements of order 6, centres; 9 squares in $A_4$ | 3/0, 2/0, 2/1; 9 | agrees |
| false-same-order-isomorphic, false-agreeing-invariants-isomorphic, false-involutions-complete-on-order-8, false-order-statistics-complete | witnesses; sweeps: two non-abelian groups with equal $\lvert Z \rvert$ first at order 8, order statistics complete for $n \le 15$ | as stated | agrees |
| eg-census-of-small-groups | gnu(1..49); sums 28, 93; 14, 51, 52 at 16, 32, 48; gnu(1024) = 49,487,367,289; differences 423,164,062 and 1,867 | identical | agrees (totals to 2000 not checked) |
| Ex 1, 3, 4, 5, 8 | order statistics of $C_4 \times C_4$, $C_2 \times C_8$, $C_{16}$; homs to $C_2$; $S_3 \times C_2 \cong D_6$ | as stated | agrees |
| Ex 11 | smallest order with two groups equal in involutions and centre: 9 (sweep $n \le 9$); with equal order statistics and centre: 16 | 9, 16 | agrees |
| Ex 12 | order 16: 3 classes sharing order statistics, 7 pairs; $C_2 \times Q_8$ has 7 subgroups of order 8, $C_4 \rtimes C_4$ has 3; Pauli group [16,13] | as stated | agrees |
| Ex 13 | $(N_2, N_4)$ for the abelian groups of order 16; order statistics complete on abelian groups (sweep $\le 100$) | as stated | agrees |
| Ex 16 | $c(C_n)$ for $n \le 12$; $c$ on the groups of order 8 (4, 6, 8, 7, 5) and 12 (6, 8, 8, 10, 7); $c(G) = \sum N_d/\varphi(d)$ (sweep $\le 60$) | as stated | agrees |

### Discrepancies

None.

## 02-orders-up-to-7.md

Checked: 27 claims in 20 units. Not CAS-checkable: 12 units:

- 6 proofs;
- Exercises 4, 5, 6, 9, 10 and 12. Exercise 6's witness, $(1\,2)(1\,2\,3)(1\,2) = (1\,3\,2)$, is recomputed under the pair.

`eg-plan-run-on-order-6` has no line of its own; its branches are the order-6 checks.

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| pair | element orders of $C_6$, $S_3$; conjugating $(1\,2\,3)$ by each transposition gives $(1\,3\,2)$ | as stated | agrees |
| largest-order-dichotomy | parts 2, 3 (sweep orders 2..100); smallest group with no part: $C_3 \times C_3$; $m$ for $A_4$ and the order-8 groups | as stated | agrees |
| order-4, order-6, order-up-to-7 | gnu(1..7) and the nine groups; in $S_3$ every outside $b$ has $b^2 = e$ and inverts $a$ | as stated | agrees |
| eg-nine-groups-table | element orders, centres, unit groups, permutation models, $S_4$ has no element of order 6 | as stated | agrees |
| five false statements | witnesses ($V_4$, $S_3$, $C_4 \times C_2$, $Q_8$, the transpositions) | as stated | agrees |
| Ex 1, 2, 3, 7, 8, 11, 13, 14 | unit groups; table completion is $S_3$; subgroup counts; 2 involutions generate a dihedral group (sweep 2..60); table counts 4, 6, 80 (16 without fixing $e$) | as stated | agrees |

### Discrepancies

None.

## 03-order-8.md

Checked: 35 claims in 22 units. Not CAS-checkable: 6 units:

- 4 proofs;
- Exercise 4 (fill-step);
- Exercise 5 (find-flaw).

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| pair | $s r s^{-1} = r^3$ in $D_4$; squares of $r^i s$; in $Q_8$ the outside elements square to $i^2$ | as stated | agrees |
| order-8, nonabelian-order-8 | five groups; parts 1–3 for both non-abelian groups | as stated | agrees |
| eg-order-8-invariant-table | every row (exponent, element orders, centre, classes, subgroups, normal subgroups) | as stated | agrees |
| eg-order-8-in-nature, eg-order-8-case-tree | $(\mathbb{Z}/16)^\times$; $Q_8$ in $SL_2(\mathbb{F}_3)$; squares of $a^i b$ in $C_4 \times C_2$ | as stated | agrees |
| six false statements | $Q_8$ Dedekind (smallest, sweep $\le 16$); $C_2 \times Q_8$ at 16; $C_8$, $Q_8$; no split $Q_8$; $b^2 = a$ gives order 4 | as stated | agrees |
| Ex 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13 | identifications [8,2], [8,2], [8,5], [8,3], [8,3], cyclic; Ex 7: [8,4], [8,3], [8,2], [8,5]; $\lvert\mathrm{Aut}\rvert$ 24 and 8; $Q_8 \le S_n$ only from $n = 8$; Ex 12 witness in $Q_8 \times C_4$; centres of $p^3$-groups ($p \le 7$) | as stated | agrees |

### Discrepancies

None.

## 04-orders-2p-pq-and-p-squared.md

Checked: 35 claims in 31 units. Not CAS-checkable: 10 units:

- the theorems `twist-determines-the-group` and `twist-up-to-generator-change`. Their consequence for $pq$ is swept under `order-pq`.
- 7 proofs;
- Exercise 2 (fill-step).

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| twist-congruence part 4 | $\#\{t : t^p \equiv 1 \bmod q\}$ is $p$ if $p \mid q - 1$, else 1 | sweep primes $< 200$ | agrees |
| order-pq, order-2p | 2 groups if $p \mid q-1$ else 1 ($pq \le 2000$); order $2p$ gives $C_{2p}$, $D_p$ ($p \le 97$) | sweeps | agrees |
| eg-affine-model, eg-order-9/10/14/15/21, eg-orders-22-25-26 | orders, IdGroups, order statistics, twists | as stated | agrees |
| false statements | gnu at 15, 33, 35, 51, 21, 39; $\Gamma_t$ orders $[3,21,21,3,21,3,3]$; $S_3$ witness; $V_4$ | as stated | agrees |
| Ex 1, 3–10, 12, 13, 15 | lists at 22..57; $t^3 \equiv 1 \pmod{13}$: $\{1, 3, 9\}$, 13 elements $b'$; $C_7 \rtimes C_3$ first in $S_7$; normalisers of order 20, 42, 110; gnu$(n) = 1 \iff \gcd(n, \varphi(n)) = 1$ ($n \le 1000$) | as stated | agrees |
| Ex 11, 14, 16 | non-abelian groups of order $pq \le 300$: $\lvert Z \rvert = 1$, $n_p = q$, $(q-1)/p + p$ classes, $\lvert\mathrm{Aut}\rvert = q(q-1)$ | sweep | agrees |

### Discrepancies

None.

## 05-five-groups-of-order-12.md

Checked: 34 claims in 25 units. Not CAS-checkable: 5 units:

- 4 proofs;
- Exercise 8 (order-lines).

`false-s3-times-c2-is-new` is covered by `eg-s3-times-c2-is-d6`.

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| pair | $D_6$: $b a b^{-1} = a^{-1}$, 7 involutions; the complex-matrix model of $\mathrm{Dic}_3$ | [12,4]; [12,1], one involution | agrees |
| dic3-two-presentations | both presentations have order 12 and are $\mathrm{Dic}_3$; the maps between them are inverse isomorphisms | as stated | agrees |
| eg-five-groups-of-order-12, eg-dic3-data, order-12-five-distinct | every row: order statistics, centre, Sylow subgroups, subgroups of order 6, normal subgroups | as stated | agrees |
| eg-twist-3-4, false-twist-4-3, false-quotient-by-centre-separates, false-inverted-cyclic-is-dihedral | $T_t$ orders 4, 12, 12; $\langle x, y \mid x^4, y^3, yxy^{-1} = x^3 \rangle$ has order 6; $D_6/Z \cong \mathrm{Dic}_3/Z$ | as stated | agrees |
| Ex 1–7, 9–15 | $\lvert\mathrm{Aut}(\mathrm{Dic}_3)\rvert = 12$, 6 inner; $\mathrm{Dic}_3$ first in $S_7$; derived subgroups; $\mathrm{Dic}_n$ splits as $C_n \rtimes C_4$ exactly for odd $n$ ($n \le 8$) | as stated | agrees |

### Discrepancies

None.

## 06-order-12-completeness.md

Checked: 32 claims in 27 units. Not CAS-checkable: 11 units:

- the theorem `split-data-determine-group`;
- 7 proofs. The 3-cycles-are-squares fact is checked under `s4-index-two-is-a4`.
- Exercises 2, 7 and 9.

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| pair | $A_4$: $n_3 = 4$, $n_2 = 1$; $D_6$: the three $P_i$, none normal | as stated | agrees |
| dihedral-from-inverting-involution | sweep $n = 3..30$ | true | agrees |
| s4-index-two-is-a4, order-12-normal-sylow, order-12 | $A_4$ is the only subgroup of order 12 in $S_4$; $(n_3, n_2)$ table; $n_3 = 4 \Rightarrow A_4$ | as stated | agrees |
| eg-order-12-case-tree, eg-three-kernels-one-group, eg-a4-as-v4-by-c3, eg-upper-triangular-f3 | all rows; the three $V_4$-actions all give $D_6$; $B \cong D_6$ | as stated | agrees |
| five false statements | $A_4$; no group with $n_3 = 4$, $n_2 = 3$; $S_5$ has order-12 subgroups $A_4$ and $D_6$; $C_{12}$ and $\mathrm{Dic}_3$ share parts | as stated | agrees |
| Ex 1, 3–6, 8, 10–16 | Ex 11: (a) [12,2], (b) [12,5], (d) [12,4], (e) [12,1], (f) [12,3]; Ex 13: $C_4 \rtimes C_3 = C_{12}$, $V_4 \rtimes C_3 \in \{C_6 \times C_2, A_4\}$; order 20 and 28 tables; gnu(4$p$) 5 or 4 by $p \bmod 4$ ($5 \le p \le 250$) | as stated | agrees (Ex 11(c) geometry not modelled) |

### Discrepancies

None.

## 07-list-up-to-15.md

Checked: 59 claims in 28 units. Not CAS-checkable: 5 units:

- 4 proofs;
- Exercise 12 (order-lines). Its count of 8 elements of order 3 in $A_4$ is checked under `eg-recognise-from-order-statistics`.

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| order-up-to-15, eg-table-up-to-15 | gnu(1..15), total 28; every row: order statistics, centre, class equation | as stated | agrees |
| order-statistics-complete-up-to-15, solutions-of-x-to-the-d-in-abelian | no two groups of order $\le 15$ share order statistics; $s_d(G)$ divides $\lvert G \rvert$ (abelian, $\le 100$) | as stated | agrees |
| eg-recognise-from-order-statistics, -class-equation, -presentation | $A_4$ from 8 elements of order 3; $D_5$ from $1+2+2+5$; $\langle a, b \mid a^2, b^2, (ab)^5 \rangle$ is $D_5$ | as stated | agrees |
| false statements | equal class equations ($C_4$/$V_4$, $D_4$/$Q_8$, $D_6$/$\mathrm{Dic}_3$); $C_4 \rtimes C_4$ vs $C_2 \times Q_8$ (squares 3, 2); $\langle a, b \mid a^2, b^2 \rangle$ maps onto $D_n$ for $n = 3..12$ (infiniteness itself not checked) | as stated | agrees |
| Ex 1–11, 13–16 | Ex 2: 15 cyclic, 20 abelian, 8 non-abelian; Ex 5: 4 classes give $C_4, V_4, D_5, A_4$, 5 classes give $C_5, D_4, Q_8, D_7$; Ex 7: $\mathrm{Aut}(V_4) = S_3$, $\mathrm{Aut}(C_{15}) = C_4 \times C_2$, $\mathrm{Inn}(Q_8) = V_4$, $\mathrm{Inn}(D_6) = S_3$; Ex 8: $\mathrm{Aut}(S_3) = S_3$, $\mathrm{Aut}(D_4) = D_4$; Ex 15: squares 4, 3, 2 and subgroup counts | as stated | agrees |

### Discrepancies

None.

## 08-orders-4p-and-p-squared-q.md

Checked: 35 claims in 34 units. Not CAS-checkable: 12 units:

- the theorems `order-4p-by-twist` and `faithful-c4-on-cp-unique`;
- 9 proofs;
- Exercise 10 (fill-step).

`eg-models-of-order-4p` is covered by the `order-4p-distinct` table.

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| pair, f4p, dih-cp-cp | powers of 2 mod 5; $F_{20}$, $F_{52}$; $\mathrm{Dih}(C_3 \times C_3) = $ [18,4] | as stated | agrees |
| order-4p, order-4p-distinct | gnu(4$p$) = 5 or 4 by $p \bmod 4$, $n_p = 1$ ($p \le 250$); the table for $p = 3, 5, 7, 13$; the lists are complete at 20, 52, 68 | as stated | agrees |
| order-p-squared-q-scheme, false-larger-prime-normal | some Sylow subgroup is normal ($p^2 q \le 1000$); only [12,3] lacks a normal Sylow subgroup for the larger prime | as stated | agrees |
| order-18 table, eg-order-20, eg-order-28, eg-order-45-and-75, eg-order-75 | every row; the order-75 group has 50 elements of order 3, 24 of order 5, $n_3 = 25$ and trivial centre | as stated | agrees |
| five false statements | $A_4$; gnu 5 vs 4; $F_{20}$ has no element of order 10; trivial centres at 18; $D_4 \rtimes C_2 \cong D_4 \times C_2$ | as stated | agrees |
| Ex 1–9, 11–17 | Ex 2: T, F, T, T; Ex 3: $G_2 \cong G_8 \cong G_{15}$ = [136,12], $G_4$ = [136,3]; Ex 4: classes 8, 8, 5; Ex 12: 1, 1, 5, 5, 5; Ex 13: 3, 5, 13, 17, 29, 37, 41; Ex 16: 3 classes, 2 solutions, gnu(2$p^2$) = 5; Ex 17: $A_4$ and [75,2] | as stated | agrees |

### Discrepancies

None.

## 09-order-30.md

Checked: 27 claims in 25 units. Not CAS-checkable: 5 units:

- 4 proofs;
- Exercise 10 (fill-step).

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| pair | twists 14 ($D_{15}$) and 11 ($C_5 \times S_3$); $t^2 \equiv 1 \pmod{15}$: 1, 4, 11, 14; the Case 2 permutation model is [30,1] | as stated | agrees |
| twice-odd-index-two, twice-odd-with-cyclic-half | sweep $2m = 6..398$: one subgroup of index 2, equal to the set of odd-order elements; $2^k$ groups with a cyclic half, twists = solutions; centre $m_1$, $m_2$ involutions, type $C_{m_1} \times D_{m_2}$; list complete iff all groups of order $m$ are cyclic. The bijection $t \mapsto (m_1, m_2)$ holds for odd $m \le 999$ | all true | agrees |
| order-30, eg-four-groups-of-order-30 | 4 groups; twists 1, 14, 11, 4; centres 30, 1, 5, 3; involutions 1, 15, 3, 5; classes 30, 9, 15, 12; orders 6/10/30: 2/4/8, 0/0/0, 0/12/0, 10/0/0; 2, 4, 8 elements of orders 3, 5, 15 in each | identical | agrees |
| eg-orders-66-and-70 | twists 1, 10, 23, 32 and 1, 6, 29, 34; centres 66, 3, 11, 1 and 70, 5, 7, 1; involutions 1, 11, 3, 33 and 1, 7, 5, 35 | identical | agrees |
| eg-order-42-outline | 6 groups; twists 1, 8, 13, 20; centres 42, 7, 3, 1, 2, 1; 7 involutions in $F_{42}$ ($x \mapsto -x + v$), 21 in $D_{21}$ | identical | agrees |
| four false statements | $C_6 \times C_3$ is the smallest witness (with $S_3 \times C_3$ and $\mathrm{Dih}(C_3 \times C_3)$); $A_4$ is the smallest witness for $4m$; $S_3$; centres 5 and 3 | as stated | agrees |
| Ex 1 | $t = 14, 11, 4$; groups [30,3], [30,1], [30,2]; $S_8$ has no element of order 30 | as stated | agrees |
| Ex 2, 3, 4, 5, 8 | F, F, T (24 elements of order 35 in all four); T, F, F, T (sweep $2m \le 198$); T, F, F; $n_3 = 1$ in all four; F, F, T | as stated | agrees |
| Ex 6, 7 | order 130: centres 130, 13, 5, 1; order 210: 8 groups, centres 210, 35, 21, 15, 7, 5, 3, 1; solutions mod 45 and 63; the named groups have twists 19, 26 and 8, 55; $C_3 \times C_{30}$ is not on the list | as stated | agrees |
| Ex 9, 11, 12, 13(b), 14, 15 | line A's 4-cycle; sweep $4m \le 300$; smallest pair at 18; subgroups of orders 6 and 10 (1/5/1/5 and 1/3/3/1, normal as stated); $D_{15}$; $D_9$, $\mathrm{Dih}(C_3 \times C_3)$; one class of involutions (sweep $2m \le 398$); $V_4$ and $D_6$ fail; 6 groups of order 42 | as stated | agrees |

### Discrepancies

None.

## 10-orders-16-to-31-and-counting.md

Checked: 28 claims in 28 units. Not CAS-checkable: 8 units:

- 7 proofs. Their concrete numbers (the product rule of $H_3$, $t^3 \equiv 1 \pmod 9$ giving $1, 4, 7$, $84 \equiv 3 \pmod 9$, the assembly 36 + 14 + 15) are recomputed under the theorem lines.
- Exercise 3 (fill-step). GAP prints a line for it, but the identity holds by the definition of $\varphi$, so the line cannot fail and is not counted.

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| pair | cubes mod 5; 5 abelian groups of order 16; involutions 9 and 1; gnu 1, 14, 1, 5, 51; 7 abelian groups of order 32 | as stated | agrees |
| order-27, eg-order-27-invariants | product rule of $H_3$; 5 groups; exponents 3, 9; centres of order 3 with quotient $C_3 \times C_3$; every table entry | as stated | agrees |
| cyclic-orders | gnu$(n) = 1 \iff \gcd(n, \varphi(n)) = 1$ for $n \le 1999$ where countable; conditions 2 and 3 agree for $n \le 20000$ | true | agrees |
| gnu-doubling | gnu(n) ≤ gnu(nm) for $nm \le 1000$; $G \mapsto G \times C_m$ injective ($n \le 32$, $m \le 4$) | true | agrees |
| orders-16-to-31, eg-table-16-to-31 | gnu(16..31); sums 65, 93, 36; every group of order 2..59 has a normal subgroup of prime index; the named lists are complete and distinct | identical | agrees |
| eg-order-16-families, eg-order-24-families | the 14 and 15 models are distinct and exhaustive; six have an element of order 8; families 3 and 4 indecomposable; $C_4 \circ D_4$ facts; kernel $V_4$; cyclic kernel gives $D_{12}$; 15 distinct order statistics at order 24 | as stated | agrees |
| eg-why-powers-of-two | 257; 117; 151; 15 primes; partitions 1, 2, 3, 5, 7; gnu($2^k$) 1, 2, 5, 14, 51 | identical | agrees (growth rate not checkable) |
| four false statements | composite $n \le 50$ with one group: 15, 33, 35; $H_3$ is the smallest non-abelian group of exponent 3; complements in $H_3$ and $C_9 \rtimes C_3$; 13 and 4 subgroups of order 3; the $p$-th power map is a homomorphism ($p = 3, 5, 7$); orders 4, 9, 45 | as stated | agrees |
| Ex 1, 2, 4–9 | 4, 3, 2, 5, 2 abelian groups; 9, 1, 7 involutions; gnu(561) = 1, gnu(2015) = 2; Ex 5 pair (squares 2 vs 3); nineteen $n$; Sylow 3-subgroup of $GL_3(\mathbb{F}_3)$ is $H_3$ (order 11232); gnu(15), gnu(30) = 1, 4 | as stated | agrees |
| Ex 10, 11, 12, 13, 14, 15 | Ex 10 arithmetic; gnu(2n) ≥ gnu(n) + 1 (odd $n \le 499$); six groups of order 32 with an element of order 16, involutions 17, 9, 3, 1; the Ex 14 table and the order-50 classes 3 and 2; $G(\beta)$ gives $C_4 \times C_2$, $D_4$, $Q_8$, $C_2^3$, and at order 16 exactly the 8 groups of exponent dividing 4 | as stated | agrees |

On Exercise 5: GAP finds a second pair of order-16 groups with the same order statistics and centre order, [16,3] and [16,13] ($C_4 \circ D_4$). The exercise asks for one pair, so this is not a discrepancy.

### Discrepancies

None.

## 11-simple-groups-up-to-200.md

Checked: 25 claims in 24 units. Not CAS-checkable: 6 units:

- the definition `order-sieve`. Its four tests are computed under `eg-sieve-table`.
- 5 proofs. Their numbers are recomputed under the theorem lines:
  - the 144 five-cycles and 225 odd-order elements of $A_6$;
  - $A_6$ has no subgroup of index 2, 3 or 4;
  - 174 elements at order 105 and 164 at order 132;
  - the multiples of 9 dividing 180 and 144.

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| pair | $n_7 = 1$ at 84; $n_3 \in \{1, 4\}$ at 72; $S_4 \times C_3$ has $n_3 = 4$ and kernel of order 3 | as stated | agrees |
| simple-order-filters | every non-abelian simple group of order $\le 1000$ (512, 768 skipped) has $n_p > 1$ and $n \mid n_p!/2$; their orders are 60, 168, 360, 504, 660 | true | agrees |
| eg-sieve-table | counts 1, 46, 14, 49, 71, 11, 8; the T3 and T4 lists; survivors 56, 60, 105, 120, 132, 144, 168, 180; every row of values left | identical | agrees |
| simple-up-to-200, no-simple-of-order-120, no-simple-of-order-180, eg-order-144 | the simple groups of order 60..200 are [60,5] and [168,42], one each; no simple group at 105, 120, 132, 144, 180 | as stated | agrees |
| eg-order-168-sylow-numbers | $\langle x + 1, 2x, -1/x \rangle$ has order 168 and is simple; $n_7, n_3, n_2 = 8, 28, 21$; element orders $1{:}1, 2{:}21, 3{:}56, 4{:}42, 7{:}48$; the matrices have determinant 1 | identical | agrees |
| four false statements | 12 is the smallest unforced order; 56 passes, with $8!/2$ and $7!/2$ divisible by 56; $\mathrm{PSL}_2(\mathbb{F}_7)$; survivors not divisible by 5: 132, 144, 168; $C_5$, $C_2$ | as stated | agrees |
| Ex 1–11 | forced primes; Sylow 2-subgroups at 56 meet (step 5); 144 − 128 = 16; F, F, T; index 5 gives $A_5$; Ex 6 lines B and H false ($280 \mid 8!/2$); $A_5 \times C_3$: 5, 10, 6, kernel 3; T; T; 28 subgroups of order 3, each normalising 2 Sylow 7-subgroups; $F \times C_3$ and $\Gamma$ with $n_7 = 8$, $n_3 = 1$ or 28, $n_2 = 1$ | as stated | agrees |
| Ex 12 | survivors 240, 252 with their values; 261..360: 264, 280, 288, 315, 336, 351, 360; no simple group at 240 or 252 | identical | agrees |

### Discrepancies

None.
