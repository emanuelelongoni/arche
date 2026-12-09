# sylow: findings

Cluster: `lessons/groups/sylow/`, lessons 01 to 10. The GAP code is `sylow.g` in this directory; run it with `timeout 900 gap -q sylow.g < /dev/null`. The last full run exited with code 0 and printed no error. It used 411 s of CPU time; its wall time was 13 min 52 s because the machine was shared (load about 8 on 4 cores), so on an idle machine it takes about 7 minutes. While GAP reads the file it prints some "Unbound global variable" syntax warnings. They come from variables that are bound by a loop before the line runs, and they do no harm.

**Summary.** No discrepancy was found in any of the ten lessons. No `checks/*.py` script disagrees with its lesson on any value compared. Every value GAP printed agrees with the lesson text once the lesson's own conventions are applied.

**How to read the counts.**

- *Claims* is the number of check lines GAP prints for the lesson. Each line was compared with the text by hand.
  - The checks of `find-flaw`, `fill-step`, `order-lines` and two `true-false` exercises (lesson 02 Ex 5, 7, 13; lesson 03 Ex 7; lesson 04 Ex 2, 7, 11; lesson 05 Ex 7, 9; lesson 07 Ex 3, 10) sit in a separate block at the end of `sylow.g`, headed `extra`. Their lines carry the full unit id and are counted under their lesson.
  - Many lines carry several values, and a sweep line stands for many groups, so this is a lower bound on the values compared.
- *Units* counts the units with at least one value that GAP recomputed. A theorem counts here only if it was swept over small groups.
- *Not CAS-checkable* counts these units:
  - definitions;
  - all proofs (their concrete numbers were recomputed under the theorem, example or exercise they serve);
  - `prove` exercises with no concrete computation, and `fill-step` or `order-lines` exercises whose point is a logical step;
  - units about infinite groups.
- *Not swept* counts general theorems that are finite and decidable but for which `sylow.g` has no sweep of their own. Most of them are used inside other sweeps.
- For an `explore` exercise, and for a `prove` exercise with a concrete part, only the concrete values were recomputed.

**Unit ids.** Unit ids are shortened in the tables:

- `false-x`, `eg-x` and a theorem name `t` stand for `grp.sylow.false-x`, `grp.sylow.eg-x` and `grp.sylow.t` (lesson 06 has one theorem in `grp.classification`, lessons 08 to 10 some in `grp.classification` and `grp.simple`);
- `Ex n` stands for the lesson's exercise `n`;
- `pair` is the lesson's pair unit.

**Conventions, as in `README.md`.**

- The lessons define a Sylow $p$-subgroup as a maximal $p$-subgroup. `MaxPSubs` computes these from the full subgroup lattice, without Sylow's theorems, where the lesson's point depends on it (lesson 01).
- Lessons compose permutations right to left, so the lesson's product $xy$ is GAP's `y*x`; the helper is `LP(x, y)`. The lesson's $g x g^{-1}$ of permutations is GAP's `x^g` (`LConj(g, x)`). For matrices and finitely presented groups there is no order to reverse: the lesson's $g x g^{-1}$ is computed as `g*x*g^-1` (lesson 02 Ex 10(c), lesson 05 `eg-gl2-f3`, the presentations $G(m,n,t)$ of lesson 06).
- The lesson's $D_n$ has order $2n$ and is GAP's `DihedralGroup(IsPermGroup, 2*n)` (`Dih(n)`).
- $n_p(G)$ is computed as $[G : N_G(P)]$ (`np`). The "allowed" values of $n_p$ for an order $n$ are the divisors of the $p'$-part of $n$ that are $1 \bmod p$ (`Allowed`), and "forced at $p$" means that list is $\{1\}$.
- Affine groups $x \mapsto ax + b$ over $\mathbb{F}_q$ are built as permutation groups (`AffGrp`). $\mathrm{GL}_3(\mathbb{F}_2)$ is built as permutations of the 7 non-zero column vectors, vector $(x_1,x_2,x_3)$ numbered $x_1 + 2x_2 + 4x_3$, so that the lesson's matrices $A$ and $B$ can be compared cycle by cycle.

**Sweeps.** A sweep over `AllSmallGroups` is evidence for a general statement, not a proof of it. The range of each sweep is given in its lesson's table. Orders 64, 96, 128, 192, 256 and 384 are skipped in some sweeps to keep the run short; each skip is printed on the line it affects.

**Script disagreements.** The 10 `checks/*.py` scripts were read only after the claims had been taken. All of them run and pass, each in under a minute.

- Their literal expected values were compared with the GAP output, for example the element censuses in lesson 08 and the table of orders below 60 in lesson 09 (58 rows, compared by script with GAP's values: no mismatch).
- The lessons' descriptions of what each script checks were compared with the script source. Examples: lesson 01, $k \le 16$; lesson 03, $D_{10}$, $D_{36}$ and $D_{136}$; lesson 05, 315 for $n = 7, 8$; lesson 09, Exercise 14 to $n < 3000$, the list of Exercise 17, parities for $p \le 13$, the bound $m < 60$; lesson 10, $K$ transitive with point stabilisers of order 10, the normal closure, the 168 matrices.
- No disagreement was found.

**Not checked, with reasons.**

- **Lesson 09, `eg-orders-324-3393-4095`, orders 3393 and 4095.** The SmallGroups library installed here has no groups of these orders, so only the arithmetic (allowed $n_p$, the factorial and counting tests) was recomputed, not the claims about the groups themselves.
- **Range cuts for run time.** No computation was dropped for running too long, but some sweeps were cut to keep the run near 10 minutes:
  - lesson 03, Exercise 15(b) (Burnside), orders 1 to 60;
  - lesson 09, `prime-power-factorial-test`, $n \le 100$ without 64 and 96; `sylow-intersection-normaliser`, $n \le 60$;
  - lesson 08, `elements-of-order-p` part 3 and the no-room lemma, $n \le 100$ without 64 and 96.

## 01-sylow-subgroups.md

Checked: 31 claims in 20 units. Not CAS-checkable: 13 units (the definition, 7 proofs, `prove` exercises 9, 10 and 16, the logical fill-step Ex 13, and `false-maximal-p-subgroups-in-infinite-groups`). Not swept: the 5 theorems (Ex 18 and Ex 19 sweep parts of `p-core` and `normal-iff-unique`).

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| pair-s3-and-a4 | maximal 2- and 3-subgroups of $S_3$ and $A_4$ (from the subgroup lattice), which are normal; $A_4$ has 3 elements of order 2 and 8 of order 3; $(1\,3)(1\,2)(1\,3)^{-1} = (2\,3)$ | $S_3$: three of order 2, one of order 3 (normal); $A_4$: one of order 4 (normal), four of order 3; $(2,3)$ | agrees |
| eg-s3-and-a4 | $O_2, O_3$ of $S_3$ and $A_4$ have orders 1, 3, 4, 1 | 1, 3, 4, 1 | agrees |
| false-p-elements-generate-a-p-group | $\langle(1\,2),(1\,3)\rangle = S_3$; $(1\,2)(1\,3) = (1\,3\,2)$; $H\langle a\rangle$ has 4 elements | 6; $(1,3,2)$; 4 | agrees |
| false-normal-p-subgroup-holds-every-p-element | $C_4$, $N = \langle g^2\rangle$: normal, $g \notin N$ | agrees | agrees |
| false-maximal-means-largest | maximal abelian subgroups of $S_3$ have orders 2 and 3 | three of order 2, one of order 3 | agrees |
| Ex 1, 2, 3, 4, 5, 6, 7, 8 | answers; Ex 2 $n_3(S_4), n_3(S_5), n_5(S_5) = 4, 10, 6$; Ex 3(b), Ex 6 smallest order 8; Ex 5 $D_6$: $n_2 = 3$, $n_3 = 1$; Ex 8 smallest witnesses $S_3$ ($p=2$) and $A_4$ ($p=3$), searched to order 12 | recomputed | agrees |
| Ex 11, 12 | products and conjugates of permutations, e.g. $(1\,2\,3)(1\,2)(3\,4)(1\,2\,3)^{-1} = (1\,4)(2\,3)$ | recomputed with `LP`, `LConj` | agrees |
| Ex 14, 15, 17 | $\mathrm{Syl}_3(A_4) = \mathrm{Syl}_3(S_4)$; $O_2(D_k)$ formula, $k = 2..60$; $O_2(D_3..D_6)$ = 1, 8, 1, 2 | recomputed | agrees |
| Ex 18, 19 | sweeps: $O_p(N) = O_p(G) \cap N$ and $O_p(G/O_p(G)) = 1$, orders 1 to 40 (3670 cases); all $n_p = 1$ iff nilpotent, orders 1 to 100 | no failure | agrees |

### Discrepancies

None. No discrepancy was found in 31 claims.

## 02-existence.md

Checked: 41 claims in 25 units. Not CAS-checkable: 15 units (9 proofs, `prove` exercises 14 to 17, and the logical steps of Ex 8 and Ex 9). Not swept: `stabiliser-of-a-subset`, `existence`, `prime-power-subgroups` (Ex 19 and 20 sweep a count related to the last).

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| pair-subsets-of-s3-and-c6 | orbit sizes and stabilisers of subsets of size 3 of $S_3$ and size 2 of $C_6$ | $2 + 6+6+6$ with stabiliser $A_3$; $3 + 6+6$ | agrees |
| binomial-congruence | $\binom{p^n m}{p^k} \equiv p^{n-k} m \pmod{p^{n-k+1}}$ and the exact power of $p$ when $p \nmid m$; $p \le 7$, $n \le 4$, $m \le 25$, $k \le n$ | no failure | agrees |
| sylow-descends-to-subgroup | sweep over subgroup classes, orders 1 to 40 | no failure | agrees |
| eg-subsets-of-s4, eg-class-equation-steps, eg-descent-in-s4 | $\binom{24}{3} = 2024 \equiv 2$; 4 orbits of size 8 and 83 of size 24; class sizes of $A_4$; $D_4 \times C_3$ steps; orbits of $H$ on the cosets of $P$ in $S_4$ | recomputed | agrees |
| all 5 false statements | witnesses meet the hypotheses and fail the conclusion (e.g. $V_4$, $A_4$, $D_6$ lack elements of order $p^n$; $S = \lbrace(1\,3),(1\,3\,2)\rbrace$ has stabiliser $\langle(1\,2)\rangle$; $\binom{12}{6} \equiv 0 \bmod 6$) | recomputed | agrees |
| Ex 1, 2, 3, 4, 6, 10, 11, 12, 18, 20 | answers; Ex 4(b) order 360: only 2, 3, 5 forced as element orders; Ex 6 orbit sizes $[3,1],[6,6],[12,38]$; Ex 10 $\mathrm{GL}_3(\mathbb{F}_2)$, $|U| = 8$, 21 cosets; Ex 11 order 200 (52 groups); Ex 20: 7, 7, 4, 4 | recomputed | agrees |
| Ex 19 | number of subgroups of order $p^k$ is $1 \bmod p$, orders 1 to 60 | no failure | agrees |
| Ex 5 (fill-step) | $\binom{p^n m}{p^n} \equiv m \pmod p$, $p \le 7$, $n \le 4$, $m \le 60$ | no failure | agrees |
| Ex 7, Ex 13 (find-flaw) | $(1\,3)X = \lbrace(1\,3),(1\,2\,3)\rbrace$, $(1\,2\,3)(1\,3) = (2\,3) \notin X$; stabiliser of $\lbrace(1\,3),(1\,3\,2)\rbrace$ is $\lbrace e,(1\,2)\rbrace$, $(1\,2)(1\,3) = (1\,3\,2)$ | recomputed with `LP` | agrees |

### Discrepancies

None. No discrepancy was found in 41 claims.

## 03-conjugacy-and-counting.md

Checked: 50 claims in 21 units. Not CAS-checkable: 23 units (14 proofs, `prove` exercises 9 to 13 and 19, the logical steps of Ex 5 and Ex 6, and `false-conjugacy-in-infinite-groups`). Not swept as such: the 7 theorems (the sweeps of Ex 4, 14, 15 and 16 cover consequences of them).

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| pair-one-sylow-conjugating-the-others | orbits of one Sylow subgroup on the others in $S_3$ and $A_4$: $[1,2]$, $[1,3]$; $gP_ig^{-1} = P_{g(i)}$ | recomputed | agrees |
| eg-sylow-subgroups-of-s4, eg-order-twenty, eg-higher-power-congruence | $\mathrm{Syl}_2(S_4) = \lbrace D_a, D_b, D_c\rbrace$, pairwise meets $V$; $n_3 = 4$; the fixed-coset table; $n_5 = 1$ for all 5 groups of order 20, $n_2$ of $D_{10}$ and $F_{20}$ is 5; $A_5$ $p=2$ and $A_6$ $p=3$ intersections trivial, $n_3(A_6) = 10 \equiv 1 \bmod 9$ | recomputed | agrees |
| 6 false statements | witnesses: $V_4$ and the $V$/$W$ pair in $S_4$; $\langle s\rangle$ in $D_4$ has 2 conjugates; $V_4$, $R$, $T$; $D_{10}, D_{36}, D_{136}, D_{528}$ for $j = 2..5$; no allowed value missing below 30 and the order-30 table; $D_4$ and $A_4$ for prime powers | recomputed | agrees |
| Ex 1, 2, 3, 4, 8, 17, 18 | answers; Ex 2 $A_5$: 15, 20, 24 elements of orders 2, 3, 5, $(n_5,n_3,n_2) = (6,10,5)$, orbit lists; Ex 3 allowed lists for 40, 56, 105; Ex 8 $n_3(A_4) = 4$, $n_2(D_7) = 7$, $n_3 = 7$ at 21, no group of order $\le 200$ with $n_p = 2$; Ex 17 orbits $[1,2,2,4]$; Ex 18 the realised $n_3$ values | recomputed | agrees |
| Ex 4(a),(b), 14, 15(b), 16(a) | sweeps: orders 1 to 60, 1 to 60, 1 to 60 (Burnside, 431 abelian Sylows), 1 to 100 | no failure | agrees |
| Ex 7 (find-flaw) | in $V_4$ the 3 subgroups of order 2 have normaliser $V_4$ and lie in 3 conjugacy classes | recomputed | agrees |

### Discrepancies

None. No discrepancy was found in 50 claims.

## 04-normalisers-and-inheritance.md

Checked: 30 claims in 32 units. Not CAS-checkable: 20 units (15 proofs, `prove` exercises 5, 14 and 16, the logical steps of Ex 12 and Ex 13). Not swept: `sylow-of-direct-product`, `all-sylow-normal`.

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| pair-frattini-in-s4-and-d6 | $N_{S_4}(\langle(1\,2\,3)\rangle)$ = stabiliser of 4, order 6; $N_{A_4}(P) = P$; $(3\,4)P(3\,4) = \langle(1\,2\,4)\rangle$; $D_6$ case | recomputed | agrees |
| 8 theorems | `sylow-of-subgroup`, `sylow-of-quotient`, `generated-by-sylow`, `frattini-argument`, `normaliser-self-normalising`, `self-normalising-sylow`, `sylow-of-normal-subgroup`, `normal-sylow-of-normal-subgroup`: sweep over all $(G, N, p)$, orders 2 to 36 (3289 cases) | no failure | agrees |
| eg-inheritance-in-s4, eg-self-normalising-or-not | the four rows of the inheritance table; $[|S|, |N(S)|, n_2, [G:S]]$ for $S_3, A_4, S_4, A_5$; $N_{A_5}(V) = A_4$ | recomputed | agrees |
| 6 false statements | $S_3$ intersection with $|PH| = 4$; $n_p(H) \nmid n_p(G)$ in $A_5$ (and the order-60 sweep finds only $A_5$); Frattini for $\langle(1\,2)(3\,4)\rangle$ in $A_4$; $N_{S_3}(\langle(1\,2)\rangle)$; $D_4$ normal-in-normal; $S_4$, $V$, $\langle(1\,2)\rangle$ | recomputed | agrees |
| Ex 1, 3, 4, 6, 8, 9, 10, 17, 19, 20 | answers; Ex 4 exactly $p = 2$ self-normalising in $D_n$, $n \le 40$; Ex 17 two groups of order 45; Ex 19 table; Ex 20 sizes | recomputed | agrees |
| Ex 15, 18 | inside the theorem sweep, orders 2 to 36 | no failure | agrees |
| Ex 2 (true-false, False) | witness $S_4$, $N = A_4$, $p = 3$: $\langle(1\,2\,3)\rangle \le A_4$ is Sylow in $S_4$; $|S_4/A_4| = 2$, $n_3 = 1$ | recomputed | agrees |
| Ex 7 (true-false, True) | no group of order 2 to 200 (64, 128, 192 skipped) with $N_G(P)$ normal and $P$ not normal | none | agrees |
| Ex 11 (find-flaw) | $S_3$, $P = \langle(1\,2)\rangle$, $H = \langle(1\,3)\rangle$: $|PH| = 4$, $P \cap H = 1$ | recomputed | agrees |

### Discrepancies

None. No discrepancy was found in 30 claims.

## 05-sylow-in-concrete-groups.md

Checked: 38 claims in 27 units. Not CAS-checkable: 11 units (8 proofs, `prove` exercises 11, 12 and 15).

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| pair-squares-and-lines, eg-gl2-f3 | the three square groups are $\mathrm{Syl}_2(S_4)$, self-normalising; $|\mathrm{GL}_2(\mathbb{F}_3)| = 48$, $n_3 = 4$, $N(U) = B$ of order 12; action on lines with kernel $\pm I$; Sylow 2 of order 16, semidihedral (`IdGroup` [16,8]) | recomputed | agrees |
| eg-a5 | normalisers of $V$, $\langle(1\,2\,3)\rangle$, $\langle c\rangle$; the conjugates printed in the text; every non-identity element in exactly one Sylow subgroup | recomputed | agrees |
| 4 theorems | `sylow-of-sn` (Legendre, $p \le 11$, $n \le 300$; $|W_k|$; block construction $n \le 20$); `sylow-of-sp` ($p \le 11$; Wilson for $p < 200$); `sylow-of-gl` (nine $(n,q)$); `sylow-of-dihedral` ($n \le 60$) | no failure | agrees |
| 4 false statements | Sylow 2 of $\mathrm{GL}_2(\mathbb{F}_3)$ has order 16; Sylow 2 of $S_n$ dihedral only for $n = 4, 5$; $p^p$ against $p+1$; $(n-1)!/\varphi(n) \bmod n$ for $n \le 8$ | recomputed | agrees |
| Ex 1, 2, 3, 4, 5, 6, 8, 10, 13, 14, 16, 17, 18, 19 | answers; Ex 1 $v_p(10!) = 8,4,2,1$, $v_2, v_3$ of $100!$ = 97, 48; Ex 2 $S_5$: 15, 10, 6 with normalisers 8, 12, 20; Ex 3 $n_7(S_7) = 120$; Ex 4 168, 8, 21, 8; Ex 13 $n_2(A_6) = 45$; Ex 16 element counts of $W_2$ | recomputed | agrees |
| Ex 7 (order-lines) | $n_p(S_p) = (p-2)!$, $|N(P)| = p(p-1)$, $(p-1)!$ elements of order $p$, for $p = 2, 3, 5, 7$; line G fails for $p \ge 3$ | recomputed | agrees |
| Ex 9 (fill-step) | $\sum_i \lfloor n/p^i\rfloor = (n - s_p(n))/(p-1)$, $p \le 11$, $n \le 3000$ | no failure | agrees |

### Discrepancies

None. No discrepancy was found in 38 claims.

## 06-order-pq.md

Checked: 27 claims in 28 units. Not CAS-checkable: 15 units (11 proofs, `prove` exercises 7, 16 and 17, the logical order of Ex 9). Not swept: `order-pq-relation`, `affine-group-of-order-pq` (both are used by the sweep, which builds $\mathrm{Aff}_p(q)$ and the relation).

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| pair-order-15-and-order-21 | one group of order 15; $\mathrm{Aff}_3(7)$ has 14 elements of order 3 and 6 of order 7, $n_3 = 7$; roots of $c^3 = 1$ mod 5 and mod 7 | recomputed | agrees |
| 5 theorems | `order-pq-structure` parts 1, 3, 4, `nonabelian-order-pq-is-affine`, `order-pq-presentation`, `order-pq` (number of groups), sweep over all $pq \le 200$; `roots-of-one-mod-q`, $p \le 7$, $q \le 60$ | no failure | agrees |
| eg-affine-maps, eg-order-2q-dihedral, eg-orders-with-one-group | $\beta\alpha\beta^{-1} = \alpha^2$ (lesson composition); $\mathrm{Aff}_2(q) = D_q$; lists of $pq$ with one and two groups | recomputed | agrees |
| 6 false statements | $|G(5,2,2)| = 2$, $|G(7,3,3)| = 3$; $G(7,3,2) \cong G(7,3,4)$; $G(5,4,t)$ centres 2, 1, 1; $G(8,2,t)$ involution counts 9, 5, 3; $V_4$; $C_6$ | recomputed | agrees |
| Ex 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15 | answers; Ex 3: 14 subgroups; Ex 6: 21, 27, 39; Ex 11: $k = 3$; Ex 14(a): 21, 3, 6, 30, 24, 40 | recomputed | agrees |

### Discrepancies

None. No discrepancy was found in 27 claims.

## 07-forcing-a-normal-sylow.md

Checked: 28 claims in 32 units. Not CAS-checkable: 9 units (the definition and 8 proofs). Not swept: `normal-subgroup-toolkit`.

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| pair-order-15-and-order-12 | 15 forced at 3 and 5, 12 at no prime; $n_3(A_4) = 4$, $n_2(D_6) = 3$ | recomputed | agrees |
| 5 theorems | `forced-means-normal`, `index-below-p`, `order-p-times-q-power` ($n \le 200$, 128 skipped); `normal-core-of-a-sylow`, `sylow-count-factorial` ($n \le 100$, 64 skipped) | no failure | agrees |
| 5 examples | 75: $n_3 \in \lbrace 1, 25\rbrace$; 85 cyclic; 9982 forced at 7, 23, 31; unforced orders: 569 up to 10000, 568 below; 561 cyclic | recomputed | agrees |
| 5 false statements | order-30 table; smallest witnesses at 12 | recomputed | agrees |
| Ex 1 to 16 | answers; Ex 4 sweep $n \le 2000$; Ex 5 $n_5 \in \lbrace 1, 16\rbrace$; Ex 6 $n_3 = 25$; Ex 11 core orders 9, 27; Ex 15: 12, then 24 ($S_4$); Ex 16 sweep $p^aq^b \le 300$; Ex 3 no $p < q < 200$ with $p \equiv 1 \bmod q$; Ex 10 line C fails at $m = 4$, $p = 7$ | recomputed | agrees |

### Discrepancies

None. No discrepancy was found in 28 claims.

## 08-counting-elements.md

Checked: 45 claims in 32 units. Not CAS-checkable: 11 units (11 proofs).

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| pair-order-56-and-order-30 | $(n_2,n_7)$ over order 56 in $\lbrace(1,1),(1,8),(7,1)\rbrace$; order 30 has $n_3 = n_5 = 1$ | recomputed | agrees |
| 7 theorems | `elements-of-order-p` and `no-room-for-a-second-sylow` ($n \le 100$, 64 and 96 skipped); `order-p2q` (57 orders up to 500); `mersenne-order` (orders 12, 56; 992 by construction); `order-pqr` (135 orders up to 1000); `order-30`; `order-12` | no failure | agrees |
| eg-order-56-both-ways, eg-sylow-numbers-of-orders-12-and-30 | $\mathrm{AGL}_1(8)$ census 1, 7, 48; the tables for orders 12 and 30 | recomputed | agrees |
| 4 false statements | $S_4$: 15 non-trivial elements of 2-power order; $\mathrm{AGL}_1(7)$: $n_3 = n_2 = 7$, census 1, 7, 14, 14, 6; $D_{15}$ normal subgroup orders; $\mathrm{SL}(2,3)$ and $A_4 \times C_2$ with $n_3 = 4$, kernel central of order 2 | recomputed | agrees |
| Ex 1 to 18 | answers; Ex 12 order 351; Ex 13 order 132; Ex 15 sweep $p^aq \le 500$ (384 skipped), every group of order 112 has a normal Sylow subgroup; Ex 18 censuses | recomputed | agrees |

### Discrepancies

None. No discrepancy was found in 45 claims.

## 09-no-simple-below-60.md

Checked: 39 claims in 33 units. Not CAS-checkable: 10 units (10 proofs).

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| pair-order-24-and-order-36 | allowed lists; $S_4$ action on $\lbrace D_a,D_b,D_c\rbrace$ with kernel $V$; $A_4 \times C_3$ with kernel $\langle c\rangle$ central | recomputed | agrees |
| 6 theorems | `simple-embeds-in-alternating` ($A_5$, $\mathrm{PSL}(2,7)$, $A_6$, $\mathrm{PSL}(2,8)$, $\mathrm{PSL}(2,11)$); `prime-power-factorial-test` ($n \le 100$, 64 and 96 skipped); `twice-odd-order` ($2k \le 198$); `sylow-intersection-normaliser` ($n \le 60$); `normaliser-inside-normaliser` ($n \le 100$); `no-simple-below-60` (all orders below 60) | no failure | agrees |
| eg-table-below-60 | the 58 rows | compared by script | agrees |
| eg-orders-324-3393-4095 | allowed lists, counts, factorial tests; groups of order 324 not simple, core 27 | recomputed; groups of order 3393 and 4095 not available | agrees (arithmetic only for 3393, 4095) |
| 6 false statements | $S_4$; $C_p$ and $0!$; signs of regular $C_p$; $A_4$ has no subgroup of index 2; $S_5$ with $D_a$, $D_b$; orders 30, 56, 60, 90 pass every test | recomputed | agrees |
| Ex 1 to 18 | answers; Ex 14(a) sweep $n < 3000$, (b) smallest witness $(72, 3)$; Ex 15 sweep even orders $\le 150$; Ex 17 survivors 56, 60, 105, 120, 132, 144, 168, 180 | recomputed | agrees |

### Discrepancies

None. No discrepancy was found in 39 claims.

## 10-order-60-and-168.md

Checked: 32 claims in 27 units. Not CAS-checkable: 7 units (7 proofs).

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| pair-2-and-sylow-5-in-a5 | $V_i$ are $\mathrm{Syl}_2(A_5)$, $gV_ig^{-1} = V_{g(i)}$; the words of the six Sylow 5-subgroups; the permutations $(2,4,6,5,3)$, $(1,3,4)(2,5,6)$, $(1,5)(3,6)$ | recomputed | agrees |
| 4 theorems | order-60 theorems over all 13 groups of order 60; `simple-168-first-facts` on $\mathrm{GL}_3(\mathbb{F}_2)$ | no failure | agrees |
| eg-gl3-f2 | 168 matrices; $A = (1,2,4,3,6,7,5)$, $B = (2,4,6)(3,5,7)$, $BAB^{-1} = A^2$; $n_3 = 28$, each Sylow 3 in exactly 2 of the $N(P_7)$; $U \cong D_4$; census 1, 21, 56, 42, 48 | recomputed | agrees |
| 3 false statements | $C_{60}$, $A_4 \times C_5$, $D_{30}$ have $n_5 = 1$; the group of order 55 has $n_5 = 11$; order 120 with $n_5 = 6$: $S_5$, $\mathrm{SL}(2,5)$, $C_2 \times A_5$, kernels 1, 2, 2 | recomputed | agrees |
| Ex 1 to 18 | answers; Ex 5 only $A_5$ has $n_3 = 10$; Ex 11 $n_5(A_6) = 36$; Ex 13 the cycles of $A$, $B$; Ex 16 12 subgroups of order 60 in $A_6$ in two classes, $\tau = (1,6)(2,4)(3,5)$ | recomputed | agrees |

### Discrepancies

None. No discrepancy was found in 32 claims.
