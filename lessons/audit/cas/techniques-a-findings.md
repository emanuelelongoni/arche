# techniques-a: findings

Batch: the first eleven technique lessons in `lessons/techniques/`, in alphabetical order, from `abelianise.md` to `count-fixed-points-mod-p.md`. GAP 4.12 with the SmallGroups library. The code is `techniques-a.g` in this directory. Run it with `timeout 900 gap -q techniques-a.g < /dev/null`. The final run of that command took 6 minutes 31 seconds of wall time (6 minutes 28 seconds of CPU time, on a machine shared with other GAP runs) and ended normally, with no GAP error. While reading the file GAP prints two "Unbound global variable" syntax warnings, for variables that are assigned before the loops that use them run, and two `#I` notes that `AllHomomorphisms` is slow for groups that need many generators; neither affects a result. Each lesson section of the output starts with a line `[cpu N s so far]`.

**Summary.** No discrepancy found in 364 claims across 247 units of the eleven lessons (260 units in all; 13 are not CAS-checkable). Every lesson script in `techniques/checks/*.py` runs and exits 0. The script comparison below found no place where a script and its lesson disagree; it was a targeted comparison, not a line-by-line audit of the 8290 lines of the eleven scripts. No typo or wrong id was found by the scans described under "Slips".

| Lesson | Claims checked | Units with a check | Units not CAS-checkable | Discrepancies |
|---|---|---|---|---|
| abelianise.md | 47 | 24 | 0 | 0 |
| apply-dedekind-modular-law.md | 36 | 21 | 1 | 0 |
| ask-for-the-converse.md | 45 | 23 | 0 | 0 |
| bezout-on-exponents.md | 32 | 23 | 2 | 0 |
| build-a-semidirect-product.md | 29 | 23 | 0 | 0 |
| check-on-generators.md | 30 | 21 | 3 | 0 |
| check-well-definedness.md | 31 | 24 | 1 | 0 |
| choose-an-extremal-object.md | 31 | 22 | 1 | 0 |
| compare-sizes-to-force-equality.md | 26 | 21 | 4 | 0 |
| compute-with-central-commutators.md | 29 | 22 | 0 | 0 |
| count-fixed-points-mod-p.md | 28 | 23 | 1 | 0 |
| total | 364 | 247 | 13 | 0 |

**What the counts mean.**

- A "claim" is one line of output of `techniques-a.g` (the lesson header lines, the `[cpu ...]` lines, GAP's syntax warnings and `#I` notes are not counted, nor are the lines printed for units counted as not CAS-checkable, lines that only say there is nothing to check, and one debug line `check t:` in bezout-on-exponents). Most lines hold several numbers, a list or a table, and a line may be a finite sweep of a general statement, which states its range. The tables below group the lines by unit and name the values compared.
- "Units with a check" counts units of which at least one concrete claim, or the statement itself as a finite sweep, was recomputed. The three opening problems, "The move", "The cue" and the "Near techniques" comparisons are not units, but their claims were checked and are counted in the claims column.
- "Not CAS-checkable" counts units with nothing to recompute: proofs with no concrete claim, statements about infinite groups (such as $\mathbb{Z}$, $\mathbb{Q}$ or a free group), and an argument tested only on random input. Each lesson's section names them.
- A `prove` or `explore` exercise whose statement is finite and decidable was swept over small groups, and the unit is counted as having a check. The sweep finds no counterexample in the stated range; it does not check the proof, the marking, or the statement beyond that range.
- Concrete numbers inside proofs were checked where they are also answers (priority (d) of the README); the arguments themselves were read only to take the claims.

## Conventions used

- **Composition.** The lessons compose permutations right to left. The code writes the lesson's product of a list as `LP(l) = Product(Reversed(l))`, so the lesson's $\sigma\tau$ is GAP's `t*s`.
- **Conjugation.** For permutations the lesson's $g x g^{-1}$ is GAP's `x^g` (`LConj(g, x) = LP([g, x, g^-1])`). For matrices, pc groups, finitely presented groups and $Q_8$ as `QuaternionGroup(8)` there is no order to reverse, and $g x g^{-1}$ is `g*x*g^-1`. Matrices act on column vectors, `A*v`.
- **Commutators.** Each lesson's own convention is used, as stated at the head of its section in the output:
  - $[a, b] = a b a^{-1} b^{-1}$ in `abelianise`, `check-on-generators` and `compute-with-central-commutators` (`LComm` for permutations, `MC(x,y) = x*y*x^-1*y^-1` otherwise);
  - $[x, y] = x^{-1} y^{-1} x y$ in `check-well-definedness` (`WComm`, in the lesson's order);
  - GAP's own `Comm` is used only in sweeps whose statement does not depend on the convention.
- **Dihedral groups.** $D_n$ has order $2n$. Where a lesson names elements, `Dn(n)` builds $r = (1\,2\,\dots\,n)$ and the reflection $s$ fixing 1 (for $n = 4$, $s = (2\,4)$).
- **Semidirect products.** `build-a-semidirect-product` uses $(n, h)(m, k) = (n \cdot f(h)(m), hk)$; the code builds the products on pairs with that rule, and compares with `SemidirectProduct` only through `IdGroup`.
- **Abstract groups.** Sweeps over `AllSmallGroups` use GAP's own product. Every statement swept is unchanged on passing to the opposite group, which is isomorphic.
- **GAP pitfalls met.** Elements of two calls of `SmallGroup` or `CyclicGroup` cannot be mixed (one comparison in `ask-for-the-converse` Exercise 5 was rewritten with explicit permutations); `ConjugacyClassSubgroups` returns a domain, so `Size`, not `Length`; `QuaternionGroup(28)` warns, so `DicyclicGroup(28)` is used; `X`, `Y`, `Name`, `EB`, `CF`, `SQ` and `SylowSubgroups` are read-only global names in GAP and were renamed; a two-argument arrow function `(x, g) -> ...` is not GAP 4.12 syntax and was rewritten with `function`; `AllHomomorphisms` refuses an infinite finitely presented group, so the map from $\langle a, b \mid a^2, b^2 \rangle$ onto $V_4$ is built with `GroupHomomorphismByImages`.

## Computations dropped or limited

The first scratch runs used larger ranges. Lessons 2 and 3 did not finish in 15 minutes, nor did lesson 9 with an automorphism sweep to order 48 and an endomorphism sweep to order 16. To bring the whole file under the time limit, the sweeps were cut to the ranges printed in the output and quoted in the tables. Where a larger range finished in a scratch run, it found no failure either; those runs are not part of `techniques-a.g`, and their results are not counted.

- **Cut; the larger scratch range, where it finished, also found no failure:**
  - abelianise, Near "translate-into-commutator-language": order at most 48 (64 in a scratch run, 23488 pairs).
  - apply-dedekind-modular-law: the sweeps of the worked instances to order 24 or 32 (60 or 48 in a scratch run); Exercise 2(a),(b) and Exercise 12(b,c) to order 12 (12(b,c) to 24 in a scratch run, 70820 triples); Exercises 13 and 14 to order 24 (64 and 48 did not finish).
  - ask-for-the-converse: cyclic-by-counting to order 100 (200); Hall's converse to order 36 and order 60 (63 with 120 and 168); supersolvable ⇒ CLT to order 32 (48, 233 groups); Exercise 1 to order 40 (100); Exercise 6 to order 24 (32); Exercises 8 and 9 to order 100 (400); Exercise 10 to order 24; Exercise 14(b) and the Dedekind sweep to order 32. The order-64 witnesses of `false-aut-abelian-means-cyclic` are rechecked by id (68, 69, 116) after a full scratch sweep of the 267 groups of order 64 found exactly these three.
  - bezout-on-exponents: sweeps to order 48 or 60 (100); Exercise 11 to $\lvert G \rvert \lvert H \rvert \le 60$ (120, 492 pairs); Exercise 16 to order 100 (150).
  - check-well-definedness: Exercise 12's invariant sweep to $m \le 8$ (12).
  - choose-an-extremal-object: sweeps to order 16 to 100 (24 to 200), as printed.
  - compare-sizes-to-force-equality: internal direct products to order 32 (64 did not finish); fixed-point-free automorphisms to order 32, and Exercise 15 to order 24, with $\lvert \operatorname{Aut} \rvert \le 1000$; cyclic-by-counting to order 100 (200); the endomorphism sweeps to order 15 (16 did not finish, because of $C_2^4$).
  - compute-with-central-commutators: Problem 3 to order 64 (127); `eg-second-centre` to order 32 (64); Exercise 8 to order 100 (200); Exercise 9 to order 48 (64); Exercise 13 to order 48 (100 without 64).
  - count-fixed-points-mod-p: Problems 2 and 3 to order 60 (100); the $p$-group sweeps to order 32 (64 or 127); the Sylow sweeps to order 40 (60); Exercise 2 to order 100 (200 without 128).
- **Not checked by GAP:**
  - statements about infinite groups: $\mathbb{Q}/\mathbb{Z}$, $\mathbb{Z}$, $\mathbb{Q}$, free groups, the infinite dihedral group, $U_3(\mathbb{Z})$ beyond a box of exponents; each is named in its lesson's section;
  - the trace congruence of count-fixed-points-mod-p Exercise 15, tested only on 200 random integer matrices;
  - the proofs and the marking of `prove`, `explore`, `fill-step` and `order-lines` exercises.

## The lessons' own scripts

After the claims were taken, the eleven scripts in `lessons/techniques/checks/` were run (all exit 0, in a few seconds each) and compared with their lessons:

- **Markers against scripts.** For every unit whose marker contains `script`, the unit id occurs in the script and in its output. Every id the scripts print is a unit of the lesson. The units each check record lists as "marked `script`" or "marked `attacked` only" carry those markers.
- **Coverage of the scan.** A script parsed the check record of every lesson: every unit named in its "Units ..." paragraphs exists in the lesson with the markers the record says, and no mismatch was found.
- **Values.** For a sample of values in each lesson, the value asserted in the script was compared with the lesson and with the GAP output: abelianise (10 homomorphisms $S_4 \to S_3$; 6 homomorphisms $S_4 \times C_9 \to C_{12}$; determinants $\{1, 4\}$); apply-dedekind-modular-law Exercise 13 (the nine groups, of orders up to 42); ask-for-the-converse (the subgroup of order 18); bezout-on-exponents Exercises 8, 9, 15 and 16; build-a-semidirect-product (5 and 1 involutions; the list of Exercise 1; order 56); check-on-generators Exercise 14 (72 and 48); check-well-definedness (8 left transversals; 480, 120 and 60); choose-an-extremal-object (30); compare-sizes-to-force-equality (420; the five orders); compute-with-central-commutators `false-odd-p-without-exponent-p` (729; $(3,3,6)$ against $(3,3,0)$); count-fixed-points-mod-p Exercise 16 (21). All agree with the lesson and with GAP. The rest of the 8290 lines of the scripts were not compared value by value.
- **Extra coverage by GAP.** In count-fixed-points-mod-p Exercise 16 the script checks the number of complete flags only for $p = 2$ (21); GAP also checks $p = 3$ (52), which the lesson's formula gives. This is not a disagreement.

No script disagreement was found.

## Slips

The eleven lessons were scanned, case-insensitively, for doubled words (none outside single-letter mathematics such as "$H$ $h$") and for links `[[tech.<lesson>.…]]` to units of the same lesson that do not exist (none). Every `**Exercise N.**` heading was compared with the number at the end of its unit id: all match. No slip was found.

## abelianise.md

Checked: 47 claims in 24 units, and in the three opening problems and the "Near techniques" comparisons (not units). Not CAS-checkable: 0 units in full. Parts that were not checked: the infinite-rank argument in `eg-rank-of-a-free-group`, the cases $\mathbb{R}$, $\mathbb{C}$, $\mathbb{Q}$ of `eg-psl-inside-pgl`, and the proofs of Exercises 7, 12, 13 and 14 beyond the computed models and sweeps. CPU time in the final run: 23 s.

Conventions: $[a, b] = a b a^{-1} b^{-1}$; permutations right to left. Abelianisations of presentations by `AbelianInvariants` of the fp group (0 stands for $\mathbb{Z}$).

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| Problem 1 | the presentation has abelianisation $C_2 \times C_2$ and defines $Q_8$ (order 8); 3 subgroups of index 2; the twin defines the trivial group | [2,2]; 8, [8,4]; 3; order 1 | agrees |
| Problem 2 | $S_n$ ($2 \le n \le 6$) has one subgroup of index 2; $[(1\,2),(1\,3)] = (1\,2\,3)$ | [1,1,1,1,1]; (1,2,3) | agrees |
| Problem 3 | $\lvert GL_2(\mathbb{F}_5) \rvert = 480$; $M$ of order 4; squares generate 240 elements of determinant 1 or 4; $M$ not among them | 480; 4; 240, [1,4]; false | agrees |
| eg-subgroups-of-index-two | counts 1, 3, 3, 0, 1 for $D_5, D_6, Q_8, A_4, GL_2(\mathbb{F}_3)$; the three in $D_6$ named; $GL_2(\mathbb{F}_3)' = SL_2(\mathbb{F}_3)$; $D_n$: 1 or 3; count $2^d - 1$ | as stated; sweep of $2^d - 1$ over 319 groups of order at most 63: 0 failures | agrees |
| eg-rank-of-a-free-group | $\lvert \operatorname{Hom}(F_n, C_2) \rvert = 2^n$, $n \le 4$ | [2,4,8,16] | agrees |
| eg-trefoil-group-is-infinite | abelianisation $\mathbb{Z}$; the two products in $S_3$ equal $(1\,3)$ | [0]; true | agrees |
| eg-psl-inside-pgl | index of $PSL_2$ in $PGL_2$ is 1 for $q$ even, 2 for $q$ odd ($q = 2, \dots, 9$) | [1,2,1,2,2,1,2] | agrees |
| eg-order-twice-odd | a group of order $2m$, $m$ odd, has a subgroup of index 2 | sweep, 333 groups of order at most 250: 0 failures | agrees |
| eg-commutators-under-central-index | the table for $Q_8$, $D_4$, $S_3$, Heis(27), $C_4 \times S_3$, $Q_8 \times C_3$ ($g \mapsto g^n$ trivial in the first four, image 2 and 3 in the last two) | as stated; sweep over 1048 groups of order at most 100: 0 failures | agrees |
| false-trivial-abelianisation-means-trivial | $\langle a, b \mid a^2, b^3, (ab)^5 \rangle$ is perfect of order 60; no non-trivial perfect group of order $< 60$ | [ ], 60; true; only [60,5] at 60 | agrees |
| false-same-image-means-conjugate | $e$ and $(1\,2\,3)$ lie in $S_3'$ and are not conjugate; the trefoil relator identity in the free group | true, false; true | agrees |
| false-subgroups-of-every-index | $S_3$ has 3 subgroups of index 3, none normal; $S_4/V_4 \cong S_3$, $S_4^{ab} = C_2$ | 3, 0; S3; [2] | agrees |
| Near | $(Q_8 \times C_2)^{ab} = C_2^3$; subgroups of order $p$ in $C_p^2$: $p+1$; $\lvert S_4' \rvert = 12$; $\lvert \operatorname{Hom}(A_4, C_3) \rvert = 3$; $SL \le H \le GL$ normal; $N \cap G' = 1 \Rightarrow N$ central; 3-cycles of $A_5$ are commutators | as stated; sweep of the central statement over groups of order at most 48 (in a scratch run at most 64, 23488 pairs): 0 failures | agrees |
| x.01 | $\lvert \operatorname{Hom}(S_4 \times C_9, C_{12}) \rvert = 6$ | 6 | agrees |
| x.02 | odd-order subgroups of $S_n$ lie in $A_n$, $n \le 7$ | true ×6 | agrees |
| x.03 | $D = \langle (1\,2\,3\,4), (1\,3) \rangle$, order 8, not normal in $S_4$; no normal subgroup of index 3 | as stated | agrees |
| x.04 | $\langle a, b \mid a^2 b^3, a^3 b^5 \rangle$ is trivial | ab [ ], order 1 | agrees |
| x.05 | $GL_2(\mathbb{F}_5)$ has one subgroup of index 2, the determinants $\{1, 4\}$, generated by squares | as stated | agrees |
| x.06 | $\lvert \operatorname{Hom}(S_4, S_3) \rvert = 10$; kernels of orders 24, 12, 4 | 10; kernels [4,6], [12,3], [24,1] | agrees |
| x.07 | abelianisation $\mathbb{Z}$ | [0] | agrees |
| x.08 | $\lvert \operatorname{Hom}(A_5, C_{60}) \rvert = 1$ | 1 | agrees |
| x.09 | $(C_7 \rtimes C_3)^{ab} = C_3$, $\lvert \operatorname{Hom}(G, C_{21}) \rvert = 3$ | [3]; 3 | agrees |
| x.10 | $D_4^{ab} = Q_8^{ab} = C_2^2$ but 5 against 1 involution; smallest such pair at order 8 | as stated | agrees |
| x.11 | $(Q_8 \times D_4)^{ab} = C_2^4$ | [2,2,2,2] | agrees |
| x.12 | abelianisation $C_3 \times C_3$; the model in $\mathbb{Z}[\omega]$ satisfies the relations | [3,3]; true | agrees |
| x.13 | abelianisation $\mathbb{Z} \times C_2$; $xy^{-1}$ of order 2 there; the matrix model | [0,2]; 2 | agrees |
| x.14 | order $4m$, $m$ odd, element of order 4 ⇒ normal subgroup of order $m$ | sweep, 216 groups of order at most 300: 0 failures | agrees |
| x.15 | $T(l,m,n)^{ab}$ has order $\gcd(lm, ln, mn)$, trivial iff pairwise coprime ($l, m, n \le 9$); the permutation pairs generate groups of orders 168, 2520, 360 | true; orders printed in the final run | agrees |

### Discrepancies

None found in 47 claims.

## apply-dedekind-modular-law.md

Checked: 36 claims in 21 units, and in the three opening problems and the "Near techniques" comparisons (not units). Not CAS-checkable: 1 unit (Exercise 11, a proof with no concrete claim). For the `prove` Exercises 3, 9, 10 and 13 and the `explore` Exercise 12, the instances in the text and a sweep of the statement were checked; the proofs were not. CPU time in the final run: 28 s.

Conventions: permutations right to left; $D_n$ of order $2n$; affine maps $x \mapsto ax + b$ of $\mathbb{F}_p$ as permutations of $p$ points (field element $c$ is point $c+1$).

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| Problem 1(b) | in $V_4$ with $L = \langle ab \rangle$, $(\langle a \rangle \cap L)(\langle b \rangle \cap L) = \{e\} \ne L$ | [()] against $L$ of order 2 | agrees |
| Problem 2 | $rs$ in $D_6$; $K$ regular of order 6; $L$ = stabiliser of $\{1,3,5\}$; $K \cap L = \langle r^2 \rangle$ with orbit $\{1,3,5\}$ | as stated | agrees |
| Problem 3 (the paragraph after it) | the affine group of $\mathbb{F}_5$ has order 20; $\Phi(H) = \{x, -x\}$, $\Phi(G) = 1$; the maximal subgroups not containing $N$ are the stabilisers of 1, 2, 3, 4, of order 4; each set $NM$ has 8 elements, not dividing 20 | [20,3]; true; 1; [4,4,4,4], true; [8,8,8,8] | agrees |
| eg-overgroups-of-a-four-cycle | $C \cap K = 1$, $CK = S_4$; overgroups of $C$ of orders 4, 8, 24; $N(C) = D$; $L = C(K \cap L)$ for all; $K$ has 6 subgroups | as stated | agrees |
| eg-normaliser-of-a-sylow-of-a-normal-subgroup | $N_{A_4}(P) = P$ maximal, $N_{S_4}(P)$ = point stabiliser maximal; $A_5$: 6 subgroups of order 5, normaliser 10, in $S_5$ 20, both maximal | as stated; sweep, $\lvert G \rvert \le 32$ (62 cases): 0 failures | agrees |
| eg-coprime-subgroup-lies-in-a-complement | order 42, $\lvert NX \rvert = 14$, $H \cap NX = \{\pm x\}$, $t$ fixes the field element 4, Stab(4) $= yHy^{-1}$ contains $t$; $S_4$, $N = V_4$ | as stated; sweep, $\lvert G \rvert \le 24$ (546 cases): 0 failures | agrees |
| eg-butterfly-wing | the $\mathbb{Z}$ instance (6, 12, 24, 12, …); in $S_4$ both orders give $D = V_4$ | as stated; sweep of the identity over all quadruples in groups of order at most 12 (12484): 0 failures | agrees |
| eg-diamond-of-intervals | subgroups of $S_4$ containing $V_4$: orders 4, 8, 8, 8, 12, 24, matched injectively; $N = A_4$, $H = D$: $H \cap N = V_4$, interval $[V_4, H]$ | as stated | agrees |
| false-factorisation-passes-to-every-subgroup | $V_4$ witness; smallest (no failing triple of order $< 4$; 6 in $V_4$) | as stated | agrees |
| false-join-in-place-of-product | $D_4$ witness: $\langle H, K \rangle = D_4$, $L = \{e, r^2, s, sr^2\}$, $K \cap L = 1$, $\lvert HK \rvert = 4$ not a subgroup; none of order $< 8$, 8 in $D_4$ | as stated | agrees |
| false-intersection-of-two-products | $V_4$: $HN \cap KN$ of order 4 against $(H \cap K)N$ of order 2; smallest | as stated | agrees |
| Near multiply-by-a-normal-subgroup | $\lvert C\langle(1\,2)\rangle \rvert = 8$, $(1\,2) \notin D$; neither of $C$, $K$ normalises the other | as stated | agrees |
| x.01 | $\lvert H \cap K \rvert = 2$, $\lvert HK \rvert = 72$, $\lvert K \cap L \rvert = 6$, $\lvert L \rvert = 24$ | 2, 72, 6, 24 | agrees |
| x.02 | (c) false with witnesses; no witness of order $< 8$ with $N \ne G$; (a), (b) | witnesses listed, first with $N \ne G$ at [8,2]; sweep of (a), (b) to order 12: true | agrees |
| x.03 | two groups of order 105, both with a normal subgroup of order 7 | [true, true] | agrees |
| x.04 | 8 cosets, $K$ transitive, $\lvert G_x \rvert = 3$, $K \cap A_4 = V_4$, $\lvert A_4 \cdot x \rvert = 4$ | as stated | agrees |
| x.05 | each of the four groups of order 30 has one subgroup of order 15 above the normal Sylow 5 | [1,1,1,1] | agrees |
| x.06 | overgroups of $H$ of orders 3, 6, 12, 24 meet $K$ in orders 1, 2, 4, 8 | as stated; sweep, solvable $G$ of order at most 32 (396 cases): 0 failures | agrees |
| x.07 | subgroups of $D_6$ containing $s$ have orders 2, 4, 6, 12, as listed | true | agrees |
| x.08 | $(1\,2\,3\,4)(1\,3)(1\,2\,3\,4)^{-1} = (2\,4)$; $K \cap D$ not normal in $D$ | as stated | agrees |
| x.09 | $\lvert D/V_4 \rvert = 2$; $T \cap D = \{e, (1\,3)\}$ | as stated | agrees |
| x.10 | $\Phi(Q_8) = Z$, $\Phi(D_4) = \langle r^2 \rangle$, $\lvert \Phi(C_8) \rvert = 4$ | as stated; sweep $G = H\Phi(G) \Rightarrow H = G$, order at most 32: 0 failures | agrees |
| x.12 | (a) reached subgroups for $H = C$ and $H = V_4$ | as stated; sweep of (b), (c) over all factorisations, order at most 12 (2585 triples): 0 failures | agrees |
| x.13 | $C_4$: no complement to $\Phi$; $S_4$: $V_4$ complemented by $S_3$ | as stated; sweep, order at most 24 (326 cases): 0 failures | agrees |
| x.14 | line 5 is false ($\langle (1\,2\,3) \rangle$ not normal in $S_4$) | false; sweep $N_G(L) = L$, order at most 24 (740 cases): 0 failures | agrees |

### Discrepancies

None found in 36 claims.

## ask-for-the-converse.md

Checked: 45 claims in 23 units, and in the three opening problems and the "Near techniques" comparisons (not units). Not CAS-checkable: 0 units in full; the argument about $\mathbb{Q}$ in `false-aut-abelian-means-cyclic` (an infinite group) and the proofs in the `true-false`, `fill-step` and `explore` exercises are not counted as checked. For Exercises 2, 3, 4 and 10, whose answers are general facts with proofs, only finite sweeps of the statements were run. CPU time in the final run: 50 s.

Conventions: permutations right to left; $Q_8$ as `QuaternionGroup(8)` in GAP's order; "CLT" means a subgroup of every order dividing $\lvert G \rvert$.

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| Problem 1 | $Q_8$ is the only non-abelian group of order at most 15 with every subgroup normal; $(1\,2)$ conjugated by $(1\,3)$ is $(2\,3)$; $\langle s \rangle$ not normal in $D_4$; subgroup orders of $Q_8$ | [[8,4]]; (2,3); false; [1,2,4,4,4,8] | agrees |
| Problem 2 | solutions of $x^2 = e$: 4 in $V_4$, 4 in $S_3$, 2 in $Q_8$; $x^4 = e$: 8 in $Q_8$ | 4, 4, 2, 8 | agrees; sweep (at most $d$ solutions of $x^d = e$ for all $d$ ⇔ cyclic), 1048 groups of order at most 100: 0 failures |
| Problem 3 | class sizes of $A_3$ and $A_4$; $C_{S_4}((1\,2\,3)) = \langle (1\,2\,3) \rangle$; class of $(1\,2\,3)$ has 4 elements in $A_4$, 20 in $A_5$ | as stated | agrees; sweep of the splitting criterion, $n \le 9$: true |
| eg-converse-of-lagrange | 28 groups of order at most 15; $A_4$ the only one that is not CLT; subgroup orders of $A_4$ and $S_4$ | 28; [[12,3]]; as stated | agrees |
| eg-coprime-product-cyclic | $C_m \times C_n$ cyclic iff $\gcd(m, n) = 1$; $V_4$, $C_2 \times C_4$, $C_3 \times C_3$ not cyclic | true for $m, n \le 24$; false ×3 | agrees |
| eg-two-converses | (i) holds in $S_5$ and the 28 groups; (ii) has no witness there but has one in $S_6$: $a = (5\,6)$, $b = (1\,2\,3)(4\,5\,6)$, $\lvert \langle a, b \rangle \rvert = 18$ | [0, 0], [0, 0]; 2400 witnesses in $S_6$; 18 | agrees |
| eg-converse-of-fermat | the small instances; 561 the only composite $n \le 561$ passing for all units; 341 the first base-2 pseudoprime; $\varphi(561) = 320$, exponent 80; the repaired statement | as stated; true for $n \le 2000$ | agrees |
| eg-hall-converse | $A_5$ has Hall $\{2,3\}$-subgroups (order 12) but none of orders 20, 15; $S_4$ has both complements; groups of order $< 60$ are solvable | as stated | agrees; sweep of Hall's converse, order at most 36 and order 60: true |
| false-aut-abelian-means-cyclic | no non-cyclic group of order at most 15 has abelian $\operatorname{Aut}$; the orders of $\operatorname{Aut}$ quoted (6, 6, 8, 8, 24, 168, 48); finite witnesses of order 64 exist | 0 of 13; as stated; ids 68, 69, 116 | agrees |
| false-one-hall-subgroup-is-enough | $A_5$ has 5 subgroups of order 12, is simple and not solvable | 5; true; false | agrees |
| false-solvable-groups-are-clt | $A_4$ solvable, $A_4' = V$, normal orders 12, 4, 1; groups of order $< 12$ are CLT; $S_3$ supersolvable | as stated | agrees; sweep (supersolvable ⇒ CLT), order at most 32: true |
| Near | $S_3$ CLT; smallest non-CLT order 12; smallest non-abelian CLT order 6; $V_4$ and $S_3$ instances; groups of order $n \le 16$ with more than $n$ subgroups | as stated | agrees |
| x.01 | groups with exactly two subgroups are the groups of prime order | sweep, order at most 40: exactly 1 and the primes | agrees |
| x.02 | true | sweep, subgroup classes of groups of order at most 16: true | agrees (sweep) |
| x.03 | true | sweep, order at most 60: true | agrees (sweep) |
| x.04 | true; the join is $MN$ | sweep, normal pairs, order at most 24: true | agrees (sweep) |
| x.05 | false; witness $\langle (1\,2) \rangle$ in $S_3$, smallest; $C_6$'s subgroup of order 2 has index 3 | as stated | agrees |
| x.06 | false in $S_3$ for $n = 3$; the Heisenberg group mod 3 satisfies the identity for $n = 3, 4$, not 2, 5 | as stated; sweep (identity for $n, n+1, n+2$ ⇒ abelian), order at most 24 (738 cases): 0 failures | agrees |
| x.07 | $A_5$ class sizes 1, 15, 20, 12, 12; a 5-cycle is conjugate in $A_5$ to its inverse, not to its square; the conjugating elements named | as stated | agrees |
| x.08 | pairs of non-isomorphic groups of order 16 with equal order statistics, e.g. $C_4 \times C_4$ and $C_4 \rtimes C_4$; abelian groups of equal order are separated | as stated; abelian sweep, order at most 100: true | agrees |
| x.09 | false: $Q_8$, the smallest witness; $C_2 \times C_4$, $C_2^3$, $D_4$ have 3, 7, 5 involutions; one more witness of order at most 15, $\mathrm{Dic}_3$ | [Q8, C3 : C4]; [3, 7, 5] | agrees |
| x.10 | the missing step; $\sum_{k \mid d} \varphi(k) = d$ | true for $d \le 1000$; sweeps to order 24: true | agrees |
| x.11 | (a) not all abelian for (2,3), (2,5), (3,7), (5,11); all abelian for (3,5), (5,7); (b) the criterion $q \not\equiv 1 \pmod p$ | as stated; sweep $pq \le 2000$: true | agrees |
| x.12 | step 5 is the flaw: in $Q_8$, $i j i^{-1} j^{-1} = -1$ and $\langle i \rangle \cap \langle j \rangle = \{\pm 1\}$ | true; 2 | agrees |
| x.13 | line E: $n_2(S_4) = 3 = [S_4 : P]$ | 3, 3 | agrees |
| x.14 | (a) $S_3$ and $A_4$ fail the normaliser condition, $D_4$ satisfies it; (b) normaliser condition ⇒ nilpotent | false, false, true; sweep order at most 32 (114 groups): 0 failures | agrees |
| x.15 | $M_{16}$ = [16,6] is the smallest group with every product a subgroup that is not Dedekind | [[16,6]] only, order at most 16 | agrees |

### Discrepancies

None found in 45 claims.

## bezout-on-exponents.md

Checked: 32 claims in 23 units, and in the three opening problems and the "Near techniques" comparisons (not units). Not CAS-checkable: 2 units (Exercises 3 and 7, proofs; for 7 only the Sylow arithmetic is a number, and it is not counted). For the `prove` Exercises 9, 11, 13 and 16 and the `explore` Exercise 15, the instances and a sweep of the statement were checked; the proofs were not. The debug line `check t:` printed inside Exercise 14's check is not counted as a claim. CPU time in the final run: 35 s.

Conventions: permutations right to left; additive notation for $\mathbb{Z}/m \times \mathbb{Z}/n$.

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| Problem 1 | the only $x$ mod 31 with $x^7 = 3$ is $x = 3^{13} = 24$; $13 \cdot 7 - 3 \cdot 30 = 1$ | [24]; 24; true | agrees |
| Problem 2 | $\sigma = xy$ with commuting $x$ of order 2 and $y$ of order 3 has the unique solution $x = \sigma^3$, $y = \sigma^4$ | one pair, $(\sigma^3, \sigma^4)$ | agrees |
| Problem 3 | in $\mathbb{Z}/4 \times \mathbb{Z}/9$, $9g = (1,0)$, $28g = (0,1)$, $g$ of order 36 | as stated | agrees |
| eg-a-power-with-the-same-powers | $\lvert g \rvert = 12$: $(g^5)^5 = g$, $g^4 = (g^8)^{-1}$, $g^8 = (g^4)^2$, both of order 3 | true | agrees |
| eg-factors-are-powers-of-the-product | $(ab)^9 = a$, $(ab)^{-8} = b$, $\lvert ab \rvert = 36$ | true; sweep of commuting coprime pairs, groups of order at most 48 (20000 pairs): 0 failures | agrees |
| eg-inverting-the-remainder-map | $3 \cdot 5 - 2 \cdot 7 = 1$; $\psi(2,3) = 87 \equiv 17 \pmod{35}$; $\psi$ inverts $\varphi$ | as stated | agrees |
| eg-splitting-an-abelian-group | $\lvert U(21) \rvert = 12$; $A[4] = \{1, 8, 13, 20\}$, $A[3] = \{1, 4, 16\}$; $x = x^{-3} x^4$ | as stated | agrees |
| eg-dividing-by-the-index | the transfer computation in the group of order 20 (on 200 random choices) and the fourth root $b^4 = b^{-1}$ | true | agrees (instances) |
| eg-a-power-map-that-is-a-transfer | $D_5 \times C_3$: centre $1 \times C_3$, index 10, $g \mapsto g^{10}$ a hom with kernel $D_5 \times 1$ | as stated; sweep, $\lvert G \rvert \le 60$ (261 cases): 0 failures | agrees |
| false-power-map-is-an-automorphism | in $S_3$, $(xy)^5 = (1\,2\,3) \ne (1\,3\,2) = x^5 y^5$; groups of order $< 6$ abelian | as stated | agrees |
| false-factors-without-commuting | $ab = (2\,3)$ of order 2 and $b \notin \langle ab \rangle$ | as stated | agrees |
| false-coprime-to-the-index-of-a-subgroup | $g^2 \in H$, $g \notin H$, $g^3 = (1\,3) \notin H$; no witness of order $< 6$ | as stated; 0 | agrees |
| Near | squeeze (sweep, order at most 60, 966 cases: 0 failures); averaging on $\mathbb{Z}/3 \times \mathbb{Z}/3$; abelian groups of order 45: 8 and 32 elements of order 15, 2 and 8 of order 3; $\lvert (1\,2\,3\,4)(5\,6) \rvert = 4$ | as stated | agrees |
| x.01 | $\lvert g^{14} \rvert = 10$ in $C_{20}$; solutions of $x^6 = g^4$ are $g^4, g^{14}$ | 10; [4, 14] | agrees |
| x.02 | $(1\,2\,3\,4)(5\,6\,7)$ has order 12; no element of $S_6$ has order 12 | 12; orders in $S_6$: 1 to 6 | agrees |
| x.04 | $x^3 = y^3$ and $x^5 = y^5$ force $x = y$; the $C_2$ example for exponents 2 and 4 | sweep, groups of order at most 48: 0 pairs; true | agrees |
| x.05 | $\lvert \operatorname{Hom}(\mathbb{Z}/12, \mathbb{Z}/18) \rvert = 6$, $\lvert \operatorname{Hom}(\mathbb{Z}/12, \mathbb{Z}/35) \rvert = 1$ | 6; 1 | agrees |
| x.06 | 2 has order 36 mod 37; the powers listed; 2 is not a cube mod 37 | 36; 32, 25, 34, 26, 36; no cube roots | agrees |
| x.08 | $\sigma = (1\,2\,3\,4\,5)(6\,7\,8)$, order 15; $\sigma^8$ is a square root (the only one); no cube root in $S_8$ | 15; 1 square root; 0 cube roots | agrees |
| x.09 | the product of all elements of an abelian group of odd order is $e$ | sweep, odd orders at most 199: true | agrees |
| x.10 | (b) one invariant plane of the shift over $\mathbb{F}_3$, which contains $L$ (no complement); (a) over $\mathbb{Q}$, $W = \{s = 0\}$ is a complement | 1; 0; true | agrees |
| x.11 | subgroups of $G \times H$ for coprime orders are products; $C_2 \times C_2$ has 5, not $2 \cdot 2$ | sweep, $\lvert G \rvert \lvert H \rvert \le 60$ (188 pairs): 0 failures; 5 | agrees |
| x.12 | the square roots of $g = h^2$ in $C_6$ are $h$ and $h^4$ | true | agrees |
| x.13 | normal Hall subgroups are characteristic | sweep, order at most 60 (966 cases): 0 failures | agrees |
| x.14 | line H witness: $S_3$, $p = 2$, $r = 3$ | as stated | agrees |
| x.15 | $n \le 30$ with cubing bijective on units: the 20 listed, exactly those with $3 \nmid \varphi(n)$; $\varphi$ of the 10 others; the prime rule for $n \le 1000$; squaring bijective only for $n = 1, 2$ | same lists; true | agrees |
| x.16 | $3 \nmid \lvert G \rvert$ and $(xy)^3 = x^3 y^3$ ⇒ abelian; the order-27 example has exponent 3 and is non-abelian | sweep, order at most 100 not divisible by 3 (114 groups): 0 failures; true | agrees |

### Discrepancies

None found in 32 claims.

## build-a-semidirect-product.md

Checked: 29 claims in 23 units, and in the three opening problems and the "Near techniques" comparisons (not units). Not CAS-checkable: 0 units in full; the general halves of Exercises 9, 10, 12 and 14 (proofs, and the conjecture of 14(b) beyond $n \le 500$) are not counted as checked. CPU time in the final run: 14 s.

Convention: the lesson's product in $N \rtimes_f H$ is $(n, h)(m, k) = (n \cdot f(h)(m), hk)$; the GAP code builds it on pairs with that rule, and also with `SemidirectProduct` for the `IdGroup` comparisons.

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| Problem 1 | powers of 3 mod 11 are 3, 9, 5, 4, 1; $(0,b)(1,e) \ne (1,e)(0,b)$; group of order 55 non-abelian; only the trivial hom $C_{11} \to \operatorname{Aut}(\mathbb{Z}/5)$ | [3,9,5,4,1]; [3,1] vs [1,1]; false; 1 | agrees |
| Problem 2 | $(\mathbb{Z}/3)^2 \rtimes C_3$ by the shear: order 27, non-abelian, exponent 3 | 27, non-abelian, exponent 3, [27,3] | agrees |
| Problem 3 | $\mathbb{Z}/3 \rtimes C_4$ by inversion is $\mathrm{Dic}_3$, not $D_6$ ($D_6$ has no element of order 4) | [12,1] = Dic3; D6 has no element of order 4 | agrees |
| eg-order-pq | for the six listed $(p, q, t)$, $t^p \equiv 1$, $t \not\equiv 1 \pmod q$, product non-abelian; $S_3$, $D_5$ | all six true; [6,1], [10,1] | agrees |
| eg-three-actions-of-c4-on-c5 | $t = 1$: $C_{20}$; $t = 2, 3$: same group $F_{20}$, 5 involutions, trivial centre; $t = 4$: $\mathrm{Dic}_5$, 1 involution | [20,2] cyclic; [20,3] twice, 5 involutions, centre 1; [20,1], 1 involution | agrees |
| eg-smallest-non-abelian-odd-order | 21 is the least odd order with a non-abelian group; $\mathbb{Z}/7 \rtimes_2 C_3$ non-abelian | 21; true | agrees |
| eg-order-p-cubed | the two constructions for $p = 2, 3, 5, 7$: exponents and non-abelian; $p = 2$ gives $D_4$ | [27,4] exp 9, [27,3] exp 3, etc.; [8,3] | agrees |
| eg-holomorph | $\lvert \mathrm{Hol}(C_n) \rvert = n\varphi(n)$, $n \le 12$; $\mathrm{Hol}(C_5) = F_{20}$; $\mathrm{Hol}(V_4) \cong S_4$ | true; [20,3]; [24,12] | agrees |
| eg-automorphism-made-inner | the order-3 map $i \to j \to k$ is an automorphism of $Q_8$; $Q_8 \rtimes C_3 \cong SL_2(\mathbb{F}_3)$; class of $i$ grows from 2 to 6 | hom, order 3; true; 2 and 6 | agrees |
| false-nontrivial-automorphisms-give-a-nonabelian-product | witness: no non-trivial hom $C_3 \to \operatorname{Aut}(\mathbb{Z}/3)$ although $\operatorname{Aut}$ is non-trivial; smallest such pair | 1 hom; only ([3,1],[3,1]) with $\lvert N \rvert \lvert H \rvert \le 9$ | agrees |
| false-different-actions-give-different-groups | the three non-trivial $C_2 \to \operatorname{Aut}(V_4)$ give one group ($D_4$); $\mu_2$, $\mu_4$ give one group of order 21 | [8,3] three times; [21,1] twice | agrees |
| false-every-extension-splits | $C_4$ over $C_2$ and $Q_8$ over $\langle i \rangle$ have no complement | no complements; involutions 3, 5 and 1 | agrees |
| Near (classify-actions, realise-inside) | $t^3 \equiv 1 \pmod 7$: $t \in \{1,2,4\}$; 2 groups of order 21; affine maps give [21,1]; $Q_8$ splits over no proper subgroup | as stated | agrees |
| x.01 | $q < 50$ with a non-abelian group of order $3q$: 2, 7, 13, 19, 31, 37, 43; the listed $t$ satisfy $t^3 \equiv 1$ | same list; all true | agrees |
| x.02 | 1 involution in $\mathbb{Z}/3 \rtimes C_4$, 7 in $D_6$ | 1, 7 | agrees |
| x.03 | $A^3 = I$ over $\mathbb{F}_5$; one non-abelian group of order 75 | true; 1 | agrees |
| x.04 | of the non-abelian groups of order 8, $D_4$ splits and $Q_8$ does not; every non-trivial subgroup of $Q_8$ contains $-1$ | [D8 true, Q8 false]; true | agrees |
| x.05 | associativity fails for $\mu_2$ on $\mathbb{Z}/5$ with $C_3$: $(1,0)$ against $(3,0)$; only $t = 1$ has $t^3 \equiv 1 \pmod 5$ | [1,0] vs [3,0]; [1] | agrees |
| x.06 | $t \in \{1, 4, 7\}$ mod 9; $t = 4, 7$ give the same group | [27,2], [27,4], [27,4] | agrees |
| x.07 | $V_4 \rtimes C_3 \cong A_4$; $A_4$ is the only non-abelian group of order 12 without an element of order 6 | [12,3]; ["A4"] | agrees |
| x.08 | the affine group of order 21 embeds in $S_7$; 7 does not divide 720 | [21,1]; true | agrees |
| x.09 | instances $p = 2, 3, 5, 7$; line G false ($B_3$ has no element of order 9) | as stated | agrees |
| x.10 | $\lvert \operatorname{Aut}(S_3) \rvert = 6$, all inner; of the order-12 groups only $D_6$ has a normal $S_3$ with quotient $C_2$ | 6, true; ["D12"] | agrees |
| x.11 | $\mathbb{Z}/7 \rtimes C_4$ by inversion is $\mathrm{Dic}_7$, one involution | [28,1], 1 | agrees |
| x.12 | one non-abelian group of order 21; $16 \equiv 2 \pmod 7$ | 1; true | agrees |
| x.13 | $\lvert GL_3(\mathbb{F}_2) \rvert = 168$; $C$ of order 7 permutes the 7 non-zero vectors; 2 invariant subspaces; product of order 56 is [56,11] | 168; orbit of 7; 2; [56,11] | agrees |
| x.14 | (a) $n \le 30$ with every group abelian: 1, 2, 3, 4, 5, 7, 9, 11, 13, 15, 17, 19, 23, 25, 29; (c) odd 31 to 55 | same lists; conjecture matches for $n \le 500$ outside the orders without IdGroup | agrees |

### Discrepancies

None found in 29 claims. GAP pitfall met and avoided: `QuaternionGroup(28)` warns that 28 is not a power of 2; the final file uses `DicyclicGroup(28)`.

## check-on-generators.md

Checked: 30 claims in 21 units, and in the three opening problems and the "Near techniques" comparisons (not units). Not CAS-checkable: 3 units (Exercises 9 and 11, proofs; the false statement `false-closed-under-products-is-enough`, whose witness lives in $\mathbb{Z}$, of which only the $\mathbb{Q}$-matrix part was computed). The output line for the not-checkable unit is not counted as a claim. CPU time in the final run: 29 s.

Conventions: $[a, b] = a b a^{-1} b^{-1}$; permutations right to left (`LComm`, `LConj`); matrices in GAP's order.

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| Problem 1 | $y x y^{-1} = x^2$; $\lvert \langle x, y \rangle \rvert = 21$, $\langle x \rangle$ normal; over $\mathbb{Q}$, $y^{-1} x y$ is not a power of $x$ | true; 21; true; $\begin{pmatrix}1&1/2\\0&1\end{pmatrix}$ | agrees |
| Problem 2 | the residues mod 4 form a subgroup of 4 elements containing $A, B$ and not $E_{12}(1)$, $-I$; neither lies in $\langle A, B \rangle$ mod 8 | as stated | agrees |
| Problem 3 | in $D_4$, $Q_8$ and the Heisenberg groups for $p = 2, 3, 5$, $c = [a,b]$ is central, $G' = \langle c \rangle$, $\lvert c \rvert = p$ | all true; orders 2, 2, 2, 3, 5 | agrees |
| eg-centre-of-a-dihedral-group | $\lvert Z(D_n) \rvert = 1$ for odd $n$, 2 for even $n$, $Z = \langle r^{n/2} \rangle$ ($3 \le n \le 12$) | [1,2,1,2,...]; true | agrees |
| eg-homomorphisms-of-sn-to-a-sign | $\lvert \operatorname{Hom}(S_n, C_2) \rvert = 2$, $2 \le n \le 6$ | [2,2,2,2,2] | agrees |
| eg-a-normal-subgroup-of-s4 | $v_1 v_2 = (1\,4)(2\,3)$; the four conjugates named; $\langle t, c \rangle = S_4$; $V$ normal, $\langle v_1 \rangle$ not | all as stated | agrees |
| eg-derived-subgroup-from-generators | in $A_4$, $[a,b] = (1\,3)(2\,4)$, 3 conjugates, $A_4' = V$; $D_n' = \langle r^2 \rangle$, $[r,s] = r^2$ ($n \le 10$) | as stated; sweep over all 586 groups of order at most 64 that $G'$ is the normal closure of commutators of generators: 0 failures | agrees |
| eg-associativity-on-generators | the table: $w*w = 2$, $(w*w)*w = 1 = w*(w*w)$, $(w*u)*w = 1 \ne 2 = w*(u*w)$; 20 of 27 triples associative | as stated; 20 | agrees |
| false-a-property-of-each-generator | $(1\,2)(2\,3) = (1\,2\,3)$ of order 3; smallest (groups of order $< 6$); composite of the two reflections of $\mathbb{Z}$ is a translation | as stated | agrees |
| false-commutators-of-generators | $[a,b] \in K$ for the generators of $A_4$ but $\lvert A_4' \rvert = 4$; no witness of order $< 12$ (all generating sets of size $\le 3$) | as stated; 0 | agrees |
| Near | $\lvert \operatorname{Aut}(D_4) \rvert = 8$; $(1\,2\,3)(2\,3\,4) = (1\,2)(3\,4)$, $\langle (1\,2\,3), (2\,3\,4) \rangle = A_4$; $[a^i b^j, a^k b^l] = c^{il - jk}$ in Heis($p$) | 8; true; true for $p = 2, 3, 5$ | agrees |
| x.01 | $\lvert H \rvert = 8$, $Z(H) = \{e, (1\,3)(2\,4)\}$, $t c t^{-1} = c^{-1}$ | as stated | agrees |
| x.02 | (b) in $S_3$, $ab = (1\,2\,3) \ne ba$ | as stated | agrees |
| x.03 | $(1\,2\,3)(1\,2\,4) = (1\,3)(2\,4)$; $\lvert H \rvert = 12$; smallest (no witness of order $< 12$) | as stated; 0 | agrees |
| x.04 | $\lvert \operatorname{Hom}(S_3, C_6) \rvert = 2$ | 2 | agrees |
| x.05 | $E_{21}(2) E_{12}(3) = Q$; $E_{12}(1)^3 = E_{12}(3)$; mod 8 $P, R \notin$, $Q \in \langle \text{gens} \rangle$ | as stated | agrees |
| x.06 | answer false: $a b^2 a^{-1} = (1\,4)(2\,3) \notin \langle a^2, b^2 \rangle$ | false | agrees |
| x.07 | $Y E_{12}(t) Y^{-1} = E_{12}(3t)$; $Y^{-1} X Y = E_{12}(1/3)$ | true | agrees |
| x.08 | line G: $(1\,3)(2\,4)$ conjugated by $(1\,2)$ is $(1\,4)(2\,3)$ | as stated | agrees |
| x.10 | $(ab)^3 = a^3 b^3 c^k$ with $k = -3$ in the integer Heisenberg group | $k = -3$ only; sweep over groups of order at most 64: 0 failures | agrees |
| x.12 | in $S_3$ the identity map does not satisfy the inversion law; in abelian groups inversion is a homomorphism | as stated | agrees |
| x.13 | in $C_4$ the map is multiplicative on the generator but not a hom; no witness in $C_2$, $C_3$ | as stated; [0, 0] | agrees |
| x.14 | $\lvert G_k \rvert$: $n = 4$: 24, 8, 24; $n = 6$: 720, 72, 24, 72, 720; $G_k = S_n$ iff $\gcd(k-1, n) = 1$ for $3 \le n \le 9$; stabilisers of order 72 and 48 | as stated; true | agrees |
| x.15, x.16 | sweeps of the statements the exercises ask to prove: normal closure of $a$ in 2-generated groups of order at most 64; core = intersection of conjugates, order at most 32 | 0 failures each | agrees (sweep only) |

### Discrepancies

None found in 30 claims.

## check-well-definedness.md

Checked: 31 claims in 24 units, and in the three opening problems and the "Near techniques" comparisons (not units). Not CAS-checkable: 1 unit (Exercise 9, about an infinite group). Exercise 17 is a `prove` exercise; its statement was swept and the unit is counted as having a check; the proof and the question about the choice of $g$ were not checked. CPU time in the final run: 41 s.

Conventions: this lesson writes $[x, y] = x^{-1} y^{-1} x y$ (`WComm`), permutations right to left.

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| Problem 1 | on $\mathbb{Q}/\mathbb{Z}$ only $m = \pm 1$ give automorphisms (finite proxy $\frac1n\mathbb{Z}/\mathbb{Z}$, $n \le 30$) | [-1, 1] | agrees (proxy) |
| Problem 2 | commutators of $S_3$ are $e, (1\,2\,3), (1\,3\,2)$; $[(1\,2),(1\,3)] = (1\,2\,3)$; $\lvert Z(S_3) \rvert = 1$ | as stated | agrees |
| Problem 3 | $(1\,3)(1\,2) = (1\,2\,3) = (1\,2)(2\,3)$; $n - c = 2$; parity of $k$ is $n - c$ mod 2 in $S_5$, $k \le 6$ | as stated; true | agrees |
| The cue | $H \cdot (1\,3)H$ in $S_3$ has 4 elements and is not a coset | size 4, not a coset | agrees |
| eg-coset-product | $(aH)(bH) = abH$ is well defined iff $H$ normal | sweep, 733 subgroup classes of groups of order at most 24: 0 failures | agrees |
| eg-induced-map | sign is constant on cosets of $A_4$ and of $V_4$ | true, true | agrees |
| eg-projective-line | $\lvert \mathbb{P}^1(\mathbb{F}_3) \rvert = 4$; $\lvert GL_2(\mathbb{F}_3) \rvert = 48$; kernel = the 2 scalars; image $S_4$ of order 24 | 4; 48; true; [24,12] | agrees |
| eg-rank | $\det \begin{pmatrix}2&1\\1&1\end{pmatrix} = 1$; the inverse formula; $\lvert \mathbb{Z}^2 / 2\mathbb{Z}^2 \rvert = 4$ | 1; true on a grid; 4 | agrees |
| eg-transfer | the products named; 8 left transversals of $\{e, (1\,2)\}$; $V(g) = (1\,2)$ iff $g$ odd for all of them; the $h_i$ depend on the transversal | 8; true; true | agrees |
| false-parity-for-conjugate-generators | $A_4$ has 8 three-cycles in 2 classes; for $5 \le n \le 8$ one $A_n$-class | 8, 2; true ×4 | agrees |
| false-irredundant-generating-sets | groups of order at most 5 have one size; $\mathbb{Z}/6$ has sizes 1 and 2 ($\{2, 3\}$) | as stated; [1, 2] | agrees |
| false-canonical-representatives | $f([1]+[1]) = 0 \ne 2 = f([1]) + f([1])$ | 0 vs 2 | agrees |
| Near | $\lvert \operatorname{Inn}(Q_8) \rvert = \lvert \operatorname{Inn}(D_4) \rvert = 4$; $\mathbb{Z}/9$ section values 0 and 6; left cosets equal or disjoint | as stated | agrees |
| x.01 | (b) $rs \cdot r = s$ (so the product is not well defined on cosets of $\langle s \rangle$); $\langle r^2 \rangle$ central, quotient of order 4 | as stated | agrees |
| x.02 | (b) $(4/3)^2 - (1/3)^2 = 5/3$, not an integer | 5/3 | agrees |
| x.03 | $gH \mapsto Hg^{-1}$ always well defined; $gH \mapsto Hg$ iff $H$ normal | sweep, order at most 24: 0, 0 | agrees |
| x.04 | in $\mathbb{Z}/6$ over $\{0, 3\}$, $1 + N$ has order 3, the recipe gives elements of order 3 | as stated; sweep order at most 48: true | agrees |
| x.05 | answer false: $r$ is not a product of an odd number of reflections in $D_6$ | false | agrees |
| x.06 | no hom $D_3 \to C_2$ with $r \mapsto -1$; one exists for even $n$ | 0; true ×5 | agrees |
| x.07 | (b) $(1\,2)$ and $(1\,3)$ have 1 and 3 inversions | 1, 3 | agrees |
| x.08 | $\det 2I = 4$, squares in $\mathbb{F}_5^\times$ are $\{1, 4\}$; $\lvert GL_2(\mathbb{F}_5) \rvert = 480$, $\lvert PGL_2 \rvert = 120$, kernel 60 | as stated | agrees |
| x.10 | $gH = Hk \Rightarrow gH = Hg$ | sweep, order at most 24: true | agrees |
| x.11 | $D_4 / \langle r^2 \rangle \cong V_4$ | [4,2] | agrees |
| x.12 | solutions of $2x = 0$: 4 in both products; even-$m$ count is an invariant | 4, 4; sweep true | agrees |
| x.13 | $(1\,2)(1\,2\,3)(1\,2) = (1\,3\,2)$; conjugation action of $G/A$ well defined | as stated; sweep order at most 32: true | agrees |
| x.14 | (a) [true, false, true]; (b) [true, true, false]; no complement to $Z(Q_8)$ | as stated | agrees |
| x.15 | in $Q_8$, $c$ is not a hom; factor sets equal for $s, s'$; $\mathbb{Z}/4$ over $\{0,2\}$: 2 and 2 | as stated; sweep order at most 16: true | agrees |
| x.16 | point stabilisers of $S_3$ self-normalising; $S_4$ on 2-subsets: $\lvert G_{12} \rvert = 4$, 2 fixed 2-subsets, normaliser 8 | as stated; sweep order at most 32: true | agrees |
| x.17 | $G/Z(G)$ cyclic implies $G$ abelian | sweep, order at most 100: true | agrees |

### Discrepancies

None found in 31 claims.

## choose-an-extremal-object.md

Checked: 31 claims in 22 units, and in the three opening problems and the "Near techniques" comparisons (not units). Not CAS-checkable: 1 unit (`false-every-group-has-a-maximal-subgroup`, whose witness is $\mathbb{Q}$; only the arithmetic $a/b = a(b-1)!/b!$ was computed, and the unit is not counted as checked). Parts (b) and (c) of Exercise 2 are about $\mathbb{Z}$ and $\mathbb{Q}$: neither is counted as checked: the x.02 output line also prints a true for the arithmetic of (b), $2 \le n \le 200$, but the line is counted only for the sweep of (a), and (c) was not computed. The output line of the not-checkable unit is not counted. For the `prove` Exercises 4, 6, 10, 11, 12, 14 and 15 and the `fill-step` Exercise 3, the instances and a sweep of the statement were checked; the proofs were not. CPU time in the final run: 35 s.

Conventions: permutations right to left; additive groups as tuples.

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| Problem 1 | in $\mathbb{Z}/12 \times \mathbb{Z}/18$ the orders of the five elements are 18, 12, 9, 4, 36; the largest order 36 is the exponent | [18,12,9,4,36]; 36 | agrees; sweep (abelian groups of order at most 100: every order divides the largest) true |
| Problem 2 | a finite group with exactly one maximal subgroup is cyclic of prime-power order | sweep, order 2 to 60: true | agrees |
| Problem 3 | $P$ is a subgroup of order 8 containing $(1\,2)$ and $V$, generated by $(1\,3\,2\,4)$ and $(1\,2)$; 3 maximal 2-subgroups, one containing $(1\,2)$ | true; 3; 1 | agrees; sweep (normal $p$-subgroups lie in every Sylow, order at most 32) true |
| eg-only-maximal-element | $C_8$ has one maximal subgroup (order 4); $Q_8$ has 3, none containing the others | [4]; 3 of order 4; false | agrees |
| eg-minimal-normal-subgroup | $S_4$: normal orders 24, 12, 4, 1, minimal $V$ elementary abelian; $C_6$: minimal normal of orders 2 and 3; $A_5$ perfect, minimal normal itself | as stated | agrees; sweep (minimal normal subgroups of solvable groups of order at most 60 are elementary abelian) true |
| eg-complement-of-a-largest-cyclic | in $\mathbb{Z}/4 \times \mathbb{Z}/2$, $\langle (1,1) \rangle$ has complements $\langle (0,1) \rangle$ and $\langle (2,1) \rangle$; $\langle (2,0) \rangle$ has none | as stated | agrees; sweep (abelian $p$-groups of order at most 32) true |
| eg-minimal-generating-sets-of-a-p-group | $\Phi(D_4) = \langle r^2 \rangle$, $D_4/\Phi$ of order 4, every minimal generating set has 2 elements | as stated | agrees; sweep ($p$-groups of order at most 8) true |
| eg-frattini-non-generators | the three maximal subgroups of $D_4$ and their elements; intersection $\langle r^2 \rangle$; $\langle s, rs \rangle = D_4$ | as stated | agrees; sweep (non-generators = $\Phi(G)$, order at most 24) true |
| false-largest-order-is-exponent | $S_3$, $A_4$, $S_4$ have largest orders 3, 3, 4 against exponents 6, 6, 12; $(1\,2\,3)(1\,2) = (1\,3)$; $S_3$ is the smallest witness | as stated; [6,1] | agrees |
| false-minimal-generating-set-is-smallest | $\{g^2, g^3\}$ generates $C_6$ and is minimal; $\Phi(C_6) = 1$; groups of order at most 5 have one size; $V_4$ | as stated | agrees |
| Near | Sylow 2-subgroups of $S_4$ pairwise meet in $V$; abelian normal subgroups of $D_4$ with centralisers; orders in $\mathbb{Z}/8 \times \mathbb{Z}/4 \times \mathbb{Z}/2$; $\langle i \rangle$ in $Q_8$ has no complement; the kernel and image chains in $\mathbb{Z}/12$; odd normal subgroups of $S_3$, $S_4$ | 3 Sylow 2-subgroups, pairwise intersections of order 4, all $V$, normal in both, $\langle P, Q \rangle = S_4$, $64/24 = 8/3$; [orders, centraliser orders] [1,8], [2,8], [4,4] ×3, $C(\langle r \rangle) = \langle r \rangle$, $\lvert \operatorname{Aut}(C_4) \rvert = 2$; $(1,1,1)$ of order 8, $(0,1,0)$ of order 4; no complement in $Q_8$; kernels $\{0,6\}$, $\{0,3,6,9\}$, $\{0,3,6,9\}$, images of orders 6, 3, 3; odd normal 3 and 1 | agrees (each value compared with the Near text); sweep (odd-order normal subgroups, order at most 40) true |
| x.01 | $K_1, K_2, K_3$ and the images of the subsets | as stated | agrees |
| x.02 | (a) true | sweep, order at most 16 (24 in a scratch run): true | agrees |
| x.03 | the missing step: $C \cup \{v\}$ is independent | sweep over $\mathbb{F}_2^3$ and $\mathbb{F}_3^3$: true | agrees |
| x.04 | (b) in $S_4$, $p = 3$, the four subgroups of order 3; $N(\langle (1\,2\,3) \rangle) = S_3$ | as stated | agrees; sweep of (a), order at most 60: true |
| x.05 | in $S_3$, $\langle (1\,2) \rangle$ and $A_3$ are maximal abelian, of orders 2 and 3 | true | agrees |
| x.07 | (a) complements of $\langle (1,0) \rangle$ in $\mathbb{Z}/8 \times \mathbb{Z}/2$: $\langle (0,1) \rangle$, $\langle (4,1) \rangle$; (b) only $\langle v \rangle$ is cyclic and contains $v$, and has no complement | as stated | agrees |
| x.08 | $\{e, s\}$ not normal in $D_4$; $r s r^{-1} = r^2 s$ | as stated | agrees |
| x.09 | least $n$ with an irredundant generating set of 3 elements in $\mathbb{Z}/n$ is 30, $\{6, 10, 15\}$ | 30 | agrees |
| x.10 | (b) in $S_3$ the self-centralising abelian subgroups have orders 2 and 3 | as stated | agrees |
| x.13 | the table of element orders, $m$ and exponent for $S_3$, $D_4$, $Q_8$, $A_4$, $D_6$, $S_4$; rotations of $D_6$; $D_6$ ([12,4]) is the smallest non-nilpotent group with $m = \exp$ | as stated; sweep (nilpotent ⇒ $m = \exp$, order at most 100) true | agrees |
| x.14 | (b) minimal supplements of $V$ in $S_4$ (the four $S_3$) and of $\langle g^2 \rangle$ in $C_4$ | as stated | agrees |
| x.06, x.11, x.12, x.15 | statements of the proofs | sweeps (order at most 32, 24, 60, 12): true | agrees (sweep only) |

### Discrepancies

None found in 31 claims.

## compare-sizes-to-force-equality.md

Checked: 26 claims in 21 units, and in the three opening problems, the cue and the "Near techniques" comparisons (not units). Not CAS-checkable: 4 units (Exercises 4 and 14, about real numbers and an infinite group; `false-injective-endomorphism-is-onto`, whose witnesses are infinite, though its finite counterpart was swept; Exercise 10, an argument about $\mathbb{Z}$ of which only the matrix powers were computed). For the `prove` Exercises 1, 9, 12 and 15, the instances and a sweep of the statement were checked; the proofs were not. The output lines for three of the four not-checkable units (Exercise 4 prints none) are not counted as claims. CPU time in the final run: 28 s.

Conventions: permutations right to left; affine maps of $\mathbb{F}_q$ as permutations of the field elements, and of $\mathbb{Q}$ or $\mathbb{Z}$ as $2 \times 2$ matrices acting on columns $(x, 1)$.

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| Problem 1 | a non-empty finite subset closed under products is a subgroup | sweep, every subset of every group of order at most 8: true | agrees |
| Problem 2 | $x \mapsto (x \bmod 8, x \bmod 15)$ is a bijection on $\mathbb{Z}/120$ | true | agrees |
| Problem 3 | $\alpha^3 = \beta^4 = e$, $\beta \alpha \beta^{-1} = \alpha^{-1}$; $\lvert H \rvert = 12$; the presented group has order 12 and maps onto $H$ | true; 12; 12; true | agrees |
| The cue | in $D_4$, $\langle r \rangle$ and $\{e, r^2, s, r^2 s\}$ both have order 4, one cyclic, one not | [true, false] | agrees |
| eg-inverses-modulo-n | $7 \cdot 15 = 105 = 4 \cdot 26 + 1$, the only inverse | [15] | agrees; sweep $n \le 60$: true |
| eg-internal-direct-product-by-count | $D_{10}$: centre $\langle r^5 \rangle$, $K = \langle r^2, s \rangle \cong D_5$ normal, $r^5 \notin K$, $D_{10} \cong C_2 \times D_5$ | as stated | agrees; sweep (order at most 32): true |
| eg-order-pq-is-a-product | one subgroup of order $q$, $QP = G$; order 21 instance | sweep $pq \le 300$: true; true | agrees |
| eg-kernel-of-the-action-on-pairings | $(1\,2)$ swaps $\pi_2, \pi_3$; $(1\,2\,3)$ cycles them; image $S_3$, kernel $V_4$ | as stated | agrees |
| eg-fixed-point-free-automorphism | $g \mapsto g^{-1} \alpha(g)$ is a bijection; an involutive one is inversion on an abelian group | sweep, groups of order at most 32 with $\lvert \operatorname{Aut} \rvert \le 1000$ (849 automorphisms): 0 failures | agrees |
| eg-cyclic-by-counting | at most $d$ solutions of $x^d = e$ for all $d$ ⇒ cyclic | sweep, order at most 100: true | agrees |
| false-orders-multiply-so-the-product-is-everything | witnesses of order 4 ($H = K = \{0, 2\}$ in $\mathbb{Z}/4$, and in $V_4$); every witness of order at most 12 has $\lvert H \cap K \rvert \ne 1$ | as stated | agrees |
| false-shapes-bound-the-order | $\langle a, b \mid a^2, b^2 \rangle$ is infinite ($ab$ acts on $\mathbb{Z}$ as $x \mapsto x - 1$) and maps onto $V_4$ | order of the image of $ab$: infinity; $ba$: $x \mapsto x + 1$; true | agrees |
| Near | groups of order 36 with normal subgroups of orders 9 and 4 are their product; one hom $C_5 \to S_4$; two order-2 subgroups of $V_4$ | true; 1; true | agrees |
| x.01 | (a) over $\mathbb{Q}$, $g t g^{-1} = t^2$ (so $g H g^{-1} \subsetneq H$); finite case | true; sweep (order at most 24): true | agrees |
| x.02 | $\lvert H \rvert = 12$, $\lvert K \rvert = 35$, $H \cap K = 1$, $\lvert HK \rvert = 420$, not a subgroup; in $\mathbb{Z}/840$, $\lvert H + K \rvert = 420$ | as stated | agrees |
| x.03 | cubing is a bijection mod 11; the non-zero cubes mod 13 are 1, 5, 8, 12, kernel $\{1, 3, 9\}$ | as stated | agrees |
| x.05 | (a) true: no non-trivial hom from a group of order 35 to $S_4$; (b) false: 8 non-trivial homs from each group of order 21, images of order 3 | 0; [8, 8], [1, 3] | agrees |
| x.06 | the group of order 39; $3^3 \equiv 1 \pmod{13}$; $b a b^{-1} = a^3$ | as stated | agrees |
| x.07 | a group of order 56 with 8 Sylow 7-subgroups has a normal Sylow 2-subgroup; $AGL_1(\mathbb{F}_8)$, order 56, 8 Sylow 7-subgroups | [[56,11], true]; 56, 8 | agrees |
| x.08 | $G = S_3$, $H = A_3$, $K = \langle (1\,2) \rangle$; $S_3$ is the smallest such group | $\lvert HK \rvert = 6$, $(1\,2)(1\,2\,3) = (2\,3)$, $(1\,2\,3)(1\,2) = (1\,3)$; witnesses of order at most 12: [6,1], [8,3], [10,1], [12,1], [12,3], [12,4], so none below order 6 | agrees with "No smaller group is a witness" |
| x.09 | in $S_3$, $\varphi \circ \varphi = \varphi$, $K = A_3$, $I = \langle (1\,2) \rangle$ | as stated; sweep (order at most 15): true | agrees |
| x.11 | $A_4$ is the only group of order 12 without a normal Sylow 3-subgroup, with 4 of them | ["A4"]; 4 | agrees |
| x.12 | $\lvert A \rvert + \lvert B \rvert > \lvert G \rvert \Rightarrow AB = G$; the $\mathbb{Z}/2$ boundary case | sweep, all subset pairs of groups of order at most 6: true | agrees |
| x.13 | the order (d), (f), (i), (a), (g), (b), (e), and 5 valid orders in all; (c) is about $C_G(U)$; (h) false for $p \ge 3$: $\operatorname{diag}(1, -1)$ normalises $U$ and is not in $C_G(U)$ | $[G:B] = p+1$, $N_G(U) = B$, $C_G(U) \le B$ for $p \le 7$; diag normalises $U$, outside $C_G(U)$ for $p = 3, 5, 7$; 5 orders | agrees |
| x.15 | $g\,\alpha(g) \cdots \alpha^{n-1}(g) = e$ for fixed-point-free $\alpha$ of order $n$; $\mathbb{Z}/7$ with $\alpha = 2x$ | sweep, order at most 24 with $\lvert \operatorname{Aut} \rvert \le 1000$: 0 failures; true | agrees |
| x.16 | (b) $C(\sigma) = \langle \sigma \rangle$ exactly for the types listed in $S_4$ and $S_5$; (c) the rule for $n \le 9$; $S_6$: centralisers of orders 6 and 18 | tables as stated; true; 6, 18 | agrees |

### Discrepancies

None found in 26 claims.

## compute-with-central-commutators.md

Checked: 29 claims in 22 units, and in the three opening problems, the move, the cue and the "Near techniques" comparisons (not units). Not CAS-checkable: 0 units in full; the proofs of Exercises 3, 7, 8 and 9 and the minimality arguments of the three false statements (proofs about all groups) are not counted as checked, though each statement was swept over a finite range. CPU time in the final run: 47 s.

Conventions: this lesson writes $[x, y] = x y x^{-1} y^{-1}$; for permutations `LComm` (right to left), for matrices, pc groups and $Q_8$ `MC(x,y) = x*y*x^-1*y^-1` in GAP's order. $U_3(R)$ is built as matrices over $R$, and $(a, b, z)$ is the matrix with $a, b, z$ in places $(1,2)$, $(2,3)$, $(1,3)$.

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| Problem 1 | in each group of order $p^3$, $p = 3, 5, 7$, $\{x : x^p = e\}$ is a subgroup; for $p = 2$ it fails in $D_4$ (6 elements) and holds in $Q_8$; $(ij)^2 = -1 \ne 1 = i^2 j^2$ | sizes $p, p^2, p^3$ (so $p-1$, $p^2-1$, $p^3-1$ elements of order $p$), each a subgroup, for $p = 3, 5, 7$; [6, false], [2, true]; true | agrees |
| Problem 2 | $(XY)^k = X^k Y^k$ in $U_3(\mathbb{F}_p)$ exactly for $k \equiv 0, 1 \pmod p$ ($p$ odd) and mod 4 ($p = 2$); the commutator formula $(0, 0, ab' - a'b)$ | lists of $k$ match; true | agrees |
| Problem 3 | in a group with central commutators, elements of coprime orders commute; $(1\,2)$, $(1\,2\,3)$ in $S_3$ do not | sweep, order at most 64 (127 in a scratch run): true; false | agrees |
| The move | $x^{-1} y^{-1} x y = x y x^{-1} y^{-1}$ when commutators are central; $(xy)^n = x^n y^n [y,x]^{n(n-1)/2}$ | sweeps, class at most 2, order at most 64 and 32: true | agrees |
| The cue | in $U_4(\mathbb{F}_3)$, $[I + E_{12}, I + E_{23}] = I + E_{13}$, which does not commute with $I + E_{34}$; in $D_n$, $[s, r] = r^{-2}$ commutes with $s$ only for $n = 4$ ($3 \le n \le 12$) | as stated | agrees |
| eg-heisenberg-exponent | the power formula; exponents 4, 3, 5, 7 for $p = 2, 3, 5, 7$; $U_3(\mathbb{F}_2) \cong D_4$ with order statistics 1, 5, 2; $XY = (1,1,1)$ of order 4 | as stated | agrees |
| eg-commutator-pairing | $Z(U_3(\mathbb{F}_p)) = \{(0,0,w)\}$; $D_4$: $[r,s] = r^2$, $D_4' = \langle [r,s] \rangle$; $Q_8$: $[i,j] = -1$; the pairing is non-trivial exactly on distinct non-trivial cosets | as stated; sweep ($G'$ generated by commutators of a minimal generating set, $\exp G' \mid \exp G/Z$, class 2, order at most 64): true | agrees |
| eg-power-map-into-the-centre | groups of order $p^3$ for $p = 3, 5$: exponents and element counts; $M$ for $p = 3$ is [27,4]; $U_3(\mathbb{F}_3) \times C_9$: $G/Z \cong C_3^2$, the cube map is a hom with image 3 and kernel 81 | [exponent, #order $p$, #order $p^2$] = [3, 26, 0], [9, 8, 18] for $p = 3$ and [5, 124, 0], [25, 24, 100] for $p = 5$, so $p^2 - 1$ and $p^3 - p^2$ in the second kind; [27,4]; $G/Z \cong C_3^2$ true, hom true, image 3, kernel 81 | agrees; sweep (class 2, $n$ odd, $x^n$ central ⇒ hom), order at most 100, $n = 3, 5, 7, 9$: true |
| eg-squares-in-d4-and-q8 | $D_4$: 5 involutions, 2 elements of order 4; $Q_8$: 1 and 6; $q(uv) = q(u) q(v) \beta(v, u)$ | as stated | agrees |
| eg-second-centre | $D_8$ (order 16): $Z = \{e, \rho^4\}$, $\rho^2 \in Z_2$, $[\rho^2, \rho^k \sigma] = \rho^4$, $\lvert Z_2 \rvert = 4$; $S_3 \times D_4$: $Z = e \times \langle r^2 \rangle$, $x = (e, r) \in Z_2$, $\varphi$ onto $Z$ with kernel $S_3 \times \langle r \rangle$ | as stated; sweep (order at most 32; 64 in a scratch run): true | agrees |
| false-odd-exponent-without-centrality | in $S_3$, $(xy)^3 = e \ne (1\,3\,2) = x^3 y^3$; $S_3$ is the only witness of order at most 8 | as stated; witnesses only [6,1] | agrees |
| false-squaring-in-class-two | $D_4$: $(rs)^2 = e \ne r^2 = r^2 s^2$; no non-abelian class-2 group of order $< 8$; $x \mapsto x^4$ a hom when commutators are central of order at most 2; $A_4$ instance | as stated; sweep order at most 64: true | agrees |
| false-odd-p-without-exponent-p | $\lvert U_3(\mathbb{Z}/9) \rvert = 729$, class 2, $\lvert [X,Y] \rvert = 9$, $(XY)^3 = (3,3,6) \ne (3,3,0) = X^3 Y^3$, exponent 9 | as stated; class-2 groups of order $3^k \le 243$ whose cube map is not a hom: 0, consistent with the claim that the least witness has order $3^6$ | agrees |
| Near | $[a^i b^j, a^k b^l] = c^{il - jk}$ in $U_3(\mathbb{F}_5)$; $A_4$: $c$ not central, normal closure $V_4$; orders of $I + E_{12} + E_{23}$; $B$ of order 9, $B^3 = I + E_{14}$; 81 factorisations; $\langle \dots \rangle \cong Q_8$ in $U_4(\mathbb{F}_2)$ | as stated | agrees |
| x.01 | $[g^3, h^5] = (0,0,5) = [g,h]$, $g^4 = (1,5,0)$, $(gh)^7 = e$ | true | agrees |
| x.02 | $\lvert A \rvert = 3$, $\lvert B \rvert = 9$; $N^2 = E_{13} + E_{24}$, $N^3 = E_{14}$; exponent of $U_4(\mathbb{F}_3)$ is 9 | 3; 9; true; true; 9 | agrees |
| x.03 | $[G : Z] = p^2 \Rightarrow \lvert G' \rvert = p$ | sweep, order at most 200 (not 128): true | agrees |
| x.04 | $[G : Z] = 6 \Rightarrow$ elements of $G'$ have order 1 or 3; $\lvert G' \rvert = 3$ in the four examples | sweep, order at most 200 (not 128): true; [6,3] ×4 | agrees |
| x.05 | orders 1, 2, 4 occur for $[x, y]$ with $\lvert x \rvert = 8$, $\lvert y \rvert = 12$, in $U_3(\mathbb{Z}/4) \times C_{24}$ | [8,12,4], [8,12,2], [8,12,1] | agrees; sweep (order divides gcd, class 2, order at most 63) true |
| x.06 | $\mathrm{Dic}_3$ = [12,1], order statistics; $a^k b$ of order 4; $[b,a] = a^{-2}$; $(ab)^3 = a^4 b$ | [12,1]; orders 1, 2, 3, 4, 6 occur 1, 1, 2, 6, 2 times; true; true; $(ab)^3 = a^4 b$ and $a^3 b^3 [b,a]^3 = b$ | agrees |
| x.07, x.08, x.09 | statements of the proofs; x.09: $(1\,2\,3\,4)(1\,2)(1\,2\,3\,4)^{-1} = (2\,3)$, $c = (1\,3\,2)$, $\lvert S_4' \rvert = 12$ | sweeps (order $p^3$ with $p \le 7$; order at most 100 for $n = 3, 5, 7$; 2-generated groups of order at most 48): true; values as stated | agrees |
| x.10 | $M$ for $p = 3, 5$: order $p^3$, generated by $(1,0), (0,1)$, $(1,0)$ of order $p^2$, $\lvert \{x^p = e\} \rvert = p^2$, two elements of order $p$ do not generate | [27, true, 9, 9, false] and [125, true, 25, 25, false] | agrees |
| x.11 | $D_4$: $[r,s] = r^2$ central, $rs \ne sr$ | true | agrees |
| x.12 | $U_3(\mathbb{Z})$: $[X, Y] = I + E_{13}$; $X^m$ and $Y^n$ commute iff $mn = 0$; $[X^m, Y^n] = C^{mn}$ ($\lvert m \rvert, \lvert n \rvert \le 6$) | true | agrees |
| x.13 | $n$ with $x \mapsto x^n$ an endomorphism: $D_4$: 0, 1 mod 4; $U_3(\mathbb{F}_3)$, $U_3(\mathbb{F}_5)$, $U_3(\mathbb{Z}/9)$: 0, 1; $U_3(\mathbb{F}_3) \times C_9$: 0, 1, 3, 4, 6, 7 mod 9; criterion $d \mid n(n-1)/2$ | as stated; sweep order at most 48: true | agrees |
| x.14 | (a) $(xy)^2 = x^2 y^2$ for all ⇒ abelian; (b) $U_3(\mathbb{F}_3)$ satisfies $(xy)^3 = x^3 y^3$ and is not abelian | sweep order at most 100: true; true, false | agrees |

### Discrepancies

None found in 29 claims.

## count-fixed-points-mod-p.md

Checked: 28 claims in 23 units, and in the three opening problems and the "Near techniques" comparisons (not units). Not CAS-checkable: 1 unit (Exercise 15, a proof about traces of integer matrices; GAP only tested $\operatorname{tr}(A^p) \equiv \operatorname{tr}(A)$ on 200 random matrices, which is not counted). For the `prove` Exercises 9, 10, 11, 13 and 14 and the `explore` Exercise 16, the instances and a sweep of the statement were checked; the proofs were not. The output line for Exercise 15's random test is not counted as a claim. CPU time in the final run: 56 s.

Conventions: permutations right to left, so the lesson's $g x g^{-1}$ is GAP's `x^g`; matrices act on column vectors (`A*v`).

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| Problem 1 | a group of order 81 has a centre of order at least 3 | least $\lvert Z \rvert$ over the 15 groups: 3 | agrees |
| Problem 2 | $n_p \equiv 1 \pmod p$, and $P$ is the only Sylow $p$-subgroup normalised by $P$ | sweep, order at most 60, all $p$: true | agrees |
| Problem 3 | $\#\{x : x^p = e\} \equiv 0 \pmod p$ for $p \mid \lvert G \rvert$ | sweep, order at most 60: true | agrees |
| eg-three-pairings | $D_4$ fixes $13 \vert 24$ only; $(1\,2\,3\,4)$ sends $12 \vert 34$ to $14 \vert 23$; $\langle (1\,2) \rangle$ fixes $12 \vert 34$; $V$ fixes all 3; the stabilisers are the 3 subgroups of order 8, one containing $(1\,2)$ | as stated | agrees |
| eg-fixed-vector-and-flag | $A(x,y) = (x, x+y)$ has order 3 and fixes the 3 vectors $(0, *)$; Sylow subgroups of $GL_n(\mathbb{F}_p)$ fix a non-zero vector and are conjugate to the unitriangular group ($n = 2, 3$; $p = 2, 3$) | as stated | agrees |
| eg-normal-subgroup-meets-centre | $D_4$, $N = \langle r \rangle$: fixed points $e, r^2$, orbit $\{r, r^3\}$ | as stated; sweep ($\lvert N \cap Z \rvert \ge p$, $p$-groups of order at most 32) true | agrees |
| eg-fixed-coset-of-a-sylow | the stabiliser of $13 \vert 24$ is the $D_4$ of the first instance; $(2\,3)$ moves $13 \vert 24$ to $12 \vert 34$; $(1\,2) \in (2\,3) P (2\,3)$ | as stated; sweep (order at most 40) true | agrees |
| eg-normaliser-grows | $N_{D_4}(\langle s \rangle) = \{e, r^2, s, r^2 s\}$, $[N : H] = 2$, $[G : H] = 4$ | as stated; sweep of $[N(H):H] \equiv [G:H]$ (order at most 40) true | agrees |
| false-any-prime-divisor | $S_3$ on the 2 cosets of $A_3$: no fixed point although $3 \mid 6$; holds for groups of order at most 5 | 0 fixed points; true | agrees |
| false-a-fixed-point-for-free | $C_2$ acting on itself fixes nothing | 0 | agrees |
| false-only-itself-is-fixed | the two conjugates of $\langle s \rangle$ in $D_4$; $Q = \langle r^2, s \rangle$ normalises both; no witness of order $< 8$ | as stated; [ ] | agrees |
| Near | $p \mid \binom{p}{k}$; 7 is not a sum of 3s and 5s, so every action of $C_{15}$ on 7 points has a fixed point; necklaces of 5 beads: 8, of 4 beads: 6; $\binom{p^a m}{p^a} \equiv m$; involutions in groups of even order; $A_n$-classes | as stated | agrees |
| x.01 | an action of a group of order 25 on 12 points fixes 2, 7 or 12 points | [2, 7, 12] | agrees |
| x.02 | the number of elements of order 3 is even | sweep, order at most 100: true | agrees |
| x.03 | elements of order 3 in $S_{13}$ fix 1, 4, 7 or 10 points | [1, 4, 7, 10] | agrees |
| x.04 | fixed colourings 64, 2, 4, 8, 4, 2; 14 necklaces | as stated | agrees |
| x.05 | (a) true; (b) false, witness $\langle (1\,2\,3), (4\,5\,6) \rangle$ with orbits $\{1,2,3\}$, $\{4,5,6\}$ | Sylow 2 of $S_9$ (order 128) moves 8 points; orbits as stated | agrees |
| x.06 | $n_2 \in \{1, 3\}$, $n_3 \in \{1, 4, 16\}$ for order 48 | allowed and occurring values both [1,3] and [1,4,16] | agrees |
| x.07 | step 6 wrong; the claim is false ($D_4$, $N = \langle r \rangle$ not central) | as stated | agrees |
| x.08 | (a) exists: $C_{12}$ through $(1\,2)(3\,4\,5)$ on 5 points; $A_4$ cannot; (b) none for order 20 on 3 points | 0 fixed points; true; true | agrees |
| x.11 | $D_4$: 5 subgroups of order 2 (1 normal), 3 of order 4 (3 normal) | as stated; sweep ($p$-groups of order at most 32) true | agrees |
| x.12 | groups of order $p^2$ are abelian ($p \le 13$); $C_{p^2}$ has one subgroup of order $p$ | true | agrees |
| x.13 | a group of order 12 has a normal Sylow 2- or 3-subgroup; $A_4$: $n_3 = 4$, normal $V$ | true | agrees |
| x.14 | $S_4$: 1 Sylow 2-subgroup contains $(1\,2)$, 3 contain $(1\,2)(3\,4)$ | 1, 3; sweep (order at most 40) true | agrees |
| x.16 | $n_p(GL_2(\mathbb{F}_p)) = n_p(SL_2(\mathbb{F}_p)) = p + 1$, each Sylow fixes one line; $n_p(GL_3)$ = number of complete flags, 21 and 52 | as stated, $p \le 7$ | agrees |
| x.09, x.10 | statements of the proofs | sweeps, order at most 40 and 60: true | agrees (sweep only) |

### Discrepancies

None found in 28 claims.
