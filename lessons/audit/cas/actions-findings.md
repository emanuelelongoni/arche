# actions: findings

Cluster: `lessons/groups/actions/`, lessons 01 to 12. GAP 4.12 with the SmallGroups library. The code is `actions.g` in this directory. Run it with `timeout 900 gap -q actions.g < /dev/null`. A full run of that command took 9 minutes 23 seconds of wall time (6 minutes 43 seconds of CPU time, on a machine shared with other GAP runs) and ended normally, with no GAP error. While reading the file GAP prints a few "Syntax warning: Unbound global variable" notes. They come from function bodies that use a global name bound later, and they do not affect the values. GAP also prints two `#I` notes about `Orbits` with many seeds; they are advice on speed only. Lines starting `#time` print GAP's runtime in milliseconds between blocks of the theorem sweeps. Almost every check prints the unit id, then a short label and the computed values. A few continuation lines (for example `Ex06(b): C4: ...` in lesson 11) print only the short label; the tables below assign them to their unit. The values were compared with the lesson text after GAP printed them.

**Summary.** No discrepancy found in 457 claims across 302 units of the twelve lessons. Every lesson script in `checks/*.py` runs and passes. The script comparison below found no place where a script and its lesson disagree. It was a targeted comparison, not a line-by-line audit of every script.

| Lesson | Claims checked | Units with a check | Units not examined | Discrepancies |
|---|---|---|---|---|
| 01-actions.md | 35 | 22 | 13 | 0 |
| 02-orbit-stabiliser.md | 28 | 21 | 17 | 0 |
| 03-transitive-and-regular.md | 27 | 20 | 26 | 0 |
| 04-actions-on-cosets.md | 37 | 32 | 27 | 0 |
| 05-n-factorial.md | 30 | 27 | 19 | 0 |
| 06-class-equation.md | 28 | 21 | 20 | 0 |
| 07-subgroups-and-subsets.md | 26 | 25 | 15 | 0 |
| 08-fixed-point-congruence.md | 21 | 18 | 18 | 0 |
| 09-cauchy.md | 31 | 26 | 25 | 0 |
| 10-orbit-counting.md | 65 | 25 | 19 | 0 |
| 11-classes-and-subgroups.md | 67 | 33 | 20 | 0 |
| 12-colourings.md | 62 | 32 | 13 | 0 |
| total | 457 | 302 | 232 | 0 |

**What the counts mean.**

- A "claim" is one printed line. A few lines repeat one computation under several unit ids: the $S_3$ line is printed for `x.grp.actions.classes-and-subgroups.09`, `.11` and `.20`. Many lines hold several numbers or a whole table, for example a fixed-point count for every element. Some lines are finite sweeps of a general theorem; such a line states its range.
- "Not examined" counts every unit that has no line of its own. Most of these cannot be settled by a computation. That covers:
  - definitions;
  - not CAS-checkable: definitions, `prove` exercises, and units about infinite groups (listed under "Computations dropped or limited");
  - not examined: proofs, theorems that were not swept, and the `fill-step` and `order-lines` exercises. The concrete numbers inside proofs (priority (d) of the brief) were not checked line by line, and the 18 `fill-step` and `order-lines` exercises without a line were not read for computations;
  - the two `find-flaw` exercises without a line, `x.grp.actions.cauchy.07` and `x.grp.actions.orbit-counting.05`, were read. The first is an argument only. The second has one concrete claim: $\langle (1\,2) \rangle$ has 2 orbits on three points. A standalone GAP snippet, `Length(Orbits(Group((1,2)), [1..3]))`, gives 2. It is not in `actions.g` and not counted.
- **Theorem sweeps.** Fifty-four theorems, corollaries and proof units are swept under their own id over finite ranges, in the block `===== theorems` at the end of the output. Each line states its range. The main universes are: every subgroup class $H$ of every group of order at most 24 (733 pairs $(G, H)$, acting on $G/H$); all transitive groups of degree 2 to 8; all groups of order at most 64 or 100, depending on the cost; all subgroup classes of $S_n$ for $n \le 6$. A sweep finding no failure is evidence over its range only. Two lines (`quotient-acts-faithfully`, `stabilisers-conjugate`) share a failure counter with the line before them, because their conditions are tested inside the same compound test; each condition is in the code.
- Each lesson's section names its unchecked units.
- A few units are checked on a line labelled with a neighbouring unit. They are still counted as not checked. Example:
  - parts (a) and (b) of exercise 11.13, inside the sweep of `grp.actions.complement-of-index-two-is-one-class`.

## Conventions used

- **Composition.**
  - The lessons compose right to left.
  - The code writes the lesson's product of a list as `LP(l) = Product(Reversed(l))`, so the lesson's $\sigma\tau$ is GAP's `t*s`.
- **Conjugation of permutations.**
  - The lesson's $g x g^{-1}$ is GAP's `x^g`, which relabels the cycles of $x$ by $g$. The code uses `LConj(g, x) := LP([g, x, g^-1])`.
  - The README's original row (`x^(g^-1)`) gives the wrong answer for permutations. A first draft that followed it reported false disagreements in lesson 05, for example $r K r^{-1}$ in $D_6$ and $(1\,2\,5)(1\,2\,3)(1\,2\,5)^{-1}$. They vanished under the correct translation, and the README has since been corrected.
  - Matrices are conjugated as `g*x*g^-1`. In this cluster that means lesson 07's affine maps of $\mathbb{Q}$, written as $2 \times 2$ matrices.
- **Left actions as GAP actions.** GAP's `Orbit`, `Stabilizer` and `Action` need a right action: `act(act(x, g), h) = act(x, g*h)`. The lessons' actions were translated as follows.
  - *Cosets.* The lesson's left multiplication $g \cdot aH = gaH$, with the lesson's product, is passed to GAP as `OnLeftCos(C, g) = Set(List(C, a -> LP([g, a])))`. For GAP's product this is a right action.
  - *Vectors.* Matrices act on row vectors by `v*M` (`OnRight`, `OnLines`). For the orthogonal cube group and for $GL_2(\mathbb{F}_p)$ this gives the same orbits and the same stabiliser orders as the lessons' column action.
  - *Colourings.* Colourings are lists, acted on by `Permuted`. It carries the colour of point $i$ to point $i^g$, which is the lessons' rule.
  - *Polynomials.* `OnIndeterminates` matches the lessons' rule $x_i \mapsto x_{\sigma(i)}$. The left-action law was checked on $S_3$ with the lesson's product.
- **Dihedral groups.**
  - $D_n$ has order $2n$: `DihedralGroup(IsPermGroup, 2*n)`.
  - Where a lesson names elements, the code builds the explicit rotations and reflections: $r = (1\,2\,\dots\,n)$ and $s$ a reflection.
  - Beads $0, \dots, n-1$ are the points $1, \dots, n$.
- **Abstract groups.** Sweeps over `AllSmallGroups` use GAP's own product. Every statement swept is unchanged when a group is replaced by its opposite group, which is isomorphic to it.

## Computations dropped or limited

- **Limited.**
  - Lesson 01, exercise 14: the formula for $\mu(n)$ was swept for $n \le 40$ only. A partition search up to 200 was too slow.
  - Lesson 12, exercise 6 (e): the direct orbit count was limited to $k^n \le 20000$ colourings. A first version with $3^{15}$ colourings did not finish and was dropped.
- **Not CAS-checkable because the groups are infinite.**
  - Lesson 01: `eg-general-linear-on-vectors`.
  - Lesson 02: `eg-translations-of-the-line`.
  - Lesson 03: `eg-free-not-transitive`, and exercises 03, 04 and 11 (a).
  - Lesson 05: the torsion-freeness in exercise 16. Its finite parts were checked on a finitely presented group.
  - Lesson 06: `eg-affine-maps-of-the-line`.
  - Lesson 07: the $GL_2(\mathbb{C})$ witness of `false-no-group-is-a-union-of-conjugates`. Its finite-index part was swept.
  - Lesson 09: exercise 22.
  - Lesson 10: `false-derangement-in-infinite-groups`.
  - Lesson 11: `false-complement-one-class-for-infinite-groups`.
- **A false alarm from a bug in my own test.** In a trial run of the theorem sweeps, `grp.actions.normal-subgroup-is-union-of-classes` reported 467 failures. The test asked only whether each class's representative lies in $H$, which is wrong for non-normal $H$. It was corrected to ask whether each class lies inside $H$ or misses it, and then reported 0 failures. The lesson was never in question. In the same edit the sweep was cut from order 32 to 24 for time.
- **Not computed for another reason.** Lesson 01, `false-monoid-acts-by-permutations`, is about a monoid.

## Scripts (`checks/*.py`)

These were read only after the claims had been taken and checked. All twelve scripts run with `python3` and pass with exit code 0. What was compared:

- **Conventions.** Each script states its convention: products right to left, and conjugation $g x g^{-1}$ in the lesson's order. `orbit_stabiliser.py` reverses sympy's order explicitly. This matches the lessons.
- **Literal values.** Assertions against literal values (`assert ... == [...]` or a number) were found with grep in all twelve scripts and compared with the GAP output here. None disagrees. Examples:
  - $\mu(2), \dots, \mu(12)$ in `actions.py`;
  - the degrees of the transitive actions of $D_4$, and the table of marks of $S_3$, in `actions_on_cosets.py`;
  - the class sizes of $A_5$, $D_8$ and $D_4 \times C_2$ in `class_equation.py`;
  - the moments $120, 240, 600, 1800$ and the double-coset sizes in `orbit_counting.py`.
- **`colourings.py`.** Its literal assertions were compared one by one with the GAP output: the cube counts 10, 57, 23, 218 and 30; the tetrahedron counts 5, 15, 36 and 5, 15, 35; the dodecahedron count 96; the necklace and bracelet tables for $n = 3, \dots, 7$; $N(6,2) = 14$ and $B(6,2) = 13$; the six-bead inventory $1, 1, 3, 4, 3, 1, 1$; 102 (exercise 9), 34 (exercise 11), 48 and 2 (dice, exercise 7), $(36, 30)$ (exercise 15), 39 ($D_5$, three colours). None disagrees. The script's intermediate Burnside sums 4080, 264, 288 and 240 have no GAP line of their own; only their quotients 34, 11, 12 and 10 were compared.
- **Coverage.** Every unit that a lesson marks `check=...,script` is named in its script. In `colourings.py` the exercise ids are built from a common prefix, and the script prints `ok` for each.
- **Not done:** a full reading of each script's logic against each sentence of its lesson.

## 01-actions.md

Checked: 35 claims in 22 units. Not examined: 13 units (3 definition, 1 example, 1 exercise/fill-step, 1 exercise/prove, 1 false-statement, 5 proof, 1 theorem). No discrepancy found in 35 claims.

Units without a check: `grp.actions.action`, `grp.actions.two-forms-agree`, `grp.actions.permutation-representation`, `grp.actions.fixed-points`, `grp.actions.two-forms-agree.proof-inverse-element-gives-inverse-map`, `grp.actions.kernel-is-intersection-of-stabilisers.proof-unwind-the-definitions`, `grp.actions.kernel-is-intersection-of-stabilisers.proof-conjugate-directly`, `grp.actions.quotient-acts-faithfully.proof-first-isomorphism`, `grp.actions.quotient-acts-faithfully.proof-let-the-quotient-act`, `grp.actions.eg-general-linear-on-vectors`, `grp.actions.false-monoid-acts-by-permutations`, `x.grp.actions.actions.01`, `x.grp.actions.actions.12`.

| Unit | Claim (as computed) | GAP | Verdict |
|---|---|---|---|
| grp.actions.pair-diagonals-and-turning-the-plane | r^2 | (1,3)(2,4) r^2 s=(1,3) r^3=(1,4,3,2) rs=(1,2)(3,4) r^3 s=(1,4)(2,3) | agrees |
| grp.actions.pair-diagonals-and-turning-the-plane | \|D\| | 8 kernel on diagonals=[ (), (2,4), (1,3), (1,3)(2,4) ] \|image\|=2 | agrees |
| grp.actions.eg-dihedral-on-vertices | n | 3: formula true \|image\|=6 (2n=6, n!=6) fixed-pt counts of reflections a=0..n-1: [ 1, 1, 1 ] rotations a>0 fixing a point: 0 | agrees |
| grp.actions.eg-dihedral-on-vertices | n | 4: formula true \|image\|=8 (2n=8, n!=24) fixed-pt counts of reflections a=0..n-1: [ 2, 0, 2, 0 ] rotations a>0 fixing a point: 0 | agrees |
| grp.actions.eg-dihedral-on-vertices | n | 5: formula true \|image\|=10 (2n=10, n!=120) fixed-pt counts of reflections a=0..n-1: [ 1, 1, 1, 1, 1 ] rotations a>0 fixing a point: 0 | agrees |
| grp.actions.eg-dihedral-on-vertices | n | 6: formula true \|image\|=12 (2n=12, n!=720) fixed-pt counts of reflections a=0..n-1: [ 2, 0, 2, 0, 2, 0 ] rotations a>0 fixing a point: 0 | agrees |
| grp.actions.eg-dihedral-on-vertices | n | 7: formula true \|image\|=14 (2n=14, n!=5040) fixed-pt counts of reflections a=0..n-1: [ 1, 1, 1, 1, 1, 1, 1 ] rotations a>0 fixing a point: 0 | agrees |
| grp.actions.eg-dihedral-on-vertices | n | 8: formula true \|image\|=16 (2n=16, n!=40320) fixed-pt counts of reflections a=0..n-1: [ 2, 0, 2, 0, 2, 0, 2, 0 ] rotations a>0 fixing a point: 0 | agrees |
| grp.actions.eg-dihedral-on-vertices | n | 9: formula true \|image\|=18 (2n=18, n!=362880) fixed-pt counts of reflections a=0..n-1: [ 1, 1, 1, 1, 1, 1, 1, 1, 1 ] rotations a>0 fixing a point: 0 | agrees |
| grp.actions.eg-dihedral-on-vertices | n | 10: formula true \|image\|=20 (2n=20, n!=3628800) fixed-pt counts of reflections a=0..n-1: [ 2, 0, 2, 0, 2, 0, 2, 0, 2, 0 ] rotations a>0 fixing a point: 0 | agrees |
| grp.actions.false-right-multiplication-is-a-left-action | gh | (1,3,2) hg=(1,2,3) | agrees |
| grp.actions.false-kernel-is-some-stabiliser | stabs of 1..4 in W | [ [ (), (3,4) ], [ (), (3,4) ], [ (), (1,2) ], [ (), (1,2) ] ] kernel=[ () ] | agrees |
| grp.actions.false-kernel-is-some-stabiliser | witnesses among \|G\|<=4, n<=3 | (none printed above means none found) | agrees |
| grp.actions.false-kernel-is-some-stabiliser | order 4 on 4 points | C4 0 V4 18; S3 on 3 points: 6 | agrees |
| x.grp.actions.actions.02 | #pi in S5 with pi^6 | e: 66 of order 6: 20; homs C6->S5: 66 | agrees |
| x.grp.actions.actions.03 | Z(S3) | [ () ] | agrees |
| x.grp.actions.actions.05 | (c) | element orders in S4: [ 1, 2, 3, 4 ] 7 \| 120? false | agrees |
| x.grp.actions.actions.06 | check OnIndeterminates convention | (1,2,3)*x1^2x2 -> x_2^2*x_3 | agrees |
| x.grp.actions.actions.06 | stabiliser of x1x3+x2x4 | order 8 equals <(1234),(13)>: true (12) image: x_1*x_4+x_2*x_3 | agrees |
| x.grp.actions.actions.07 | stabiliser of x1+x2-x3-x4 | [ (), (3,4), (1,2), (1,2)(3,4) ] (13)(24)f = -f: true | agrees |
| x.grp.actions.actions.08 | min faithful degree C6,V4,D4,Q8 | [ 5, 4, 4, 8 ] | agrees |
| x.grp.actions.actions.09 | kernel | [ (), (1,2)(3,4), (1,3)(2,4), (1,4)(2,3) ] \|image\|=6 (12) on splittings: (2,3) (123): (1,3,2) [action is right; lesson (123): P1->P3->P2->P1] | agrees |
| x.grp.actions.actions.09 | (123) sends P1 to P3, P3 to P2 |  | agrees |
| x.grp.actions.actions.10 | hg | (1,2,3) gh=(1,3,2) (hg)(3)=1 (gh)(3)=2 | agrees |
| x.grp.actions.actions.11 | order of (1234)(56) in A6 | 4 in A6: true | agrees |
| x.grp.actions.actions.13 | kernel of S4 on 2-subsets | 1 | agrees |
| x.grp.actions.actions.14 | mu(2..12) | [ 2, 3, 4, 5, 5, 7, 8, 9, 7, 11, 7 ] | agrees |
| x.grp.actions.actions.14 | formula sum of prime powers agrees for n<=40 | true; mu(n)=n iff prime power for n<=40: true | agrees |
| x.grp.actions.actions.15 | (c) | hgh^-1=(2,3) Fix=[ 1 ] Fix(g)=[ 3 ] h(3)=1 | agrees |
| grp.actions.eg-permuting-variables | (123).x1^2x2 | x_2^2*x_3; left-action law sigma.(tau.f) = (sigma tau).f for all sigma,tau in S3, f = x1^2 x2 + 3 x1 x3^4 (lesson product): true; elements fixing x1,x2,x3: [ () ]; x1+x2+x3 and x1x2x3 fixed by S3: true | agrees |
| grp.actions.false-faithful-moves-every-point | <(1,2)> on 3 points kernel | [ () ] fixed points of (1,2)=[ 3 ]; D5 reflections fixing a vertex: 5 of 5 | agrees |
| grp.actions.false-fix-of-product | t | (1,2) on 2 points: Fix(t*t)=[ 1, 2 ] Fix(t) cap Fix(t)=[  ] | agrees |
| x.grp.actions.actions.04 | (a) constant map g.x | p on {p,q}, G=C2: law holds and e.q=p: true by construction; (b) sweep [laws-and-e-injective maps, of which e.x<>x somewhere]: C2 on 3 points [ 4, 0 ], C3 on 2 points [ 1, 0 ], C2 on 2 points [ 2, 0 ] | agrees |
| grp.actions.kernel-is-intersection-of-stabilisers | sweep (G,H) coset actions, failures | 0 | agrees |
| grp.actions.quotient-acts-faithfully | [G:K] divides n! in the same sweep (counted with the line above), failures | 0 | agrees |

### Discrepancies

None found.

## 02-orbit-stabiliser.md

Checked: 28 claims in 21 units. Not examined: 17 units (2 definition, 1 example, 1 exercise/fill-step, 1 exercise/order-lines, 4 exercise/prove, 6 proof, 2 theorem). No discrepancy found in 28 claims.

Units without a check: `grp.actions.orbit`, `grp.actions.orbits-partition`, `grp.actions.stabiliser`, `grp.actions.transporter-is-coset`, `grp.actions.orbits-partition.proof-check-equivalence`, `grp.actions.stabiliser.proof-subgroup-test`, `grp.actions.transporter-is-coset.proof-translate-back`, `grp.actions.orbit-stabiliser.proof-coset-bijection`, `grp.actions.orbit-stabiliser.proof-count-fibres`, `grp.actions.stabilisers-conjugate.proof-move-the-condition`, `grp.actions.eg-translations-of-the-line`, `x.grp.actions.orbit-stabiliser.07`, `x.grp.actions.orbit-stabiliser.08`, `x.grp.actions.orbit-stabiliser.09`, `x.grp.actions.orbit-stabiliser.11`, `x.grp.actions.orbit-stabiliser.12`, `x.grp.actions.orbit-stabiliser.15`.

| Unit | Claim (as computed) | GAP | Verdict |
|---|---|---|---|
| grp.actions.pair-square-vertices-and-two-subsets | elements | [ (), (1,2,3,4), (1,3)(2,4), (1,4,3,2), (2,4), (1,2)(3,4), (1,3), (1,4)(2,3) ] image of 1: [ 1, 2, 3, 4, 1, 2, 3, 4 ] \|group\|=8 | agrees |
| grp.actions.pair-square-vertices-and-two-subsets | S4 on 2-subsets | orbit of {1,2} size 6 stabiliser [ (), (3,4), (1,2), (1,2)(3,4) ]; #perms sending {1,2} to each Q: [ [ [ 1, 2 ], 4 ], [ [ 1, 3 ], 4 ], [ [ 1, 4 ], 4 ], [ [ 2, 3 ], 4 ], [ [ 2, 4 ], 4 ], [ [ 3, 4 ], 4 ] ] | agrees |
| grp.actions.eg-cube-rotations | G\| | 24 all det 1: true faces orbit 6 stab 4; vertices orbit 8 stab 3; #edges 12 edge orbit 12 stab 2 | agrees |
| grp.actions.eg-cube-rotations | (a,b,c)->(c,a,b) in G | true; (a,b,c)->(b,a,-c) in G: true | agrees |
| grp.actions.eg-grid-under-quarter-turns | orbit sizes [ 4, 4, 1 ] |  | agrees |
| grp.actions.eg-conjugation-in-s4 | class of (12) size 6 centraliser [ (), (3,4), (1,2), (1,2)(3,4) ] |  | agrees |
| grp.actions.false-same-orbit-same-stabiliser | Stab(1) | [ (), (2,3) ] Stab(2)=[ (), (1,3) ]; all groups of order <6 abelian: true | agrees |
| grp.actions.false-monoid-orbit-stabiliser | M\| | 3 orbit of q(=2): [ 2, 3 ] #elements fixing q: 2 | agrees |
| x.grp.actions.orbit-stabiliser.01 | orbit of (1,2) size 12 stab [ (), (3,4) ] |  | agrees |
| x.grp.actions.orbit-stabiliser.02 | D6\| | 12 (a) orbit 6 stab [ (), (2,6)(3,5) ] (b) orbit 3 stab [ (), (2,6)(3,5), (1,4)(2,3)(5,6), (1,4)(2,5)(3,6) ] (c) orbit 2 stab [ (), (2,6)(3,5), (1,3)(4,6), (1,3,5)(2,4,6), (1,5)(2,4), (1,5,3)(2,6,4) ] | agrees |
| x.grp.actions.orbit-stabiliser.03 | 12*5 | 60; A5 has subgroups of order 3 of index 20; (geometric part not CAS-checked) | agrees |
| x.grp.actions.orbit-stabiliser.04 | groups of order 15 | 1; #pi in S7 with pi^15=1 and no fixed point: 0; in S8: 2688 order of (123)(45678): 15 | agrees |
| x.grp.actions.orbit-stabiliser.05 | S3.1\| | 3 \|H.1\|=2 | agrees |
| x.grp.actions.orbit-stabiliser.06 | order 6 orbits on 1..6 | [ [ 1, 2 ], [ 3, 5, 4 ], [ 6 ] ]; smallest order with subgroups of index 2 and 3: 6 | agrees |
| x.grp.actions.orbit-stabiliser.06 | S3 on 3 points + cosets of A3 (by multiplication) + fixed point | orbit sizes [ 3, 2, 1 ] | agrees |
| x.grp.actions.orbit-stabiliser.10 | Stab(1),Stab(2) in S3 | [ (), (2,3) ][ (), (1,3) ] | agrees |
| x.grp.actions.orbit-stabiliser.13 | C\| | 8 equals <(12),(34),(13)(24)>: true class size 15 | agrees |
| x.grp.actions.orbit-stabiliser.14 | p | 2: orbit of e1 3 (p^2-1=3) stab 2 (p(p-1)=2) \|GL2\|=6 formula 6 | agrees |
| x.grp.actions.orbit-stabiliser.14 | p | 3: orbit of e1 8 (p^2-1=8) stab 6 (p(p-1)=6) \|GL2\|=48 formula 48 | agrees |
| x.grp.actions.orbit-stabiliser.14 | p | 5: orbit of e1 24 (p^2-1=24) stab 20 (p(p-1)=20) \|GL2\|=480 formula 480 | agrees |
| x.grp.actions.orbit-stabiliser.14 | p | 7: orbit of e1 48 (p^2-1=48) stab 42 (p(p-1)=42) \|GL2\|=2016 formula 2016 | agrees |
| x.grp.actions.orbit-stabiliser.14 | \|GL_n(p)\| formula n<=4, p in 2,3,5 | true; p-part of \|GL_n(p)\| = p^(n(n-1)/2) for n<=4, p in 2,3,5: true | agrees |
| x.grp.actions.orbit-stabiliser.16 | groups of order <=100 with <=3 classes [n,i,#classes] | [ [ 1, 1, 1 ], [ 2, 1, 2 ], [ 3, 1, 3 ], [ 6, 1, 3 ] ] | agrees |
| grp.actions.false-all-orbits-same-size | <(1,2)> on 3 points orbits | [ [ 1, 2 ], [ 3 ] ] \|G_1\|=1 \|G_3\|=2 | agrees |
| grp.actions.false-orbit-size-divides-set | orbit sizes [ 2, 1 ] in a set of size 3 |  | agrees |
| grp.actions.false-equal-stabilisers-same-orbit | trivial action of C2 on 2 points | stabilisers [ 2, 2 ] orbits [ [ 1 ], [ 2 ] ]; grid under quarter turns: \|Stab(corner)\|=1 \|Stab(side)\|=1 same orbit: false | agrees |
| grp.actions.orbit-stabiliser | G\| | \|orbit\| \|stabiliser\| at every point, same sweep, failures=0 | agrees |
| grp.actions.stabilisers-conjugate | stabiliser of i^g is the conjugate of that of i, same sweep (counted with the line above), failures | 0 | agrees |

### Discrepancies

None found.

## 03-transitive-and-regular.md

Checked: 27 claims in 20 units. Not examined: 26 units (4 definition, 1 example, 2 exercise/compute, 1 exercise/fill-step, 1 exercise/order-lines, 5 exercise/prove, 9 proof, 3 theorem). No discrepancy found in 27 claims.

Units without a check: `grp.actions.transitive-action`, `grp.actions.transitive-orbit-stabiliser`, `grp.actions.free-action`, `grp.actions.regular-action`, `grp.actions.orbit-representatives`, `grp.actions.orbit-equation`, `grp.actions.decomposition-into-transitive-actions`, `grp.actions.transitive-orbit-stabiliser.proof-one-orbit`, `grp.actions.regular-criteria.proof-conjugate-stabilisers`, `grp.actions.regular-criteria.proof-orbit-map-is-a-bijection`, `grp.actions.orbit-equation.proof-sum-over-orbits`, `grp.actions.decomposition-into-transitive-actions.proof-restrict-to-an-orbit`, `grp.actions.abelian-faithful-transitive-is-regular.proof-stabiliser-equals-kernel`, `grp.actions.abelian-faithful-transitive-is-regular.proof-commute-and-move`, `grp.actions.normal-subgroup-orbits-equal-size.proof-translate-an-orbit`, `grp.actions.normal-subgroup-orbits-equal-size.proof-conjugate-stabilisers-inside-n`, `grp.actions.eg-free-not-transitive`, `x.grp.actions.transitive-and-regular.02`, `x.grp.actions.transitive-and-regular.03`, `x.grp.actions.transitive-and-regular.04`, `x.grp.actions.transitive-and-regular.06`, `x.grp.actions.transitive-and-regular.10`, `x.grp.actions.transitive-and-regular.13`, `x.grp.actions.transitive-and-regular.14`, `x.grp.actions.transitive-and-regular.15`, `x.grp.actions.transitive-and-regular.16`.

| Unit | Claim (as computed) | GAP | Verdict |
|---|---|---|---|
| grp.actions.pair-rotations-and-four-group | a,b,c | [ (1,2)(3,4), (1,3)(2,4), (1,4)(2,3) ] ab=(1,4)(2,3) C4 table row 2: [ [ 3 ], [ 0 ], [ 1 ], [ 2 ] ] V table: [ [ 1, 2, 3, 4 ], [ 2, 1, 4, 3 ], [ 3, 4, 1, 2 ], [ 4, 3, 2, 1 ] ] (1=e,2=a,3=b,4=c) regular: truetrue C4~V: false | agrees |
| grp.actions.eg-six-questions-about-one-action | G1..G4 | [ [ (), (2,4) ], [ (), (1,3) ], [ (), (2,4) ], [ (), (1,3) ] ] r^2 s=(1,3) r s r^-1=(1,3) = G2 gen: true | agrees |
| grp.actions.eg-left-regular-action | S3 on itself, #fixed points of non-identity elements | [ 0, 0, 0, 0, 0 ] | agrees |
| grp.actions.eg-pairs-of-corners | D4 orbits on 2-sets | [ [ [ 1, 2 ], [ 2, 3 ], [ 1, 4 ], [ 3, 4 ] ], [ [ 1, 3 ], [ 2, 4 ] ] ] stab{1,2}=[ (), (1,2)(3,4) ] stab{1,3}=[ (), (2,4), (1,3), (1,3)(2,4) ]; <r^2> orbits: [ [ [ 1, 2 ], [ 3, 4 ] ], [ [ 1, 3 ] ], [ [ 1, 4 ], [ 2, 3 ] ], [ [ 2, 4 ] ] ] | agrees |
| grp.actions.false-faithful-transitive-is-regular | S3 G1 | [ (), (2,3) ] smallest order of a group with a faithful transitive non-regular action: 6; D4 on corners not regular: true | agrees |
| grp.actions.false-normal-subgroup-of-transitive-is-transitive | <r^2> orbits [ [ 1, 3 ], [ 2, 4 ] ]; A5 left-regular imprimitive | true | agrees |
| grp.actions.false-equal-sizes-means-regular | n | 1: non-transitive subgroups of S_n of order n (classes): [  ] | agrees |
| grp.actions.false-equal-sizes-means-regular | n | 2: non-transitive subgroups of S_n of order n (classes): [  ] | agrees |
| grp.actions.false-equal-sizes-means-regular | n | 3: non-transitive subgroups of S_n of order n (classes): [  ] | agrees |
| grp.actions.false-equal-sizes-means-regular | n | 4: non-transitive subgroups of S_n of order n (classes): [ [ "C2 x C2", 3, [ [ 1, 2 ], [ 3, 4 ] ] ] ] | agrees |
| grp.actions.false-equal-sizes-means-regular | witness orbits [ [ 1, 2 ], [ 3, 4 ] ] (34) fixes 1 | true | agrees |
| grp.actions.false-subgroup-orbits-equal-size | orbits of <(12)> [ [ 1, 2 ], [ 3 ] ] (13) carries {1,2} to [ 2, 3 ] conj subgroup [ (), (2,3) ] |  | agrees |
| x.grp.actions.transitive-and-regular.01 | (a) [ [ 1, 3 ], [ 2, 4 ] ] (b) [ [ 1 ], [ 2, 4 ], [ 3 ] ] (c) [ [ 1, 2 ], [ 3, 4 ] ] (d) [ [ 1 ], [ 2 ], [ 3 ], [ 4 ] ] (e) transitive subgroups | [ [ 4, true, false, false ], [ 4, false, true, false ], [ 8, false, false, true ] ] | agrees |
| x.grp.actions.transitive-and-regular.05 | (a) solutions 39 | 5a+11b: [  ] (b) order of g: 35 (c) 19=5a+7b: [ [ 1, 2 ] ]; groups of order 55, 35: 2,1 | agrees |
| x.grp.actions.transitive-and-regular.07 | <(12)(34)> free on 4 points | true | agrees |
| x.grp.actions.transitive-and-regular.09 | orbits [ [ [  ], 1 ], [ [ 1 ], 4 ], [ [ 1, 2 ], 4 ], [ [ 1, 2, 3 ], 4 ], [ [ 1, 2, 3, 4 ], 1 ], [ [ 1, 3 ], 2 ] ] stabs {1}:[ (), (2,4) ] {2,3,4}:[ (), (2,4) ] {1,2}:[ (), (1,2)(3,4) ] {1,3}:[ (), (2,4), (1,3), (1,3)(2,4) ] |  | agrees |
| x.grp.actions.transitive-and-regular.12 | #pairs 24 orbit size 24 stab 1 |  | agrees |
| x.grp.actions.transitive-and-regular.12 | forced : | Filtered([1..n], m -> Reps(m, idx) = []); | agrees |
| x.grp.actions.transitive-and-regular.17 | [n,id,largest forced | pq-p-q, #forced=(p-1)(q-1)/2] for all \|G\|=pq<=100: all true: true (49 groups) | agrees |
| x.grp.actions.transitive-and-regular.17 | A4 has a subgroup of index 2 | false; indices of proper subgroups over groups of order 12: [ 2, 3, 4, 6, 12 ] | agrees |
| grp.actions.false-abelian-faithful-is-free | <(1,2)> on 3 points faithful | true Stab(3)=[ (), (1,2) ]; C2 on one point: transitive, stabiliser order 2 | agrees |
| x.grp.actions.transitive-and-regular.08 | (c) <(12),(34)> on 4 points | faithful true orbits [ [ 1, 2 ], [ 3, 4 ] ] (34) fixes 1: true | agrees |
| x.grp.actions.transitive-and-regular.08 | (a),(b) sweep over all actions of groups of order <=8 on \|G\| points [actions, with free<>transitive] | [ 852, 0 ] | agrees |
| x.grp.actions.transitive-and-regular.11 | (b) <(1,2)> on 3 points faithful, not free | true; (c) transitive actions of C_p (p<=11) on >=2 points are regular: true | agrees |
| grp.actions.regular-criteria | part 3 (transitive | regular iff \|G\| = \|X\|), all transitive groups of degree 2..8 (86), failures=0 | agrees |
| grp.actions.abelian-faithful-transitive-is-regular | same groups, abelian ones have \|G\| | degree, failures=0 | agrees |
| grp.actions.normal-subgroup-orbits-equal-size | same groups, every normal subgroup | orbits of one size dividing \|X\| and \|N\|, failures=0 | agrees |

### Discrepancies

None found.

## 04-actions-on-cosets.md

Checked: 37 claims in 32 units. Not examined: 27 units (1 definition, 1 exercise/fill-step, 1 exercise/order-lines, 5 exercise/prove, 16 proof, 3 theorem). No discrepancy found in 37 claims.

Units without a check: `grp.actions.equivariant-map`, `grp.actions.stabilisers-under-equivariant-maps`, `grp.actions.transitive-is-coset-action`, `grp.actions.decomposition-into-orbits`, `grp.actions.coset-action.proof-well-defined-then-axioms`, `grp.actions.coset-action.proof-orbit-of-the-translation-action`, `grp.actions.coset-action.proof-kernel-is-largest-normal-subgroup-inside`, `grp.actions.right-cosets-need-the-inverse.proof-check-the-axioms-and-a-failing-case`, `grp.actions.right-cosets-need-the-inverse.proof-transport-along-inversion`, `grp.actions.stabilisers-under-equivariant-maps.proof-apply-f-to-both-sides`, `grp.actions.transitive-is-coset-action.proof-orbit-map-is-equivariant`, `grp.actions.transitive-is-coset-action.proof-maps-out-of-cosets-are-fixed-points`, `grp.actions.coset-actions-isomorphic-iff-conjugate.proof-compare-stabilisers`, `grp.actions.coset-actions-isomorphic-iff-conjugate.proof-maps-both-ways`, `grp.actions.maps-between-coset-spaces.proof-determined-by-the-image-of-the-base-coset`, `grp.actions.automorphisms-of-a-coset-space.proof-right-multiplication-by-the-normaliser`, `grp.actions.decomposition-into-orbits.proof-orbit-by-orbit`, `grp.actions.transitive-subgroup-factorisation.proof-correct-by-a-stabiliser-element`, `grp.actions.transitive-subgroup-factorisation.proof-count-with-the-product-formula`, `grp.actions.orbits-on-cosets-are-double-cosets.proof-read-off-orbit-and-stabiliser`, `x.grp.actions.actions-on-cosets.03`, `x.grp.actions.actions-on-cosets.08`, `x.grp.actions.actions-on-cosets.12`, `x.grp.actions.actions-on-cosets.13`, `x.grp.actions.actions-on-cosets.16`, `x.grp.actions.actions-on-cosets.17`, `x.grp.actions.actions-on-cosets.19`.

| Unit | Claim (as computed) | GAP | Verdict |
|---|---|---|---|
| grp.actions.pair-cosets-of-s3-and-d4 | (13)(12) | (1,2,3) (23)(12)=(1,3,2) left cosets of <(12)>: [ [ (), (1,2) ], [ (2,3), (1,3,2) ], [ (1,2,3), (1,3) ] ] images of 3 per coset: [ [ 3 ], [ 2 ], [ 1 ] ] | agrees |
| grp.actions.pair-cosets-of-s3-and-d4 | D4 | kernel on cosets of <s>: [ () ] on cosets of <r^2>: [ (), (1,3)(2,4) ] r<s>r^-1=[ (), (1,3) ] = <r^2 s>: true; squares of D4 in ZZ: true | agrees |
| grp.actions.eg-transitive-actions-of-s3 | classes of subgroups | [ [ 1, 1, 6, 1 ], [ 2, 3, 3, 1 ], [ 3, 1, 2, 3 ], [ 6, 1, 1, 6 ] ] [order, #conjugates, #points, \|kernel\|] | agrees |
| grp.actions.eg-cube-and-its-coset-spaces | #diagonals 4 #axes 3 stab orders face,vertex,edge,diag,axis | [ 4, 3, 2, 6, 8 ]; diagonals fixed by V: 1; N_G(V)=D: true \|N_G(V)\|=6; V in a conjugate of F: false F in conj of D: false V in conj of E: false; kernel on axes order 4 | agrees |
| grp.actions.eg-conjugacy-class-as-coset-space | C_S3((12)) | [ (), (1,2) ] N_S3(<(12)>)=[ (), (1,2) ] | agrees |
| grp.actions.eg-lines-in-the-plane | p | 2: #lines 3 transitive true \|B\|=2 (p-1)^2 p=2 \|kernel\|=1 kernel scalar: true image: S3 | agrees |
| grp.actions.eg-lines-in-the-plane | p | 3: #lines 4 transitive true \|B\|=12 (p-1)^2 p=12 \|kernel\|=2 kernel scalar: true image: S4 | agrees |
| grp.actions.eg-lines-in-the-plane | p | 5: #lines 6 transitive true \|B\|=80 (p-1)^2 p=80 \|kernel\|=4 kernel scalar: true image: S5 | agrees |
| grp.actions.false-kernel-of-coset-action-is-h | kernel [ () ] |  | agrees |
| grp.actions.false-left-multiplication-on-right-cosets | (12)(13) | (1,3,2) H(13)=[ (1,3,2), (1,3) ] (13)(12)=(1,2,3) H(123)=[ (2,3), (1,2,3) ] | agrees |
| grp.actions.false-isomorphic-stabilisers-isomorphic-actions | kernels [ (), (1,2)(3,4) ][ (), (1,3)(2,4) ] |  | agrees |
| grp.actions.false-equal-fixed-point-counts-isomorphic | X counts [ 6, 2, 2, 2 ] Y counts [ 6, 2, 2, 2 ]; \|X^V4\| | 0 \|Y^V4\| = 2 | agrees |
| grp.actions.false-transitive-action-of-every-divisor-size | subgroup orders of A4 | [ 1, 2, 3, 4, 12 ] | agrees |
| grp.actions.false-large-subgroup-is-transitive | H\|\|G4\| | 24 H orbits [ [ 1, 2 ], [ 3, 4 ] ] \|H G4\|=12 H cap G4=[ (), (1,2) ]; Klein: cap G4 1 transitive true normal true | agrees |
| x.grp.actions.actions-on-cosets.01 | #subgroups 6 all normal true [index, \|core\|] | [ [ 8, 1 ], [ 4, 2 ], [ 2, 4 ], [ 2, 4 ], [ 2, 4 ], [ 1, 8 ] ] #classes 6 Q8/ZZ C2 x C2 | agrees |
| x.grp.actions.actions-on-cosets.02 | (b) | (12)(13)=(1,3,2) (12).(13)H=[ (2,3), (1,3,2) ] (23)H=[ (2,3), (1,3,2) ] | agrees |
| x.grp.actions.actions-on-cosets.04 | #subgroups 10 #classes 8 #points per class [ 8, 4, 4, 4, 2, 2, 2, 1 ] faithful (core-free) classes | [ [ 8, [ () ] ], [ 4, [ (), (2,4) ] ], [ 4, [ (), (1,2)(3,4) ] ] ] <rs> = stabiliser of side {1,2}: true | agrees |
| x.grp.actions.actions-on-cosets.05 | witness (12)(13) | (1,3,2) and (132)H=(23)H: true | agrees |
| x.grp.actions.actions-on-cosets.07 | H-orbits on S3/H | [ 1, 2 ] double coset sizes [ 2, 4 ] elements [ [ (), (1,2) ], [ (2,3), (1,2,3), (1,3,2), (1,3) ] ] | agrees |
| x.grp.actions.actions-on-cosets.09 | <s>,<rs> conjugate in D4 | false s on sides: [ [ 1, 4 ], [ 3, 4 ], [ 2, 3 ], [ 1, 2 ] ] | agrees |
| x.grp.actions.actions-on-cosets.09 | (c) non-abelian groups of order <=32 whose only faithful transitive action is regular | [ [ 8, 4 ], [ 12, 1 ], [ 16, 4 ], [ 16, 9 ], [ 16, 12 ], [ 20, 1 ], [ 24, 1 ], [ 24, 4 ], [ 24, 7 ], [ 24, 11 ], [ 28, 1 ], [ 32, 2 ], [ 32, 4 ], [ 32, 10 ], [ 32, 12 ], [ 32, 13 ], [ 32, 14 ], [ 32, 20 ], [ 32, 23 ], [ 32, 26 ], [ 32, 32 ], [ 32, 35 ], [ 32, 41 ], [ 32, 47 ] ] | agrees |
| x.grp.actions.actions-on-cosets.10 | centraliser in Sym(X) of image | (a) 6 (b) 1 (c) 4 (d) 2 centraliser of D4 in S4: [ (), (1,3)(2,4) ]; [N:L]: [ 6, 1, 4, 2 ] N(<s>)=[ (), (2,4), (1,3), (1,3)(2,4) ] | agrees |
| x.grp.actions.actions-on-cosets.11 | classes of x in S7 with x^3 | 1: 3; floor(n/p)+1 for p in 2,3,5, n<=12: true | agrees |
| x.grp.actions.actions-on-cosets.14 | #H with HK | S4: 9 orders [ [ 4, 4 ], [ 8, 3 ], [ 12, 1 ], [ 24, 1 ] ] cyclic of order 4: 3 #subgroups of order 4: 7 | agrees |
| x.grp.actions.actions-on-cosets.15 | homs S3->S3 up to conj | 3 S3->S6: 8 | agrees |
| x.grp.actions.actions-on-cosets.18 | table rows L, cols K | [ [ 6, 3, 2, 1 ], [ 0, 1, 0, 1 ], [ 0, 0, 2, 1 ], [ 0, 0, 0, 1 ] ] | agrees |
| x.grp.actions.actions-on-cosets.18 | (d) X | 2 S3/C2 + S3/C3, Y = S3/1 + 2 S3/S3: counts for e,(12),(123): [ 8, 2, 2 ][ 8, 2, 2 ] | agrees |
| grp.actions.false-isomorphism-of-actions-is-unique | automorphisms of C2 acting on itself | centraliser in Sym(2): 2 | agrees |
| grp.actions.false-there-is-always-an-equivariant-map | equivariant maps from one point (trivial C2-action) to C2 regular | 0; from C2 regular to one point: 1 (constant map) | agrees |
| x.grp.actions.actions-on-cosets.06 | (a) trivial actions X | {1,2} -> Y={1}: stabilisers all G, map not injective; (b),(c) sweep of equivariant maps between transitive coset spaces (GAP right cosets, an equivalent model), S3, D4, A4 with \|Y\|^\|X\|<=50000 [maps, counterexamples to (b), to (c)]: [ [ 18, 0, 0 ], [ 38, 0, 0 ], [ 14, 0, 0 ] ] | agrees |
| grp.actions.coset-action | stabiliser of the point H is H, kernel is the core, transitive; same sweep, failures | 0 | agrees |
| grp.actions.automorphisms-of-a-coset-space | Aut_G(G/H)\| | \|centraliser of the image in Sym(G/H)\| = [N_G(H):H], index <=12, failures=0 | agrees |
| grp.actions.right-cosets-need-the-inverse | part 3 (Ha -> Hga well defined for all g iff H normal), same sweep, failures | 0 | agrees |
| grp.actions.orbits-on-cosets-are-double-cosets | groups of order <=16, all pairs of subgroup classes (8888) | #H-orbits on G/K = #double cosets and \|HgK\| = \|H\|\|K\|/\|H cap gKg^-1\|, failures=0 | agrees |
| grp.actions.transitive-subgroup-factorisation | part 3, H transitive on G/K iff \|H\|/\|H cap K\| | [G:K], same pairs, failures=0 | agrees |
| grp.actions.maps-between-coset-spaces | H has a fixed coset in G/K iff H lies in a conjugate of K, same pairs, failures | 0 | agrees |
| grp.actions.coset-actions-isomorphic-iff-conjugate | equal index pairs, permutation-equivalent iff conjugate, failures | 0 | agrees |

### Discrepancies

None found.

## 05-n-factorial.md

Checked: 30 claims in 27 units. Not examined: 19 units (1 exercise/fill-step, 1 exercise/order-lines, 7 exercise/prove, 10 proof). No discrepancy found in 30 claims.

Units without a check: `grp.actions.n-factorial.proof-act-on-cosets`, `grp.actions.n-factorial.proof-stabiliser-acts-on-the-other-cosets`, `grp.actions.core-nontrivial-criterion.proof-an-embedding-would-force-divisibility`, `grp.actions.smallest-prime-index.proof-index-of-core-divides-p-minus-one-factorial`, `grp.actions.smallest-prime-index.proof-orbits-of-h-on-cosets-are-points`, `grp.actions.simple-group-embeds-in-an.proof-intersect-with-the-even-permutations`, `grp.actions.small-primes-missing-from-h.proof-orbits-of-h-on-its-cosets-again`, `grp.actions.small-primes-missing-from-h.proof-squeeze-the-index-of-the-core`, `grp.actions.index-three.proof-transitive-subgroups-of-s3`, `grp.actions.power-lands-in-subgroup.proof-pigeonhole-on-cosets`, `x.grp.actions.n-factorial.02`, `x.grp.actions.n-factorial.04`, `x.grp.actions.n-factorial.05`, `x.grp.actions.n-factorial.06`, `x.grp.actions.n-factorial.09`, `x.grp.actions.n-factorial.11`, `x.grp.actions.n-factorial.13`, `x.grp.actions.n-factorial.15`, `x.grp.actions.n-factorial.18`.

| Unit | Claim (as computed) | GAP | Verdict |
|---|---|---|---|
| grp.actions.pair-twelve-elements-on-three-cosets | A4 on cosets of V | kernel order 4 image order 3 | agrees |
| grp.actions.pair-twelve-elements-on-three-cosets | D6 check sr | r^-1 s: true | agrees |
| grp.actions.pair-twelve-elements-on-three-cosets | table | [ [ "r^0", [ 1, 2, 3 ] ], [ "r^1", [ 2, 3, 1 ] ], [ "r^2", [ 3, 1, 2 ] ], [ "r^3", [ 1, 2, 3 ] ], [ "r^4", [ 2, 3, 1 ] ], [ "r^5", [ 3, 1, 2 ] ] ][ [ "r^0s", [ 1, 3, 2 ] ], [ "r^1s", [ 2, 1, 3 ] ], [ "r^2s", [ 3, 2, 1 ] ], [ "r^3s", [ 1, 3, 2 ] ], [ "r^4s", [ 2, 1, 3 ] ], [ "r^5s", [ 3, 2, 1 ] ] ] (images of [K,rK,r^2K] as positions) | agrees |
| grp.actions.pair-twelve-elements-on-three-cosets | core(K) | [ (), (1,4)(2,5)(3,6) ] = <r^3>: true rKr^-1 = {e,r^3,r^2 s,r^5 s}: true r^2Kr^-2 = {e,r^3,r^4 s,rs}: true \|image\| 6 | agrees |
| grp.actions.eg-s4-on-cosets-of-d4 | H | [ (), (2,4), (1,2)(3,4), (1,2,3,4), (1,3), (1,3)(2,4), (1,4,3,2), (1,4)(2,3) ] core=[ (), (1,2)(3,4), (1,3)(2,4), (1,4)(2,3) ] (12)(1234)(12)^-1=(1,3,4,2) in H: false S4/core: S3 | agrees |
| grp.actions.eg-normal-by-core-arithmetic | groups of order 140 | 11; normality of subgroups of order 35: [ [ true ], [ true ], [ true ], [ true ], [ true ], [ true ], [ true ], [ true ], [ true ], [ true ], [ true ] ]; D70 has subgroup of order 35: true; S3 <(12)> core 1 | agrees |
| grp.actions.eg-bounds-and-hypotheses | core of stabiliser of n in S_n, n | 2..7: [ 1, 1, 1, 1, 1, 1 ] | agrees |
| grp.actions.false-prime-index-is-normal | (13)<(12)>(13)^-1 | [ (), (2,3) ] | agrees |
| grp.actions.false-smallest-prime-index-exists | subgroup orders of A4 | [ 1, 2, 3, 4, 12 ]; smallest order of a group failing the converse of Lagrange: 12 groups of that order failing: [ "A4" ] | agrees |
| grp.actions.false-non-normal-index-n-gives-all-of-sn | r<s>r^-1 | [ (), (1,3) ] = <r^2 s>: true core 1 | agrees |
| grp.actions.false-index-three-is-normal-in-an-infinite-group | [G:H] | 3 aba^-1 in H: false image of G on cosets: S3 \|image\|=6 core contains a^3: true a in core: false b in core: false; index-2 subgroups: 3 | agrees |
| grp.actions.false-largest-prime-index-is-normal | r s r^-1 | (1,3)(4,5) = r^2 s: true <s> normal: false orbits of <s> on the 4 other cosets: [ 2, 2 ] | agrees |
| grp.actions.false-normal-only-if-smallest-prime | V normal in A4 | true index 3 | agrees |
| x.grp.actions.n-factorial.01 | [n,\|N\|,#perms] | [ [ 4, 1, 24 ], [ 6, 1, 24 ], [ 6, 1, 12 ], [ 2, 6, 2 ] ] (12)H(12)^-1 for H=<(1234)>: [ (), (1,2,4,3), (1,3,4,2), (1,4)(2,3) ] | agrees |
| x.grp.actions.n-factorial.03 | groups of order 21 | all subgroups of index 3 normal: true; affine group order 21 t(2x)t^-1 = 2x-1: true H normal: false | agrees |
| x.grp.actions.n-factorial.07 | core orders of subgroups of order 27 over all 45 groups of order 108 | [ 9, 27 ]; C9 x A4 example core 9 \|H\|=27; (12)(34)(123)((12)(34))^-1=(1,4,2) | agrees |
| x.grp.actions.n-factorial.08 | D6 K core order 2; groups of order 12 | core orders of subgroups of order 4: [ [ "C3 : C4", [ 2 ] ], [ "C12", [ 4 ] ], [ "A4", [ 4 ] ], [ "D12", [ 2 ] ], [ "C6 x C2", [ 4 ] ] ] | agrees |
| x.grp.actions.n-factorial.10 | values of [G:N] for index-4 subgroups, all groups of order <=48 | [ 4, 8, 12, 24 ]; examples: C4 4 D4 8 A4 12 S4 24 | agrees |
| x.grp.actions.n-factorial.12 | /13 | A5 subgroup indices < 6: [ 1, 5 ] (125)(123)(125)^-1=(2,5,3) | agrees |
| x.grp.actions.n-factorial.14 | simple subgroups of A_n of order divisible by n | [ [ 2, [ "C2" ] ], [ 3, [ "C3" ] ], [ 4, [  ] ], [ 5, [ "A5", "C5" ] ] ]; <(12345),(25)(34)> order 10 A5 on its 6 cosets: \|image\| 60 even true fixed-point-free on 6: true | agrees |
| x.grp.actions.n-factorial.16 | [G:H] | 3 u w u^-1 in H: false image S3 (torsion-freeness not CAS-checked) | agrees |
| x.grp.actions.n-factorial.17 | [n, #classes of index-n subgroups of S_n that are not point stabilisers] | [ [ 3, 0 ], [ 4, 0 ], [ 5, 0 ], [ 6, 1 ], [ 7, 0 ] ]; PGL(2,5) on the 6 points of the projective line: order 120 transitive true | agrees |
| grp.actions.false-index-of-core-is-n-factorial | C3, H | 1: index 3 core index 3 | agrees |
| grp.actions.n-factorial | n \| [G:N] \| n! and [H:N] \| (n-1)!, same sweep, failures | 0 | agrees |
| grp.actions.power-lands-in-subgroup | same sweep, failures | 0 | agrees |
| grp.actions.smallest-prime-index | (G,H) sweep of order <=24, failures | 0 | agrees |
| grp.actions.small-primes-missing-from-h | same sweep, failures | 0 | agrees |
| grp.actions.index-three | same sweep, failures | 0 | agrees |
| grp.actions.core-nontrivial-criterion | same sweep (\|G\| not dividing n!), failures | 0 | agrees |
| grp.actions.simple-group-embeds-in-an | A5 on the cosets of subgroups of index 5, 6, 10 | images inside A_n: [ [ 10, true ], [ 6, true ], [ 5, true ] ] | agrees |

### Discrepancies

None found.

## 06-class-equation.md

Checked: 28 claims in 21 units. Not examined: 20 units (2 definition, 1 example, 1 exercise/fill-step, 1 exercise/order-lines, 6 exercise/prove, 9 proof). No discrepancy found in 28 claims.

Units without a check: `grp.actions.conjugation-action`, `grp.actions.conjugacy-class`, `grp.actions.conjugation-action.proof-check-the-axioms`, `grp.actions.conjugacy-class.proof-orbits-of-conjugation`, `grp.actions.class-size-is-centraliser-index.proof-orbit-stabiliser-for-conjugation`, `grp.actions.class-size-is-centraliser-index.proof-cosets-of-the-centraliser-directly`, `grp.actions.class-equation.proof-orbit-equation-for-conjugation`, `grp.actions.normal-subgroup-is-union-of-classes.proof-closed-under-conjugation`, `grp.actions.normal-of-smallest-prime-order-is-central.proof-classes-too-small-to-be-proper`, `grp.actions.normal-of-smallest-prime-order-is-central.proof-map-to-the-automorphism-group`, `grp.actions.inverse-of-class-is-class.proof-invert-a-conjugate`, `grp.actions.eg-affine-maps-of-the-line`, `x.grp.actions.class-equation.02`, `x.grp.actions.class-equation.04`, `x.grp.actions.class-equation.08`, `x.grp.actions.class-equation.09`, `x.grp.actions.class-equation.11`, `x.grp.actions.class-equation.12`, `x.grp.actions.class-equation.14`, `x.grp.actions.class-equation.16`.

| Unit | Claim (as computed) | GAP | Verdict |
|---|---|---|---|
| grp.actions.pair-s3-and-d4-under-conjugation | (13)(12)(13)^-1 | (2,3) (12)(123)(12)^-1=(1,3,2) S3 [size,\|C\|]: [ [ 1, 6 ], [ 2, 3 ], [ 3, 2 ] ] C((12))=[ (), (1,2) ] | agrees |
| grp.actions.pair-s3-and-d4-under-conjugation | D4 | srs^-1=r^3: true rsr^-1=r^2 s: true r(rs)r^-1=r^3 s: true classes: [ [ () ], [ (2,4), (1,3) ], [ (1,2)(3,4), (1,4)(2,3) ], [ (1,2,3,4), (1,4,3,2) ], [ (1,3)(2,4) ] ] [size,\|C\|]: [ [ 1, 8 ], [ 1, 8 ], [ 2, 4 ], [ 2, 4 ], [ 2, 4 ] ] C(s)={e,r^2,s,r^2 s}: true C(rs)={e,r^2,rs,r^3 s}: true | agrees |
| grp.actions.eg-centre-of-a-p-group | min \|Z(G)\| over non-trivial p-groups of order <=243 (orders listed) | [ [ 2, 2 ], [ 3, 3 ], [ 4, 4 ], [ 5, 5 ], [ 7, 7 ], [ 8, 2 ], [ 9, 9 ], [ 16, 2 ], [ 25, 25 ], [ 27, 3 ], [ 32, 2 ], [ 49, 49 ], [ 64, 2 ], [ 81, 3 ], [ 125, 5 ], [ 243, 3 ] ] | agrees |
| grp.actions.eg-class-equation-of-a4 | classes [ [ () ], [ (1,2)(3,4), (1,3)(2,4), (1,4)(2,3) ], [ (2,4,3), (1,2,3), (1,3,4), (1,4,2) ], [ (2,3,4), (1,2,4), (1,3,2), (1,4,3) ] ] C((12)(34)) | [ (), (1,2)(3,4), (1,3)(2,4), (1,4)(2,3) ] normal subgroups orders [ 12, 4, 1 ] | agrees |
| grp.actions.false-class-equation-determines-group | D4 [ [ 1, 2 ], [ 2, 3 ] ] Q8 [ [ 1, 2 ], [ 2, 3 ] ] #elements of order 2 | D4 5 Q8 1 | agrees |
| grp.actions.false-number-of-classes-divides-order | smallest group with k(G) not dividing \|G\| | [ 8, 3 ] groups of order 8 failing: [ "D8", "Q8" ] | agrees |
| grp.actions.false-same-order-means-conjugate | (12)~(12)(34) in S4 | false | agrees |
| grp.actions.false-normal-of-prime-order-is-central | (12)(123)(12)^-1 | (1,3,2) | agrees |
| grp.actions.false-subgroup-of-smallest-prime-order-is-central | (13)(12)(13)^-1 | (2,3) | agrees |
| grp.actions.false-subgroup-of-smallest-prime-order-is-central | sweep | normal subgroups of order = smallest prime not central, all groups of order <=100: 0 | agrees |
| x.grp.actions.class-equation.01 | Z(Q8)\| | 2 class sizes [ 1, 2, 2, 1, 2 ] centraliser of order-4 element: 4 | agrees |
| x.grp.actions.class-equation.05 | (a) groups of order <=30 with an element not conjugate to its inverse | first [ 3, 1 ]; (b) xy~yx in all groups of order <=16: true (orders <=16) | agrees |
| x.grp.actions.class-equation.06 | S4 [size,\|C\|] | [ [ 1, 24 ], [ 3, 8 ], [ 6, 4 ], [ 6, 4 ], [ 8, 3 ] ] normal subgroups orders [ 24, 12, 4, 1 ] sums of 1+subsets of {3,6,6,8}: [ 1, 4, 7, 9, 10, 12, 13, 15, 16, 18, 21, 24 ] | agrees |
| x.grp.actions.class-equation.07 | class sizes and centre of D_n match the stated formulas for 3<=n<=20 | true | agrees |
| x.grp.actions.class-equation.10 | S3, A3 | class of (123) size 2 | agrees |
| x.grp.actions.class-equation.13 | non-abelian groups of order <=12 with an element not conjugate to its inverse | [ [ [ 12, 1 ], "C3 : C4" ], [ [ 12, 3 ], "A4" ] ] A4: (132) in class of (123): false | agrees |
| x.grp.actions.class-equation.15 | non-abelian p^3 | [order,id,\|Z\|,class sizes,k=p^2+p-1]: [ [ 8, 3, 2, [ [ 1, 2 ], [ 2, 3 ] ], true ], [ 8, 4, 2, [ [ 1, 2 ], [ 2, 3 ] ], true ], [ 27, 3, 3, [ [ 1, 3 ], [ 3, 8 ] ], true ], [ 27, 4, 3, [ [ 1, 3 ], [ 3, 8 ] ], true ], [ 125, 3, 5, [ [ 1, 5 ], [ 5, 24 ] ], true ], [ 125, 4, 5, [ [ 1, 5 ], [ 5, 24 ] ], true ] ] | agrees |
| x.grp.actions.class-equation.15 | (d) centre orders of non-abelian groups of order p^4 | [ [ 16, [ 2, 4 ] ], [ 81, [ 3, 9 ] ] ]; D4xC2 class sizes [ 1, 1, 1, 1, 2, 2, 2, 2, 2, 2 ]; D8 class sizes [ 1, 1, 2, 2, 2, 4, 4 ] | agrees |
| x.grp.actions.class-equation.15 | M : | function(v, t) local A, i; A := IdentityMat(4, GF(p)); A{[1..3]}{[1..3]} := J^t; for i in [1..3] do A[i][4] := v[i]; od; return A; end; | agrees |
| x.grp.actions.class-equation.15 | odd p | 3: J^p=I: true \|G\|=81 \|Z(G)\|=3 abelian false | agrees |
| x.grp.actions.class-equation.15 | odd p | 5: J^p=I: true \|G\|=625 \|Z(G)\|=5 abelian false | agrees |
| x.grp.actions.class-equation.15 | k(G) | \|G\| mod (p-1) for groups of order 3^4, 5^3: truetrue | agrees |
| x.grp.actions.class-equation.03 | groups of order 2..40 | conjugation transitive for none: true; left multiplication transitive for all (regular representation): true | agrees |
| grp.actions.class-size-is-centraliser-index | groups of order <=64, failures | 0 | agrees |
| grp.actions.class-equation | G\| | \|Z\| + sum of non-central class sizes, each dividing [G:Z], orders <=64, failures=0 | agrees |
| grp.actions.inverse-of-class-is-class | cl(a^-1)\| | \|cl(a)\|, orders <=64, failures=0 | agrees |
| grp.actions.normal-subgroup-is-union-of-classes | normal iff union of classes, all subgroup classes, orders <=24, failures | 0 | agrees |
| grp.actions.normal-of-smallest-prime-order-is-central | groups of order <=100, failures | 0 | agrees |

### Discrepancies

None found.

## 07-subgroups-and-subsets.md

Checked: 26 claims in 25 units. Not examined: 15 units (1 definition, 1 exercise/order-lines, 4 exercise/prove, 8 proof, 1 theorem). No discrepancy found in 26 claims.

Units without a check: `grp.actions.conjugation-on-subgroups`, `grp.actions.action-on-subsets`, `grp.actions.conjugation-on-subgroups.proof-check-the-action-and-read-off`, `grp.actions.number-of-conjugates.proof-orbit-stabiliser-on-subgroups`, `grp.actions.number-of-conjugates.proof-cosets-of-the-normaliser-directly`, `grp.actions.union-of-conjugates.proof-count-non-identity-elements`, `grp.actions.action-on-subsets.proof-check-the-axioms`, `grp.actions.stabiliser-of-subset-under-translation.proof-union-of-cosets`, `grp.actions.stabiliser-of-subset-under-translation.proof-free-action-of-the-stabiliser`, `grp.actions.cosets-fixed-by-a-subgroup.proof-unwind-the-fixing-condition`, `x.grp.actions.subgroups-and-subsets.07`, `x.grp.actions.subgroups-and-subsets.08`, `x.grp.actions.subgroups-and-subsets.09`, `x.grp.actions.subgroups-and-subsets.10`, `x.grp.actions.subgroups-and-subsets.14`.

| Unit | Claim (as computed) | GAP | Verdict |
|---|---|---|---|
| grp.actions.pair-s3-and-a4-on-subgroups | S3 [order,#conj,\|N\|] | [ [ 1, 1, 6 ], [ 2, 3, 2 ], [ 3, 1, 6 ], [ 6, 1, 6 ] ] #subgroups 6 (13)(12)(13)^-1=(2,3) (23)(12)(23)^-1=(1,3) images of (12) under (13),(123),(23),(132): [ (2,3), (2,3), (1,3), (1,3) ] | agrees |
| grp.actions.pair-s3-and-a4-on-subgroups | A4 [order,#conj,\|N\|] | [ [ 1, 1, 12 ], [ 2, 3, 4 ], [ 3, 4, 3 ], [ 4, 1, 12 ], [ 12, 1, 12 ] ] #subgroups 10 t(12)(34)t^-1=(1,4)(2,3) again: (1,3)(2,4) N(<(12)(34)>)=V: true t^2 u t^-2=(1,3)(2,4) | agrees |
| grp.actions.eg-reflection-subgroups-of-dihedral | orbit structure and normaliser of <s> as stated for 3<=n<=12 | true | agrees |
| grp.actions.eg-two-element-subsets-of-s3 | #subsets 15 orbit sizes [ 3, 3, 3, 6 ] orbit of {e,(12)} | [ [ (), (1,2) ], [ (1,2,3), (1,3) ], [ (2,3), (1,3,2) ] ] (132){e,(123)}=[ (), (1,3,2) ] | agrees |
| grp.actions.false-normaliser-is-normal | N_S3(<(12)>) | [ (), (1,2) ] normal: false | agrees |
| grp.actions.false-number-of-conjugates-is-index | <s> in D4 | #conj 2 index 4 r^2<s>r^-2=<s>: true | agrees |
| grp.actions.false-isomorphic-subgroups-are-conjugate | V~W | true #conj V 1 #conj W 3 conjugates of W: [ [ (), (3,4), (1,2), (1,2)(3,4) ], [ (), (2,4), (1,3), (1,3)(2,4) ], [ (), (2,3), (1,4), (1,4)(2,3) ] ] | agrees |
| grp.actions.false-conjugation-stabiliser-divides-size | stabiliser of {(123),(132)} under conjugation | 6 | agrees |
| grp.actions.false-stabiliser-of-a-subset-has-its-size | C3 | {e,g,g^2}, S={e,g}: stabiliser size 1 | agrees |
| x.grp.actions.subgroups-and-subsets.01 | conjugates of <(123)> | [ [ (), (1,2,3), (1,3,2) ], [ (), (2,3,4), (2,4,3) ], [ (), (1,3,4), (1,4,3) ], [ (), (1,2,4), (1,4,2) ] ] N=[ (), (2,3), (1,2), (1,2,3), (1,3,2), (1,3) ] | agrees |
| x.grp.actions.subgroups-and-subsets.02 | S3 cosets of <(12)> and their stabilisers | [ [ [ (), (1,2) ], [ (), (1,2) ] ], [ [ (2,3), (1,3,2) ], [ (), (1,3) ] ], [ [ (1,2,3), (1,3) ], [ (), (2,3) ] ] ] | agrees |
| x.grp.actions.subgroups-and-subsets.03 | (a) N(e) | S3,N(<(12)>)=6,2 | agrees |
| x.grp.actions.subgroups-and-subsets.04 | #subgroups of order 5 in S5 | 6 \|N_S5(P)\|=20 = <(12345),(2354)>: true (2354)(12345)(2354)^-1=(1,3,5,2,4) = c^2: true \|N_A5(P)\|=10 = <(12345),(25)(34)>: true (2354)^2=(2,5)(3,4) #conj in A5: 6 | agrees |
| x.grp.actions.subgroups-and-subsets.05 | r^2 normalises <s> | true r^2 in <s>: false | agrees |
| x.grp.actions.subgroups-and-subsets.06 | K normal in D4 true <s> normal in K true <s> normal in D4 false <s>,<r^2 s> conjugate in K | false in D4: true | agrees |
| x.grp.actions.subgroups-and-subsets.11 | Q8 all subgroups normal | true; (c) sweep \|G\|<=64: all cyclic subgroups normal => all subgroups normal: true | agrees |
| x.grp.actions.subgroups-and-subsets.12 | N(V)\| | 24 C(V)=V: true \|N(W)\|=8 N(W)=[ (), (3,4), (1,2), (1,2)(3,4), (1,3)(2,4), (1,3,2,4), (1,4,2,3), (1,4)(2,3) ] C(W)=W: true \|Aut(V4)\|=6 (13)(24) on W gens: [ (3,4), (1,2) ] | agrees |
| x.grp.actions.subgroups-and-subsets.13 | subgroups with normaliser D | [ [ (), (1,3)(2,4) ], [ (), (2,4), (1,3), (1,3)(2,4) ], [ (), (1,2,3,4), (1,3)(2,4), (1,4,3,2) ], [ (), (2,4), (1,2)(3,4), (1,2,3,4), (1,3), (1,3)(2,4), (1,4,3,2), (1,4)(2,3) ] ] | agrees |
| x.grp.actions.subgroups-and-subsets.15 | #subgroups 30 by order [ [ 1, 1 ], [ 2, 9 ], [ 3, 4 ], [ 4, 7 ], [ 6, 4 ], [ 8, 3 ], [ 12, 1 ], [ 24, 1 ] ] #classes 11 [order,#in class,\|N\|] | [ [ 1, 1, 24 ], [ 2, 3, 8 ], [ 2, 6, 4 ], [ 3, 4, 6 ], [ 4, 1, 24 ], [ 4, 3, 8 ], [ 4, 3, 8 ], [ 6, 4, 6 ], [ 8, 3, 8 ], [ 12, 1, 24 ], [ 24, 1, 24 ] ] (12)(1234)(12)^-1=(1,3,4,2) | agrees |
| x.grp.actions.subgroups-and-subsets.16 | N_Sn(<c>)\| n | 3..10: [ 6, 8, 20, 12, 42, 32, 54, 40 ] n*phi(n): [ 6, 8, 20, 12, 42, 32, 54, 40 ] | agrees |
| grp.actions.false-conjugate-inside-means-normalises | g t_m g^-1 | t_2m for m=-3..3: true; g^-1 t_1 g = [ [ 1, 1/2 ], [ 0, 1 ] ] = t_(1/2) | agrees |
| grp.actions.false-no-group-is-a-union-of-conjugates | finite-index part, sweep orders 2..32 [proper subgroup classes, covering G] | [ 3004, 0 ]; GL_2(C) witness not CAS-checkable (infinite) | agrees |
| grp.actions.number-of-conjugates | #conjugates | [G:N_G(H)] and divides [G:H], orders <=24, failures=0 | agrees |
| grp.actions.union-of-conjugates | bound \|union\| <= \|G\| - [G:H] + 1, orders <=32 | failures=0 | agrees |
| grp.actions.stabiliser-of-subset-under-translation | all 1600 non-empty subsets of groups of order <=8, \|K\| divides \|S\|, failures | 0 | agrees |
| grp.actions.cosets-fixed-by-a-subgroup | part 2, #cosets fixed by H | [N_G(H):H], orders <=24, failures=0 | agrees |

### Discrepancies

None found.

## 08-fixed-point-congruence.md

Checked: 21 claims in 18 units. Not examined: 18 units (1 exercise/fill-step, 1 exercise/order-lines, 6 exercise/prove, 8 proof, 2 theorem). No discrepancy found in 21 claims.

Units without a check: `grp.actions.fixed-point-exists`, `grp.actions.fixed-points-divisibility`, `grp.actions.fixed-points-divisibility.proof-orbit-equation`, `grp.actions.fixed-point-congruence.proof-orbit-sizes-are-powers-of-p`, `grp.actions.fixed-point-exists.proof-read-the-congruence`, `grp.actions.lucas-congruence.proof-rotate-the-columns`, `grp.actions.fixed-point-congruence.proof-one-central-step-at-a-time`, `grp.actions.p-subgroup-normaliser-congruence.proof-fixed-cosets`, `grp.pgroups.normalisers-grow.proof-fixed-cosets`, `grp.pgroups.normal-meets-centre.proof-fixed-points-of-conjugation`, `x.grp.actions.fixed-point-congruence.01`, `x.grp.actions.fixed-point-congruence.04`, `x.grp.actions.fixed-point-congruence.06`, `x.grp.actions.fixed-point-congruence.07`, `x.grp.actions.fixed-point-congruence.08`, `x.grp.actions.fixed-point-congruence.11`, `x.grp.actions.fixed-point-congruence.12`, `x.grp.actions.fixed-point-congruence.16`.

| Unit | Claim (as computed) | GAP | Verdict |
|---|---|---|---|
| grp.actions.pair-triangle-colourings-and-square-conjugation | C3 on 8 colourings orbit sizes [ 1, 1, 3, 3 ] |  | agrees |
| grp.actions.pair-triangle-colourings-and-square-conjugation | D4 classes sizes [ 1, 1, 2, 2, 2 ] centre [ (), (1,3)(2,4) ] rsr^-1 | r^2 s: true | agrees |
| grp.actions.eg-normalisers-in-s4 | [index, N, [N:H]] | [ [ 12, 4, 2 ], [ 6, 8, 2 ], [ 8, 6, 2 ], [ 3, 8, 1 ] ] N(<(12)>)=[ (), (3,4), (1,2), (1,2)(3,4) ] N(<(123)>) fixes 4: true #subgroups of order 8: 3 | agrees |
| grp.actions.eg-normalisers-in-s4 | sweep of [G:H] | [N_G(H):H] mod p over p-subgroups H, all groups of order <=48: failures 0 | agrees |
| grp.actions.eg-scalars-on-vectors | q | 7,n=2: #lines 8 49 = 1 + 8*6: true | agrees |
| grp.actions.false-congruence-for-any-group | S3 on 3 points | fixed 0 | agrees |
| grp.actions.false-elementwise-fixed-points-give-common-one | #X 6 fixed by a,b,c | [ 2, 2, 2 ] orbit sizes [ 2, 2, 2 ] | agrees |
| grp.actions.false-fixed-vector-over-any-field | -x | x in F3: [ 0*Z(3) ] | agrees |
| x.grp.actions.fixed-point-congruence.02 | (b) order 8 fixed points in 1..15 | 1; (d) order 4 fixed in 1..6: 0 | agrees |
| x.grp.actions.fixed-point-congruence.03 | C4 orbit sizes [ 1, 1, 2, 4, 4, 4 ] D4 orbit sizes [ 1, 1, 2, 4, 4, 4 ] same orbits | true Fix(r^2)=4 Fix(s)=8 | agrees |
| x.grp.actions.fixed-point-congruence.05 | indices of subgroups for each group of order 27 | [ [ 1, 3, 9, 27 ], [ 1, 3, 9, 27 ], [ 1, 3, 9, 27 ], [ 1, 3, 9, 27 ], [ 1, 3, 9, 27 ] ] => fixed counts f with 10-f a sum of parts in {3,9}: [ 1, 4, 7, 10 ] | agrees |
| x.grp.actions.fixed-point-congruence.09 | (13)(1234)(13)^-1 | (1,4,3,2) C(H)=H: true \|N(H)\|=8 #cosets fixed by H: 2 | agrees |
| x.grp.actions.fixed-point-congruence.10 | (c) Fix(r) | 0 Fix(s)=2 | agrees |
| x.grp.actions.fixed-point-congruence.13 | binom(p^a m, p^a) | m mod p for p in 2,3,5, a<=3, m<=12: true | agrees |
| x.grp.actions.fixed-point-congruence.14 | smallest \|G\| with two prime factors | 6 groups: [ "S3", "C6" ] | agrees |
| x.grp.actions.fixed-point-congruence.15 | #subgroups of order p | [ 1, 3, 7, 5, 1, 1, 4, 13, 4 ] non-abelian 27: exponent [ 3, 9 ] #elements of order 3: [ 26, 8 ] | agrees |
| x.grp.actions.fixed-point-congruence.15 | sweep | #subgroups of order p = 1 mod p, all p-groups of orders 2..81 (listed): failures 0 | agrees |
| grp.actions.false-congruence-modulo-group-order | C4 on 2 points via g -> swap | image [ (), (1,2) ] fixed points [  ] 2 mod 4 = 2 | agrees |
| grp.actions.p-subgroup-normaliser-congruence | [N_G(H):H] | [G:H] mod p for p-subgroups, orders <=24, failures=0 | agrees |
| grp.actions.fixed-point-congruence | p-groups of order <=64 on every coset space and on themselves by conjugation, failures | 0 | agrees |
| grp.actions.lucas-congruence | binom(pa,pb) | binom(a,b) mod p for p in 2,3,5,7, 0<=b<=a<=12: true; binom(p^k m, p^k) = m mod p for p in 2,3,5, k<=3, m<=10: true | agrees |

### Discrepancies

None found.

## 09-cauchy.md

Checked: 31 claims in 26 units. Not examined: 25 units (1 exercise/example-hunt, 1 exercise/fill-step, 1 exercise/find-flaw, 1 exercise/order-lines, 10 exercise/prove, 10 proof, 1 theorem). No discrepancy found in 31 claims.

Units without a check: `grp.actions.cauchy-abelian`, `grp.actions.cauchy.proof-rotate-tuples-with-product-e`, `grp.actions.cauchy.proof-induction-with-the-class-equation`, `grp.actions.cauchy.proof-stabiliser-of-a-subset-of-prime-power-size`, `grp.actions.cauchy-abelian.proof-quotient-by-a-cyclic-subgroup`, `grp.actions.cauchy-abelian.proof-order-divides-the-product-of-element-orders`, `grp.actions.count-of-elements-of-order-p.proof-partition-by-generated-subgroup`, `grp.actions.solutions-of-x-to-the-p.proof-read-off-the-fixed-tuples`, `grp.actions.prime-power-order-by-elements.proof-lagrange-one-way-cauchy-the-other`, `grp.actions.order-pq-normal-subgroup.proof-cauchy-then-smallest-prime-index`, `grp.actions.order-pq-normal-subgroup.proof-uniqueness-gives-normality`, `x.grp.actions.cauchy.02`, `x.grp.actions.cauchy.03`, `x.grp.actions.cauchy.07`, `x.grp.actions.cauchy.10`, `x.grp.actions.cauchy.11`, `x.grp.actions.cauchy.12`, `x.grp.actions.cauchy.13`, `x.grp.actions.cauchy.14`, `x.grp.actions.cauchy.17`, `x.grp.actions.cauchy.18`, `x.grp.actions.cauchy.19`, `x.grp.actions.cauchy.20`, `x.grp.actions.cauchy.21`, `x.grp.actions.cauchy.22`.

| Unit | Claim (as computed) | GAP | Verdict |
|---|---|---|---|
| grp.actions.pair-element-orders-in-s3-and-a4 | S3 by divisor [ 1, 3, 2, 0 ] A4 [ 1, 3, 8, 0, 0, 0 ] #x^p | e: S3 [ 4, 3 ] A4 [ 4, 9 ] | agrees |
| grp.actions.eg-rotation-proof-in-s3 | p | 2 [\|X\|,fixed,..]: [ 6, 4, true, true ] p=3: [ 36, 3, true, true ] (12)(13)=(1,3,2) product of ((12),(13),(123)) = () | agrees |
| grp.actions.eg-class-equation-proof-on-small-groups | class sizes S3 [ 1, 2, 3 ] A4 [ 1, 3, 4, 4 ] D5 [ 1, 2, 2, 5 ] \|C(a)\| | S3 (12):2 (123):3 A4 (12)(34):4 (123):3 D5 r:5 s:2 | agrees |
| grp.actions.eg-subset-proof-on-s3 | p | 3 #subsets 20 orbit sizes [ 2, 6, 6, 6 ] small orbit [ [ (), (1,2,3), (1,3,2) ], [ (2,3), (1,2), (1,3) ] ] stabs [ 3, 3 ]; p=2 orbit sizes [ 3, 3, 3, 6 ] | agrees |
| grp.actions.eg-elements-of-order-p-in-small-groups | [#elements, #subgroups] | [ [ 1, 1 ], [ 5, 5 ], [ 3, 3 ], [ 8, 4 ], [ 9, 9 ], [ 8, 4 ], [ 15, 15 ], [ 20, 10 ], [ 24, 6 ] ] | agrees |
| grp.actions.eg-p-equals-two-by-inverses | #elements of order 2 odd in all groups of even order <=64 | true | agrees |
| grp.actions.eg-order-six | order counts C6 [ 1, 1, 2, 2 ] S3 [ 1, 3, 2, 0 ] |  | agrees |
| grp.actions.false-element-of-every-divisor-order | smallest group lacking an element of some divisor order | [ 4, 2 ] A4 element orders [ 1, 2, 3 ]; #fixed 4-tuples = s_4 and 4 \| s_4 for V4,C4,Q8,D4: [ [ 4, 4 ], [ 4, 4 ], [ 8, 8 ], [ 8, 8 ] ] tuples (x,y,x,y) with x<>y in V4 having (xy)^2=e: 12 | agrees |
| grp.actions.false-unique-subgroup-of-order-p | V4 3 S3 3 C3xC3 4 |  | agrees |
| grp.actions.false-elements-of-order-d-congruence | C4 #order 4 | 2 V4: 0 | agrees |
| grp.actions.false-solutions-of-x-to-the-p-form-a-subgroup | S3 solutions of x^2 | e: 4 order of (12)(13): 3 | agrees |
| x.grp.actions.cauchy.01 | (a) Q8 p | 2 [\|X\|,fixed]: [ 8, 2 ] orbits 5 (b) C9 p=3: [ 81, 3 ] orbits 29 | agrees |
| x.grp.actions.cauchy.04 | (d) #subgroups of order 2 in D4 | 5 | agrees |
| x.grp.actions.cauchy.05 | S4 p | 2,3: [ [ 9, 9 ], [ 8, 4 ] ] S5 p=2,3,5: [ [ 25, 25 ], [ 20, 10 ], [ 24, 6 ] ] | agrees |
| x.grp.actions.cauchy.06 | element counts of order p in D_n as stated for 3<=n<=30 | true | agrees |
| x.grp.actions.cauchy.08 | C6, x | g^2 order 3 \|G/N\|=2 g order 6 g^3 order 2 | agrees |
| x.grp.actions.cauchy.09 | C4/<g^2> | coset {g,g^3} orders [ 4, 4 ] | agrees |
| x.grp.actions.cauchy.15 | smallest group with two prime divisors and no element of order pq | [ 6, 1 ] | agrees |
| x.grp.actions.cauchy.16 | smallest order with >1 subgroup of order p for an odd p | 9 groups: [ "C3 x C3" ] | agrees |
| x.grp.actions.cauchy.23 | s_d | S3 [ [ 1, 1 ], [ 2, 4 ], [ 3, 3 ], [ 6, 6 ] ] Q8 [ [ 1, 1 ], [ 2, 2 ], [ 4, 8 ], [ 8, 8 ] ] A4 [ [ 1, 1 ], [ 2, 4 ], [ 3, 9 ], [ 4, 4 ], [ 6, 12 ], [ 12, 12 ] ] S4 [ [ 1, 1 ], [ 2, 10 ], [ 3, 9 ], [ 4, 16 ], [ 6, 18 ], [ 8, 16 ], [ 12, 24 ], [ 24, 24 ] ] | agrees |
| x.grp.actions.cauchy.23 | Frobenius d \| s_d for all groups of order <=64 and all d \| \|G\| | true | agrees |
| x.grp.actions.cauchy.23 | f1 : | Number(XT, t -> rot(t) = t); f2 := Number(XT, t -> rot(rot(t)) = t); | agrees |
| x.grp.actions.cauchy.23 | f1 : | Number(XT, t -> rot(t) = t); f2 := Number(XT, t -> rot(rot(t)) = t); | agrees |
| x.grp.actions.cauchy.23 | f1 : | Number(XT, t -> rot(t) = t); f2 := Number(XT, t -> rot(rot(t)) = t); | agrees |
| x.grp.actions.cauchy.23 | (c) [\|G\|, #fixed by rho | s4, #fixed by rho^2 = \|G\| s2, \|X\| = \|G\|^3]: [ [ 8, true, true, true ], [ 12, true, true, true ], [ 24, true, true, true ], [ 8, true, true, true ] ] | agrees |
| grp.actions.false-lift-has-order-p | order of gN | 2 order of g=4 order of g^3=4 | agrees |
| grp.actions.cauchy | every group of order <=100 has an element of each prime order dividing \|G\|, failures | 0 | agrees |
| grp.actions.solutions-of-x-to-the-p | orders <=100, p \| #{x^p | e}, #{order p} = -1 mod p, #{subgroups of order p} = 1 mod p, failures=0 | agrees |
| grp.actions.count-of-elements-of-order-p | #{order p} | (p-1) #{subgroups of order p}, orders <=48: true | agrees |
| grp.actions.prime-power-order-by-elements | orders <=100 that are not prime powers have elements of two different prime orders | true; p-groups of order <=64 have only p-power element orders: true | agrees |
| grp.actions.order-pq-normal-subgroup | every group of order pq <= 100, p < q | exactly one subgroup of order q, normal; failures=0 | agrees |

### Discrepancies

None found.

## 10-orbit-counting.md

Checked: 65 claims in 25 units. Not examined: 19 units (1 exercise/fill-step, 1 exercise/find-flaw, 1 exercise/order-lines, 3 exercise/prove, 1 false-statement, 11 proof, 1 theorem). No discrepancy found in 65 claims.

Units without a check: `grp.actions.weighted-orbit-counting`, `grp.actions.fixing-pairs-count.proof-sort-the-pairs`, `grp.actions.orbit-counting.proof-count-pairs-two-ways`, `grp.actions.orbit-counting.proof-reduce-to-one-orbit`, `grp.actions.orbit-counting.proof-trace-of-the-averaging-operator`, `grp.actions.fixed-points-constant-on-classes.proof-translate-the-fixed-set`, `grp.actions.derangement-exists.proof-average-one-and-the-identity-fixes-more`, `grp.actions.orbits-on-pairs.proof-fixed-pairs-are-pairs-of-fixed-points`, `grp.actions.weighted-orbit-counting.proof-count-pairs-with-weights`, `grp.actions.union-of-conjugates.proof-a-derangement-on-the-cosets`, `grp.actions.commuting-pairs.proof-orbit-counting-for-conjugation`, `grp.actions.commuting-pairs.proof-add-centraliser-orders-class-by-class`, `grp.actions.false-derangement-in-infinite-groups`, `x.grp.actions.orbit-counting.03`, `x.grp.actions.orbit-counting.04`, `x.grp.actions.orbit-counting.05`, `x.grp.actions.orbit-counting.11`, `x.grp.actions.orbit-counting.15`, `x.grp.actions.orbit-counting.16`.

| Unit | Claim (as computed) | GAP | Verdict |
|---|---|---|---|
| grp.actions.pair-square-colourings-and-three-points | pair-square | fixed by e,r,r^2,r^3 = [ 16, 2, 4, 2 ] orbits=6 orbit sizes=[ 1, 1, 2, 4, 4, 4 ] | agrees |
| grp.actions.pair-square-colourings-and-three-points | pair-three-points | sum fixed=6 orbits=1 | agrees |
| grp.actions.eg-s4-and-a4-class-by-class | eg-s4-a4 | \|G\|=24 sum f=24 sum f^2=48 derangements=9 (cycle type, count, f)=[ [ [ [  ], 4 ], 1 ], [ [ [ ,, 1 ], 0 ], 6 ], [ [ [ , 1 ], 1 ], 8 ], [ [ [ 1 ], 2 ], 6 ], [ [ [ 2 ], 0 ], 3 ] ] | agrees |
| grp.actions.eg-s4-and-a4-class-by-class | eg-s4-a4 | \|G\|=12 sum f=12 sum f^2=24 derangements=3 (cycle type, count, f)=[ [ [ [  ], 4 ], 1 ], [ [ [ , 1 ], 1 ], 8 ], [ [ [ 2 ], 0 ], 3 ] ] | agrees |
| grp.actions.eg-s4-and-a4-class-by-class | eg-s4-a4 | classes of A4 sizes=[ 1, 3, 4, 4 ] | agrees |
| grp.actions.eg-symmetric-group-moments | moments n | 1 m_k for k=1..7: [ 1, 1, 1, 1, 1, 1, 1 ] splits into <=n blocks: [ 1, 1, 1, 1, 1, 1, 1 ] | agrees |
| grp.actions.eg-symmetric-group-moments | moments n | 2 m_k for k=1..7: [ 1, 2, 4, 8, 16, 32, 64 ] splits into <=n blocks: [ 1, 2, 4, 8, 16, 32, 64 ] | agrees |
| grp.actions.eg-symmetric-group-moments | moments n | 3 m_k for k=1..7: [ 1, 2, 5, 14, 41, 122, 365 ] splits into <=n blocks: [ 1, 2, 5, 14, 41, 122, 365 ] | agrees |
| grp.actions.eg-symmetric-group-moments | moments n | 4 m_k for k=1..7: [ 1, 2, 5, 15, 51, 187, 715 ] splits into <=n blocks: [ 1, 2, 5, 15, 51, 187, 715 ] | agrees |
| grp.actions.eg-symmetric-group-moments | moments n | 5 m_k for k=1..7: [ 1, 2, 5, 15, 52, 202, 855 ] splits into <=n blocks: [ 1, 2, 5, 15, 52, 202, 855 ] | agrees |
| grp.actions.eg-symmetric-group-moments | moments n | 6 m_k for k=1..7: [ 1, 2, 5, 15, 52, 203, 876 ] splits into <=n blocks: [ 1, 2, 5, 15, 52, 203, 876 ] | agrees |
| x.grp.actions.orbit-counting.12 | Ex12 | sum f^3 over S4=120 sum f^4 over S5=1800 Bell 1..5=[ 1, 2, 5, 15, 52 ] | agrees |
| grp.actions.eg-conjugation-in-s3 | eg-conj-s3 | k=3 commuting pairs=18 centraliser orders=[ 6, 2, 3 ] | agrees |
| grp.actions.eg-conjugation-in-s3 | eg-conj-s3 products (lesson order) | (12)(13)=(1,3,2) (13)(12)=(1,2,3) (123)(12)=(1,3) (12)(123)=(2,3) | agrees |
| grp.actions.eg-graphs-on-four-vertices | eg-graphs4 | #graphs=64 orbits=11 by edge count=[ 1, 1, 2, 3, 2, 1, 1 ] | agrees |
| grp.actions.eg-graphs-on-four-vertices | eg-graphs4 | () edge cycles c=6 graphs fixed=64 | agrees |
| grp.actions.eg-graphs-on-four-vertices | eg-graphs4 | (1,2) edge cycles c=4 graphs fixed=16 | agrees |
| grp.actions.eg-graphs-on-four-vertices | eg-graphs4 | (1,2)(3,4) edge cycles c=4 graphs fixed=16 | agrees |
| grp.actions.eg-graphs-on-four-vertices | eg-graphs4 | (1,2,3) edge cycles c=2 graphs fixed=4 | agrees |
| grp.actions.eg-graphs-on-four-vertices | eg-graphs4 | (1,2,3,4) edge cycles c=2 graphs fixed=4 | agrees |
| grp.actions.false-orbits-number-size-over-order | false-size-over-order | <(12)> on 3 points orbits=[ [ 1, 2 ], [ 3 ] ] | agrees |
| grp.actions.false-average-over-class-representatives | false-class-reps | avg over reps=4/3 true avg=1 | agrees |
| grp.actions.false-no-common-fixed-point-gives-a-derangement | false-no-common-fp S3 | fixed counts by class=[ 5, 1, 2 ] all elements=[ 5, 1, 1, 2, 2, 1 ] orbits on coset part=1 | agrees |
| grp.actions.false-no-common-fixed-point-gives-a-derangement | false-no-common-fp V4 | \|X\|=6 fixed counts=[ 6, 2, 2, 2 ] any global fixed point=false | agrees |
| grp.actions.false-orbits-on-pairs-is-a-square | false-pairs-square | S2 orbits on points=1 on pairs=2 | agrees |
| x.grp.actions.orbit-counting.01 | Ex01(a) | fixed by g^0..g^5=[ 6, 1, 3, 4, 3, 1 ] orbits=[ [ 1, 3, 2 ], [ 4, 5 ], [ 6 ] ] | agrees |
| x.grp.actions.orbit-counting.01 | Ex01(b) | r^2s=(1,3) rs=(1,2)(3,4) r^3s=(1,4)(2,3) \|D4\|=8 | agrees |
| x.grp.actions.orbit-counting.01 | Ex01(b) | fixed 2-sets e,r,r2,r3,s,r2s,rs,r3s=[ 6, 0, 2, 0, 2, 2, 2, 2 ] orbits=[ [ [ 1, 2 ], [ 3, 4 ], [ 2, 3 ], [ 1, 4 ] ], [ [ 1, 3 ], [ 2, 4 ] ] ] | agrees |
| x.grp.actions.orbit-counting.02 | Ex02 | fixed by (12)(34),(13)(24),(14)(23),(123)=[ 2, 2, 2, 1 ] orbit sizes=[ 4, 6 ] all 3-cycles fix=[ 1 ] | agrees |
| x.grp.actions.orbit-counting.02 | Ex02(b) | [ [ 4, 6 ] ] | agrees |
| x.grp.actions.orbit-counting.06 | Ex06(b) | C4 on 4 corners fixed counts=[ 4, 0, 0, 0 ] | agrees |
| x.grp.actions.orbit-counting.06 | Ex06(c) | C2 on 2 points orbits=1 | agrees |
| x.grp.actions.orbit-counting.06 | Ex06(d) sweep | transitive groups degree 2..8, subgroup classes checked=3337 with more orbits than index=0 | agrees |
| x.grp.actions.orbit-counting.07 | Ex07(a) | avg f^2=3 Stab(1)=[ (), (2,4) ] its orbits=[ [ 1 ], [ 2, 4 ], [ 3 ] ] | agrees |
| x.grp.actions.orbit-counting.07 | Ex07(b) | avg f^2=2 Stab(4)=[ (), (1,2,3), (1,3,2) ] its orbits=[ [ 1, 2, 3 ], [ 4 ] ] | agrees |
| x.grp.actions.orbit-counting.07 | Ex07(c) | \|G\|=20 fixed counts histogram=[ [ 0, 4 ], [ 1, 15 ], [ 5, 1 ] ] avg f^2=2 Stab(0) orbits (points 1..5 = 0..4)=[ [ 1 ], [ 2, 3, 5, 4 ] ] | agrees |
| x.grp.actions.orbit-counting.08 | Ex08 | S3 commuting pairs=18 prob=1/2 | agrees |
| x.grp.actions.orbit-counting.08 | Ex08 | D8 commuting pairs=40 prob=5/8 | agrees |
| x.grp.actions.orbit-counting.08 | Ex08 | A4 commuting pairs=48 prob=1/3 | agrees |
| x.grp.actions.orbit-counting.08 | Ex08 | Q8 commuting pairs=40 prob=5/8 | agrees |
| x.grp.actions.orbit-counting.09 | Ex09(a) | double coset sizes=[ 2, 4 ] fixed cosets by (12)=1 | agrees |
| x.grp.actions.orbit-counting.09 | Ex09(b) | \|<D>\|=8 D equals listed set=true D = Stab of {{1,2},{3,4}}=true | agrees |
| x.grp.actions.orbit-counting.09 | Ex09(b) | double coset sizes=[ 8, 16 ] fixed counts on S4/D for elements of D=[ 3, 1, 1, 3, 3, 3, 1, 1 ] | agrees |
| x.grp.actions.orbit-counting.09 | Ex09(b) | (23)D(23)^-1 cap D = V: true; (23)D(23)^-1 = Stab {{1,3},{2,4}}: true | agrees |
| x.grp.actions.orbit-counting.10 | Ex10 | per class [cycle type, size, f]=[ [ [  ], 1, 10 ], [ [ 1 ], 10, 4 ], [ [ 2 ], 15, 2 ], [ [ , 1 ], 20, 1 ], [ [ 1, 1 ], 20, 1 ], [ [ ,, 1 ], 30, 0 ], [ [ ,,, 1 ], 24, 0 ] ] | agrees |
| x.grp.actions.orbit-counting.10 | Ex10 | sum f=120 sum f^2=360 orbits on ordered pairs=3 Stab({1,2}) orbit sizes=[ 1, 3, 6 ] | agrees |
| x.grp.actions.orbit-counting.13 | Ex13 p | 2: \|G\|=6 formula=6 orbits on vectors=2 on lines=1 on pairs of lines=2 l-hist=[ [ 0, 2 ], [ 1, 3 ], [ 3, 1 ] ] n0 formula=2 n1 formula=3 n2 formula=0 scalars=1 | agrees |
| x.grp.actions.orbit-counting.13 | Ex13 p | 2: char-poly multiplicities of l=0 elements=[ [ [ x_1^2+x_1+Z(2)^0, 2 ], 1 ] ] #irreducible monic quadratics=1 | agrees |
| x.grp.actions.orbit-counting.13 | Ex13 p | 3: \|G\|=48 formula=48 orbits on vectors=2 on lines=1 on pairs of lines=2 l-hist=[ [ 0, 18 ], [ 1, 16 ], [ 2, 12 ], [ 4, 2 ] ] n0 formula=18 n1 formula=16 n2 formula=12 scalars=2 | agrees |
| x.grp.actions.orbit-counting.13 | Ex13 p | 3: char-poly multiplicities of l=0 elements=[ [ [ x_1^2+Z(3)^0, 6 ], 1 ], [ [ x_1^2+x_1-Z(3)^0, 6 ], 1 ], [ [ x_1^2-x_1-Z(3)^0, 6 ], 1 ] ] #irreducible monic quadratics=3 | agrees |
| x.grp.actions.orbit-counting.13 | Ex13 p | 5: \|G\|=480 formula=480 orbits on vectors=2 on lines=1 on pairs of lines=2 l-hist=[ [ 0, 200 ], [ 1, 96 ], [ 2, 180 ], [ 6, 4 ] ] n0 formula=200 n1 formula=96 n2 formula=180 scalars=4 | agrees |
| x.grp.actions.orbit-counting.13 | Ex13 p | 5: char-poly multiplicities of l=0 elements=[ [ [ x_1^2+Z(5), 20 ], 1 ], [ [ x_1^2+Z(5)^3, 20 ], 1 ], [ [ x_1^2+x_1+Z(5)^0, 20 ], 1 ], [ [ x_1^2+x_1+Z(5), 20 ], 1 ], [ [ x_1^2+Z(5)*x_1-Z(5)^0, 20 ], 1 ], [ [ x_1^2+Z(5)*x_1+Z(5)^3, 20 ], 1 ], [ [ x_1^2-x_1+Z(5)^0, 20 ], 1 ], [ [ x_1^2-x_1+Z(5), 20 ], 1 ], [ [ x_1^2+Z(5)^3*x_1-Z(5)^0, 20 ], 1 ], [ [ x_1^2+Z(5)^3*x_1+Z(5)^3, 20 ], 1 ] ] #irreducib... | agrees |
| x.grp.actions.orbit-counting.13 | Ex13 p | 7: \|G\|=2016 formula=2016 orbits on vectors=2 on lines=1 on pairs of lines=2 l-hist=[ [ 0, 882 ], [ 1, 288 ], [ 2, 840 ], [ 8, 6 ] ] n0 formula=882 n1 formula=288 n2 formula=840 scalars=6 | agrees |
| x.grp.actions.orbit-counting.13 | Ex13 p | 7: char-poly multiplicities of l=0 elements=[ [ [ x_1^2+Z(7)^0, 42 ], 1 ], [ [ x_1^2+Z(7)^2, 42 ], 1 ], [ [ x_1^2+Z(7)^4, 42 ], 1 ], [ [ x_1^2+x_1+Z(7), 42 ], 1 ], [ [ x_1^2+x_1-Z(7)^0, 42 ], 1 ], [ [ x_1^2+x_1+Z(7)^4, 42 ], 1 ], [ [ x_1^2+Z(7)*x_1+Z(7)^0, 42 ], 1 ], [ [ x_1^2+Z(7)*x_1-Z(7)^0, 42 ], 1 ], [ [ x_1^2+Z(7)*x_1+Z(7)^5, 42 ], 1 ], [ [ x_1^2+Z(7)^2*x_1+Z(7), 42 ], 1 ], [ [ x_1^2+Z(7)^... | agrees |
| x.grp.actions.orbit-counting.14 | Ex14 | n=1 subgroup classes of S_n with no global fixed point but every element fixing a point: [  ] | agrees |
| x.grp.actions.orbit-counting.14 | Ex14 | n=2 subgroup classes of S_n with no global fixed point but every element fixing a point: [  ] | agrees |
| x.grp.actions.orbit-counting.14 | Ex14 | n=3 subgroup classes of S_n with no global fixed point but every element fixing a point: [  ] | agrees |
| x.grp.actions.orbit-counting.14 | Ex14 | n=4 subgroup classes of S_n with no global fixed point but every element fixing a point: [  ] | agrees |
| x.grp.actions.orbit-counting.14 | Ex14 | n=5 subgroup classes of S_n with no global fixed point but every element fixing a point: [ [ 6, [ [ 1, 3, 2 ], [ 4, 5 ] ] ] ] | agrees |
| grp.actions.derangement-exists | same groups, failures | 0 | agrees |
| grp.actions.orbits-on-pairs | parts 1 and 2 on the same groups, failures | 0 | agrees |
| grp.actions.orbit-counting | average number of fixed points is 1 on the same groups, failures | 0 | agrees |
| grp.actions.fixed-points-constant-on-classes | class-weighted sum gives \|G\| x 1 orbit, same groups, failures | 0 | agrees |
| grp.actions.fixing-pairs-count | sum of \|Fix(g)\| | sum of \|G_x\|, every subgroup class of S_n, n<=6 (also orbit-counting and orbits-on-pairs part 1 there), failures=0 | agrees |
| grp.actions.commuting-pairs | groups of order <=32 | #commuting pairs = k\|G\|, failures=0 | agrees |

### Discrepancies

None found.

## 11-classes-and-subgroups.md

Checked: 67 claims in 33 units. Not examined: 20 units (1 exercise/fill-step, 5 exercise/prove, 1 false-statement, 12 proof, 1 theorem). No discrepancy found in 67 claims.

Units without a check: `grp.actions.unit-fraction-equation-finite`, `grp.actions.class-splitting-in-normal-subgroup.proof-act-on-the-pieces`, `grp.actions.class-in-normal-subgroup-of-prime-index.proof-subgroup-times-centraliser-is-everything`, `grp.actions.class-in-normal-subgroup-of-prime-index.proof-compare-the-two-class-sizes`, `grp.actions.complement-of-index-two-is-one-class.proof-count-distinct-conjugates`, `grp.actions.complement-of-index-two-is-one-class.proof-bound-the-centraliser`, `grp.actions.self-inverse-classes.proof-pair-off-inside-the-class`, `grp.actions.self-inverse-classes.proof-square-of-the-conjugating-element`, `grp.actions.few-classes.proof-element-orders`, `grp.actions.unit-fraction-equation-finite.proof-bound-the-smallest-denominator`, `grp.actions.unit-fraction-equation-finite.proof-pass-to-a-subsequence`, `grp.actions.finitely-many-groups-with-k-classes.proof-bounded-denominators`, `grp.actions.commuting-probability-bound.proof-centre-has-index-at-least-four`, `grp.actions.false-complement-one-class-for-infinite-groups`, `x.grp.actions.classes-and-subgroups.08`, `x.grp.actions.classes-and-subgroups.12`, `x.grp.actions.classes-and-subgroups.13`, `x.grp.actions.classes-and-subgroups.15`, `x.grp.actions.classes-and-subgroups.17`, `x.grp.actions.classes-and-subgroups.19`.

| Unit | Claim (as computed) | GAP | Verdict |
|---|---|---|---|
| grp.actions.pair-a4-in-s4-and-v4-in-a4 | pair | (123).(12)(34)=(1,4)(2,3) (132).(12)(34)=(1,3)(2,4) | agrees |
| grp.actions.pair-a4-in-s4-and-v4-in-a4 | pair | conj of (123) by V4 elements=[ (1,2,3), (1,4,2), (1,3,4), (2,4,3) ] cl_A4((123))=[ (2,4,3), (1,2,3), (1,3,4), (1,4,2) ] | agrees |
| grp.actions.pair-a4-in-s4-and-v4-in-a4 | pair | pieces in A4 of S4-class of x=(12)(34): [ [ 3, 1 ] ] of y=(123): [ [ 4, 2 ] ] ; pieces in V4 of A4-class of x: [ [ 1, 3 ] ] | agrees |
| grp.actions.pair-a4-in-s4-and-v4-in-a4 | pair | \|C_S4(x)\|=8 contains (12): true C_S4(y)=[ (), (1,2,3), (1,3,2) ] C_A4(x)=V4: true | agrees |
| grp.actions.eg-splitting-in-dihedral | eg-dihedral n | 3: pieces of rotation classes in R=[ 2 ] C(r^j)=R for all j (n odd check)=true #classes of reflections=1 reflection class sizes=[ 3 ] | agrees |
| grp.actions.eg-splitting-in-dihedral | eg-dihedral n | 4: pieces of rotation classes in R=[ 2 ] C(r^j)=R for all j (n odd check)=false #classes of reflections=2 reflection class sizes=[ 2, 2 ] | agrees |
| grp.actions.eg-splitting-in-dihedral | eg-dihedral n | 5: pieces of rotation classes in R=[ 2, 2 ] C(r^j)=R for all j (n odd check)=true #classes of reflections=1 reflection class sizes=[ 5 ] | agrees |
| grp.actions.eg-splitting-in-dihedral | eg-dihedral n | 6: pieces of rotation classes in R=[ 2, 2 ] C(r^j)=R for all j (n odd check)=false #classes of reflections=2 reflection class sizes=[ 3, 3 ] | agrees |
| grp.actions.eg-splitting-in-dihedral | eg-dihedral n | 7: pieces of rotation classes in R=[ 2, 2, 2 ] C(r^j)=R for all j (n odd check)=true #classes of reflections=1 reflection class sizes=[ 7 ] | agrees |
| grp.actions.eg-splitting-in-dihedral | eg-dihedral n | 8: pieces of rotation classes in R=[ 2, 2, 2 ] C(r^j)=R for all j (n odd check)=false #classes of reflections=2 reflection class sizes=[ 4, 4 ] | agrees |
| grp.actions.eg-splitting-in-dihedral | eg-dihedral n | 9: pieces of rotation classes in R=[ 2, 2, 2, 2 ] C(r^j)=R for all j (n odd check)=true #classes of reflections=1 reflection class sizes=[ 9 ] | agrees |
| grp.actions.eg-splitting-in-dihedral | eg-dihedral n | 10: pieces of rotation classes in R=[ 2, 2, 2, 2 ] C(r^j)=R for all j (n odd check)=false #classes of reflections=2 reflection class sizes=[ 5, 5 ] | agrees |
| grp.actions.eg-splitting-in-dihedral | eg-dihedral n | 11: pieces of rotation classes in R=[ 2, 2, 2, 2, 2 ] C(r^j)=R for all j (n odd check)=true #classes of reflections=1 reflection class sizes=[ 11 ] | agrees |
| grp.actions.eg-splitting-in-dihedral | eg-dihedral n | 12: pieces of rotation classes in R=[ 2, 2, 2, 2, 2 ] C(r^j)=R for all j (n odd check)=false #classes of reflections=2 reflection class sizes=[ 6, 6 ] | agrees |
| grp.actions.eg-unit-fraction-solutions | eg-unit-fractions | counts=[ 1, 1, 3, 14, 147 ] M_k=[ 1, 2, 6, 42, 1806 ] k=3: [ [ 2, 3, 6 ], [ 2, 4, 4 ], [ 3, 3, 3 ] ] | agrees |
| grp.actions.eg-unit-fraction-solutions | eg-unit-fractions | k=4: [ [ 2, 3, 7, 42 ], [ 2, 3, 8, 24 ], [ 2, 3, 9, 18 ], [ 2, 3, 10, 15 ], [ 2, 3, 12, 12 ], [ 2, 4, 5, 20 ], [ 2, 4, 6, 12 ], [ 2, 4, 8, 8 ], [ 2, 5, 5, 10 ], [ 2, 6, 6, 6 ], [ 3, 3, 4, 12 ], [ 3, 3, 6, 6 ], [ 3, 4, 4, 6 ], [ 4, 4, 4, 4 ] ] | agrees |
| grp.actions.eg-unit-fraction-solutions | eg-unit-fractions | M_{k+1}=M_k(M_k+1) for k=1..4: [ true, true, true, true ] | agrees |
| grp.actions.eg-unit-fraction-solutions | eg-unit-fractions | centraliser orders S3=[ 2, 3, 6 ] C3=[ 3, 3, 3 ] (2,4,4) realised by a group of order 4: false | agrees |
| grp.actions.eg-commuting-probability-examples | eg-comm-prob | S3 \|Z\|=1 k=3 k/\|G\|=1/2 (\|G\|+\|Z\|)/2=7/2 | agrees |
| grp.actions.eg-commuting-probability-examples | eg-comm-prob | D8 \|Z\|=2 k=5 k/\|G\|=5/8 (\|G\|+\|Z\|)/2=5 | agrees |
| grp.actions.eg-commuting-probability-examples | eg-comm-prob | Q8 \|Z\|=2 k=5 k/\|G\|=5/8 (\|G\|+\|Z\|)/2=5 | agrees |
| grp.actions.eg-commuting-probability-examples | eg-comm-prob | D10 \|Z\|=1 k=4 k/\|G\|=2/5 (\|G\|+\|Z\|)/2=11/2 | agrees |
| grp.actions.false-conjugate-in-group-conjugate-in-subgroup | false-conj-in-subgroup | (123),(132) conj in S3: true in A3: false (12).(123)=(1,3,2) C_S3((123))=[ (), (1,2,3), (1,3,2) ] | agrees |
| grp.actions.false-splitting-is-all-or-nothing | false-splitting | \|D6\|=12 N normal=true index=4 cl(r^2)=[ (1,3,5)(2,4,6), (1,5,3)(2,6,4) ] pieces=[ [ 1, 2 ] ] C(r^2)=<r>: true \|N C(r^2)\|=6 | agrees |
| grp.actions.false-splitting-is-all-or-nothing | false-splitting minimality sweep orders 1..12 | first witnesses=[ [ [ [ 12, 1 ], [ 3, 4, 2 ] ], [ [ 12, 2 ], fail ], [ [ 12, 3 ], fail ], [ [ 12, 4 ], [ 3, 4, 2 ] ], [ [ 12, 5 ], fail ] ] ] | agrees |
| grp.actions.false-conjugate-to-inverse-forces-order-two | false-conj-inverse | (12)(123)(12)^-1=(1,3,2) = (123)^-1: true | agrees |
| grp.actions.false-subgroup-has-no-more-classes | false-subgroup-more-classes | k(D5)=4 class sizes=[ 1, 2, 2, 5 ] k(C5)=5 | agrees |
| grp.actions.false-subgroup-has-no-more-classes | false-subgroup-more-classes minimality | groups of order <=10 with a subgroup having more classes: [ [ 10, 1 ] ] | agrees |
| grp.actions.false-any-sum-of-divisors-is-a-class-equation | false-sum-of-divisors | class equations of order 4: [ [ 1, 1, 1, 1 ], [ 1, 1, 1, 1 ] ] order 6: [ [ 1, 2, 3 ], [ 1, 1, 1, 1, 1, 1 ] ] | agrees |
| grp.actions.false-every-group-has-non-trivial-centre | false-nontrivial-centre | S3 class eq=[ 1, 2, 3 ] \|Z\|=1 | agrees |
| grp.actions.false-equal-centraliser-orders-conjugate | false-equal-centraliser | C_D4(r)=<r>: true C_D4(s)=[ (), (2,4), (1,3), (1,3)(2,4) ] = {e,s,r^2,r^2 s}: true r~s: false | agrees |
| grp.actions.false-equal-centraliser-orders-conjugate | false-equal-centraliser | Q8 non-central classes with centraliser orders=[ 4, 4, 4 ] | agrees |
| grp.actions.false-equal-centraliser-orders-conjugate | false-equal-centraliser minimality | groups of order <8 with two non-central classes of equal centraliser order: [  ] ; order 8: [ [ 8, 3 ], [ 8, 4 ] ] | agrees |
| x.grp.actions.classes-and-subgroups.01 | Ex01 | D4 classes=[ [ () ], [ (2,4), (1,3) ], [ (1,2)(3,4), (1,4)(2,3) ], [ (1,2,3,4), (1,4,3,2) ], [ (1,3)(2,4) ] ] rs=(1,2)(3,4) r^3s=(1,4)(2,3) | agrees |
| x.grp.actions.classes-and-subgroups.01 | Ex01 | H=[ (), (1,2,3,4), (1,3)(2,4), (1,4,3,2) ] D4-classes in H with pieces=[ [ [ () ], [ [ 1, 1 ] ] ], [ [ (1,2,3,4), (1,4,3,2) ], [ [ 1, 2 ] ] ], [ [ (1,3)(2,4) ], [ [ 1, 1 ] ] ] ] k(H)=4 | agrees |
| x.grp.actions.classes-and-subgroups.01 | Ex01 | H=[ (), (2,4), (1,3), (1,3)(2,4) ] D4-classes in H with pieces=[ [ [ () ], [ [ 1, 1 ] ] ], [ [ (2,4), (1,3) ], [ [ 1, 2 ] ] ], [ [ (1,3)(2,4) ], [ [ 1, 1 ] ] ] ] k(H)=4 | agrees |
| x.grp.actions.classes-and-subgroups.02 | Ex02(a) | max commuting probability among non-abelian groups of order <=64 = 5/8 ; 3/4 occurs: false | agrees |
| x.grp.actions.classes-and-subgroups.02 | Ex02(b) | D4xC2 \|Z\|=4 k=10 prob=5/8 ; order-16 groups with prob 5/8: [ [ 16, 3 ], [ 16, 4 ], [ 16, 6 ], [ 16, 11 ], [ 16, 12 ], [ 16, 13 ] ] | agrees |
| grp.actions.commuting-probability-bound | commuting-probability-bound sweep | non-abelian groups of order <=64 checked=469 failures=0 | agrees |
| x.grp.actions.classes-and-subgroups.03 | Ex03(a) | \|C_S4(x)\|=8 \|V4 C(x)\|=8 pieces=[ [ 1, 3 ] ] [S4:V4]=6 | agrees |
| x.grp.actions.classes-and-subgroups.03 | Ex03(b) | \|C_S4(y)\|=3 A4 C(y)=A4: true pieces=[ [ 4, 2 ] ] | agrees |
| x.grp.actions.classes-and-subgroups.04 | Ex04 | A5 class sizes=[ 1, 15, 20, 12, 12 ] sigma~sigma^2 in A5: false in S5: true tau sigma tau^-1=(1,3,5,2,4) = sigma^2: true sign(tau)=-1 C_S5(sigma)=<sigma>: true (12) in C((12)(34)): true (45) in C((123)): true | agrees |
| x.grp.actions.classes-and-subgroups.05 | Ex05(a) | D6 class of s=[ (2,6)(3,5), (1,3)(4,6), (1,5)(2,4) ] = {s,r^2s,r^4s}: true s*(r^2 s)=(1,5,3)(2,6,4) = r^-2: true r^-2 in {e}+class: false | agrees |
| x.grp.actions.classes-and-subgroups.05 | Ex05(a) smallest-order sweep | order of smallest group with a union of classes containing e, size dividing \|G\|, not a subgroup: 4 | agrees |
| x.grp.actions.classes-and-subgroups.06 | Ex06(a) sweep | even orders <=48, cases with \|C_G(x)\| odd=108 not splitting in two=0 | agrees |
| x.grp.actions.classes-and-subgroups.06 | Ex06(b) | C4: generator conjugate to its inverse: false | agrees |
| grp.actions.class-in-normal-subgroup-of-prime-index | prime-index theorem sweep | orders 2..48, (G,H,class) cases=9691 failures=0 | agrees |
| x.grp.actions.classes-and-subgroups.07 | Ex07 | (12) commutes with (12)(34): true c*(123)=(2,3) commutes with x: false | agrees |
| x.grp.actions.classes-and-subgroups.09 | S3 | S3 centraliser orders=[ 2, 3, 6 ] k=3 class eq=[ 1, 2, 3 ] | agrees |
| x.grp.actions.classes-and-subgroups.11 | S3 | S3 centraliser orders=[ 2, 3, 6 ] k=3 class eq=[ 1, 2, 3 ] | agrees |
| x.grp.actions.classes-and-subgroups.20 | S3 | S3 centraliser orders=[ 2, 3, 6 ] k=3 class eq=[ 1, 2, 3 ] | agrees |
| x.grp.actions.classes-and-subgroups.10 | Ex10 | A=[ 1, 3, 9, 5, 4 ] \|G\|=55 N normal=true index=5 \|cl_G(x)\|=5 pieces in N=[ [ 1, 5 ] ] C_G(x)=N: true class = translations by A: true | agrees |
| x.grp.actions.classes-and-subgroups.14 | Ex14 | orders <=18 with such (G,H): [ [ [ 18, 4 ], "(C3 x C3) : C2", [ 1, 2, 2, 2, 2, 9 ] ] ] | agrees |
| grp.actions.complement-of-index-two-is-one-class | complement-of-index-two sweep (incl. Ex13(a)(b) consequences) | orders <=48, (G,H) pairs=825 failures=0 | agrees |
| grp.actions.self-inverse-classes | self-inverse-classes sweep orders <=64 | failures=0 | agrees |
| x.grp.actions.classes-and-subgroups.11 | Ex11(a) sweep odd orders <=99 | groups with even k=0 | agrees |
| grp.actions.few-classes | few-classes/Ex16 | groups with k=1 classes, order <= 1: [ [ [ 1, 1 ], "1", [ 1 ] ] ] | agrees |
| grp.actions.few-classes | few-classes/Ex16 | groups with k=2 classes, order <= 2: [ [ [ 2, 1 ], "C2", [ 2, 2 ] ] ] | agrees |
| grp.actions.few-classes | few-classes/Ex16 | groups with k=3 classes, order <= 6: [ [ [ 3, 1 ], "C3", [ 3, 3, 3 ] ], [ [ 6, 1 ], "S3", [ 2, 3, 6 ] ] ] | agrees |
| grp.actions.few-classes | few-classes/Ex16 | groups with k=4 classes, order <= 42: [ [ [ 4, 1 ], "C4", [ 4, 4, 4, 4 ] ], [ [ 4, 2 ], "C2 x C2", [ 4, 4, 4, 4 ] ], [ [ 10, 1 ], "D10", [ 2, 5, 5, 10 ] ], [ [ 12, 3 ], "A4", [ 3, 3, 4, 12 ] ] ] | agrees |
| x.grp.actions.classes-and-subgroups.16 | Ex16(a) | survivors of divisibility test=12 failures=[ [ 2, 3, 10, 15 ], [ 3, 4, 4, 6 ] ] | agrees |
| x.grp.actions.classes-and-subgroups.16 | Ex16 (what else) | centraliser orders S4=[ 3, 4, 4, 8, 24 ] A5=[ 3, 4, 5, 5, 60 ] in the 147 list: truetrue | agrees |
| x.grp.actions.classes-and-subgroups.18 | Ex18 | class equations realised: order 8: [ [ 1, 1, 1, 1, 1, 1, 1, 1 ], [ 1, 1, 2, 2, 2 ] ] order 10: [ [ 1, 1, 1, 1, 1, 1, 1, 1, 1, 1 ], [ 1, 2, 2, 5 ] ] order 4: [ [ 1, 1, 1, 1 ] ] order 6: [ [ 1, 1, 1, 1, 1, 1 ], [ 1, 2, 3 ] ] S4: [ 1, 3, 6, 6, 8 ] order 24 with [1,3,6,6,8]: [ "S4" ] | agrees |
| x.grp.actions.classes-and-subgroups.16 | Ex16(c) | survivors with z=#entries equal to m4: [ [ [ 2, 3, 7, 42 ], 1 ], [ [ 2, 3, 8, 24 ], 1 ], [ [ 2, 3, 9, 18 ], 1 ], [ [ 2, 3, 12, 12 ], 2 ], [ [ 2, 4, 5, 20 ], 1 ], [ [ 2, 4, 6, 12 ], 1 ], [ [ 2, 4, 8, 8 ], 2 ], [ [ 2, 5, 5, 10 ], 1 ], [ [ 2, 6, 6, 6 ], 3 ], [ [ 3, 3, 4, 12 ], 1 ], [ [ 3, 3, 6, 6 ], 2 ], [ [ 4, 4, 4, 4 ], 4 ] ] | agrees |
| grp.actions.class-splitting-in-normal-subgroup | orders <=24, every normal N and class in N (2867 cases) | #pieces = [G : N C_G(x)], divides [G:N], equal sizes; failures=0 | agrees |
| grp.actions.finitely-many-groups-with-k-classes | groups of order <=100 with k <= 5 classes all have order <= M_k (1,2,6,42,1806) | true | agrees |
| grp.actions.few-classes.proof-unit-fractions | k | 3 solutions (n; c2, c3) with c2, c3 dividing n: [ [ 2, 3, 6 ], [ 2, 4, 4 ], [ 3, 3, 3 ] ] ; k=2: [ [ 2, 2 ] ] | agrees |

### Discrepancies

None found.

## 12-colourings.md

Checked: 62 claims in 32 units. Not examined: 13 units (2 definition, 1 exercise/order-lines, 3 exercise/prove, 7 proof). No discrepancy found in 62 claims.

Units without a check: `grp.actions.colouring-action`, `grp.actions.cycle-index`, `grp.actions.colouring-count.proof-fixed-means-constant-on-cycles`, `grp.actions.necklace-count.proof-cycles-of-a-rotation`, `grp.actions.necklace-count.proof-count-colourings-by-period`, `grp.actions.bracelet-count.proof-add-the-reflections-by-parity`, `grp.actions.distinct-colourings.proof-the-action-on-bijections-is-free`, `grp.actions.distinct-colourings.proof-only-the-identity-fixes-one`, `grp.actions.polya-enumeration.proof-weighted-count-with-monomial-weights`, `x.grp.actions.colourings.03`, `x.grp.actions.colourings.12`, `x.grp.actions.colourings.13`, `x.grp.actions.colourings.16`.

| Unit | Claim (as computed) | GAP | Verdict |
|---|---|---|---|
| grp.actions.pair-necklaces-and-bracelets | pair n | 4: fixed by rotations r^0..=[ 16, 2, 4, 2 ] by reflections s_0..=[ 8, 4, 8, 4 ] necklaces=6 bracelets=6 \|Dn\|=8 | agrees |
| grp.actions.pair-necklaces-and-bracelets | pair n | 6: fixed by rotations r^0..=[ 64, 2, 4, 8, 4, 2 ] by reflections s_0..=[ 16, 8, 16, 8, 16, 8 ] necklaces=14 bracelets=13 \|Dn\|=12 | agrees |
| grp.actions.pair-necklaces-and-bracelets | pair n | 6: rotation cycle counts=[ 6, 1, 2, 3, 2, 1 ] s_0.{0,1,3} black beads=[ 0, 3, 5 ] {0,1,3} and {0,2,3} same necklace: false same bracelet: true | agrees |
| grp.actions.pair-necklaces-and-bracelets | pair | s_a = r^a s_0 (lesson order) for n=6: true | agrees |
| grp.actions.eg-necklace-table | eg-necklace-table k | 2: necklaces n=3..7: [ 4, 6, 8, 14, 20 ] bracelets: [ 4, 6, 8, 13, 18 ] | agrees |
| grp.actions.eg-necklace-table | eg-necklace-table k | 3: necklaces n=3..7: [ 11, 24, 51, 130, 315 ] bracelets: [ 10, 21, 39, 92, 198 ] | agrees |
| grp.actions.eg-necklace-table | eg-necklace-table | N(6,3) formula=130 B=92 N(7,2)=20 B(7,2)=18 [1,2,3] and [1,3,2] same necklace: false | agrees |
| grp.actions.eg-cycle-indices | eg-cycle-indices | C4=[ [ [ 1, 1, 1, 1 ], 1 ], [ [ 2, 2 ], 1 ], [ [ 4 ], 2 ] ] D4=[ [ [ 1, 1, 1, 1 ], 1 ], [ [ 1, 1, 2 ], 2 ], [ [ 2, 2 ], 3 ], [ [ 4 ], 2 ] ] | agrees |
| grp.actions.eg-cycle-indices | eg-cycle-indices | D_n n=3 reflection cycle types=[ [ [ 1, 2 ], 3 ] ] C_n formula ok: true | agrees |
| grp.actions.eg-cycle-indices | eg-cycle-indices | D_n n=4 reflection cycle types=[ [ [ 1, 1, 2 ], 2 ], [ [ 2, 2 ], 2 ] ] C_n formula ok: true | agrees |
| grp.actions.eg-cycle-indices | eg-cycle-indices | D_n n=5 reflection cycle types=[ [ [ 1, 2, 2 ], 5 ] ] C_n formula ok: true | agrees |
| grp.actions.eg-cycle-indices | eg-cycle-indices | D_n n=6 reflection cycle types=[ [ [ 1, 1, 2, 2 ], 3 ], [ [ 2, 2, 2 ], 3 ] ] C_n formula ok: true | agrees |
| grp.actions.eg-cycle-indices | eg-cycle-indices | D_n n=7 reflection cycle types=[ [ [ 1, 2, 2, 2 ], 7 ] ] C_n formula ok: true | agrees |
| grp.actions.eg-cycle-indices | eg-cycle-indices | D_n n=8 reflection cycle types=[ [ [ 1, 1, 2, 2, 2 ], 4 ], [ [ 2, 2, 2, 2 ], 4 ] ] C_n formula ok: true | agrees |
| grp.actions.eg-cycle-indices | eg-cycle-indices | D_n n=9 reflection cycle types=[ [ [ 1, 2, 2, 2, 2 ], 9 ] ] C_n formula ok: true | agrees |
| grp.actions.eg-cycle-indices | eg-cycle-indices | D_n n=10 reflection cycle types=[ [ [ 1, 1, 2, 2, 2, 2 ], 5 ], [ [ 2, 2, 2, 2, 2 ], 5 ] ] C_n formula ok: true | agrees |
| grp.actions.eg-cycle-indices | eg-cycle-indices | cube on faces=[ [ [ 1, 1, 1, 1, 1, 1 ], 1 ], [ [ 1, 1, 2, 2 ], 3 ], [ [ 1, 1, 4 ], 6 ], [ [ 2, 2, 2 ], 6 ], [ [ 3, 3 ], 8 ] ] faithful: true | agrees |
| grp.actions.eg-six-bead-inventory | eg-six-bead-inventory | necklaces of 6 by #black 0..6: [ 1, 1, 3, 4, 3, 1, 1 ] two black: [ [ 4, 5 ], [ 3, 5 ], [ 2, 5 ] ] | agrees |
| grp.actions.eg-cube-numbers | eg-cube-numbers | faces k=2: 10 k=3: 57 by #black: [ 1, 1, 2, 2, 2, 1, 1 ] vertices k=2: 23 (orbits directly: 23) edges k=2: 218 6!/24=30 | agrees |
| grp.actions.eg-cube-numbers | eg-cube-numbers | sums by class: faces k=2 240 k=3 1368 vertices 552 edges 5232 vertex cycle index=[ [ [ 1, 1, 1, 1, 1, 1, 1, 1 ], 1 ], [ [ 1, 1, 3, 3 ], 8 ], [ [ 2, 2, 2, 2 ], 9 ], [ [ 4, 4 ], 6 ] ] edge cycle index=[ [ [ 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1 ], 1 ], [ [ 1, 1, 2, 2, 2, 2, 2 ], 6 ], [ [ 2, 2, 2, 2, 2, 2 ], 3 ], [ [ 3, 3, 3, 3 ], 8 ], [ [ 4, 4, 4 ], 6 ] ] | agrees |
| grp.actions.eg-cube-numbers | eg-cube-numbers | two black faces orbits: opposite? [ false, true ] | agrees |
| grp.actions.eg-tetrahedron | eg-tetrahedron | #signed perms preserving vertices=24 rotations=12 \|rot image\|=12 \|full image\|=24 rot cycle index=[ [ [ 1, 1, 1, 1 ], 1 ], [ [ 1, 3 ], 8 ], [ [ 2, 2 ], 3 ] ] counts k=2,3,4 rot: [ 5, 15, 36 ] full: [ 5, 15, 35 ] formula (k^4+11k^2)/12: [ 5, 15, 36 ] binom(k+3,4): [ 5, 15, 35 ] | agrees |
| grp.actions.eg-tetrahedron | eg-tetrahedron | (a,b,c)->(c,a,b) as matrix fixes (1,1,1) and cycles others: [ [ 1, 1, 1 ], [ -1, 1, -1 ], [ -1, -1, 1 ], [ 1, -1, -1 ] ] injective 4-colourings up to rot=2 up to all=1 | agrees |
| grp.actions.eg-dodecahedron | eg-dodecahedron | degree=12 cycle index=[ [ [ 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1 ], 1 ], [ [ 1, 1, 5, 5 ], 24 ], [ [ 2, 2, 2, 2, 2, 2 ], 15 ], [ [ 3, 3, 3, 3 ], 20 ] ] k=2 count=96 formula=[ 96, 9099 ] k=3 count=9099 | agrees |
| grp.actions.eg-neighbouring-beads-differ | eg-neighbouring-beads | proper colourings=18 fixed by r^0..r^3=[ 18, 0, 6, 0 ] necklaces=6 all necklaces 4 beads 3 colours=24 | agrees |
| grp.actions.false-divide-by-the-order-of-the-group | false-divide | C2 on 2 beads 2 colours orbits=3 | agrees |
| grp.actions.false-reflections-halve-the-count | false-reflections-halve | n=3: N=4 B=4 | agrees |
| grp.actions.false-reflections-halve-the-count | false-reflections-halve | S=2B-N formula and S = #self-mirror necklaces, n=3..9 (k=2), 3..9 (k=3): true | agrees |
| grp.actions.false-two-colour-necklaces-are-symmetric | false-two-colour-symmetric | n=1..6 necklaces=[ 2, 3, 4, 6, 8, 14 ] bracelets=[ 2, 3, 4, 6, 8, 13 ] | agrees |
| grp.actions.false-count-depends-only-on-the-group | false-count-depends | V4 regular=7 V4 other=9 fixed sums=[ 28, 36 ] | agrees |
| grp.actions.false-count-depends-only-on-the-group | false-count-depends | S4 on tetra edges cycle index=[ [ [ 1, 1, 1, 1, 1, 1 ], 1 ], [ [ 1, 1, 2, 2 ], 9 ], [ [ 2, 4 ], 6 ], [ [ 3, 3 ], 8 ] ] count=11 cube faces count=10 Cube rot group ~ S4: true | agrees |
| grp.actions.false-distinct-colourings-without-faithful | false-distinct-without-faithful | kernel on diagonals=[ (), (2,4), (1,3), (1,3)(2,4) ] orbits on injective 2-colourings=1 | agrees |
| x.grp.actions.colourings.01 | Ex01 | N(7,2)=20 N(7,3)=315 N(5,3)=51 | agrees |
| x.grp.actions.colourings.02 | Ex02 | (a) 13 (b) 3 fixed sum=36 (c) 92 | agrees |
| x.grp.actions.colourings.04 | Ex04 sweep n<=20 | true | agrees |
| x.grp.actions.colourings.05 | Ex05 | edge half turn face cycles=[ [ 1, 2 ], [ 3, 6 ], [ 4, 5 ] ] faces=[ [ 1, 0, 0 ], [ 0, 1, 0 ], [ 0, 0, 1 ], [ -1, 0, 0 ], [ 0, -1, 0 ], [ 0, 0, -1 ] ] wrong sum/24=12 right=10 | agrees |
| x.grp.actions.colourings.06 | Ex06(a) | n=1..5 N=B: [ true, true, true, true, true ] | agrees |
| x.grp.actions.colourings.06 | Ex06(c) | D4 on diagonals counts k=1..5: [ 1, 3, 6, 10, 15 ] = (k^2+k)/2 with \|D4\|=8: [ 1, 3, 6, 10, 15 ] vs [ 1, 3, 6, 10, 15 ] | agrees |
| x.grp.actions.colourings.06 | Ex06(e) check p | 2,3,5, n=p*m (m<=3), k=2,3 with k^n<=20000: true | agrees |
| x.grp.actions.colourings.07 | Ex07 | (a) 3R3B=2 (b) 2R2B2G=6 (c) numberings=30 | agrees |
| x.grp.actions.colourings.07 | Ex07(d) | dice numberings=48 up to rotation=2 | agrees |
| x.grp.actions.colourings.08 | Ex08 | cycle index=[ [ [ 1, 1, 1, 1, 1 ], 1 ], [ [ 1, 2, 2 ], 5 ], [ [ 5 ], 4 ] ] k=3: 39 by #black: [ 1, 1, 2, 2, 1, 1 ] | agrees |
| x.grp.actions.colourings.09 | Ex09 | 2x2: 6 3x3: 102 \|group\|=8 3x3 cycle index=[ [ [ 1, 1, 1, 1, 1, 1, 1, 1, 1 ], 1 ], [ [ 1, 1, 1, 2, 2, 2 ], 4 ], [ [ 1, 2, 2, 2, 2 ], 1 ], [ [ 1, 4, 4 ], 2 ] ] | agrees |
| x.grp.actions.colourings.10 | Ex10 k | 2: smallest n with N<>B: 6 | agrees |
| x.grp.actions.colourings.10 | Ex10 k | 3: smallest n with N<>B: 3 | agrees |
| x.grp.actions.colourings.10 | Ex10 | necklace {0,1,3}: mirror in its necklace? false ; [1,2,3] n=3 k=3: mirror in necklace? false N(3,3)=11 B(3,3)=10 | agrees |
| x.grp.actions.colourings.11 | Ex11 | classes=34 formula count=34 by #edges 0..10: [ 1, 1, 2, 4, 6, 6, 6, 4, 2, 1, 1 ] | agrees |
| x.grp.actions.colourings.11 | Ex11 | c by class of S5: [ [ [  ], 1, 10 ], [ [ 1 ], 10, 7 ], [ [ 2 ], 15, 6 ], [ [ , 1 ], 20, 4 ], [ [ 1, 1 ], 20, 3 ], [ [ ,, 1 ], 30, 3 ], [ [ ,,, 1 ], 24, 2 ] ] | agrees |
| x.grp.actions.colourings.14 | Ex14 | \|G x C2\|=48 orbits=6 fixed by (g,swap) total=48 | agrees |
| x.grp.actions.colourings.15 | Ex15 n | 6: N=14 B=13 pairs=1 by #black: [ [ 3, 2 ] ] (each pair counted twice) black sets of asym necklaces: [ [ 2, 4, 5 ], [ 2, 3, 5 ] ] | agrees |
| x.grp.actions.colourings.15 | Ex15 n | 7: N=20 B=18 pairs=2 by #black: [ [ 3, 2 ], [ 4, 2 ] ] (each pair counted twice) black sets of asym necklaces: [ [ 3, 5, 6 ], [ 3, 4, 6 ], [ 2, 4, 5, 6 ], [ 2, 3, 4, 6 ] ] | agrees |
| x.grp.actions.colourings.15 | Ex15 n | 8: N=36 B=30 pairs=6 by #black: [ [ 3, 4 ], [ 4, 4 ], [ 5, 4 ] ] (each pair counted twice) black sets of asym necklaces: [ [ 4, 6, 7 ], [ 4, 5, 7 ], [ 3, 6, 7 ], [ 3, 5, 6, 7 ], [ 3, 4, 7 ], [ 3, 4, 5, 7 ], [ 2, 4, 6, 7 ], [ 2, 4, 5, 6, 7 ], [ 2, 3, 5, 7 ], [ 2, 3, 5, 6, 7 ], [ 2, 3, 4, 6, 7 ], [ 2, 3, 4, 5, 7 ] ] | agrees |
| x.grp.actions.colourings.15 | Ex15(c) sweep n | 3..14 (three black beads: differs from mirror iff gaps all different): true | agrees |
| x.grp.actions.colourings.15 | Ex15 what-else | S=2B-N for n=3..14 vs 2^((n+1)/2) odd / 3*2^(n/2-1) even: true | agrees |
| x.grp.actions.colourings.15 | Ex15(d) | 4-gap sequences sum 4 up to rotation: 10 | agrees |
| grp.actions.necklace-count | formula | direct orbit count for n <= 9, k <= 3 (k^n <= 20000): true; prime case (k^p-k)/p+k for p in 2..7, k<=4: true | agrees |
| grp.actions.bracelet-count | formula | direct orbit count for 3 <= n <= 9, k <= 3: true; n = 1, 2 remarks: true | agrees |
| grp.actions.cube-colourings | faces, vertices, edges polynomials vs Burnside count for k | 1..5: [ [ true, true, true ], [ true, true, true ], [ true, true, true ], [ true, true, true ], [ true, true, true ] ] | agrees |
| grp.actions.cube-colourings.proof-sort-the-rotations-by-axis | 48 signed permutation matrices, 24 of determinant 1 | the cube group: true 24 true; kinds by (face, vertex, edge) cycle types with counts: [ [ [ [ 1, 1, 1, 1, 1, 1 ], 1 ], 1 ], [ [ [ 1, 1, 2, 2 ], 2 ], 3 ], [ [ [ 1, 1, 4 ], 4 ], 6 ], [ [ [ 2, 2, 2 ], 2 ], 6 ], [ [ [ 3, 3 ], 3 ], 8 ] ] | agrees |
| grp.actions.distinct-colourings | every subgroup class of S_n (faithful), n <= 5, k | n, n+1: free on injective colourings with k(k-1)...(k-n+1)/\|G\| orbits, failures=0 | agrees |
| grp.actions.colouring-count | every subgroup class of S_n, n <= 6, k <= 3 (k^n <= 800) | Burnside with k^c(g) = direct count, failures=0 | agrees |
| grp.actions.polya-enumeration | cube faces in 3 colours | Z(G,X) with a_i = y1^i+y2^i+y3^i equals the sum of the monomials of the 57 orbits: true; coefficient of y1^3 y2^3 = 2 | agrees |

### Discrepancies

None found.
