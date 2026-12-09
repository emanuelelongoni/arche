# techniques-b: findings

Lessons: the last eleven technique lessons of `lessons/techniques/` in alphabetical order, from `count-two-ways.md` to `use-the-smallest-prime-divisor.md`. GAP 4.12.1 with the SmallGroups library. The code is `techniques-b.g` in this directory. Run it with `timeout 900 gap -q techniques-b.g < /dev/null`. A full run took 318 seconds of wall time and about 313 seconds of CPU time. The machine was shared with other GAP runs at a load average of 6 to 10. The run ended normally (exit code 0) with no GAP error. While reading the file GAP prints 20 "Syntax warning: Unbound global variable" notes. They come from function bodies that name a global bound later, and they do not affect the values. A line `##### <lesson>.md` opens each lesson. A line `#time <ms>` closes it and gives GAP's CPU time for that lesson in milliseconds. Every check prints one line: a label (the unit id where there is one), a short description of what is computed, and the computed value. The values were compared with the lesson text after GAP printed them.

**Summary.** No discrepancy in the mathematics was found in the 334 claims of the run, across 231 units of the eleven lessons. Reading the solutions alongside the run found one false sentence in a solution, in `x.tech.define-on-generators-and-check-relations.11`. The answer of that exercise is right. The script comparison found one script disagreement: `checks/define-on-generators-and-check-relations.py` labels two of its assertions with unit ids that do not exist in the lesson. Every lesson script in `checks/*.py` of this batch runs and exits 0.

| Lesson | Claims checked | Units with a check | Units not CAS-checkable | Units not examined | Discrepancies |
|---|---|---|---|---|---|
| count-two-ways.md | 42 | 22 | 1 | 0 | 0 |
| define-on-generators-and-check-relations.md | 33 | 22 | 2 | 0 | 2 (1 error, 1 script disagreement) |
| define-the-smallest-such-object.md | 31 | 19 | 5 | 0 | 0 |
| distinguish-by-an-invariant.md | 29 | 18 | 5 | 1 | 0 |
| do-linear-algebra-over-fp.md | 39 | 25 | 1 | 1 | 0 |
| fibres-are-cosets.md | 30 | 21 | 1 | 2 | 0 |
| lift-from-a-quotient.md | 28 | 21 | 0 | 2 | 0 |
| pass-through-a-characteristic-subgroup.md | 26 | 23 | 0 | 1 | 0 |
| recognise-a-product-from-inside.md | 27 | 20 | 3 | 1 | 0 |
| split-with-a-section.md | 25 | 16 | 6 | 0 | 0 |
| use-the-smallest-prime-divisor.md | 24 | 24 | 1 | 0 | 0 |
| total | 334 | 231 | 25 | 8 | 2 |

**What the counts mean.**

- **Claims.** A claim is one printed line, so a line holding a list of values counts once. Some lines are finite sweeps of a general statement; each such line states its range. The three opening problems and the near-technique comparisons have no unit id. Their lines are labelled `<lesson> problem N`, `<lesson> near <technique>` or `<lesson> sweeps`. They are counted as claims but not as units.
- **Units with a check.** These units have at least one line under their own id, or under a combined label such as `x.tech.use-the-smallest-prime-divisor.05-09-10-11`. The number includes 49 `prove` or `explore` exercises whose statement is finite and decidable on small groups and was swept over a range. Such a sweep tests the statement only. It does not check the proof, and these exercises are not marked anything by this check.
- **Not CAS-checkable.** These are `prove` and `explore` exercises with no sweep, and units about infinite groups: $\mathbb{Z}$, $\mathbb{Z}^2$, $\mathbb{Q}/\mathbb{Z}$, $(\mathbb{R}, +)$ and $(\mathbb{R}_{>0}, \cdot)$, groups of fractions, $D_\infty$ and the plane isometries $E_2$. The few finitely presented infinite instances were checked through abelian invariants or through a concrete action on the line.
- **Not examined.** These are the `fill-step`, `order-lines` and `find-flaw` exercises with no line of their own. They were not read for computations. They are listed in each lesson's section.

## Conventions used

- **Composition.** The lessons compose permutations right to left. The code writes the lesson's product of a list as `LP(l) = Product(Reversed(l))`, so the lesson's $\sigma\tau$ is GAP's `t*s`.
- **Conjugation.** For permutations, the lesson's $g x g^{-1}$ is GAP's `x^g`. For matrix, pc and finitely presented groups it is `g*x*g^-1`.
- **Commutator.** The lessons that use one define it as $aba^{-1}b^{-1}$, coded as `LComm`. GAP's `Comm(a,b)` is $a^{-1}b^{-1}ab$ and is used only where the two give the same subgroup, for example derived subgroups.
- **Dihedral groups.** $D_n$ has order $2n$: `DihedralGroup(IsPermGroup, 2*n)`. Where a lesson names $r$ and $s$, the code builds $r = (1\,2\,\dots\,n)$ and the reflection $i \mapsto -i$.
- **Semidirect products.** $\mathbb{Z}/m \rtimes_t \mathbb{Z}/n$, with the lessons' product $(a,b)(c,d) = (a + t^b c, b + d)$, is built from the presentation $\langle a, b \mid a^m, b^n, b a b^{-1} = a^t \rangle$ and converted to a permutation group.
- **Matrices.** Matrices act on column vectors, as in the lessons. Signed permutation matrices (cube rotations; $W_n^+$ in `split-with-a-section` Exercise 15) are taken over $\mathbb{F}_3$, which represents them faithfully, to avoid slow integer matrix groups.
- **Families.** Elements from two calls to `SmallGroup` or a non-permutation `CyclicGroup` are never mixed.

## Computations dropped or limited

Every sweep is limited to the range its line states. The ranges were cut to keep the run under 10 minutes:

- groups of order up to 32, 48, 60 or 63, depending on the cost;
- `use-the-smallest-prime-divisor`: the all-Sylow-cyclic sweep to order 200, except orders 128 and 192;
- `use-the-smallest-prime-divisor`: odd orders below 150 for Exercises 5 and 9.

These computations were dropped or replaced:

- **`do-linear-algebra-over-fp` Exercise 5.** A brute-force search over pairs in a group of order 1800 did not finish. It was replaced by a computation of the largest $p$-rank.
- **`do-linear-algebra-over-fp` Exercise 7.** Computing the index of an infinite-index subgroup of a free group does not terminate. The claim was checked through the image in $F/F'F^2$ and a determinant instead.
- **`split-with-a-section` Exercise 15.** A version over the integers did not finish. It was redone over $\mathbb{F}_3$, generated by the kernel and one lift of each generator of $S_n$, for $n \le 5$ only.
- **`lift-from-a-quotient`.** A composition-length sweep was too slow for the time limit and was dropped.


## count-two-ways.md

Checked: 42 claims in 22 units. Not CAS-checkable: 1 unit (`x.tech.count-two-ways.12` (prove)). Not examined: 0 units. Units in the lesson: 23. GAP CPU time: 18.7 s.

| Unit | Computed (claim as checked) | GAP | Verdict |
|---|---|---|---|
| `count-two-ways problem 1` | all (H,K) orders 8,6 in S4: nr pairs; set of [\|H meet K\|, \|HK\|] | `[ 12, [ [ 2, 24 ] ] ]` | agrees |
| `count-two-ways problem 1` | named H=<(1234),(13)>, K=Stab(4): sizes; fibre sizes of (h,k)->hk | `[ 8, 6, [ 2 ], 24 ]` | agrees |
| `count-two-ways problem 2` | S4: fixed points by class (rep, size, nr fixed); total | `[ [ [ (), 1, 4 ], [ (1,2), 6, 2 ], [ (1,2)(3,4), 3, 0 ], [ (1,2,3), 8, 1 ], [ (1,2,3,4), 6, 0 ] ], 24 ]` | agrees |
| `count-two-ways problem 2` | n=1..7: sum_g \|fix g\| = n! | `[ [ 1, 1 ], [ 2, 2 ], [ 6, 6 ], [ 24, 24 ], [ 120, 120 ], [ 720, 720 ], [ 5040, 5040 ] ]` | agrees |
| `count-two-ways problem 3` | nr subgroups of order 4 in C2^3 | `7` | agrees |
| `count-two-ways problem 3` | p=2,3,5: nr subgroups of order p^2 in C_p^3; p^2+p+1 | `[ [ 7, 7 ], [ 13, 13 ], [ 31, 31 ] ]` | agrees |
| `tech.count-two-ways.eg-orbit-stabiliser` | \|cube rotations on faces\|; orbit of front; \|stab front\|; stab fixes back; orbits of front under <vert>, <horiz> | `[ 24, 6, 4, true, [ 1, 3, 2, 4 ], [ 1, 5, 2, 6 ] ]` | agrees |
| `tech.count-two-ways.eg-orbit-counting` | S3 on ordered pairs: (rep, class size, fixed); sum; nr orbits | `[ [ [ (), 1, 9 ], [ (1,2), 3, 1 ], [ (1,2,3), 2, 0 ] ], 12, 2 ]` | agrees |
| `tech.count-two-ways.eg-totient-sum` | phi(d) for d | `12; sum \| [ [ 1, 1, 2, 2, 2, 4 ], 12 ]` | agrees |
| `tech.count-two-ways.eg-totient-sum` | sum_{d\|n} phi(d) = n for n<=300 | `true` | agrees |
| `tech.count-two-ways.eg-commuting-probability` | groups of order <=64: nr groups; failures of #commuting=k\|G\| or <=5/8\|G\|^2; nonabelian with equality (IdGroup) | `[ 586, 0, [ [ 8, 3 ], [ 8, 4 ], [ 16, 3 ], [ 16, 4 ], [ 16, 6 ], [ 16, 11 ], [ 16, 12 ], [ 16, 13 ], [ 24, 10 ], [ 24, 11 ], [ 32, 2 ], [ 32, 4 ], [ 32, 5 ], [ 32, 12 ], [ 32, 17 ], [ 32, 22 ], [ 32, 23 ], [ 32, 24 ], [ 32, 25 ], [ 32, 26 ], [ 32, 37 ... (cut; full line in the run output)` | agrees |
| `tech.count-two-ways.eg-commuting-probability` | D4, Q8: order, nr classes | `[ [ 8, 5 ], [ 8, 5 ] ]` | agrees |
| `tech.count-two-ways.eg-sylow-count-in-gl2` | p=2: \|GL2\|, p(p-1)^2(p+1), n_p, p+1, #elts of order p, #N with N^2=0, all have tr=det=0, unitriangular is Sylow | `[ 6, 6, 3, 3, 3, 4, true, true ]` | agrees |
| `tech.count-two-ways.eg-sylow-count-in-gl2` | p=3: \|GL2\|, p(p-1)^2(p+1), n_p, p+1, #elts of order p, #N with N^2=0, all have tr=det=0, unitriangular is Sylow | `[ 48, 48, 4, 4, 8, 9, true, true ]` | agrees |
| `tech.count-two-ways.eg-sylow-count-in-gl2` | p=5: \|GL2\|, p(p-1)^2(p+1), n_p, p+1, #elts of order p, #N with N^2=0, all have tr=det=0, unitriangular is Sylow | `[ 480, 480, 6, 6, 24, 25, true, true ]` | agrees |
| `tech.count-two-ways.eg-sylow-count-in-gl2` | p=7: \|GL2\|, p(p-1)^2(p+1), n_p, p+1, #elts of order p, #N with N^2=0, all have tr=det=0, unitriangular is Sylow | `[ 2016, 2016, 8, 8, 48, 49, true, true ]` | agrees |
| `tech.count-two-ways.eg-sylow-count-in-gl2` | GL2(F2) iso S3 | `true` | agrees |
| `tech.count-two-ways.false-double-coset-size` | HgK for H=K=<(12)>, g=(13), lesson products; \|HgK\| | `[ [ (1,3), (1,3,2), (1,2,3), (2,3) ], 4 ]` | agrees |
| `tech.count-two-ways.false-double-coset-size` | g K g^-1 (lesson) for K=<(12)>, g=(13) | `(2,3)` | agrees |
| `tech.count-two-ways.false-double-coset-size` | abelian groups of order <=12: failures of the formula | `0` | agrees |
| `tech.count-two-ways.false-sylows-share-no-elements` | D6: n_2; elts of order 2 in each Sylow 2; total elts of order 2 | `[ 3, [ 3, 3, 3 ], 7 ]` | agrees |
| `tech.count-two-ways.false-sylows-share-no-elements` | groups of order <=12 where the claim fails [IdGroup, p] | `[ [ [ 12, 1 ], 2 ], [ [ 12, 4 ], 2 ] ]` | agrees |
| `tech.count-two-ways.false-average-over-classes` | S3 on {1,2,3}: fix of class reps; avg over reps; true avg; nr orbits | `[ [ 3, 1, 0 ], 4/3, 1, 1 ]` | agrees |
| `count-two-ways near averaging` | tetrahedron 2-colourings: fixed by (id, 3-cycle, double transp); nr orbits | `[ [ 16, 4, 4 ], 5, 8, 3 ]` | agrees |
| `count-two-ways near averaging` | \|S\|; \|action group\|; free; nr orbits; each orbit = pairs generating one subgroup | `[ 42, 6, true, 7, true ]` | agrees |
| `count-two-ways near orbit-sizes` | 21 on 11 points: 11 as sum of 1-free {3,7}; 8 on 5 points sum of {2,4,8} | `[ [  ], [  ] ]` | agrees |
| `x.tech.count-two-ways.01` | nr of type 2^2 in S5 | `15` | agrees |
| `x.tech.count-two-ways.02` | [\|H\|\|K\|, \|HK\|, \|H meet K\|] for (Stab5, <(12345)>), (A5,<(12)>), (A5,<(12)(34)>) | `[ [ 120, 120, 1 ], [ 120, 120, 1 ], [ 120, 60, 2 ] ]` | agrees |
| `x.tech.count-two-ways.03` | groups of even order <=64 with an even number of involutions | `0` | agrees |
| `x.tech.count-two-ways.04` | \|GL2(5)\|; upper triangular invertible | `[ 480, 80 ]` | agrees |
| `x.tech.count-two-ways.05` | class size of (123)(456); \|C\|; C = <(123),(456),(14)(25)(36)> | `[ 40, 18, true ]` | agrees |
| `x.tech.count-two-ways.06` | groups of order 12: [IdGroup, n3, n2, #order 3] | `[ [ [ 12, 1 ], "C3 : C4", 1, 3, 2 ], [ [ 12, 2 ], "C12", 1, 1, 2 ], [ [ 12, 3 ], "A4", 4, 1, 8 ], [ [ 12, 4 ], "D12", 1, 3, 2 ], [ [ 12, 5 ], "C6 x C2", 1, 1, 2 ] ]` | agrees |
| `x.tech.count-two-ways.07` | S4,D6,Q8,A5,D4,S5: pairs with aba^-1=b^2, bab^-1=a^2 other than (e,e) | `0` | agrees |
| `x.tech.count-two-ways.08` | nonabelian 21: class sizes; nr classes; solutions of 3a+7b=20 | `[ [ 1, 3, 3, 7, 7 ], 5, [ [ 2, 2 ] ] ]` | agrees |
| `x.tech.count-two-ways.08` | maps x->ux+v of Z/7, u in {1,2,4}: order, IdGroup, nonabelian | `[ 21, [ 21, 1 ], [ 21, 1 ], false ]` | agrees |
| `x.tech.count-two-ways.09` | double cosets K\S4/K: sizes | `[ 6, 18 ]` | agrees |
| `x.tech.count-two-ways.10` | transitive groups of degree 2..8 with no derangement | `0` | agrees |
| `x.tech.count-two-ways.11` | square corners: [elt, fixed colourings]; total; orbits | `[ [ [ (), 16 ], [ (2,4), 8 ], [ (1,2)(3,4), 4 ], [ (1,2,3,4), 2 ], [ (1,3), 8 ], [ (1,3)(2,4), 4 ], [ (1,4,3,2), 2 ], [ (1,4)(2,3), 4 ] ], 48, 6 ]` | agrees |
| `x.tech.count-two-ways.13` | n=3..12: [n, commuting pairs in D_n, formula, nr classes, formula, proportion] | `[ [ 3, 18, 18, 3, 3, 1/2 ], [ 4, 40, 40, 5, 5, 5/8 ], [ 5, 40, 40, 4, 4, 2/5 ], [ 6, 72, 72, 6, 6, 1/2 ], [ 7, 70, 70, 5, 5, 5/14 ], [ 8, 112, 112, 7, 7, 7/16 ], [ 9, 108, 108, 6, 6, 1/3 ], [ 10, 160, 160, 8, 8, 2/5 ], [ 11, 154, 154, 7, 7, 7/22 ], [ ... (cut; full line in the run output)` | agrees |
| `x.tech.count-two-ways.13` | n<=60 with proportion >= 1/2 | `[ 3, 4, 6 ]` | agrees |
| `x.tech.count-two-ways.14` | groups of order <=64 where (x^d=e has <=d solutions for all d\|n) <> cyclic | `0` | agrees |
| `x.tech.count-two-ways.15` | [p,n, #order p, #order p^(n-1), (p^n-1)/(p-1)] | `[ [ 2, 1, 1, 1, 1 ], [ 3, 1, 1, 1, 1 ], [ 5, 1, 1, 1, 1 ], [ 2, 2, 3, 3, 3 ], [ 2, 3, 7, 7, 7 ], [ 2, 4, 15, 15, 15 ], [ 3, 2, 4, 4, 4 ], [ 3, 3, 13, 13, 13 ], [ 5, 2, 6, 6, 6 ] ]` | agrees |

### Discrepancies

None found. No discrepancy found in 42 claims.

## define-on-generators-and-check-relations.md

Checked: 33 claims in 22 units. Not CAS-checkable: 2 units (`x.tech.define-on-generators-and-check-relations.06` (prove); `x.tech.define-on-generators-and-check-relations.10` (prove)). Not examined: 0 units. Units in the lesson: 24. GAP CPU time: 6.1 s.

The two false-statement units marked `check=script` were checked in GAP under the ids that the lesson uses.

| Unit | Computed (claim as checked) | GAP | Verdict |
|---|---|---|---|
| `define-on-generators problem 1` | lesson sigma*rho; relator values rho^6, sigma^2, sigma rho sigma rho; hom exists; onto; kernel = {e,r^3} | `[ (2,3), (), (), (), true, true, true ]` | agrees |
| `define-on-generators problem 2` | 2^3 mod 7; 3^3 mod 7 | `[ 1, 6 ]` | agrees |
| `define-on-generators problem 2` | (0,b)(1,e); (1,e)(0,b) | `[ [ 2, 1 ], [ 1, 1 ] ]` | agrees |
| `define-on-generators problem 3` | groups of order 8 containing such a, b | `[ "Q8" ]` | agrees |
| `tech.define-on-generators-and-check-relations.eg-homs-out-of-a-cyclic-group` | #h in S4 with h^4=e; #homs C4->S4; #h in S3, h^4=e; h^6=e; #homs C2xC2->S3 | `[ 16, 16, 4, 6, 10 ]` | agrees |
| `tech.define-on-generators-and-check-relations.eg-dihedral-onto-a-smaller-dihedral` | 3<=m<=n<=12: failures of (hom r->rho,s->sigma exists iff m\|n, kernel <r^m> of order n/m) | `[  ]` | agrees |
| `tech.define-on-generators-and-check-relations.eg-dihedral-onto-a-smaller-dihedral` | D6->D4: rho^6 = rho^2 <> e | `[ true, false ]` | agrees |
| `tech.define-on-generators-and-check-relations.eg-the-action-behind-a-semidirect-product` | m<=30, n<=8: failures of (b->mu_t extends iff t^n=1 mod m) | `[  ]` | agrees |
| `tech.define-on-generators-and-check-relations.eg-the-action-behind-a-semidirect-product` | 2^3 mod 7, 2^4 mod 5, 3^3 mod 7; nonabelian groups of order 20 with Z5 normal and C4 acting by 2 | `[ 1, 1, 6, [ 20, 3 ] ]` | agrees |
| `tech.define-on-generators-and-check-relations.eg-automorphisms-of-q8` | \|Aut(Q8)\|; \|Inn(Q8)\|; #pairs (u,v) of order 4 with v<>u^{+-1}; #such pairs giving a hom (i,j)->(u,v) | `[ 24, 4, 24, 24 ]` | agrees |
| `tech.define-on-generators-and-check-relations.eg-two-presentations-of-dn` | n=1..10: [n, \|<r,s\|r^n,s^2,srsr>\|, \|<u,v\|u^2,v^2,(uv)^n>\|, maps r->uv,s->v and u->rs,v->s are homs] | `[ [ 1, 2, 2, true ], [ 2, 4, 4, true ], [ 3, 6, 6, true ], [ 4, 8, 8, true ], [ 5, 10, 10, true ], [ 6, 12, 12, true ], [ 7, 14, 14, true ], [ 8, 16, 16, true ], [ 9, 18, 18, true ], [ 10, 20, 20, true ] ]` | agrees |
| `tech.define-on-generators-and-check-relations.eg-sign-from-a-presentation` | n=2..6: [n, \|Coxeter presentation\|, n!, all relators of even length, s_i->(i,i+1) hom] | `[ [ 2, 2, 2, true, true ], [ 3, 6, 6, true, true ], [ 4, 24, 24, true, true ], [ 5, 120, 120, true, true ], [ 6, 720, 720, true, true ] ]` | agrees |
| `tech.define-on-generators-and-check-relations.false-some-relations-are-enough` | lesson ab in S3; order; #homs S3->C3; a->0,b->1 hom? | `[ (2,3), 2, 1, false ]` | agrees |
| `tech.define-on-generators-and-check-relations.false-some-relations-are-enough` | <a,b\|a^2,b^3> -> A4 by (12)(34),(123) is hom, onto; order of product of images; (12),(13) commute? | `[ true, true, 3, false ]` | agrees |
| `tech.define-on-generators-and-check-relations.false-relations-hold-so-the-map-is-injective` | V4 -> C2, a,b -> c: hom; kernel size | `[ true, 2 ]` | agrees |
| `tech.define-on-generators-and-check-relations.false-relations-up-to-the-centre` | C2 -> C4, a -> g a hom?; i^2, j^2, (ij)^2 equal -1 (central, nontrivial); V4 -> Q8 by i,j hom?; #homs V4->Q8; their images in Z(Q8); Q8/Z iso V4 | `[ false, true, false, 4, true, true ]` | agrees |
| `define-on-generators near free basis` | a->(12), b->(123): from <a,b\|a^2,b^3,(ab)^2> iso? ; from C2xC3 hom? | `[ true, false ]` | agrees |
| `define-on-generators near pin-down` | #homs Q8 -> C4 | `4` | agrees |
| `define-on-generators near semidirect` | every nontrivial subgroup of Q8 contains Z(Q8) | `true` | agrees |
| `x.tech.define-on-generators-and-check-relations.01` | #homs D5 -> C2; D6 -> C2 | `[ 2, 4 ]` | agrees |
| `x.tech.define-on-generators-and-check-relations.02` | n=2..7: <(12), (1..n)> = S_n | `[ true, true, true, true, true, true ]` | agrees |
| `x.tech.define-on-generators-and-check-relations.03` | t^4 mod 13 for t=1..6; t with t^4=1; nonabelian SDPs among them | `[ [ 1, 3, 3, 9, 1, 9 ], [ 1, 5, 8, 12 ], 3 ]` | agrees |
| `x.tech.define-on-generators-and-check-relations.04` | #homs S4 -> C4; # onto; image sizes | `[ 2, 0, [ 1, 2 ] ]` | agrees |
| `x.tech.define-on-generators-and-check-relations.05` | lesson ab for a=(12)(34), b=(123); (ab)^3; #homs A4 -> C2; <a,b\|a^2,b^3,(ab)^3> order | `[ (2,4,3), (), 1, 12 ]` | agrees |
| `x.tech.define-on-generators-and-check-relations.07` | nonabelian groups of order 6 iso S3 | `[ true ]` | agrees |
| `x.tech.define-on-generators-and-check-relations.08` | \|Aut(S3)\|; \|Z(S3)\|; \|C(123)\| | `[ 6, 1, 3 ]` | agrees |
| `x.tech.define-on-generators-and-check-relations.09` | det A, det B; A^2 = -I; B^2 = -I; BA; A^-1 B; BAB^-1 = A^-1; \|<A,B>\|; <A,B> iso Q8; \|SL2(3)\| | `[ Z(3)^0, Z(3)^0, true, true, [ [ Z(3)^0, Z(3) ], [ Z(3), Z(3) ] ], [ [ Z(3)^0, Z(3) ], [ Z(3), Z(3) ] ], true, 8, true, 24 ]` | agrees |
| `x.tech.define-on-generators-and-check-relations.11` | a->b, b->ab: hom; bijective; order; a->b, b->b^-1 hom? | `[ true, true, 3, false ]` | agrees; the line-H remark is a discrepancy, below |
| `x.tech.define-on-generators-and-check-relations.12` | (a) lesson t1t2, t2t3; hom; onto; kernel. (b) #homs S5 onto S3; orders of normal subgroups of S5 | `[ (1,2,3), (1,3,2), true, true, true, 0, [ 120, 60, 1 ] ]` | agrees |
| `x.tech.define-on-generators-and-check-relations.13` | Q8 regular rep in S8 faithful; Sylow 2 of S7: order, contains a Q8? | `[ true, 16, false ]` | agrees |
| `x.tech.define-on-generators-and-check-relations.14` | groups of order <=32, all pairs of distinct involutions s,t: failures of \|<s,t>\| = 2n, D_n / C2xC2 | `0` | agrees |
| `x.tech.define-on-generators-and-check-relations.15` | n=3..8: [n, #(i,j) extending, #automorphisms among them, \|Aut D_n\|, n phi(n), Aut iso Hol(C_n), set of [gcd(i,n), \|image\|], has outer auts, #End(D_n)] | `[ [ 3, 9, 6, 6, 6, true, [ [ 1, 6 ], [ 3, 2 ] ], false, 10 ], [ 4, 16, 8, 8, 8, true, [ [ 1, 8 ], [ 2, 4 ], [ 4, 2 ] ], true, 36 ], [ 5, 25, 20, 20, 20, true, [ [ 1, 10 ], [ 5, 2 ] ], true, 26 ], [ 6, 36, 12, 12, 12, true, [ [ 1, 12 ], [ 2, 6 ], [ 3, ... (cut; full line in the run output)` | agrees |
| `x.tech.define-on-generators-and-check-relations.15` | n=5,6: failures of the composition rule and of conj(r^k)=f_{1,2k}, conj(r^k s)=f_{-1,2k} | `[  ]` | agrees |

### Discrepancies

#### x.tech.define-on-generators-and-check-relations.11: the reason given for line H cites a witness that does not have the property claimed

Claim, as written in the lesson (solution, "Why H does not belong", line 515): "A homomorphism can send two generators to different elements and still have a kernel; the first false statement of this lesson's second kind, [[tech.define-on-generators-and-check-relations.false-relations-hold-so-the-map-is-injective]], has such a kernel whenever its two generators are sent to different places in a larger target as well."

The cited unit is the lesson's second false statement. Its witness is $V_4 = \langle a, b \rangle \to C_2$ with $a, b \mapsto c$. That map sends the two generators to the same element, and the kernel $\lbrace e, ab \rbrace$ comes from exactly that. If $a$ and $b$ go to different elements that each have order 2, which the unit's hypothesis of "the right orders" requires, then $ab \mapsto xy \ne e$ and the kernel is trivial in every target. So the second half of the sentence is false. The first half is true. An example: $Q_8 \to Q_8/\lbrace \pm 1 \rbrace \cong V_4$ sends $i$ and $j$ to different elements and has kernel of order 2. The answer of the exercise (lines B and H do not belong) is unaffected.

GAP (standalone snippet, `techb_snip3.g`):

```gap
V := Group((1,2),(3,4)); a := (1,2); b := (3,4);
homs := AllHomomorphisms(V, SymmetricGroup(4));
Print(Number(homs, f -> Image(f,a) <> Image(f,b) and Order(Image(f,a)) = 2 and Order(Image(f,b)) = 2), " ",
      Number(homs, f -> Image(f,a) <> Image(f,b) and Order(Image(f,a)) = 2 and Order(Image(f,b)) = 2 and Size(Kernel(f)) > 1), "\n");
Q := QuaternionGroup(IsPermGroup, 8); h := NaturalHomomorphismByNormalSubgroup(Q, Centre(Q));
Print(Image(h, Q.1) <> Image(h, Q.2), " ", Size(Kernel(h)), "\n");
```

Output:

```
24 0
true 2
```

The same count with target $C_2$ gives 0 homomorphisms that send $a$ and $b$ to different non-identity elements; with target $D_4$ it gives 12, none with a kernel.

The sentence is false under the weaker reading too, where the images may have any order (`techb_snip4.g`). Among the homomorphisms from $V_4$ that send $a$ and $b$ to different elements, those with a kernel are exactly the ones that send $a$ or $b$ to the identity: 2 of 2 into $C_2$, 10 of 22 into $D_4$, and 18 of 42 into $S_4$. So "whenever" fails in every target larger than $C_2$. The only homomorphisms with a kernel are the ones that break the unit's hypothesis of "the right orders".

Classification: **error**, minor. It is not a slip, a typo or a wrong number: the sentence states a property of the cited witness, and that property is false under either reading. The sentence makes a false mathematical statement about the cited witness. It sits in a supporting remark, and the answer and the rest of the solution are right. A fix would cite an example such as $Q_8 \to V_4$, or drop the second half of the sentence. "The first false statement of this lesson's second kind" is also unclear, since the lesson does not define kinds of false statement and the cited unit is its second false statement. That part is a slip.

#### tech.define-on-generators-and-check-relations.false-some-relations-are-enough and .false-relations-hold-so-the-map-is-injective: the script labels its assertions with ids the lesson does not have

Claim, as written in the lesson: both units are marked `check=script` (lines 205 and 218). FORMAT says the script names the unit id beside each assertion.

Script: `checks/define-on-generators-and-check-relations.py` labels the assertions for these two units with
- `tech.define-on-generators-and-check-relations.false-the-relations-i-know-are-enough` (lines 358 and 373), and
- `tech.define-on-generators-and-check-relations.false-relations-hold-so-the-copy-is-faithful` (lines 375 and 381).

Neither id exists in any lesson. The lesson's ids are `...false-some-relations-are-enough` and `...false-relations-hold-so-the-map-is-injective`. The assertions agree with the lesson's witnesses: $S_3 \to \mathbb{Z}/3$, the map to $A_4$, $V_4 \to S_3$, and $V_4 \to C_2$ with kernel $\lbrace e, ab \rbrace$. GAP gives the same values; see the four lines above.

Reproduction (shell, from `lessons/techniques/`):

```sh
grep -n 'false-the-relations-i-know-are-enough\|false-relations-hold-so-the-copy-is-faithful' checks/define-on-generators-and-check-relations.py
grep -c 'id=tech.define-on-generators-and-check-relations.false-the-relations-i-know-are-enough\|id=tech.define-on-generators-and-check-relations.false-relations-hold-so-the-copy-is-faithful' define-on-generators-and-check-relations.md   # 0
```

Classification: **script disagreement**. The ids were probably renamed in the lesson and not in the script. The mathematics agrees.

## define-the-smallest-such-object.md

Checked: 31 claims in 19 units. Not CAS-checkable: 5 units (`tech.define-the-smallest-such-object.false-smallest-subgroup-of-finite-index` (witness $\mathbb{Z}$); `x.tech.define-the-smallest-such-object.03` (prove); `x.tech.define-the-smallest-such-object.07` (prove); `x.tech.define-the-smallest-such-object.09` (example $D_\infty$, infinite); `x.tech.define-the-smallest-such-object.11` (prove)). Not examined: 0 units. Units in the lesson: 24. GAP CPU time: 35.6 s.

Note on `x.tech.define-the-smallest-such-object.14`: in GAP, `fail` in the second line marks a case with no smallest kernel. That happens for the cyclic class in $V_4$ and in $D_4$, which is the lesson's answer to part (b).

| Unit | Computed (claim as checked) | GAP | Verdict |
|---|---|---|---|
| `define-the-smallest problem 1` | classes of the generated equivalence; number of equivalence relations on 6 points (Bell) | `[ [ [ 1 .. 3 ], [ 4 .. 5 ], [ 6 ] ], 203 ]` | agrees |
| `define-the-smallest problem 2` | lesson [(12),(13)]; normal N of S4 with S4/N abelian (orders); derived subgroup | `[ (1,2,3), [ 24, 12 ], true ]` | agrees |
| `define-the-smallest problem 3` | S4: n_2; intersection of Sylow 2s = V; n_3; O_3; O_2(S3) (PCore) | `[ 3, true, 4, 1, 1 ]` | agrees |
| `define-the-smallest problem 3` | groups of order 2..60: failures of (intersection of Sylow p = O_p, contains every normal p-subgroup) | `0` | agrees |
| `tech.define-the-smallest-such-object.eg-generated-subgroup` | <(123),(12)(34)> = A4; A4 has subgroup of order 6 | `[ true, false ]` | agrees |
| `tech.define-the-smallest-such-object.eg-normal-closure` | D4: lesson r s r^-1 = r^2 s; <s> normal?; normal closure of s = {e,s,r^2,r^2 s}; D5: conjugates of s; normal closure = D5 | `[ true, false, true, 5, true ]` | agrees |
| `tech.define-the-smallest-such-object.eg-core-two-ways` | S4: nr conjugates of D4; core = V; core of <(12)> in S3 | `[ 3, true, 1 ]` | agrees |
| `tech.define-the-smallest-such-object.eg-fitting-subgroup` | F(S4) = V; nilpotent normal subgroups of S4 (orders); \|Z(A4)\|, \|Z(S4)\|; F = O_2 O_3 | `[ true, [ 4, 1 ], 1, 1, true ]` | agrees |
| `tech.define-the-smallest-such-object.eg-joins-in-the-subgroup-lattice` | S3, H=<(12)>, K=<(13)>: \|H u K\|, \|HK\|, join | `[ 3, 4, "S3" ]` | agrees |
| `tech.define-the-smallest-such-object.eg-largest-quotient-killing-a-set` | normal subgroups of S4 containing (12)(34) (orders); normal closure = V; S4/V order, abelian | `[ [ 24, 12, 4 ], true, 6, false ]` | agrees |
| `tech.define-the-smallest-such-object.false-smallest-nontrivial-normal-subgroup` | groups of order 2..12 with no smallest nontrivial normal subgroup | `[ "C2 x C2", "C6", "C4 x C2", "C2 x C2 x C2", "C3 x C3", "C10", "C3 : C4", "C12", "D12", "C6 x C2" ]` | agrees |
| `tech.define-the-smallest-such-object.false-smallest-nontrivial-normal-subgroup` | V4: order-2 subgroups normal, pairwise intersections trivial | `[ [ true, true, true ], [ 1 ] ]` | agrees |
| `tech.define-the-smallest-such-object.false-largest-abelian-normal-subgroup` | groups of order <=16 with no largest abelian normal subgroup | `[ "D8", "Q8", "(C4 x C2) : C2", "C4 : C4", "C8 : C2", "C2 x D8", "C2 x Q8", "(C4 x C2) : C2" ]` | agrees |
| `tech.define-the-smallest-such-object.false-largest-abelian-normal-subgroup` | D4: abelian normal subgroups (orders); join of <r> and {e,s,r^2,r^2 s}; S3 abelian normal subgroups (orders) | `[ [ 1, 2, 4, 4, 4 ], 8, [ 3, 1 ] ]` | agrees |
| `x.tech.define-the-smallest-such-object.01` | lesson tct = c^-1; <c,t> elements; normal closure; conjugates of (13) number | `[ true, (1,4,3,2), true, true, 6 ]` | agrees |
| `x.tech.define-the-smallest-such-object.02` | S3: union of conjugates of <(12)>; size; generates; nonabelian groups of order <6 | `[ [ (), (2,3), (1,2), (1,3) ], 4, true, 0 ]` | agrees |
| `x.tech.define-the-smallest-such-object.04` | D6: O_2' = <r^2>, O_3' = <r^3>; A4: \|O_2'\|, O_3' = V; #elts of D6 of order prime to 3 | `[ true, true, 1, true, 8 ]` | agrees |
| `x.tech.define-the-smallest-such-object.04` | groups of order 2..60, p | `n: no largest normal subgroup of order prime to p \| 0` | agrees |
| `x.tech.define-the-smallest-such-object.05` | #homs A4 -> C6; S4 -> C6 | `[ 3, 2 ]` | agrees |
| `x.tech.define-the-smallest-such-object.06` | V4: union of two order-2 subgroups has 3 elements; A4, S4 commute elementwise? | `[ 3, false ]` | agrees |
| `x.tech.define-the-smallest-such-object.08` | n=2: P(S3) = A3; P(S4) = A4; P(Q8) = Z(Q8); Q8/P: order, exponent; squares of 3-cycles, 4-cycles in S4 | `[ true, true, true, 4, 2, [ [ , 1 ] ], [ [ 2 ] ] ]` | agrees |
| `x.tech.define-the-smallest-such-object.08` | groups of order <=32, n=2,3: failures of (G/N has exponent | `n iff N contains <g^n>) \| 0` | agrees |
| `x.tech.define-the-smallest-such-object.10` | S3: [a,e][e,d] vs [a,d] (lesson); set of commutators of S3 = A3? | `[ (), (1,2,3), true ]` | agrees |
| `x.tech.define-the-smallest-such-object.12` | C((12)) in S4; C(C((12))) = C((12)) | `[ [ (), (3,4), (1,2), (1,2)(3,4) ], true ]` | agrees |
| `x.tech.define-the-smallest-such-object.12` | all subgroups A of S4: failures of (b), (c) | `0` | agrees |
| `x.tech.define-the-smallest-such-object.13` | V4: subgroups avoiding ab (orders) | `[ 1, 2, 2 ]` | agrees |
| `x.tech.define-the-smallest-such-object.14` | S4 quotients by normal subgroups (StructureDescription) | `[ [ 24, "1" ], [ 12, "C2" ], [ 4, "S3" ], [ 1, "S4" ] ]` | agrees |
| `x.tech.define-the-smallest-such-object.14` | kernel orders and smallest kernel order for abelian, solvable, nilpotent, cyclic: S4; V4; D4; A5; D6 (nilpotent); A4 (nilpotent) | `[ [ [ [ 24, 12 ], 12 ], [ [ 24, 12, 4, 1 ], 1 ], [ [ 24, 12 ], 12 ], [ [ 24, 12 ], 12 ] ], [ 1, 1, 1, fail ], [ [ 4, 4, 4, 8 ], fail ], [ 60, 60, 60, 60 ], true, true ]` | agrees |
| `x.tech.define-the-smallest-such-object.14` | S4: smallest normal subgroup with 2-group quotient; = <elements of order 3> | `[ 12, true ]` | agrees |
| `x.tech.define-the-smallest-such-object.14` | groups of order <=48: abelian/solvable/nilpotent with no smallest kernel | `0` | agrees |
| `x.tech.define-the-smallest-such-object.15` | D4: \|Aut\|; char. closure of s; normal closure order; normal closure characteristic?; a: r->r, s->rs (lesson rs) is aut; image of normal closure | `[ 8, true, 4, false, true, true ]` | agrees |

### Discrepancies

None found. No discrepancy found in 31 claims.

## distinguish-by-an-invariant.md

Checked: 29 claims in 18 units. Not CAS-checkable: 5 units (`tech.distinguish-by-an-invariant.eg-real-numbers-under-two-operations` (infinite); `tech.distinguish-by-an-invariant.eg-divisibility-in-groups-of-fractions` (infinite); `tech.distinguish-by-an-invariant.false-never-isomorphic-to-a-proper-subgroup` (witness $\mathbb{Z}$); `x.tech.distinguish-by-an-invariant.02` ($\mathbb{Z} \cong 3\mathbb{Z}$, infinite); `x.tech.distinguish-by-an-invariant.16` (prove)). Not examined: 1 unit (`x.tech.distinguish-by-an-invariant.09` (order-lines)). Units in the lesson: 24. GAP CPU time: 3.7 s.

| Unit | Computed (claim as checked) | GAP | Verdict |
|---|---|---|---|
| `distinguish problem 1` | Z6xZ10: max element order; exponent; Z60 has element of order 60 | `[ 30, 30, 60 ]` | agrees |
| `distinguish problem 2` | \|M\|; a^3 = -I; order stats of T (A4), D6, M; IdGroup(M) | `[ 12, true, [ [ 1, 1 ], [ 2, 3 ], [ 3, 8 ] ], [ [ 1, 1 ], [ 2, 7 ], [ 3, 2 ], [ 6, 2 ] ], [ [ 1, 1 ], [ 2, 1 ], [ 3, 2 ], [ 4, 6 ], [ 6, 2 ] ], [ 12, 1 ] ]` | agrees |
| `distinguish problem 3` | #homs F2 -> C2, F3 -> C2 (epimorphisms by GQuotients, plus the trivial one) | `[ 4, 8 ]` | agrees |
| `tech.distinguish-by-an-invariant.eg-unit-groups-of-order-8` | n=15,16,20,24,30: [n, solutions of x^2=1 among units, structure] | `[ [ 15, [ 1, 4, 11, 14 ], "C4 x C2" ], [ 16, [ 1, 7, 9, 15 ], "C4 x C2" ], [ 20, [ 1, 9, 11, 19 ], "C4 x C2" ], [ 24, [ 1, 5, 7, 11, 13, 17, 19, 23 ], "C2 x C2 x C2" ], [ 30, [ 1, 11, 19, 29 ], "C4 x C2" ] ]` | agrees |
| `tech.distinguish-by-an-invariant.eg-unit-groups-of-order-8` | number of solutions of x^2=e in C8, C4xC2, C2^3 | `[ 2, 4, 8 ]` | agrees |
| `tech.distinguish-by-an-invariant.eg-three-groups-of-order-24` | \|Z\| of S4, SL2(3), A4xC2; G/Z of last two iso A4; order stats; \|G^ab\| | `[ [ 1, 2, 2 ], true, true, [ [ [ 1, 1 ], [ 2, 9 ], [ 3, 8 ], [ 4, 6 ] ], [ [ 1, 1 ], [ 2, 1 ], [ 3, 8 ], [ 4, 6 ], [ 6, 8 ] ], [ [ 1, 1 ], [ 2, 7 ], [ 3, 8 ], [ 6, 8 ] ] ], [ 2, 3, 6 ] ]` | agrees |
| `tech.distinguish-by-an-invariant.eg-two-presentations` | AbelianInvariants of G, H; IdGroup(G), IdGroup(H) | `[ [ 2 ], [ 3 ], [ 6, 1 ], [ 12, 3 ] ]` | agrees |
| `tech.distinguish-by-an-invariant.false-a-property-of-the-description` | V, W iso V4; orbit of 1 under V, W; V, W normal in S4 | `[ true, [ 1, 2, 3, 4 ], [ 1, 2 ], true, false ]` | agrees |
| `tech.distinguish-by-an-invariant.false-a-property-of-the-description` | S3: subgroups of the same order conjugate | `true` | agrees |
| `tech.distinguish-by-an-invariant.false-a-property-of-the-description` | C4xC2 / <(2,0)>, / <(0,1)> (generators orders) | `[ [ 4, 2 ], "C2 x C2", "C4" ]` | agrees |
| `tech.distinguish-by-an-invariant.false-a-property-of-the-description` | groups of order <8 with two normal subgroups of the same order and non-iso quotients | `[  ]` | agrees |
| `tech.distinguish-by-an-invariant.false-many-agreeing-invariants` | invariants of D4 = invariants of Q8; D4: invariants; #subgroups of order 4 and normal; #involutions D4, Q8; Z = G' | `[ true, [ 8, [ 2, 1 ], [ 4, 2 ], [ 4, 2 ], [ 1, 1, 2, 2, 2 ], [ [ 1, 1 ], [ 2, 1 ], [ 4, 3 ], [ 8, 1 ] ] ], [ [ 3, 3 ], [ 3, 3 ] ], [ 5, 1 ], [ true, true ] ]` | agrees |
| `tech.distinguish-by-an-invariant.false-many-agreeing-invariants` | pairs of non-iso groups of order <=16 agreeing on the whole list | `[ [ [ 8, 3 ], [ 8, 4 ] ], [ [ 16, 3 ], [ 16, 4 ] ], [ [ 16, 7 ], [ 16, 8 ] ], [ [ 16, 7 ], [ 16, 9 ] ], [ [ 16, 8 ], [ 16, 9 ] ], [ [ 16, 11 ], [ 16, 12 ] ] ]` | agrees |
| `tech.distinguish-by-an-invariant.false-many-agreeing-invariants` | first pair of non-iso groups with equal order statistics | `[ [ 16, 2 ], [ 16, 4 ] ]` | agrees |
| `distinguish near techniques` | #order 6 in C6xC6; unitriangular 3x3 over F2: order, abelian, #involutions, iso D4; C4 x\| C2 groups and involutions | `[ 24, 8, false, 5, true, [ [ "C4 x C2", 3 ], [ "D8", 5 ] ] ]` | agrees |
| `x.tech.distinguish-by-an-invariant.01` | involutions in Z2xZ12, Z4xZ6, Z24, Z2xZ2xZ6; Z2xZ12 iso Z4xZ6 | `[ [ 3, 3, 1, 7 ], true ]` | agrees |
| `x.tech.distinguish-by-an-invariant.03` | \|Z(S_n)\| for n=3..6 | `[ 1, 1, 1, 1 ]` | agrees |
| `x.tech.distinguish-by-an-invariant.04` | groups of order 12: [name, #involutions] | `[ [ "C3 : C4", 1 ], [ "C12", 1 ], [ "A4", 3 ], [ "D12", 7 ], [ "C6 x C2", 3 ] ]` | agrees |
| `x.tech.distinguish-by-an-invariant.05` | \|G\|, \|H\|; abelian invariants; names | `[ 12, 12, [ 2, 2 ], [ 4 ], "D12", "C3 : C4" ]` | agrees |
| `x.tech.distinguish-by-an-invariant.06` | groups of order <=100 with exactly 2 involutions | `0` | agrees |
| `x.tech.distinguish-by-an-invariant.07` | #order 3 in S4, SL2(3); lower unitriangular in SL2(3) of order 3; order-3 elements = trace 2, det 1, <> I | `[ 8, 8, true, true ]` | agrees |
| `x.tech.distinguish-by-an-invariant.08` | abelian invariants; lesson alpha beta; order; <alpha,beta> = A5; \|G\| | `[ [  ], (1,4,3,5,2), 5, true, 60 ]` | agrees |
| `x.tech.distinguish-by-an-invariant.10` | \|R\|; order stats; action on 4 diagonals faithful, image = S4 | `[ 24, [ [ 1, 1 ], [ 2, 9 ], [ 3, 8 ], [ 4, 6 ] ], 24, 1 ]` | agrees |
| `x.tech.distinguish-by-an-invariant.11` | (12), (12)(34)(56) conjugate in S6?; an automorphism of S6 sends (12) to a 2^3 element | `[ false, true ]` | agrees |
| `x.tech.distinguish-by-an-invariant.12` | involutions in C4xC2, D4, Q8; -1 in every subgroup of order 4 of Q8 | `[ [ 3, 5, 1 ], true ]` | agrees |
| `x.tech.distinguish-by-an-invariant.13` | #involutions GL2(3), S4xC2; \|C(d)\|; class size; \|Z\|; G/Z iso S4; \|G^ab\| | `[ 13, 19, 4, 12, [ 2, 2 ], [ [ 24, 12 ], [ 24, 12 ] ], [ 2, 4 ] ]` | agrees |
| `x.tech.distinguish-by-an-invariant.14` | index-2 subgroups of F2: ranks (AbelianInvariants of the subgroup); <a^2,b>: index | `[ [ 3, 3, 3 ], infinity ]` | agrees |
| `x.tech.distinguish-by-an-invariant.15` | c(G) = \|G\| k(G) for groups of order 8 and 12; class sizes of D4, Q8, A4, D6, Dic3 | `[ [ [ "C8", 64, 64 ], [ "C4 x C2", 64, 64 ], [ "D8", 40, 40 ], [ "Q8", 40, 40 ], [ "C2 x C2 x C2", 64, 64 ], [ "C3 : C4", 72, 72 ], [ "C12", 144, 144 ], [ "A4", 48, 48 ], [ "D12", 72, 72 ], [ "C6 x C2", 144, 144 ] ], [ [ 1, 1, 2, 2, 2 ], [ 1, 1, 2, 2 ... (cut; full line in the run output)` | agrees |
| `x.tech.distinguish-by-an-invariant.15` | nonabelian groups of order <=64: failures of (c(G)=5/8\|G\|^2 iff [G:Z]=4) | `0` | agrees |

### Discrepancies

None found. No discrepancy found in 29 claims.

## do-linear-algebra-over-fp.md

Checked: 39 claims in 25 units. Not CAS-checkable: 1 unit (`x.tech.do-linear-algebra-over-fp.02` (prove)). Not examined: 1 unit (`x.tech.do-linear-algebra-over-fp.13` (order-lines)). Units in the lesson: 27. GAP CPU time: 37.4 s.

| Unit | Computed (claim as checked) | GAP | Verdict |
|---|---|---|---|
| `do-linear-algebra problem 1` | subgroups of order 4 in C2^4 | `35` | agrees |
| `do-linear-algebra problem 2` | D4xC2: #subgroups of index 2; d(G) (RankPGroup); dim G/Phi | `[ 7, 3, 3 ]` | agrees |
| `do-linear-algebra problem 2` | 2-groups of order <=64: failures of (#index-2 subgroups = 2^d - 1) | `0` | agrees |
| `tech.do-linear-algebra-over-fp.eg-subgroups-of-elementary-abelian` | [[p,n,k], #subgroups of order p^k in C_p^n, formula] | `[ [ [ 2, 2, 1 ], 3, 3 ], [ [ 2, 3, 1 ], 7, 7 ], [ [ 2, 3, 2 ], 7, 7 ], [ [ 2, 4, 2 ], 35, 35 ], [ [ 3, 2, 1 ], 4, 4 ], [ [ 3, 3, 1 ], 13, 13 ], [ [ 3, 3, 2 ], 13, 13 ], [ [ 5, 2, 1 ], 6, 6 ], [ [ 2, 4, 1 ], 15, 15 ], [ [ 2, 4, 3 ], 15, 15 ] ]` | agrees |
| `tech.do-linear-algebra-over-fp.eg-automorphisms-are-matrices` | \|Aut\| of V4, C2^3, C3^2, C4xC2, C8; Aut(V4) iso S3 | `[ [ 6, 168, 48, 8, 4 ], true ]` | agrees |
| `tech.do-linear-algebra-over-fp.eg-rank-of-a-free-group` | F_n, p: #normal subgroups with quotient C_p = (p^n-1)/(p-1), for (n,p)=(2,2),(3,2),(2,3),(3,3) | `[ [ [ 2, 2 ], 3, 3 ], [ [ 3, 2 ], 7, 7 ], [ [ 2, 3 ], 4, 4 ], [ [ 3, 3 ], 13, 13 ] ]` | agrees |
| `tech.do-linear-algebra-over-fp.eg-burnside-basis` | D4: Phi = <r^2>; max subgroups = <r>, <r^2,s>, <r^2,rs>; Q8: Phi = Z, #max; Heis27: exponent, Phi = Z, d, #max; D4xC2: d, #max | `[ true, true, true, 3, [ 27, 3, true, true, 2, 4 ], [ 3, 7 ] ]` | agrees |
| `tech.do-linear-algebra-over-fp.eg-burnside-basis` | p-groups of order 2..81 (excluding none): count; failures of (Phi = G'G^p, #max = (p^d-1)/(p-1), d(G) = d) | `[ 369, 0 ]` | agrees |
| `tech.do-linear-algebra-over-fp.eg-minimal-normal-irreducible` | A4: t (12)(34) t^-1 (lesson); V4 minimal normal in A4; lines fixed by t | `[ (1,4)(2,3), true, 0 ]` | agrees |
| `tech.do-linear-algebra-over-fp.eg-minimal-normal-irreducible` | A^3 = A + I; order A; (A+I)(A^2+A) = I; (x^7-1)/(x^3+x+1); \|G\|; N normal & minimal normal; #proper nontrivial subgroups of N; P case: \|G\|, N minimal?, line e1+e2+e3 and sum-zero plane invariant | `[ true, 7, true, x^4+x^2+x+Z(2)^0, 56, true, true, 14, 24, 3, true, true ]` | agrees |
| `tech.do-linear-algebra-over-fp.false-abelian-p-group-is-a-vector-space` | #subgroups of order 2 in C4, C4xC2; C9: #order 3; Omega(C4xC2) order | `[ 1, 3, 1, 4 ]` | agrees |
| `tech.do-linear-algebra-over-fp.false-irredundant-sets-have-one-size` | C6: {1}, {2,3} irredundant; S4: {(1234),(12)} and {(12),(23),(34)} irredundant; sizes of irredundant sets for groups of order 1..6 | `[ true, true, true, true, [ [ [ 1, 1 ], [ 0 ] ], [ [ 2, 1 ], [ 1 ] ], [ [ 3, 1 ], [ 1 ] ], [ [ 4, 1 ], [ 1 ] ], [ [ 4, 2 ], [ 2 ] ], [ [ 5, 1 ], [ 1 ] ], [ [ 6, 1 ], [ 2 ] ], [ [ 6, 2 ], [ 1, 2 ] ] ] ]` | agrees |
| `tech.do-linear-algebra-over-fp.false-irredundant-sets-have-one-size` | Phi(C6), Phi(S4) sizes; \|S4 / S4'S4^2\| | `[ 1, 1, 2 ]` | agrees |
| `tech.do-linear-algebra-over-fp.false-exponent-p-is-enough` | (1,0,0)(0,1,0), (0,1,0)(1,0,0); Heis: #order 3, #subgroups order 3, 9; C3^3 same; \|Aut(Heis)\|; \|GL3(3)\| | `[ [ 1, 1, 1 ], [ 1, 1, 0 ], 26, 13, 4, 13, 13, 432, 11232 ]` | agrees |
| `tech.do-linear-algebra-over-fp.false-exponent-p-is-enough` | smallest nonabelian groups of prime exponent (prime-power order) | `[ [ 27, 3 ] ]` | agrees |
| `tech.do-linear-algebra-over-fp.false-exponent-p-is-enough` | Heis/Phi iso C3^2; #maximal subgroups (= subgroups of order 9) | `[ [ 9, 2 ], 4 ]` | agrees |
| `do-linear-algebra near work-in-quotient` | D4: subgroups of order 4 containing <r^2>; Heis: subgroups of order 9 containing Z; 3-cycles in A4 | `[ 3, 4, true ]` | agrees |
| `do-linear-algebra near abelianise` | Q8xC4: #index 2 subgroups; abelian invariants; #homs to C4; #homs to C2 | `[ 7, [ 2, 2, 4 ], 16, 8 ]` | agrees |
| `do-linear-algebra near discard` | SL2(3): maximal subgroups (names); Phi = Z; SL2(3)/Z name | `[ [ "Q8", "C6", "C6", "C6", "C6" ], true, "A4" ]` | agrees |
| `do-linear-algebra near successive` | #ordered pairs generating S3 | `18` | agrees |
| `x.tech.do-linear-algebra-over-fp.01` | C5xC5: #subgroups; #cyclic | `[ 8, 7 ]` | agrees |
| `x.tech.do-linear-algebra-over-fp.03` | #homs A4 -> C4; S4 -> C4; lesson (12)(13)(12)^-1(13)^-1; S4^2 (squares) = A4; \|S4/S4'S4^2\|; #homs S4 -> C2xC2; #homs C4 -> C4 | `[ 1, 2, (1,2,3), true, 2, 4, 4 ]` | agrees |
| `x.tech.do-linear-algebra-over-fp.04` | groups of order 2..200 of exponent 3 whose order is not a power of 3 | `0` | agrees |
| `x.tech.do-linear-algebra-over-fp.05` | abelian invariants; \|G/2G\|, \|G/3G\|, \|G/5G\|; iso C30xC30xC2 | `[ [ 2, 2, 2, 3, 3, 5, 5 ], [ 8, 9, 25 ], true ]` | agrees |
| `x.tech.do-linear-algebra-over-fp.05` | least number of generators = max p-rank (dims of G/G^p for p=2,3,5); IndependentGenerators length | `[ 3, 7 ]` | agrees |
| `x.tech.do-linear-algebra-over-fp.06` | #subgroups of S4 iso C2xC2 | `4` | agrees |
| `x.tech.do-linear-algebra-over-fp.07` | image of <ab,bc,ca> in F/F'F^2 (size, of 8); det of exponent matrix; det mod 3 | `[ 4, 2, 2 ]` | agrees |
| `x.tech.do-linear-algebra-over-fp.08` | <b, a^2, aba^-1>: index in F2; = kernel of a->1, b->0 ?; rank (abelian invariants of K) | `[ 2, true, [ 0, 0, 0 ] ]` | agrees |
| `x.tech.do-linear-algebra-over-fp.09` | \|Aut(F4,+)\|; Frobenius additive and moves omega; omega^2 = omega+1 | `[ 6, true, true ]` | agrees |
| `x.tech.do-linear-algebra-over-fp.10` | nonabelian groups of order p^3, p=2,3,5: \|Z\|; exponent of C9 x\| C3; Phi(D4) order | `[ [ [ 2, 2 ], [ 3, 3 ], [ 5, 5 ] ], [ 3, 9 ], 2 ]` | agrees |
| `x.tech.do-linear-algebra-over-fp.11` | #surjections C3^3 -> C3^2; #kernels; \|GL2(3)\|; 26*24 | `[ 624, 13, 48, 624 ]` | agrees |
| `x.tech.do-linear-algebra-over-fp.12` | groups of order <=100 with G/Phi(G) cyclic but G not cyclic; Phi(S3); \|S3/S3'S3^2\|, \|S3/S3'S3^3\| | `[ 0, 1, 2, 1 ]` | agrees |
| `x.tech.do-linear-algebra-over-fp.14` | groups of order 16: [id, d, sizes of irredundant generating sets up to 5]; all one size = d | `[ true, [ [ 1, 1, [ 1 ] ], [ 2, 2, [ 2 ] ], [ 3, 2, [ 2 ] ], [ 4, 2, [ 2 ] ], [ 5, 2, [ 2 ] ], [ 6, 2, [ 2 ] ], [ 7, 2, [ 2 ] ], [ 8, 2, [ 2 ] ], [ 9, 2, [ 2 ] ], [ 10, 3, [ 3 ] ], [ 11, 3, [ 3 ] ], [ 12, 3, [ 3 ] ], [ 13, 3, [ 3 ] ], [ 14, 4, [ 4 ] ] ] ]` | agrees |
| `x.tech.do-linear-algebra-over-fp.15` | \|<X12,X23,X34>\|; = all unitriangular (64); d; #max; \|Phi\|; commutator identities; \|GL4(2)\|, its 2-part | `[ 64, true, 3, 7, 8, [ true, true, true ], 20160, [ [ 2, 6 ], [ 3, 2 ], [ 5, 1 ], [ 7, 1 ] ] ]` | agrees |
| `x.tech.do-linear-algebra-over-fp.16` | (a) [p, \|G\|, N minimal normal]; A(1,2) over F5; (c) block matrix: no eigenvector, N minimal? | `[ [ [ 2, 8, false ], [ 2, 12, true ], [ 3, 36, true ], [ 5, 100, false ] ], [ 3, 1 ], 0, false ]` | agrees |
| `x.tech.do-linear-algebra-over-fp.16` | GL3(2), GL3(3): failures of (eigenvector exists iff char poly reducible, i.e. iff proper invariant subspace) | `0` | agrees |
| `x.tech.do-linear-algebra-over-fp.17` | p-groups of order 2..81: failures of (exactly one subgroup of index p iff cyclic); S3: #index-2 subgroups | `[ 0, 1 ]` | agrees |
| `x.tech.do-linear-algebra-over-fp.18` | groups of order 8, 27, 125: [name, #subgroups of index p] | `[ [ [ "C8", 1 ], [ "C4 x C2", 3 ], [ "D8", 3 ], [ "Q8", 3 ], [ "C2 x C2 x C2", 7 ] ], [ [ "C27", 1 ], [ "C9 x C3", 4 ], [ "(C3 x C3) : C3", 4 ], [ "C9 : C3", 4 ], [ "C3 x C3 x C3", 13 ] ], [ [ "C125", 1 ], [ "C25 x C5", 6 ], [ "(C5 x C5) : C5", 6 ],  ... (cut; full line in the run output)` | agrees |
| `x.tech.do-linear-algebra-over-fp.19` | <sigma,tau> = A5; \|<x,y>\|; \|<(s,s),(t,t)>\|; abelianisation of A5xA5 trivial | `[ true, 3600, 60, 1 ]` | agrees |

### Discrepancies

None found. No discrepancy found in 39 claims.

## fibres-are-cosets.md

Checked: 30 claims in 21 units. Not CAS-checkable: 1 unit (`x.tech.fibres-are-cosets.09` (prove)). Not examined: 2 units (`x.tech.fibres-are-cosets.10` (fill-step); `x.tech.fibres-are-cosets.11` (order-lines)). Units in the lesson: 24. GAP CPU time: 31.5 s.

| Unit | Computed (claim as checked) | GAP | Verdict |
|---|---|---|---|
| `fibres-are-cosets problem 1` | #2x2 matrices over F5 with det 3; \|GL2(5)\| | `[ 120, 480 ]` | agrees |
| `fibres-are-cosets problem 2` | #sigma with sigma c sigma^-1 = c^2; = {x -> 2x+b}; \|C(c)\|; #7-cycles in S7 | `[ 7, true, 7, 720 ]` | agrees |
| `fibres-are-cosets problem 3` | x in 0..34 with x^2 = 4 mod 35; K; \|U\|; #squares in U; 12^2 mod 35 | `[ [ 2, 12, 23, 33 ], [ 1, 6, 29, 34 ], 24, 6, 4 ]` | agrees |
| `tech.fibres-are-cosets.eg-sign-halves-the-symmetric-group` | (12)(123), (12)(132) lesson products; (12)A3 = odd perms of S3; \|A_n\| = n!/2, n=2..6 | `[ (2,3), (1,3), true, [ true, true, true, true, true ] ]` | agrees |
| `tech.fibres-are-cosets.eg-matrices-behind-a-projective-group` | \|GL2(7)\|, \|Z(GL2(7))\|, \|PGL2(7)\|, \|SL2(7)\|, \|Z(SL2(7))\|, \|PSL2(7)\| | `[ 2016, 6, 336, 336, 2, 168, 336, 168 ]` | agrees |
| `tech.fibres-are-cosets.eg-three-pairings` | stabiliser of P1 = lesson D; (23)P1 = P2, (24)P1 = P3; #perms P1->P2; = (23)D; kernel = V; \|image\| | `[ true, true, true, 8, true, true, 6 ]` | agrees |
| `tech.fibres-are-cosets.eg-a-product-set-in-a4` | \|H cap K\|; \|HK\|; <H,K> = A4 | `[ 1, 9, true ]` | agrees |
| `tech.fibres-are-cosets.eg-a-product-set-in-a4` | groups of order 24, class reps H, K in {H, random cyclic}: failures of \|H\|\|K\| = \|HK\|\|H cap K\| | `0` | agrees |
| `tech.fibres-are-cosets.eg-commutators-with-a-fixed-element` | C((12)); lesson tau(12) products for (34),(13),(14),(23),(24); values of kappa with multiplicities | `[ [ (), (3,4), (1,2), (1,2)(3,4) ], [ (1,2)(3,4), (1,2,3), (1,2,4), (1,3,2), (1,4,2) ], [ [ (), 4 ], [ (1,2)(3,4), 4 ], [ (1,2,3), 4 ], [ (1,2,4), 4 ], [ (1,3,2), 4 ], [ (1,4,2), 4 ] ] ]` | agrees |
| `tech.fibres-are-cosets.eg-commutators-with-a-fixed-element` | groups of order <=64, class reps g: failures of (each value of x g x^-1 g^-1 taken \|C(g)\| times) | `0` | agrees |
| `tech.fibres-are-cosets.false-squaring-has-equal-fibres` | S3: multiplicities of x^2; lesson (12)(13); #x with x^2 = e; is that set a subgroup | `[ [ [ (), 4 ], [ (1,2,3), 1 ], [ (1,3,2), 1 ] ], (1,3,2), 4, false ]` | agrees |
| `tech.fibres-are-cosets.false-squaring-has-equal-fibres` | smallest group where squaring has unequal fibres | `[ 6, 1 ]` | agrees |
| `tech.fibres-are-cosets.false-a-right-coset-of-the-stabiliser` | S3 on points: elements sending 1 to 2; G1; G1 h (lesson products); is the set a right coset of G1; G2 h | `[ [ (1,2), (1,2,3) ], [ (), (2,3) ], [ (1,2), (1,3,2) ], false, [ (1,2), (1,2,3) ] ]` | agrees |
| `tech.fibres-are-cosets.false-every-fibre-is-non-empty` | C2: #solutions of x^2 = e, x^2 = a | `[ 2, 0 ]` | agrees |
| `fibres-are-cosets near partition` | S5: #order 5, #order 3; \|X^-1 X\| for X = <x>\{e}, p=5 (vs \|X\| = 4); GL2(5): det fibre sizes | `[ 24, 20, 5, 120 ]` | agrees |
| `fibres-are-cosets near quotient` | (01)c(01)^-1 in 1-based points (lesson (1 0 2 3 4 5 6) = (2,1,3,4,5,6,7)); #conjugates of <c> in S7 | `[ (1,3,4,5,6,7,2), true, 120 ]` | agrees |
| `fibres-are-cosets near orbit-stabiliser` | A4: elements sending 1 to 2; \|stab of 1\| | `[ true, 3 ]` | agrees |
| `x.tech.fibres-are-cosets.01` | 9x = 6, 9x = 5 in Z/24; kernel; image size | `[ [ 6, 14, 22 ], [  ], [ 0, 8, 16 ], 8 ]` | agrees |
| `x.tech.fibres-are-cosets.02` | D5: g with g s g^-1 = rs; = {r^3, r^3 s}; C(s) | `[ 2, true, true ]` | agrees |
| `x.tech.fibres-are-cosets.03` | #GL2(7) with square det; \|GL2(7)\| | `[ 1008, 2016 ]` | agrees |
| `x.tech.fibres-are-cosets.04` | GL2(3): #trace 0,1,2; AB; trace of AB | `[ [ 18, 15, 15 ], [ [ Z(3), Z(3)^0 ], [ Z(3)^0, Z(3)^0 ] ], 0*Z(3) ]` | agrees |
| `x.tech.fibres-are-cosets.05` | groups of order <=64: failures of (squaring injective iff \|G\| odd) | `0` | agrees |
| `x.tech.fibres-are-cosets.06` | C3 -> C2, e->e, a,a^2 -> b: fibre sizes; f(g^-1) = f(g)^-1 for all g; is a homomorphism; groups of order 1,2: every such map has equal fibres | `[ [ 1, 2 ], true, false, "orders 1,2: by the lesson's case split, not computed" ]` | agrees |
| `x.tech.fibres-are-cosets.07` | S4 on 2-subsets: transitive; #elements carrying {1,2} to each 2-subset | `[ true, [ 4 ] ]` | agrees |
| `x.tech.fibres-are-cosets.08` | A5 (icosahedral rotations) on cosets of C5: degree; \|A5\|; transporter sizes | `[ 12, 60, [ 5 ] ]` | agrees |
| `x.tech.fibres-are-cosets.12` | F5: \|stab of (1,1)\|; #with det 2; #nonzero vectors; (rows (1,0),(1-d,d)) fixes v and has det d | `[ 20, 5, 24, true ]` | agrees |
| `x.tech.fibres-are-cosets.13` | ways to write 11 as a sum of orbit sizes from {5,25} (no fixed point) | `0` | agrees |
| `x.tech.fibres-are-cosets.14` | groups of order <=48: failures of (normal Hall subgroup is the only subgroup of its order) | `0` | agrees |
| `x.tech.fibres-are-cosets.15` | groups of order 2..32: proper subgroups whose conjugates cover G | `0` | agrees |
| `x.tech.fibres-are-cosets.16` | [p, \|SL2\|, \|image of SL2 in PGL2\|, \|PGL2\|, index] for p = 2,3,5,11 | `[ [ 2, 6, 6, 6, 1 ], [ 3, 24, 12, 24, 2 ], [ 5, 120, 60, 120, 2 ], [ 11, 1320, 660, 1320, 2 ] ]` | agrees |

### Discrepancies

None found. No discrepancy found in 30 claims.

## lift-from-a-quotient.md

Checked: 28 claims in 21 units. Not CAS-checkable: 0 units. Not examined: 2 units (`x.tech.lift-from-a-quotient.03` (fill-step); `x.tech.lift-from-a-quotient.10` (find-flaw)). Units in the lesson: 23. GAP CPU time: 39.2 s.

| Unit | Computed (claim as checked) | GAP | Verdict |
|---|---|---|---|
| `lift-from-a-quotient problem 1` | normal N of S4 with S4/N simple (orders) | `[ 12 ]` | agrees |
| `lift-from-a-quotient problem 2` | C360 (model of (1/360)Z/Z): #subgroups of order 6; for m,n | `360: (H_m <= H_n) iff m \| n, failures \| [ 1, 0 ]` | agrees |
| `lift-from-a-quotient problem 3` | p-groups of order <=32, all normal N < G: count; failures of (some normal M > N with \|M\| = p\|N\|) | `[ 2146, 0 ]` | agrees |
| `tech.lift-from-a-quotient.eg-subgroups-above-the-centre-of-d6` | Z = <r^3>; D6/Z name; subgroups above Z (orders); lesson's order-4 lists; #normal among them; order-4 ones conjugate; #subgroups of D6; all order-4 subgroups contain Z | `[ true, "S3", [ 2, 4, 4, 4, 6, 12 ], true, 3, 1, 16, true ]` | agrees |
| `tech.lift-from-a-quotient.eg-composition-series-through-a-normal-subgroup` | S4 > A4 > V4 > <(12)(34)> > 1: each normal in previous; factor orders | `[ true, [ 2, 3, 2, 2 ], "S3" ]` | agrees |
| `tech.lift-from-a-quotient.eg-sylow-from-a-central-element` | C3xS3: <z> central; quotient name; preimage of order-3 subgroup has order 9 and is C3xA3; Z(S3) trivial | `[ true, "S3", 9, true, 1 ]` | agrees |
| `tech.lift-from-a-quotient.eg-maximal-subgroups-of-a-p-group` | p-groups of order <=81 except 64: failures; D4: max subgroups all order 4 contain Z; D4/Z name | `[ 0, true, "C2 x C2" ]` | agrees |
| `tech.lift-from-a-quotient.eg-maximal-subgroups-of-a-solvable-group` | solvable groups of order 2..60: failures of prime-power index of maximal subgroups; S4: maximal subgroups [order, contains V, index] | `[ 0, [ [ [ 6, false, 4, 1 ], 4 ], [ [ 8, true, 3, 4 ], 3 ], [ [ 12, true, 2, 4 ], 1 ] ] ]` | agrees |
| `tech.lift-from-a-quotient.false-lift-an-element-of-the-same-order` | C4/<a^2>: orders in coset aN; smallest witness; Q8/{+-1}: cosets of order 2 contain only order-4 elements | `[ [ 4, 4 ], [ 4, 1 ], true ]` | agrees |
| `tech.lift-from-a-quotient.false-a-subgroup-of-the-quotient-has-a-copy-upstairs` | Q8/Z iso V4; #involutions in Q8; Q8 has a V4 subgroup; any two nontrivial subgroups meet nontrivially; <i> has a complement | `[ true, 1, false, true, false ]` | agrees |
| `tech.lift-from-a-quotient.false-a-subgroup-of-the-quotient-has-a-copy-upstairs` | groups of order <=8 where some subgroup of some quotient has no isomorphic copy in G | `[ [ 8, 4 ] ]` | agrees |
| `tech.lift-from-a-quotient.false-lift-over-a-subgroup-that-is-not-normal` | groups of order 4,8,12, H of index 4 with no index-2 overgroup; A4 order-6 subgroups; lesson (12)(34) (123) ((12)(34))^-1; core of <(123)> in A4 | `[ [ [ [ 12, 3 ], 3 ] ], 0, (1,4,2), 1 ]` | agrees |
| `tech.lift-from-a-quotient near work-in-quotient` | groups of order <=32: subgroups containing G' that are not normal | `0` | agrees |
| `x.tech.lift-from-a-quotient.01` | D4: #subgroups by order; #normal | `[ [ [ 1, 1 ], [ 2, 5 ], [ 4, 3 ], [ 8, 1 ] ], 6 ]` | agrees |
| `x.tech.lift-from-a-quotient.02` | groups of order 24 without a subgroup of order 6 | `0` | agrees |
| `x.tech.lift-from-a-quotient.04` | C12, N = <3>: orders of 4, 10, 1; their cosets have order 3; g^4 in coset of order 3 (sweep over groups of order 12,24,48 with \|N\|=4) | `[ [ 3, 6, 12 ], [ 3, 3, 3 ] ]` | agrees |
| `x.tech.lift-from-a-quotient.04` | groups of order 12,24,36,48, \|N\| = 4, gN of order 3: failures of (\|g\| in {3,6,12}, g^4 of order 3 in gN) | `0` | agrees |
| `x.tech.lift-from-a-quotient.05` | groups of order 56 with normal Sylow 7: failures of (subgroup of every order); AGL(1,8): order, n_7, has subgroup of order 28, elements of odd order, of order 7, has subgroup of order 14 | `[ 0, 56, 8, false, 49, 48, false ]` | agrees |
| `x.tech.lift-from-a-quotient.06` | S3, N = A3: #Sylow 2; groups of order <6 nonabelian | `[ 3, 0 ]` | agrees |
| `x.tech.lift-from-a-quotient.07` | S3: <(12)> maximal, index, normal; D4: maximal subgroups normal, indices | `[ true, 3, false, [ [ true, 2 ], [ true, 2 ], [ true, 2 ] ] ]` | agrees |
| `x.tech.lift-from-a-quotient.08` | groups of order <=64 with G/Z cyclic and G nonabelian | `0` | agrees |
| `x.tech.lift-from-a-quotient.09` | orders 6..36 (mult of 6) with normal K of index 6: failures of (a),(b); S3 normal subgroups of index 3; lesson (13)(12)(13)^-1 | `[ 0, 0, (2,3) ]` | agrees |
| `x.tech.lift-from-a-quotient.11` | groups of order <=32, N < G normal: failures of Phi(G)N/N <= Phi(G/N) | `0` | agrees |
| `x.tech.lift-from-a-quotient.12` | S3/A3: N, G/N abelian, G not; V4: N, G/N cyclic, G not | `[ true, true ]` | agrees |
| `x.tech.lift-from-a-quotient.13` | S4' = A4; A4' = V4; A5 normal subgroups of prime index | `[ true, true, 0 ]` | agrees |
| `x.tech.lift-from-a-quotient.14` | SL2(3): order statistics; elements of order 1,2,4 form normal Q8; #subgroups of order 12 | `[ [ [ 1, 1 ], [ 2, 1 ], [ 3, 8 ], [ 4, 6 ], [ 6, 8 ] ], true, 0 ]` | agrees |
| `x.tech.lift-from-a-quotient.15` | [d, a_d, b_d] for S4/V4 and D4/Z | `[ [ [ 1, 7, 1 ], [ 2, 3, 3 ], [ 3, 1, 1 ], [ 6, 1, 1 ] ], [ [ 1, 5, 1 ], [ 2, 3, 3 ], [ 4, 1, 1 ] ] ]` | agrees |
| `x.tech.lift-from-a-quotient.15` | groups of order <=24, N normal Hall: failures of a_d = b_d | `0` | agrees |

### Discrepancies

None found. No discrepancy found in 28 claims.

## pass-through-a-characteristic-subgroup.md

Checked: 26 claims in 23 units. Not CAS-checkable: 0 units. Not examined: 1 unit (`x.tech.pass-through-a-characteristic-subgroup.12` (fill-step)). Units in the lesson: 24. GAP CPU time: 75.3 s.

| Unit | Computed (claim as checked) | GAP | Verdict |
|---|---|---|---|
| `pass-through problems 1-3` | groups of order <=48: failures of P1 (subgroups of cyclic normal N normal), P2 (normal Q8 => central involution), P3 (solvable normal N > 1 contains nontrivial abelian normal subgroup of G) | `[ 0, 0, 0 ]` | agrees |
| `tech.pass-through-a-characteristic-subgroup.eg-klein-four-in-s4` | A4: subgroups of order 4 = [V]; V = A4'; V char in A4; S4: #subgroups of order 4, #cyclic, #V4-type | `[ [ true ], true, true, 7, 3, 4 ]` | agrees |
| `tech.pass-through-a-characteristic-subgroup.eg-quaternion-subgroup-of-gl2-f3` | \|GL2(3)\|; SL2(3): #2-power-order elements, #A^2=I, #order 4, all order-4 have trace 0, #trace-0 in SL; #subgroups of order 8, iso Q8; GL2(3): #subgroups of order 8 by type; Sylow 2 order; #order-4 elements of GL; order-4 elements of GL all in SL; Q generated by order-4 elements of GL; Q normal in GL | `[ 48, 8, 2, 6, true, 6, 1, true, [ [ "C8", 3 ], [ "D8", 3 ], [ "Q8", 1 ] ], 16, 6, true, true, true ]` | agrees |
| `tech.pass-through-a-characteristic-subgroup.eg-minimal-normal-is-elementary-abelian` | minimal normal subgroups: A4, S4 (= V?); GL2(3) (order, = {+-I}); A5 perfect | `[ [ true ], [ true ], [ true ], true ]` | agrees |
| `tech.pass-through-a-characteristic-subgroup.eg-minimal-normal-is-elementary-abelian` | groups of order 2..60: solvable minimal normal subgroups that are not elementary abelian | `0` | agrees |
| `tech.pass-through-a-characteristic-subgroup.eg-fitting-subgroup` | F(S4) = V; F(GL2(3)) = Q | `[ true, true ]` | agrees |
| `tech.pass-through-a-characteristic-subgroup.eg-order-pqr` | orders pqr <= 400 (count); groups with non-normal Sylow r; identity pq(r-1)+r(q-1)+q(p-1)+1 = pqr+(q-1)(r-1) on these | `[ 43, 0, true ]` | agrees |
| `tech.pass-through-a-characteristic-subgroup.eg-normaliser-of-a-sylow-normaliser` | S4, P = <(123)>: N(P) = S3 on {1,2,3}; N(N(P)) = N(P); sweep groups <=64 failures | `[ true, true, 0 ]` | agrees |
| `tech.pass-through-a-characteristic-subgroup.false-normal-in-the-middle-will-do` | D4: N normal, K normal in N, K normal in G; lesson r s r^-1 = r^2 s; smallest witnesses (normal-in-normal; normal-in-characteristic); A4: V char in A4; <(12)(34)> normal in A4; alpha: r->r, s->rs is aut swapping the Klein subgroups; characteristic subgroups of D4 (orders); <r> characteristic in D4 | `[ true, true, false, true, [ 8, 3 ], [ 12, 3 ], true, false, true, [ 1, 2, 4, 8 ], true ]` | agrees |
| `tech.pass-through-a-characteristic-subgroup.false-a-chosen-subgroup-will-do` | D6: N = <r^2,s> normal, iso S3; <s> Sylow 2 of N; normal in D6?; lesson r s r^-1 = r^2 s; smallest witness with N proper; S3 with N = G; S4/A4/<(123)> | `[ true, true, true, false, true, [ 12, 4 ], false, false ]` | agrees |
| `tech.pass-through-a-characteristic-subgroup.false-the-middle-group-need-not-be-normal` | S3: <(12)> normal?, N(<(12)>) = <(12)>; S4: P = <(123)> unique order 3 in N(P), N(P) iso S3, P normal in S4 | `[ false, true, 1, true, false ]` | agrees |
| `pass-through near combine-all-conjugates` | groups <=48: failures of core_G(P) = O_p(N); S4xC2 example gives V4 x 1 | `[ 0, true ]` | agrees |
| `pass-through near show-normal-by-uniqueness` | S3xC3: derived subgroup order; abelian; #subgroups of order 3; #cyclic; #normal in S3xC3; groups of order 45: n_5 | `[ 3, true, 4, 4, 2, [ 1, 1 ] ]` | agrees |
| `x.tech.pass-through-a-characteristic-subgroup.01` | D12: #subgroups of <r> normal in D12; #subgroups of order 2; #non-normal; lesson r (r^k s) r^-1 = r^(k+2) s for k=0..11 | `[ 6, 13, 12, true ]` | agrees |
| `x.tech.pass-through-a-characteristic-subgroup.02` | groups of order 45: normal subgroup of order 5 | `[ true, true ]` | agrees |
| `x.tech.pass-through-a-characteristic-subgroup.03` | D4: <s> normal | `false` | agrees |
| `x.tech.pass-through-a-characteristic-subgroup.04` | groups <=48: N normal, P normal Sylow of N, not normal in G | `0` | agrees |
| `x.tech.pass-through-a-characteristic-subgroup.05` | S4: largest subgroup of a Sylow 2 normal in S4 = V | `true` | agrees |
| `x.tech.pass-through-a-characteristic-subgroup.06-07` | groups <=48: failures of F(N) = F(G) cap N (Ex 6); of G = N N_G(P) (Ex 7, Frattini) | `[ 0, 0 ]` | agrees |
| `x.tech.pass-through-a-characteristic-subgroup.08` | groups of order 30: Sylow 3 and Sylow 5 normal | `[ [ true, true ], [ true, true ], [ true, true ], [ true, true ] ]` | agrees |
| `x.tech.pass-through-a-characteristic-subgroup.09` | (a) groups <=48 with normal D4 but no normal C4: count; (b) D8 (order 16): N = <rho^2,sigma> normal, iso D4; #normal V4 subgroups of D8 | `[ 0, true, true, 0 ]` | agrees |
| `x.tech.pass-through-a-characteristic-subgroup.10` | groups <=48 with normal S3: failures of G = N x C_G(N) | `0` | agrees |
| `x.tech.pass-through-a-characteristic-subgroup.11` | A4 normal subgroups (orders); class sizes; V minimal normal; <(12)(34)> normal in A4 | `[ [ 12, 4, 1 ], [ 1, 3, 4, 4 ], true, false ]` | agrees |
| `x.tech.pass-through-a-characteristic-subgroup.13-14` | groups of order 2..100: failures of Ex 13 (\|G\| = 2m, m odd => normal index 2), Ex 14 (\|G\| = 4m, m odd, element of order 4 => normal of order m) | `[ 0, 0 ]` | agrees |
| `x.tech.pass-through-a-characteristic-subgroup.15` | S4, N = A4: (b),(d),(g),(h) witnesses normal in S4?; (123)^(34) (lesson (34)(123)(34)^-1); <(123)> maximal in A4; C_A4((123)); N_A4(<(123)>); A4: maximal subgroups of V normal? | `[ [ false, false, false, false ], (1,2,4), true, true, true, [ false, false, false ] ]` | agrees |
| `x.tech.pass-through-a-characteristic-subgroup.15` | groups <=32: failures of (a),(c),(e),(f) always normal | `0` | agrees |

### Discrepancies

None found. No discrepancy found in 26 claims.

## recognise-a-product-from-inside.md

Checked: 27 claims in 20 units. Not CAS-checkable: 3 units (`tech.recognise-a-product-from-inside.eg-plane-isometries` ($E_2$, infinite); `tech.recognise-a-product-from-inside.false-a-copy-of-the-quotient-is-a-complement` (witness in $\mathbb{Z}^2$; the lesson notes there is no finite witness); `x.tech.recognise-a-product-from-inside.13` (prove)). Not examined: 1 unit (`x.tech.recognise-a-product-from-inside.12` (fill-step)). Units in the lesson: 24. GAP CPU time: 15.0 s.

Note: the lesson gives order 16 as the smallest order for its one-factor witness and names no group. GAP finds `SmallGroup(16,3)` first.

| Unit | Computed (claim as checked) | GAP | Verdict |
|---|---|---|---|
| `recognise problem 1` | V normal, H = Stab(4) iso S3, V cap H trivial, \|VH\| = 24; H normal; lesson (14)(12)(14)^-1; \|Z(S4)\|; action of H on V faithful | `[ true, true, 1, 24, false, (2,4), 1, 6 ]` | agrees |
| `recognise problem 2` | groups of order 45: [n_3, n_5, abelian, invariants] | `[ [ 1, 1, true, [ 5, 9 ] ], [ 1, 1, true, [ 3, 3, 5 ] ] ]` | agrees |
| `recognise problem 3` | [q, \|B\|, \|U\|, \|T\|, B = U x\| T, T normal, B abelian] | `[ [ 3, 12, 3, 4, true, false, false ], [ 4, 36, 4, 9, true, false, false ], [ 5, 80, 5, 16, true, false, false ], [ 7, 252, 7, 36, true, false, false ], [ 2, 2, 2, 1, true, true, true ] ]` | agrees |
| `tech.recognise-a-product-from-inside.eg-hexagon` | <r> x\| <s> (semi, direct?); <r^3> x <r^2,s> direct, iso S3; <r^2> x\| {e,r^3,s,r^3s} semi, direct?, H iso V4; lesson r s r^-1 = r^2 s | `[ true, false, true, true, true, false, true, true, true ]` | agrees |
| `tech.recognise-a-product-from-inside.eg-order-pq` | groups of order pq <= 300: count; failures (Sylow q normal; nonabelian => p | `q-1) \| [ 137, 0 ]` | agrees |
| `tech.recognise-a-product-from-inside.eg-order-twelve` | groups of order 12: [name, n_3, n_2, Sylow 2 type] | `[ [ "C3 : C4", 1, 3, "C4" ], [ "C12", 1, 1, "C4" ], [ "A4", 4, 1, "C2 x C2" ], [ "D12", 1, 3, "C2 x C2" ], [ "C6 x C2", 1, 1, "C2 x C2" ] ]` | agrees |
| `tech.recognise-a-product-from-inside.eg-order-twelve` | Dic3 presentation: IdGroup; order of b; b inverts a^2; A4 = V x\| <(123)>; D6 = <r^2> x\| {e,r^3,s,r^3 s} | `[ [ 12, 1 ], 4, true, true, true ]` | agrees |
| `tech.recognise-a-product-from-inside.eg-all-sylows-normal` | groups <=100: failures of (all Sylows normal iff nilpotent); SL2(3): Q normal, n_3, Q x\| C3 | `[ 0, true, 4, true ]` | agrees |
| `tech.recognise-a-product-from-inside.eg-coprime-exponents` | Z/12: A[4], A[3]; 1 = 9 + 4 mod 12; S3 elements with x^2 = e | `[ [ 0, 3, 6, 9 ], [ 0, 4, 8 ], 9, 1, 4 ]` | agrees |
| `tech.recognise-a-product-from-inside.false-one-factor-must-be-normal` | C2xD4: H, K sizes, iso V4, meet trivially, \|HK\|, H normal, K normal; conjugates by (e,r) (lesson); smallest witness; N = 1 x <r^2,s>: normal, V4, N cap K, C2xD4 = N x\| K | `[ 4, 4, true, 1, 16, false, false, [ true, true ], [ 16, 3 ], true, true, 1, true ]` | agrees |
| `tech.recognise-a-product-from-inside.false-one-factor-must-be-normal` | S4: Stab(4) cap <(1234)>; \|HK\|; normal subgroup orders; normal subgroups iso S3 or C4 | `[ 1, 24, [ 24, 12, 4, 1 ], 0 ]` | agrees |
| `tech.recognise-a-product-from-inside.false-every-normal-subgroup-has-a-complement` | smallest [G, \|N\|] without complement; Q8: proper nontrivial normal subgroups with a complement; nontrivial subgroups all contain -1; D4 #involutions; Q8 iso to C4 x C2 or D4 | `[ [ [ 4, 1 ], 2 ], 0, true, 5, false ]` | agrees |
| `recognise near multiply-by-normal` | S4: \|V<(12)>\|; iso D4; (12) fixes (12)(34), swaps (13)(24),(14)(23) | `[ 8, true, true, true ]` | agrees |
| `recognise near classify-actions` | C3 x\| C4 with nontrivial action iso Dic3 = SmallGroup(12,1) | `true` | agrees |
| `x.tech.recognise-a-product-from-inside.01` | U(20): elements; order of 3, of 11; <3> cap <11>; <3><11> = U; cyclic? | `[ [ 1, 3, 7, 9, 11, 13, 17, 19 ], 4, 2, [ 1 ], true, false ]` | agrees |
| `x.tech.recognise-a-product-from-inside.02` | S4: normal subgroups of order 2; S4 iso A4 x C2 | `[ 0, false ]` | agrees |
| `x.tech.recognise-a-product-from-inside.03` | groups of order 99: count, all abelian | `[ 2, true ]` | agrees |
| `x.tech.recognise-a-product-from-inside.04` | groups of order 8 with one involution; for each: is there N normal, H with N cap H = 1, \|N\|\|H\| = 8, both nontrivial | `[ [ "C8", false ], [ "Q8", false ] ]` | agrees |
| `x.tech.recognise-a-product-from-inside.05` | \|<(12345),(2354)>\|; = N_S5(<(12345)>) | `[ 20, true ]` | agrees |
| `x.tech.recognise-a-product-from-inside.06` | \|B(F5)\|; \|F20\|; B iso C4 x F20 | `[ 80, 20, true ]` | agrees |
| `x.tech.recognise-a-product-from-inside.07` | groups of order 63: names | `[ "C7 : C9", "C63", "C3 x (C7 : C3)", "C21 x C3" ]` | agrees |
| `x.tech.recognise-a-product-from-inside.08` | groups <=48: N normal, N cap G' = 1, N not central | `0` | agrees |
| `x.tech.recognise-a-product-from-inside.09` | groups of order 4, 8, 16 (G embeds in C4xC4) with such M, N | `[ "C4", "C4 x C2", "C4 x C4" ]` | agrees |
| `x.tech.recognise-a-product-from-inside.10` | abelian groups <=200: failures of (at most one subgroup of each prime order iff cyclic) | `0` | agrees |
| `x.tech.recognise-a-product-from-inside.11` | A4 iso V4 x C3; <(123)> normal in A4 | `[ false, false ]` | agrees |
| `x.tech.recognise-a-product-from-inside.14` | n=3..20: failures of (direct iff n = 2 mod 4), (semidirect always); D6 iso C2 x S3; D10 iso C2 x D5 | `[ 0, 0, true, true ]` | agrees |
| `x.tech.recognise-a-product-from-inside.15` | C4 -> C2: complement to <c^2>; C4 iso C2 x C2 | `[ false, false ]` | agrees |

### Discrepancies

None found. No discrepancy found in 27 claims.

## split-with-a-section.md

Checked: 25 claims in 16 units. Not CAS-checkable: 6 units (`tech.split-with-a-section.eg-torsion-splits-off` (finitely generated abelian groups in general); `tech.split-with-a-section.false-elementwise-coprime-kernel-splits` (witness $\mathbb{Z} \to \mathbb{Z}/2$); `x.tech.split-with-a-section.04` (prove); `x.tech.split-with-a-section.08` (prove); `x.tech.split-with-a-section.11` (prove); `x.tech.split-with-a-section.13` ($\mathbb{Q}/\mathbb{Z}$, infinite)). Not examined: 0 units. Units in the lesson: 22. GAP CPU time: 22.3 s.

| Unit | Computed (claim as checked) | GAP | Verdict |
|---|---|---|---|
| `split-with-a-section problem 1` | abelian invariants of <x,y | `xyx^-1 = y^2> (0 = Z, so x has infinite order) \| [ 0 ]` | agrees |
| `split-with-a-section problem 2` | k=3..10: [k, order of 5 mod 2^k, -1 in <5>?, U_k iso C_{2^(k-2)} x C2] | `[ [ 3, 2, false, true ], [ 4, 4, false, true ], [ 5, 8, false, true ], [ 6, 16, false, true ], [ 7, 32, false, true ], [ 8, 64, false, true ], [ 9, 128, false, true ], [ 10, 256, false, true ] ]` | agrees |
| `split-with-a-section problem 3` | groups <=32: N normal, G/N cyclic, coprime, no complement | `0` | agrees |
| `tech.split-with-a-section.eg-sign` | [n, #complements of A_n, #odd involutions, order and sign of (1234)] | `[ [ 3, 3, 3, 4, -1 ], [ 4, 6, 6, 4, -1 ], [ 5, 10, 10, 4, -1 ] ]` | agrees |
| `tech.split-with-a-section.eg-cube-rotations-over-the-axes` | \|G\|; P_sigma P_tau = P_(sigma tau) (lesson product); det P_(12); s(sigma) in G, det 1; s homomorphism; H = s(S3): order, meets K trivially; H fixes line through (1,1,1); -P_(12) (x,y,z) = (-y,-x,-z), fixes (1,-1,0); G iso S4 | `[ 24, true, -1, true, true, 6, 1, true, true, true, true, true ]` | agrees |
| `tech.split-with-a-section.eg-retraction-of-a-free-product` | D_inf on the line: a(t) = -t, b(t) = 1-t: ab(t), aba^-1(t) at t = 0, 1 (lesson composition right to left) | `[ [ -1, 0 ], [ -1, -2 ] ]` | agrees |
| `tech.split-with-a-section.false-generators-lift-to-their-orders` | D4/Z iso V4; lifts of sZ, rsZ orders; any lifts s',t' with (s't')^2 = e; Z complemented in D4; groups <=7 with uncomplemented normal N; smallest [G,\|N\|] where every element of Q lifts to its order but no complement | `[ true, [ 2, 2 ], [ 2, 2 ], false, false, [ [ [ 4, 1 ], 2 ] ], [ [ 16, 3 ], 2 ] ]` | agrees |
| `tech.split-with-a-section.false-generators-lift-to-their-orders` | <a,b\|a^4,b^4,bab^-1=a^-1>: order; IdGroup; N = <a^2b^2> normal of order 2; complement?; every element of G/N lifts to its order | `[ 16, [ 16, 4 ], true, 2, false, true ]` | agrees |
| `tech.split-with-a-section.false-abstractly-split-means-split` | C2xD4: Z(G) order, iso V4; G/Z iso V4; Z complemented; M normal V4, K V4, M cap K, M x\| K; #groups of order <=15; witnesses of order <=16 [G, \|N\|] | `[ 4, true, true, false, true, true, 1, 16, 28, [ [ [ 16, 11 ], 4 ] ], [ 16, 11 ] ]` | agrees |
| `split near choose-a-section` | Z/9 -> Z/3: 3g for g in {1,4,7} | `[ 3, 3, 3 ]` | agrees |
| `split near maximal-order` | Z/4 x Z/2: for each element u of order 2, [u in 2A, <u> has a complement]; the elements outside 2A = <(2,0)> are (0,1) and (2,1) (the lesson: <(1,0)> complements <(2,1)>) | `[ [ false, true ], [ true, false ], [ false, true ] ]` | agrees |
| `split near maximal-order` | Z/8 x Z/2, U = <(2,1)>: \|U\|; order of (1,0)+U in the quotient; lifts of (1,0)+U and their orders; U has a complement (cyclic of order 4 meeting U trivially, as the quotient is cyclic of order 4) | `[ 4, 4, [ [ [ 1, 0 ], 8 ], [ [ 3, 1 ], 8 ], [ [ 5, 0 ], 8 ], [ [ 7, 1 ], 8 ] ], false ]` | agrees |
| `split near rule-out-by-orders` | Q8: orders outside centre | `[ 4 ]` | agrees |
| `x.tech.split-with-a-section.01` | Z^2/<(6,4)>: 2(3,2) = (6,4); f(x,y) = 2x-3y: f(2,1), f(5,3), f(3,2); (5,3)-(2,1) | `[ true, 1, 1, 0, [ 3, 2 ] ]` | agrees |
| `x.tech.split-with-a-section.01` | abelian invariants of Z^2/<(6,4)> | `[ 0, 2 ]` | agrees |
| `x.tech.split-with-a-section.02` | groups of order 20: Sylow 5 normal and has a complement | `[ true, true, true, true, true ]` | agrees |
| `x.tech.split-with-a-section.03` | U(16): 3^2, 7^2, 3*7 mod 16 and mod 8; abelian invariants | `[ 9, 1, 5, [ 2, 4 ] ]` | agrees |
| `x.tech.split-with-a-section.05` | Dic3: complements of <a^2>, <a^3>, <a> | `[ true, false, false ]` | agrees |
| `x.tech.split-with-a-section.06` | det [[1,3],[0,5]]; (1,3),(0,5) satisfy y = 3x mod 5; (x,y) = x(1,3) + ((y-3x)/5)(0,5) on a box | `[ 5, true ]` | agrees |
| `x.tech.split-with-a-section.07` | -I reduces to I mod 2; SL2(F2) has elements of order 2 (count) | `[ true, 3 ]` | agrees |
| `x.tech.split-with-a-section.09` | Z4xZ4: every cyclic order-4 subgroup complemented; some order-2 subgroup complemented | `[ true, false ]` | agrees |
| `x.tech.split-with-a-section.10` | <(12),(123)> = S3 | `true` | agrees |
| `x.tech.split-with-a-section.12` | [p, \|H\|, \|Z\|, H/Z invariants, Z complemented, every element of H/Z lifts to its order] | `[ [ 2, 8, 2, [ 2, 2 ], false, false ], [ 3, 27, 3, [ 3, 3 ], false, true ], [ 5, 125, 5, [ 5, 5 ], false, true ] ]` | agrees |
| `x.tech.split-with-a-section.14` | \|<A,B>\|; reduction mod 2 injective on it, image GL2(F2) | `[ 6, 6, true ]` | agrees |
| `x.tech.split-with-a-section.15` | [n, \|W_n^+\|, \|K\|, #complements of K = #homomorphic sections] | `[ [ 2, 4, 2, 0 ], [ 3, 24, 4, 4 ], [ 4, 192, 8, 0 ], [ 5, 1920, 16, 16 ] ]` | agrees |

### Discrepancies

None found. No discrepancy found in 25 claims.

## use-the-smallest-prime-divisor.md

Checked: 24 claims in 24 units. Not CAS-checkable: 1 unit (`x.tech.use-the-smallest-prime-divisor.14` (explore, infinite groups)). Not examined: 0 units. Units in the lesson: 25. GAP CPU time: 28.2 s.

Note on `eg-all-sylow-cyclic-solvable`: the value `fail` means the search found no group with all Sylow subgroups cyclic that is not solvable in its range, which is what the lesson claims.

| Unit | Computed (claim as checked) | GAP | Verdict |
|---|---|---|---|
| `use-the-smallest-prime problem 1` | groups of order 105: #subgroups of order 35 | `[ 1, 1 ]` | agrees |
| `use-the-smallest-prime problem 2` | groups of order 1001: count; normal subgroups of order 7 central | `[ 1, true ]` | agrees |
| `use-the-smallest-prime problem 3` | groups of order 2m, m odd, 2..198: failures of (odd-order elements form a subgroup of index 2) | `0` | agrees |
| `tech.use-the-smallest-prime-divisor.eg-index-two` | S4 index-2 = [A4]; D4 index-2 = lesson list; D6 = lesson list; Q8: count, all normal; A4 count | `[ true, true, true, 3, true, 0 ]` | agrees |
| `tech.use-the-smallest-prime-divisor.eg-index-p` | gcd(\|G\|, l!) for 105/3, 385/5, 567/3, 48/3, 20/5; D4xC2 in S4xC2: index, normal; F20: #subgroups of order 4, any normal; F20 iso affine group | `[ [ 3, 5, 3, 6, 20 ], 3, false, 5, false, true ]` | agrees |
| `use-the-smallest-prime sweeps` | groups of order 2..63: failures of index-p normal (use 1); normal of order p central (use 2); cyclic Sylow p => normal p-complement | `[ 0, 0, 0 ]` | agrees |
| `tech.use-the-smallest-prime-divisor.eg-all-sylow-cyclic-solvable` | groups of order 2..200 except 128, 192, with all Sylows cyclic but not solvable | `fail` | agrees |
| `tech.use-the-smallest-prime-divisor.eg-central-and-cyclic-quotient` | S3: A3 normal, S3/A3 cyclic, S3 abelian; groups of order 2q (q odd prime <= 47) with normal order-2 subgroup are cyclic; D_q normal subgroups of order 2 | `[ true, false, true, [ 0, 0, 0 ] ]` | agrees |
| `tech.use-the-smallest-prime-divisor.eg-order-pqr` | order 30: [name, Sylow 5 normal, normal of order 15]; order 105: same with 7, 35; C5xF21: #subgroups of order 3 | `[ [ [ "C5 x S3", true, true ], [ "C3 x D10", true, true ], [ "D30", true, true ], [ "C30", true, true ] ], [ [ "C5 x (C7 : C3)", true, true ], [ "C105", true, true ] ], 7 ]` | agrees |
| `tech.use-the-smallest-prime-divisor.eg-cyclic-sylow-complement` | order 12 with cyclic Sylow 2 (names); order 20 with cyclic Sylow 2 (names); Dic5, F20 ids; F20: n_2, N(P) = C(P) = P | `[ [ "C3 : C4", "C12" ], [ [ 20, 1 ], [ 20, 2 ], [ 20, 3 ] ], [ 20, 1 ], [ 20, 3 ], 5, true ]` | agrees |
| `tech.use-the-smallest-prime-divisor.false-index-p-squared` | D4: <s> normal; lesson r s r^-1 = r^2 s; smallest witness; A4: core of <(123)>; gcd(8,24), gcd(12,24) | `[ false, true, [ 8, 3 ], 1, 8, 12 ]` | agrees |
| `tech.use-the-smallest-prime-divisor.false-normal-of-order-p-squared-central` | D4 <r> central?; smallest witness; Q8 <i> central?; Z9 x\|_4 Z3: order, order of generator a, <a> normal, <a> central, (0,1)(1,0)(0,1)^-1; A4: V central?; \|Aut C4\|, \|Aut V4\|; image of A4 in Aut(V) order | `[ false, [ 8, 3 ], false, 27, 9, true, false, [ 4, 0 ], false, 2, 6, 3 ]` | agrees |
| `tech.use-the-smallest-prime-divisor.false-abelian-sylow-complement` | smallest group, abelian Sylow p (smallest p), no normal p-complement; A4 #order 3; S3 normal of order 2; \|N(V)/C(V)\| in A4 | `[ [ 12, 3 ], 4, 0, 3 ]` | agrees |
| `smallest-prime near act-on-normal` | groups of order 105: normal N of order 3, 5, 7 central? (per group) | `[ [ true, true, false ], [ true, true, true ] ]` | agrees |
| `smallest-prime near n-factorial` | S4 Sylow 2 normal; groups of order 15 all cyclic | `[ false, true ]` | agrees |
| `x.tech.use-the-smallest-prime-divisor.01` | [n, every index-3 subgroup normal]; S3 lesson (13)(12)(13); D4xC2 index 3 in S4xC2, normal | `[ [ [ 6, false ], [ 27, true ], [ 33, true ], [ 48, false ], [ 75, true ] ], (2,3), 3, false ]` | agrees |
| `x.tech.use-the-smallest-prime-divisor.02` | groups of order 20: all subgroups of order 4 normal | `[ false, true, false, false, true ]` | agrees |
| `x.tech.use-the-smallest-prime-divisor.03` | (a) order 63: normal order 3 central; (b) D15: <r^5> normal, central | `[ true, true, false ]` | agrees |
| `x.tech.use-the-smallest-prime-divisor.04` | groups of order 12 with element of order 4 and no normal subgroup of order 3 | `0` | agrees |
| `x.tech.use-the-smallest-prime-divisor.05-09-10-11` | odd orders <150: Ex 5 failures, Ex 9 failures; odd orders <=63: Ex 10 failures (index-3 class reps only); orders <=48: Ex 11 failures | `[ 0, 0, 0, 0 ]` | agrees |
| `x.tech.use-the-smallest-prime-divisor.08` | #groups of order 255 | `1` | agrees |
| `x.tech.use-the-smallest-prime-divisor.12` | groups of order 210: normal subgroups of orders 105 and 35 | `[ [ true, true ], [ true, true ], [ true, true ], [ true, true ], [ true, true ], [ true, true ], [ true, true ], [ true, true ], [ true, true ], [ true, true ], [ true, true ], [ true, true ] ]` | agrees |
| `x.tech.use-the-smallest-prime-divisor.13` | n with a nonabelian group of order n | `[ 21, 39, 55, 57 ]` | agrees |
| `x.tech.use-the-smallest-prime-divisor.06-07-15-16` | order 21: groups non-cyclic exist; 105: normal 35 and 7 in all; 45: all abelian; 36: none simple | `[ 1, true, true, 0 ]` | agrees |

### Discrepancies

None found. No discrepancy found in 24 claims.

## The lesson scripts

After the claims had been taken and checked in GAP, each of the eleven scripts `lessons/techniques/checks/<lesson>.py` was run with `python3`. All eleven ran and exited 0. Then the scripts were compared with their lessons in two ways:

- **In both directions.**
  - Every unit id named in a script was checked against the unit ids of its lesson. Only the two ids reported under `define-on-generators-and-check-relations` are missing.
  - Every unit marked `check=...script` in a lesson was checked for its id in the script. Only the same two units are missing.
- **Targeted reading.** Only these comparisons were made by reading:
  - The `define-on-generators-and-check-relations` script's assertions for the two false statements were compared with the lesson's witnesses, and they agree.
  - The lesson's statements that the script checks "the 28 groups of order at most 15" were compared with the scripts. Those statements are `split-with-a-section` lines 175 and 199, and the attack record of `recognise-a-product-from-inside`. The scripts assert `len(SMALL) == 28` in `checks/split-with-a-section.py` and `len(below16) == 28` in `checks/recognise-a-product-from-inside.py`. GAP also counts 28 groups of order at most 15, and finds no witness below order 16; see the lines for `false-abstractly-split-means-split` and `false-generators-lift-to-their-orders`.
  - Nothing else in the scripts was read line by line. This is not an audit of the scripts.

Several scripts also assert facts for units that are not marked `check=script` in the lesson. This does no harm and is not counted as a discrepancy.
