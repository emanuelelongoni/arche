# solvable: findings

Cluster: `lessons/groups/solvable/`, lessons 01 to 10. GAP 4.12 with the SmallGroups library. The code is `solvable.g` in this directory. Run it with `timeout 900 gap -q solvable.g < /dev/null`. A full run of that command took 8 minutes 4 seconds of wall time (7 minutes 59 seconds of CPU time, on a machine shared with other GAP runs) and ended normally, with no GAP error. While reading the file GAP prints some "Syntax warning: Unbound global variable" notes. They come from function bodies and loops that use a global name bound later, and they do not affect the values. Lines starting `#time` print GAP's cumulative runtime in milliseconds at the end of each lesson.

Every check prints the unit id, then a short label and the computed values. Where one computation serves several units, the line names them all, joined by ` / `; the line counts once as a claim and once for each unit named. Indented continuation lines belong to the unit above. The values were compared with the lesson text after GAP printed them; no assertion was written first and tuned.

**Summary.** No discrepancy found in 356 claims across 290 units of the ten lessons. Every lesson script in `checks/*.py` runs and passes. The script comparison below found no place where a script and its lesson disagree. It was a targeted comparison, not a line-by-line audit of every script.

| Lesson | Claims checked | Units with a check | Units not CAS-checkable | Units not examined | Discrepancies |
|---|---|---|---|---|---|
| 01-commutators.md | 52 | 26 | 14 | 0 | 0 |
| 02-derived-subgroup.md | 44 | 26 | 7 | 1 | 0 |
| 03-derived-series.md | 30 | 23 | 15 | 0 | 0 |
| 04-closure-properties.md | 21 | 24 | 12 | 0 | 0 |
| 05-orders-and-symmetric-groups.md | 33 | 34 | 16 | 0 | 0 |
| 06-minimal-normal-and-maximal-subgroups.md | 33 | 35 | 15 | 0 | 0 |
| 07-schur-zassenhaus.md | 42 | 29 | 12 | 0 | 0 |
| 08-hall-theorems.md | 38 | 30 | 14 | 0 | 0 |
| 09-supersolvable-groups.md | 34 | 35 | 18 | 0 | 0 |
| 10-mixed-sheet.md | 29 | 28 | 5 | 0 | 0 |
| total | 356 | 290 | 128 | 1 | 0 |

**What the counts mean.**

- A "claim" is one printed line. Many lines hold several numbers or a whole table, for example a list of chief series or a table of Hall subgroups. Some lines are finite sweeps of a general theorem over `AllSmallGroups`; such a line states its range, and a count of 0 failures is evidence over that range only.
- "Units with a check" counts the distinct unit ids named on the printed lines.
- "Not CAS-checkable" counts definitions, proofs, `prove` and `explore` exercises without a line of their own, and false statements whose witness is an infinite group ($\mathbb{Q}$, $\mathbb{Z}$, restricted direct products of the groups $P_n$, the affine group of $\mathbb{Q}$).
- "Not CAS-checkable" also counts the `fill-step`, `find-flaw` and `order-lines` exercises that were read and found to be arguments with no computation to check; each lesson's section names them and says why. Every such exercise of the cluster was read. Where the flaw or the missing step is a concrete computation (a witness group, a false line with a small counterexample), the exercise has a line of its own.
- "Not examined" counts the remaining units without a line. Only one is left: the theorem `grp.solvable.abelianisation-universal-property` (lesson 02), which is finite and decidable for finite groups but was not swept.
- Concrete numbers inside proofs (priority (d)) were checked where they repeat a number of an example, exercise or theorem sweep (derived series and derived lengths, chief series, Hall subgroups and their counts, supersolvability, orders where every group is solvable). Proof units were not read line by line, and none is counted as checked.
- Some `prove` and `explore` exercises have lines, for example `x.grp.solvable.supersolvable-groups.13`, `x.grp.solvable.schur-zassenhaus.06` and most of lesson 10. They count as units with a check for the concrete facts or the finite sweep printed, never for the proof the exercise asks for or for its marking.
- Every theorem of the cluster except one has a sweep or an instance on a line of its own. The sweeps of the theorems that are general statements about all groups (lesson 01's commutator criteria, the functoriality of the derived subgroup and series, the solvable residual, the reduction to simple groups, the action on a minimal normal subgroup, the abelian case of Schur–Zassenhaus) run over small orders only; each line states its range. The odd order theorem is swept over odd orders below 1000 except 729, by the library's solvability filter, which is a check of the library's data and the statement there, not of the theorem.

## Conventions used

- **Composition.** The lessons compose permutations right to left. The code writes the lesson's product of a list as `LP(l) = Product(Reversed(l))`, so the lesson's $\sigma\tau$ is GAP's `t*s`.
- **Commutators.** The lessons define $[a,b] = aba^{-1}b^{-1}$ (lesson 01). For permutations the code uses `LComm(a,b) = LP([a,b,a^-1,b^-1])`. For matrix groups, pc groups and the abstract groups of `AllSmallGroups` it uses `GComm(a,b) = a*b*a^-1*b^-1`. GAP's `Comm` ($a^{-1}b^{-1}ab$) is not used.
- **Conjugation of permutations.** The lesson's $g x g^{-1}$ is `LP([g, x, g^-1])`, which is GAP's `x^g`: it relabels each cycle entry $i$ of $x$ as $g(i)$.
- **Dihedral groups.** $D_n$ has order $2n$: `DihedralGroup(IsPermGroup, 2*n)`, or the explicit rotation $r = (1\,2\,\dots\,n)$ and a reflection $s$ where a lesson names elements.
- **Affine groups.** The affine maps $z \mapsto uz + v$ of $\mathbb{F}_p$ are permutations of the points $1, \dots, p$ (point $z+1$ for $z$). Affine groups of $\mathbb{F}_q$ for $q$ not prime, and triangular groups $B_n(\mathbb{F}_q)$, are matrix groups.
- **Hall subgroups.** A Hall $\pi$-subgroup is a subgroup whose order is the $\pi$-part of $|G|$; the code computes the $\pi$-part exactly (`PiPart`) rather than by a gcd test, because a first draft with a gcd test counted the trivial subgroup as a Hall subgroup for sets $\pi$ of primes not dividing the order.
- **Abstract groups.** Sweeps over `AllSmallGroups` use GAP's own product. Every statement swept is unchanged when a group is replaced by its opposite group, which is isomorphic to it.

## Computations dropped or limited

- **Limited for run time.** A first assembly of all ten lessons used about 14.5 minutes of CPU time (25 minutes of wall time on the loaded machine), far over the budget, and was stopped before it finished lesson 09. These sweeps were cut, and each printed line states the range that ran:
  - Lesson 01: exercise 3 (b) to odd orders up to 63 (first draft 135); the "what is true" line of exercise 9 and exercise 12 (b) to orders up to 48 (first drafts 60 and 100).
  - Lesson 04: exercise 4 to groups of order at most 48 (first draft 96).
  - Lesson 06: the sweeps for minimal normal subgroups, chief factors, and exercises 3, 5 and 17 to order 48 (first draft 64); the maximal-subgroup sweeps run to order 32, one subgroup per conjugacy class.
  - Lesson 07: the normal Hall subgroup sweep (Schur–Zassenhaus, conjugacy, counting) to orders 2 to 48 that are not prime powers (first draft 80, then 60); exercise 2 to order 48 (first draft 64); Hall subgroups in normal subgroups and quotients to order 40.
  - Lesson 08: Hall existence, containment and Sylow systems to solvable groups of order up to 48 (first draft 60); exercise 3 to 48; the Frattini argument to 36 (first draft 48); "solvable groups lacking a $p$-complement" to 60 (first draft 100).
  - Lesson 09: the main sweep of the supersolvable theorems to solvable groups of order up to 48 (first draft 100, then 64); the closure sweeps to 32 and 48.
  - Lesson 10: the sweeps to 48 (exercise 21 (b) from 64); exercise 15 to 24; exercise 22 (b) to 32.
- **Replaced by a construction.** Lesson 10, exercise 20 (a): a sweep calling `CharacteristicSubgroups` was too slow. The line instead builds the subgroup $E$ of the solution (the elements of order dividing $p$ in the last non-trivial derived term of $N$) and tests that it is a non-trivial elementary abelian $p$-group normal in $G$. Characteristic-ness in $N$ is therefore not tested by GAP; part (b) for $V_4$ is.
- **Not CAS-checkable because the groups are infinite.** The witnesses of `false-solvable-has-series-with-cyclic-factors` and `false-solvable-has-composition-series` (lesson 03), `false-infinite-group-has-solvable-radical` (04), `false-infinite-p-group-is-solvable` (05), `false-infinite-abelian-minimal-normal-is-elementary` and `false-solvable-group-has-normal-subgroup-of-prime-index` (06). The finite groups $P_n$ behind the infinite products of lessons 04 and 05 were checked for $n \le 5$ (`false-infinite-product-of-solvable-is-solvable`).
- **False alarms from bugs in my own tests,** all fixed before the final run: the gcd test for Hall subgroups above; `IsNormal` called on two separately built copies of the same dihedral group; a placeholder `true` in a first draft of lesson 10, exercise 3; and two lines that printed a literal string instead of computing (lesson 04, exercise 8, and lesson 09, exercise 13), now replaced by computations.
- **An observation, not a discrepancy.** Lesson 09, exercise 16 gives a non-supersolvable group of order 200 that is the product of two proper normal supersolvable subgroups. The sweep of orders 2 to 100 in `solvable.g` finds one smaller group of this kind: `SmallGroup(72,40)`, $(S_3 \times S_3) \rtimes C_2$, with two normal supersolvable subgroups of order 36 (one unordered pair, printed as two ordered pairs). The lesson does not claim that 200 is the smallest order. Standalone snippet:

  ```gap
  G := SmallGroup(72, 40);; L := Filtered(NormalSubgroups(G), N -> Size(N) = 36 and IsSupersolvableGroup(N));;
  Print(IsSupersolvableGroup(G), " ", Length(L), " ", Size(ClosureGroup(L[1], L[2])), "\n");   # false 2 72
  ```

## Scripts (`checks/*.py`)

These were read only after the claims had been taken and checked. All ten scripts run with `python3 -I` and pass with exit code 0. What was compared:

- **Conventions.** The scripts use the lessons' commutator $aba^{-1}b^{-1}$ and right-to-left composition of permutations. This matches the lessons and the code here.
- **Literal values.** Assertions against literal values were found with grep in all ten scripts and compared with the GAP output here. None disagrees. Examples: the 36 and 261 wedge counts and the homomorphism count 12 from $Q_8 \times C_3$ to $C_6$ (lesson 02); the derived series orders $1440, 720, 240, 60$ of $S_4 \times A_5$ (lesson 04); $|B_2(\mathbb{F}_4)| = 36$ and that it is not supersolvable (lesson 10).
- **Not done:** a full reading of each script's logic against each sentence of its lesson.

## 01-commutators.md

Checked: 52 claims in 26 units. Not CAS-checkable: 14 units (definitions, proofs, `prove` and `explore` exercises, false statements whose witness is an infinite group, and exercises read and found to be arguments only). Not examined: 0 units. No discrepancy found in 52 claims.

Units without a check (2 definition, 1 exercise/order-lines, 4 exercise/prove, 7 proof): `grp.solvable.commutator`, `grp.solvable.commutator-of-subgroups`, `grp.solvable.commutator-trivial-iff-commute.proof-multiply-out`, `grp.solvable.commutator-identities.proof-expand-the-definition`, `grp.solvable.commutator-subgroup-criteria.proof-check-on-generators`, `grp.solvable.normal-subgroup-without-commutators-central.proof-the-commutator-lies-in-n`, `grp.solvable.central-commutator-powers.proof-induct-on-the-exponents`, `grp.solvable.central-commutator-powers.proof-commutator-map-is-a-homomorphism`, `grp.solvable.power-of-product-with-central-commutator.proof-move-the-xs-to-the-front`, `x.grp.solvable.commutators.02`, `x.grp.solvable.commutators.04`, `x.grp.solvable.commutators.06`, `x.grp.solvable.commutators.07`, `x.grp.solvable.commutators.10`.

Read and found to be arguments without a computation to check (counted as not CAS-checkable): `x.grp.solvable.commutators.10` (exercise/order-lines): read; the ordering is an argument, and its formulas $(xy)^n = x^n y^n d^{n(n-1)/2}$ and $[y^n,x] = d^n$ are swept under `grp.solvable.power-of-product-with-central-commutator` and `grp.solvable.central-commutator-powers`.

Not examined, though not excluded in principle: none.

| Unit | Claim (as computed) | GAP | Verdict |
|---|---|---|---|
| grp.solvable.pair-commutators-in-s3-and-d4 | S3 [x,y]=(1,2,3) [y,x]=(1,3,2) xyx^-1=(1,3,2) counts over 36 pairs | [ [ (), 18 ], [ (1,2,3), 9 ], [ (1,3,2), 9 ] ] | agrees |
| grp.solvable.pair-commutators-in-s3-and-d4 | D4 | \|D4\|=8 srs^-1=(1,4,3,2) (r^-1=(1,4,3,2)) rsr^-1=(1,3) (r^2 s=(1,3)) [r,s]=(1,3)(2,4) counts over 64 pairs: [ [ (), 40 ], [ (1,3)(2,4), 24 ] ] | agrees |
| grp.solvable.pair-commutators-in-s3-and-d4 | D4 classes | [ [ () ], [ (2,4), (1,3) ], [ (1,2)(3,4), (1,4)(2,3) ], [ (1,2,3,4), (1,4,3,2) ], [ (1,3)(2,4) ] ] centre [ (), (1,3)(2,4) ] | agrees |
| grp.solvable.pair-commutators-in-s3-and-d4 | set of commutators a subgroup/normal | S3 true D4 true \|D4/D4'\|=4 abelian true | agrees |
| grp.solvable.commutator-identities | identities 1-5 for all a,b,c,g in S4 (lesson product) | true | agrees |
| grp.solvable.eg-commutators-in-q8 | counts over 64 pairs | [ [ 1, 40 ], [ 2, 24 ] ] (order 1 = identity, order 2 = -1) centre size 2 #commuting pairs 40 | agrees |
| grp.solvable.eg-commutators-in-heisenberg | Z/3 | \|U\|=27 product+commutator formula true inverse true \|Z(U)\|=3 centre = {(0,0,w)} true c=(0,0,1) true power rules true | agrees |
| grp.solvable.eg-commutators-in-heisenberg | Z/5 | \|U\|=125 product+commutator formula true inverse true \|Z(U)\|=5 centre = {(0,0,w)} true c=(0,0,1) true power rules true | agrees |
| grp.solvable.eg-commutators-in-heisenberg | Z/4 | \|U\|=64 product+commutator formula true inverse true \|Z(U)\|=4 centre = {(0,0,w)} true c=(0,0,1) true power rules true | agrees |
| grp.solvable.eg-commutator-subgroups-in-s4 |  | \|D4b\|=8 [A4,V4]=V4 true [S4,V4]=V4 true set {[g,v]}=V4 true [(1,2,3),(1,2)(3,4)]=(1,3)(2,4) [S4,A4]=A4 true [(1,2),(1,2,3)]=(1,2,3) | agrees |
| grp.solvable.eg-commutator-subgroups-in-s4 |  | [D4,V4]=[ (), (1,3)(2,4) ] centre D4b [ (), (1,3)(2,4) ] [(1,2,3,4),(1,2)(3,4)]=(1,3)(2,4) [V4,V4]=[ () ] [<(1,2)>,<(3,4)>]=[ () ] [<(1,2)>,<(2,3)>]=[ (), (1,2,3), (1,3,2) ] commutator set [ (), (1,3,2) ] | agrees |
| grp.solvable.false-commutator-is-multiplicative |  | [ab,c]=() [a,c][b,c]=(1,3,2) | agrees |
| grp.solvable.false-commutator-power-rule-without-centrality | c=(1,2,3) c^2=(1,3,2) [x^2,y]=() xcx^-1=(1,3,2) [x,y^n]=c^n n=-6..6 | true | agrees |
| grp.solvable.false-power-of-product-without-centrality |  | xy=(2,3) (xy)^2=() x^2y^2[y,x]=(1,2,3) | agrees |
| grp.solvable.false-commutator-subgroup-inside-intersection |  | [(1,2),(2,3)]=(1,3,2) [H,K]=[ (), (1,2,3), (1,3,2) ] (1,2)(2,3)(1,2)=(1,3) | agrees |
| grp.solvable.false-subgroup-without-commutators-central |  | commutators of S3 [ (), (1,2,3), (1,3,2) ] N meets them in [ () ] Z(S3)=[ () ] | agrees |
| x.grp.solvable.commutators.01 |  | [s,t]=(1,4)(2,3) [t,s]=(1,4)(2,3) sts^-1=(1,4,3) | agrees |
| x.grp.solvable.commutators.03 |  | [r,s]=(1,3)(2,4) [s,r]=(1,3)(2,4) rs=sr? false | agrees |
| x.grp.solvable.commutators.03 | (b) sweep odd orders 1..63 | groups with [a,b]=[b,a] but ab<>ba: 0 | agrees |
| x.grp.solvable.commutators.05 |  | n=3 formulas true #commutators 3 = <r^2> true | agrees |
| x.grp.solvable.commutators.05 |  | n=4 formulas true #commutators 2 = <r^2> true | agrees |
| x.grp.solvable.commutators.05 |  | n=5 formulas true #commutators 5 = <r^2> true | agrees |
| x.grp.solvable.commutators.05 |  | n=6 formulas true #commutators 3 = <r^2> true | agrees |
| x.grp.solvable.commutators.05 |  | n=7 formulas true #commutators 7 = <r^2> true | agrees |
| x.grp.solvable.commutators.05 |  | n=8 formulas true #commutators 4 = <r^2> true | agrees |
| x.grp.solvable.commutators.05 |  | n=9 formulas true #commutators 9 = <r^2> true | agrees |
| x.grp.solvable.commutators.05 |  | n=10 formulas true #commutators 5 = <r^2> true | agrees |
| x.grp.solvable.commutators.05 |  | n=11 formulas true #commutators 11 = <r^2> true | agrees |
| x.grp.solvable.commutators.05 |  | n=12 formulas true #commutators 6 = <r^2> true | agrees |
| x.grp.solvable.commutators.08 |  | [b,c]=(1,3,2) [a,c]=() [b,c][a,c]=(1,3,2) ab=(2,3) [ab,c]=(1,2,3) steps 1-3 rule holds in S4 (see identities line) | agrees |
| x.grp.solvable.commutators.09 |  | \|G\|=21 IdGroup [ 21, 1 ] mu t mu^-1 = t^2 true [mu,t]=t true [t,mu]=t^-1 true conjugate? false conjugates of t are translations by [ 1, 2, 4 ] | agrees |
| x.grp.solvable.commutators.09 | smallest order of a group with [a,b] not conjugate to [b,a] (sweep 1..21) | [ 21, [ 21, 1 ] ] | agrees |
| x.grp.solvable.commutators.09 | 'what is true' [a,b] conjugated by (ab)^-1 is [a^-1,b^-1], failures over orders 1..48 | 0 | agrees |
| x.grp.solvable.commutators.11 | (sr)^2=() s^2r^2=(1,3)(2,4) D4 commutators central of square e | true | agrees |
| x.grp.solvable.commutators.11 | (a) instance | \|G\|=27 max element order 9 commutators central true exponent of G' 3 cubing hom true \|image of cubing\| 3 IdGroup [ 27, 4 ] | agrees |
| x.grp.solvable.commutators.12 | D4 orders r,s,[r,s] | [ 4, 2, 2 ] Q8 orders i,j,[i,j]: [ 4, 4, 2 ] Q8.1*Q8.2<>Q8.2*Q8.1 true Heis Z/4 (1,0,0),(0,1,0): [ 4, 4, 4 ] (1,0,0),(0,2,0): [ 4, 2, 2 ] [x,y]=(0,0,2) true | agrees |
| x.grp.solvable.commutators.12 | (b) conjecture | ord[x,y] \| gcd(ord x, ord y) when [x,y] commutes with x,y; failures over orders 1..48: 0 | agrees |
| x.grp.solvable.commutators.12 | (c) S3 x=(1,2),y=(1,2,3) | ord[x,y]=3 | agrees |
| x.grp.solvable.commutators.13 | x=(1,2,3),y=(1,2) | yx^-1y^-1=(1,2,3) c=(1,3,2) cx=xc true cy=yc false [x,y^2]=() c^2=(1,2,3) | agrees |
| x.grp.solvable.commutators.13 | A4 pair | xyx^-1=(1,3)(2,4) c=(1,4)(2,3) cy=yc true cx=xc false xy=(1,3,2) (xy)^2=(1,2,3) x^2y^2c^k k=0,1: [ (2,4,3), (1,3,4) ] (xy)^3=() x^3y^3c^k: [ (1,2)(3,4), (1,3)(2,4) ] (yx)^2=(1,4,2) y^2x^2c^k: [ (2,4,3), (1,3,4) ] | agrees |
| x.grp.solvable.commutators.14 | groups of order <=64 with G' <= Z(G) | 284, with a class size not dividing \|Z(G)\|: 0 | agrees |
| x.grp.solvable.commutators.14 | checks | class sizes D4 [ 1, 2 ] Q8 [ 1, 2 ] Heis F3 [ 1, 3 ] | agrees |
| x.grp.solvable.commutators.15 |  | n=2 \|<x,y>\| in Heis(Z/2)=8 n^3=8 [x,y] central true #elements of order 2 5 D8 | agrees |
| x.grp.solvable.commutators.15 | n=3 \|<x,y>\| in Heis(Z/3)=27 n^3=27 [x,y] central true #elements of order 2 0 (C3 x C3) | C3 | agrees |
| x.grp.solvable.commutators.15 | n=4 \|<x,y>\| in Heis(Z/4)=64 n^3=64 [x,y] central true #elements of order 2 7 (C8 x C2) | C4 | agrees |
| x.grp.solvable.commutators.15 | n=5 \|<x,y>\| in Heis(Z/5)=125 n^3=125 [x,y] central true #elements of order 2 0 (C5 x C5) | C5 | agrees |
| x.grp.solvable.commutators.15 |  | n=6 \|<x,y>\| in Heis(Z/6)=216 n^3=216 [x,y] central true #elements of order 2 5 ((C3 x C3) : C3) x D8 | agrees |
| x.grp.solvable.commutators.16 | smallest order with a witness (sweep 1..24) | [ 24, [ 24, 12 ], "S4" ]; S4 x=(1,2,3,4),y=(1,3): xyx^-1=(2,4) c=(1,3)(2,4) =x^2 true cy=yc true (1,2)c(1,2)=(1,4)(2,3) #groups of order 24 with a witness 1 | agrees |
| grp.solvable.central-commutator-powers / grp.solvable.power-of-product-with-central-commutator | failures over orders 1..32, exponents -3..3 / -4..4 | 0 | agrees |
| grp.solvable.commutator-trivial-iff-commute | groups of order 1..24, all pairs | ab = [a,b]ba and ([a,b]=e iff ab=ba) failures 0, abelian iff all commutators e failures 0 | agrees |
| grp.solvable.commutator-subgroup-criteria | all ordered pairs (H,K) of subgroups of groups of order 1..16 (10682 pairs) | failures of (a)..(f) [ 0, 0, 0, 0, 0, 0 ] | agrees |
| grp.solvable.normal-subgroup-without-commutators-central | groups of order 1..32, normal N meeting the commutators only in e but not central | 0 | agrees |

### Discrepancies

None found.

## 02-derived-subgroup.md

Checked: 44 claims in 26 units. Not CAS-checkable: 7 units (definitions, proofs, `prove` and `explore` exercises, false statements whose witness is an infinite group, and exercises read and found to be arguments only). Not examined: 1 units. No discrepancy found in 44 claims.

Units without a check (3 definition, 4 proof, 1 theorem): `grp.solvable.derived-subgroup`, `grp.solvable.abelianisation`, `grp.solvable.abelianisation-universal-property`, `grp.solvable.perfect-group`, `grp.solvable.abelian-quotient-criterion.proof-commutators-die-in-the-quotient`, `grp.solvable.abelian-quotient-criterion.proof-intersect-all-abelian-kernels`, `grp.solvable.derived-subgroup-functorial.proof-image-of-generators`, `grp.solvable.abelianisation-universal-property.proof-kernel-contains-commutators`.

Not examined, though not excluded in principle: `grp.solvable.abelianisation-universal-property` (theorem).

| Unit | Claim (as computed) | GAP | Verdict |
|---|---|---|---|
| grp.solvable.pair-abelian-quotients-of-s3-and-q8 |  | S3 normal subgroup orders [ 6, 3, 1 ] with abelian quotient [ 6, 3 ] (1,2)(1,3)=(1,3,2) (1,3)(1,2)=(1,2,3) (1,3)(1,2)(1,3)=(2,3) [(1,2),(1,3)]=(1,2,3) [(1,3),(1,2)]=(1,3,2) commutator set = A3 true | agrees |
| grp.solvable.pair-abelian-quotients-of-s3-and-q8 | Q8 | #subgroups 6 all normal true orders with abelian quotient [ 2, 4, 4, 4, 8 ] Q8/Z C2 x C2 commutator set [ 1, 2 ] = Z(Q8) true; smallest abelian kernel contained in all: S3 true Q8 true | agrees |
| grp.solvable.eg-derived-subgroup-of-symmetric-groups | S_n' = A_n for n=1..7 | [ true, true, true, true, true, true, true ] [(a,b),(a,c)]=(a,b,c) for all distinct a,b,c in 1..5: true | agrees |
| grp.solvable.eg-derived-subgroup-of-symmetric-groups | A3'=1 A4'=V4 true [(1,2,3),(1,2,4)]=(1,2)(3,4) conj by (1,2,3) | (1,4)(2,3) by (1,3,2): (1,3)(2,4) A4^ab C3 | agrees |
| grp.solvable.eg-derived-subgroup-of-dihedral-groups |  | n=1 \|D_n\|=2 abelian true | agrees |
| grp.solvable.eg-derived-subgroup-of-dihedral-groups |  | n=2 \|D_n\|=4 abelian true | agrees |
| grp.solvable.eg-derived-subgroup-of-dihedral-groups |  | n=3 \|D_n'\|=3 =<r^2> true index 2 ab C2 [r,s]=r^2 true | agrees |
| grp.solvable.eg-derived-subgroup-of-dihedral-groups |  | n=4 \|D_n'\|=2 =<r^2> true index 4 ab C2 x C2 [r,s]=r^2 true | agrees |
| grp.solvable.eg-derived-subgroup-of-dihedral-groups |  | n=5 \|D_n'\|=5 =<r^2> true index 2 ab C2 [r,s]=r^2 true | agrees |
| grp.solvable.eg-derived-subgroup-of-dihedral-groups |  | n=6 \|D_n'\|=3 =<r^2> true index 4 ab C2 x C2 [r,s]=r^2 true | agrees |
| grp.solvable.eg-derived-subgroup-of-dihedral-groups |  | n=7 \|D_n'\|=7 =<r^2> true index 2 ab C2 [r,s]=r^2 true | agrees |
| grp.solvable.eg-derived-subgroup-of-dihedral-groups |  | n=8 \|D_n'\|=4 =<r^2> true index 4 ab C2 x C2 [r,s]=r^2 true | agrees |
| grp.solvable.eg-derived-subgroup-of-dihedral-groups |  | n=9 \|D_n'\|=9 =<r^2> true index 2 ab C2 [r,s]=r^2 true | agrees |
| grp.solvable.eg-derived-subgroup-of-dihedral-groups |  | n=10 \|D_n'\|=5 =<r^2> true index 4 ab C2 x C2 [r,s]=r^2 true | agrees |
| grp.solvable.eg-derived-subgroup-of-dihedral-groups |  | n=11 \|D_n'\|=11 =<r^2> true index 2 ab C2 [r,s]=r^2 true | agrees |
| grp.solvable.eg-derived-subgroup-of-dihedral-groups |  | n=12 \|D_n'\|=6 =<r^2> true index 4 ab C2 x C2 [r,s]=r^2 true | agrees |
| grp.solvable.eg-derived-subgroup-of-q8 |  | Q8'=Z true \|Q8'\|=2 ab C2 x C2 | agrees |
| grp.solvable.eg-counting-homomorphisms-to-abelian-groups | formulas for m=1..12 (S_n n<=5, D_n n<=8, Q8, A4, C_k k<=12, V4) | true D4->C2 4 Q8->C2 4 D5->C2 2 S5->C2 2 A4 onto C2: 0 | agrees |
| grp.solvable.false-derived-subgroup-is-set-of-commutators |  | p=2 #distinct u^v (commutators in G') = 36 of p^6=64 Omega a wedge? false rank Omega 4 max rank of a wedge 2 | agrees |
| grp.solvable.false-derived-subgroup-is-set-of-commutators |  | p=3 #distinct u^v (commutators in G') = 261 of p^6=729 Omega a wedge? false rank Omega 4 max rank of a wedge 2 | agrees |
| grp.solvable.false-derived-subgroup-is-set-of-commutators | model p=2 on 60 random elements | associative true inverse true [x,y]=(0,u^v) true | agrees |
| grp.solvable.false-derived-subgroup-of-subgroup-is-intersection |  | A3'=1 \|A3 cap S3'\|=3 A4'=V4 true A4 cap S4' = A4 true | agrees |
| grp.solvable.false-abelianisation-is-a-subgroup | Q8 #elements of order 2 1 Q8^ab C2 x C2; groups of order <=16 with no subgroup isomorphic to G^ab | [ [ 8, "Q8" ], [ 16, "Q16" ], [ 16, "C2 x Q8" ], [ 16, "(C4 x C2) : C2" ] ]; D4 subgroups of order 4 containing r^2: true {e,s,r^2,r^2s} is a V4 subgroup: C2 x C2 | agrees |
| grp.solvable.false-every-homomorphism-factors-through-abelianisation |  | (1,2,3) in S3' true | agrees |
| x.grp.solvable.derived-subgroup.01 |  | [ [ "C8", 1, 8, "C8", false, true, 1 ], [ "C4 x C2", 1, 8, "C4 x C2", false, true, 3 ], [ "D8", 2, 2, "C2 x C2", true, true, 5 ], [ "Q8", 2, 2, "C2 x C2", true, true, 1 ], [ "C2 x C2 x C2", 1, 8, "C2 x C2 x C2", false, true, 7 ] ] | agrees |
| x.grp.solvable.derived-subgroup.03 | (b) S3/A3 | A3 abelian true S3 abelian false; (c) groups of order <=64 with \|G'\|=2: 75, G' not central: 0 | agrees |
| x.grp.solvable.derived-subgroup.03 | (d) N normal => N' normal in G, failures over orders 1..48 | 0 | agrees |
| x.grp.solvable.derived-subgroup.04 |  | (a) S4->C6 2 (b) D6->C4 4 (c) A4->C6 3 (d) Q8xC3->C6 12 | agrees |
| x.grp.solvable.derived-subgroup.05 | \|G\|=12 G'=C3 = <a> true G^ab C4 bab^-1=a^-1 true b^2=(4,6)(5,7) b^3=(1,2)(4,7,6,5) [b,a]=a true IdGroup [ 12, 1 ] C3 | C4; groups of order <=12 with G'=C3 and G^ab=C4: [ [ 12, 1 ] ]; order-12 groups: [ [ "C3 : C4", "C3", "C4" ], [ "C12", "1", "C12" ], [ "A4", "C2 x C2", "C3" ], [ "D12", "C3", "C2 x C2" ], [ "C6 x C2", "1", "C6 x C2" ] ] | agrees |
| x.grp.solvable.derived-subgroup.06 |  | [a,b][c,d]=(1,3,2) [ac,bd]=() | agrees |
| x.grp.solvable.derived-subgroup.10 | A_n perfect n=5..8 | [ true, true, true, true ] [(a,b,d),(a,c,f)]=(a,b,c) for all 5-tuples of distinct points in 1..6: true A3'=1 A4'=V4 true 3-cycles in A4' false | agrees |
| x.grp.solvable.derived-subgroup.11 | (b) S3 | H=A3, H'=1 G'=3; (c) homs A5->S4: 1 SL(2,5)->S4: 1 derived series S4: [ 24, 12, 4, 1 ] | agrees |
| x.grp.solvable.derived-subgroup.11 | (a) H cap G' = 1 => H abelian, failures over orders 1..32 (subgroup classes) | 0 | agrees |
| x.grp.solvable.derived-subgroup.12 | \|GL(2,3)\|=48 G'=SL(2,3) true \|G'\|=24 G^ab C2 dtd^-1=t^-1 true [d,t]=t true [d,u]=u true <t,u>=SL true; GL(2,2) | S3 \|GL(2,2)'\|=3 SL(2,2)=GL(2,2) true | agrees |
| x.grp.solvable.derived-subgroup.13 | 2-generated groups of order <=64 with G'<=Z(G) | 128, failures (G'=<[x,y]> for a minimal generating pair, every element of G' a commutator): 0 | agrees |
| x.grp.solvable.derived-subgroup.15 | 3-generated (not 2-generated) groups of order <=64 with G'<=Z(G) | 81, with an element of G' not a commutator: 0 | agrees |
| x.grp.solvable.derived-subgroup.14 | (c) Dedekind groups of order <=8 | [ "1", "C2", "C3", "C4", "C2 x C2", "C5", "C6", "C7", "C8", "C4 x C2", "Q8", "C2 x C2 x C2" ] | agrees |
| x.grp.solvable.derived-subgroup.14 | conjecture sweep orders 1..64 | non-abelian Dedekind groups 8, without a Q8 subgroup 0; candidates D5,D6,A4,Dic3,D7 Dedekind? [ false, false, false, false, false ] aba^-1=(2,3)(4,5,6,7) A4: (1,2,3)(1,2)(3,4)(1,2,3)^-1=(1,4)(2,3); Q8xC4 Dedekind false Q8xC2 true Q8xC3 true | agrees |
| x.grp.solvable.derived-subgroup.09 | (b) G/Z abelian => exp(G') \| exp(G/Z), failures over orders 1..64 | 0 | agrees |
| x.grp.solvable.derived-subgroup.08 | N normal, N cap G' = 1 => N <= Z(G) and Z(G/N)=Z(G)/N, failures over orders 1..48 | 0; D4: Z(D4/Z(D4)) order 4 | agrees |
| x.grp.solvable.derived-subgroup.02 | [g,h]h = ghg^-1 for all g,h in S4 (lesson product) | true | agrees |
| x.grp.solvable.derived-subgroup.07 | line F | [b,a] = [a,b]^-1 for all a,b in S4 true; pairs with [b,a] <> [a,b]: 288 of 576; e.g. [(1,2),(1,2,3)]=(1,2,3) [(1,2,3),(1,2)]=(1,3,2) | agrees |
| grp.solvable.abelian-quotient-criterion / grp.solvable.derived-subgroup-functorial | groups of order 1..32 | G' not normal 0, (G/N abelian iff G' <= N) failures 0, H >= G' not normal or G/H not abelian 0, (G/N)' <> image of G' or H' not in G' 0 | agrees |
| grp.solvable.abelian-quotient-criterion | part 4 | (G x H)' = G' x H' for all G, H of order <= 8, failures 0 | agrees |

### Discrepancies

None found.

## 03-derived-series.md

Checked: 30 claims in 23 units. Not CAS-checkable: 15 units (definitions, proofs, `prove` and `explore` exercises, false statements whose witness is an infinite group, and exercises read and found to be arguments only). Not examined: 0 units. No discrepancy found in 30 claims.

Units without a check (3 definition, 1 exercise/find-flaw, 2 exercise/prove, 2 false-statement, 7 proof): `grp.solvable.derived-series`, `grp.solvable.solvable-group`, `grp.solvable.metabelian-group`, `grp.solvable.derived-series-functorial.proof-image-of-a-commutator`, `grp.solvable.derived-series-functorial.proof-characteristic-in-characteristic`, `grp.solvable.derived-series-descends-fastest.proof-induct-down-the-series`, `grp.solvable.solvable-equivalent-definitions.proof-derived-series-descends-fastest`, `grp.solvable.solvable-equivalent-definitions.proof-refine-abelian-factors-to-prime-order`, `grp.solvable.solvable-simple-is-prime-order.proof-derived-subgroup-is-normal`, `grp.solvable.solvable-simple-is-prime-order.proof-shortest-abelian-series`, `grp.solvable.false-solvable-has-series-with-cyclic-factors`, `grp.solvable.false-solvable-has-composition-series`, `x.grp.solvable.derived-series.09`, `x.grp.solvable.derived-series.12`, `x.grp.solvable.derived-series.13`.

Of these, false statements with an infinite witness (not CAS-checkable): `grp.solvable.false-solvable-has-series-with-cyclic-factors`, `grp.solvable.false-solvable-has-composition-series`.

Read and found to be arguments without a computation to check (counted as not CAS-checkable): `x.grp.solvable.derived-series.09` (exercise/find-flaw): read; argument only, about the infinite groups $\mathbb{Z}$ and $\mathbb{Z}/2 \times \mathbb{Z}$.

Not examined, though not excluded in principle: none.

| Unit | Claim (as computed) | GAP | Verdict |
|---|---|---|---|
| grp.solvable.pair-derived-series-of-s4-and-triangular-matrices |  | S4 derived series orders [ 24, 12, 4, 1 ] terms A4,V4 true factors [ "C2", "C3", "C2 x C2" ] S4/V4 S3 abelian false | agrees |
| grp.solvable.pair-derived-series-of-s4-and-triangular-matrices | B over F5 | \|B\|=80 B'=U true \|U\|=5 derived series orders [ 80, 5, 1 ] [diag(2,1),u_x]=u_x for all x true \|B/U\|=16 C4 x C4 | agrees |
| grp.solvable.eg-derived-series-of-s4 |  | series [ 24, 12, 4, 1 ] derived length 3 3-cycles all commutators true [(1,2,3),(1,2,4)]=(1,2)(3,4) t(1,2)(3,4)t^-1=(1,4)(2,3) t(1,4)(2,3)t^-1=(1,3)(2,4) | agrees |
| grp.solvable.eg-derived-series-of-dihedral-groups | derived lengths of D_n n=1..12 | [ 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2 ] | agrees |
| grp.solvable.eg-triangular-matrices-2x2 |  | q=3 \|B\|=12 B'=U true U abelian true DL(B)=2 every u in U a commutator true | agrees |
| grp.solvable.eg-triangular-matrices-2x2 |  | q=4 \|B\|=36 B'=U true U abelian true DL(B)=2 every u in U a commutator true | agrees |
| grp.solvable.eg-triangular-matrices-2x2 |  | q=5 \|B\|=80 B'=U true U abelian true DL(B)=2 every u in U a commutator true | agrees |
| grp.solvable.eg-triangular-matrices-2x2 |  | q=7 \|B\|=252 B'=U true U abelian true DL(B)=2 every u in U a commutator true | agrees |
| grp.solvable.eg-triangular-matrices-2x2 |  | q=8 \|B\|=392 B'=U true U abelian true DL(B)=2 every u in U a commutator true | agrees |
| grp.solvable.eg-triangular-matrices-2x2 |  | q=9 \|B\|=576 B'=U true U abelian true DL(B)=2 every u in U a commutator true | agrees |
| grp.solvable.eg-triangular-matrices-2x2 | q=2 | \|B\|=2 DL 1 B'=1 | agrees |
| grp.solvable.eg-derived-series-of-gl2-f3 | series orders [ 48, 24, 8, 2, 1 ] DL 4 terms | SL true Q true {±I} true #trace0 in SL 6 Q = tr0 u {±I} true i^2=j^2=(ij)^2=-I true ji=-ij true Q Q8 normal in G true #order 2,4 in Q [ 1, 6 ] [h,u]=u true trace [u,i] 0*Z(3) order-4 elements of SL form the class of i true [i,j]=-I true | agrees |
| grp.solvable.false-every-normal-series-has-abelian-factors |  | V4 normal in S4 true S4/V4 S3 (1,2,3) in V4 false | agrees |
| grp.solvable.false-derived-series-below-every-series |  | \|S3'\|=3 S4' in V4 false | agrees |
| x.grp.solvable.derived-series.01 | DL of C6,S3,D4,Q8,A4,S4 | [ 1, 2, 2, 2, 2, 3 ] | agrees |
| x.grp.solvable.derived-series.02 |  | (b) S3 DL 2 (c) A5 derived series orders [ 60 ] | agrees |
| x.grp.solvable.derived-series.03 | derived lengths of all groups of order p^3 | [ [ 2, [ 1, 1, 2, 2, 1 ] ], [ 3, [ 1, 1, 2, 2, 1 ] ], [ 5, [ 1, 1, 2, 2, 1 ] ], [ 7, [ 1, 1, 2, 2, 1 ] ] ] UT3(p) p=2,3,5: [ [ 8, 2 ], [ 27, 2 ], [ 125, 2 ] ] UT3(2)=D4 true Z/9 affine group: order 27 DL 2 max order 9 | agrees |
| x.grp.solvable.derived-series.04 |  | \|G\|=21 series [ 21, 7, 1 ] G'=T true g^-1=f_{4,0} true [g,t]=t true DL 2 | agrees |
| x.grp.solvable.derived-series.05 | (b) D4 > <r> > 1 abelian series | <r> normal true D4/<r> abelian true D4'=<r^2> true DL 2 | agrees |
| x.grp.solvable.derived-series.06 |  | K=[ (), (2,4), (1,3), (1,3)(2,4) ] \|K\|=4 <s> normal in K true <s> normal in D4 false rsr^-1=(1,3) (r^2 s=(1,3)) | agrees |
| x.grp.solvable.derived-series.06 | smallest solvable group with a subnormal non-normal subgroup (sweep 1..16) | [ 8, "D8" ] S3: (1,2,3)(1,2)(1,2,3)^-1=(2,3) | agrees |
| x.grp.solvable.derived-series.07 | groups of order <=48 with an abelian normal N, G/N abelian, not metabelian | 0 | agrees |
| x.grp.solvable.derived-series.08 |  | (G) D4/<r> 2 D4/D4' 4 \|<r>\| 4 \|D4'/D4''\| 2 | agrees |
| x.grp.solvable.derived-series.10 | DL(GxH) vs max for S4xD4, S3xC5, GL(2,3)xA4, S4xSL(2,3) | [ [ 3, 3 ], [ 2, 2 ], [ 4, 4 ], [ 3, 3 ] ] A5xC2 solvable false | agrees |
| x.grp.solvable.derived-series.11 | G' cyclic => subgroups of G' normal, failures over orders 1..64 | 0 A4: <(1,2)(3,4)> normal false | agrees |
| x.grp.solvable.derived-series.14 | h u_x h^-1 = u_{tx} and [h,u_x]=u_{(t-1)x} for all t<>0,1, x in GF(q), q=3,4,5,7 | true | agrees |
| x.grp.solvable.derived-series.15 | (a) DL B_n over GF(3), n=2..5 | [ 2, 3, 3, 4 ] over GF(4) n=2..4: [ 2, 3, 3 ] U_n over GF(3) n=2..6: [ 1, 2, 2, 3, 3 ] ceil(log2 n): [ 1, 2, 2, 3, 3 ]; (d) U_n over GF(2) n=2..8: [ 1, 2, 2, 3, 3, 3, 3 ] ceil(log2 n) [ 1, 2, 2, 3, 3, 3, 3 ]; nilpotency class of U_n(GF(3)) n=2..5: [ 1, 2, 3, 4 ] | agrees |
| grp.solvable.solvable-equivalent-definitions | (a) <=> (c) (one composition series from GAP), disagreements over orders 1..63 and 120 | 0 | agrees |
| grp.solvable.derived-series-functorial / grp.solvable.derived-series-descends-fastest | groups of order 1..24 | f(G^(i)) <> f(G)^(i) for quotient maps 0, H^(i) not in G^(i) (subgroup classes) 0, a chief, composition or abelian-factor lower central series with G^(i) not in G_i (solvable G) 0 | agrees |
| grp.solvable.solvable-simple-is-prime-order | simple groups of order 2..120 and 168 [n, solvable, n prime, perfect or abelian] with solvable <> n prime | [  ]; non-abelian ones [ [ 60, false, false, true ], [ 168, false, false, true ] ]; all perfect or abelian true | agrees |

### Discrepancies

None found.

## 04-closure-properties.md

Checked: 21 claims in 24 units. Not CAS-checkable: 12 units (definitions, proofs, `prove` and `explore` exercises, false statements whose witness is an infinite group, and exercises read and found to be arguments only). Not examined: 0 units. No discrepancy found in 21 claims.

Units without a check (1 exercise/fill-step, 1 exercise/order-lines, 2 exercise/prove, 1 false-statement, 7 proof): `grp.solvable.closure-properties.proof-derived-series-functorial`, `grp.solvable.closure-properties.proof-restrict-project-and-splice-a-series`, `grp.solvable.products-of-solvable-groups.proof-componentwise-commutators`, `grp.solvable.products-of-solvable-groups.proof-by-extensions`, `grp.solvable.solvable-radical.proof-largest-order`, `grp.solvable.solvable-residual.proof-chain-stabilises`, `grp.solvable.nonsolvable-section-criterion.proof-simple-sections`, `grp.solvable.false-infinite-group-has-solvable-radical`, `x.grp.solvable.closure-properties.03`, `x.grp.solvable.closure-properties.06`, `x.grp.solvable.closure-properties.07`, `x.grp.solvable.closure-properties.09`.

Of these, false statements with an infinite witness (not CAS-checkable): `grp.solvable.false-infinite-group-has-solvable-radical`.

Read and found to be arguments without a computation to check (counted as not CAS-checkable): `x.grp.solvable.closure-properties.03` (exercise/fill-step): read; argument only (the identity $f([x,y]) = [f(x), f(y)]$ is swept for quotient maps under `grp.solvable.derived-series-functorial`); `x.grp.solvable.closure-properties.09` (exercise/order-lines): read; argument only (the bound it proves is swept under `grp.solvable.closure-properties`).

Not examined, though not excluded in principle: none.

| Unit | Claim (as computed) | GAP | Verdict |
|---|---|---|---|
| grp.solvable.pair-series-inside-s4-and-f20 |  | D4=[ (), (2,4), (1,2)(3,4), (1,2,3,4), (1,3), (1,3)(2,4), (1,4,3,2), (1,4)(2,3) ] cap A4 = V4 true cut series orders [ 8, 4, 4, 1 ] images in S4/V4 orders [ 6, 3, 1, 1 ] | agrees |
| grp.solvable.pair-series-inside-s4-and-f20 | F20 | \|G\|=20 T normal true G/T C4 \|M\|=10 M = {x->±x+b} true chain orders [ 20, 10, 5, 1 ] powers of 2 mod 5: [ 2, 4, 3, 1 ] composition f_{a,b}(f_{c,d}) = f_{ac,ad+b} true | agrees |
| grp.solvable.eg-s4-from-v4-and-s3 |  | image of S4 on splittings S3 kernel = V4 true (1,2) on splittings (2,3) (2,3,4) (1,2,3) dl(S3)=2 dl(S4)=3 [(1,2),(1,3)]=(1,2,3) [(1,2,3),(1,2)(3,4)]=(1,3)(2,4) | agrees |
| grp.solvable.eg-affine-group-f20 | [m_a,t_b]=t_{(a-1)b} for all a,b | true G'=T true dl 2 C5 : C4 | agrees |
| grp.solvable.eg-sl2-f3-from-q8-and-c3 |  | \|SL\|=24 element orders [ [ 1, 1 ], [ 2, 1 ], [ 3, 8 ], [ 4, 6 ], [ 6, 8 ] ] #Sylow2 1 P=<i,j> is the Sylow 2 true i^2=j^2=-I true ji=-ij true Q8 ord c 3 ord [c,i] 4 G'=P true series [ 24, 8, 2, 1 ] dl 3 | agrees |
| grp.solvable.false-extension-of-abelian-is-abelian | (1,2)(1,3)=(1,3,2) (1,3)(1,2)=(1,2,3) non-abelian groups of order <6 | 0 | agrees |
| grp.solvable.false-derived-length-is-additive | witnesses (G, \|N\|) of order <=4 | [ [ 4, "C4", 2 ], [ 4, "C2 x C2", 2 ], [ 4, "C2 x C2", 2 ], [ 4, "C2 x C2", 2 ] ] C4: dl 1 | agrees |
| grp.solvable.false-join-of-solvable-subgroups-is-solvable | <H,K>=A5 true \|HK\| as a set 15 subgroups of order 15 in A5 | 0 | agrees |
| grp.solvable.false-infinite-product-of-solvable-is-solvable / x.grp.solvable.closure-properties.13 | [n, \|P_n\|, log2, dl, 2^n-1, nu_2((2^n)!)] | [ [ 1, 2, 1, 1, 1, 1 ], [ 2, 8, 3, 2, 3, 3 ], [ 3, 128, 7, 3, 7, 7 ], [ 4, 32768, 15, 4, 15, 15 ], [ 5, 2147483648, 31, 5, 31, 31 ] ] P2=D4 true P_n Sylow in S_{2^n} n=1..4 [ true, true, true, true ]; (d) p=3: Q_n order, dl, p-part of (p^n)!: [ [ 3, 1, 3 ], [ 81, 2, 81 ], [ 1594323, 3, 1594323 ] ] | agrees |
| x.grp.solvable.closure-properties.01 |  | dl D4 2 dl <r> 1 D4/<r^2> C2 x C2 dl 1 | agrees |
| x.grp.solvable.closure-properties.02 |  | (c) S4/V4 dl 2 (d) dl A4 2 dl S4 3 | agrees |
| x.grp.solvable.closure-properties.04 | pairs (G,N) with N cyclic normal, G/N=S3, \|G\|<=48 | 35, with dl(G)<>2: 0; S4: Aut(V4) S3 C_S4(V4)=V4 true; GL(2,3)/Q8 S3 dl GL(2,3) 4 Q8 normal true; S3xC2 dl 2 | agrees |
| x.grp.solvable.closure-properties.05 |  | R(S5) 1 S5^(inf)=A5 true R(S4xA5)=S4x1 true (S4xA5)^(inf)=1xA5 true derived series orders S4xA5 [ 1440, 720, 240, 60 ] | agrees |
| x.grp.solvable.closure-properties.08 | step (1) K=<(1,2,3,4,5)> normal in L=<H,K> | false L = A5 true HK a subgroup (\|HK\| = \|<H,K>\|) false L solvable false | agrees |
| x.grp.solvable.closure-properties.10 | nonsolvable groups of order 60,120,168,180,240 | 14; smallest index of a solvable subgroup in each: [ [ 5, 13 ], [ 7, 1 ] ]; (b) A4 index in A5 5 A4 solvable true | agrees |
| x.grp.solvable.closure-properties.11 / grp.solvable.solvable-radical | R(N)=R(G) cap N and R(G/R(G))=1 failures over the nonsolvable groups above | 0; <(1,2)(3,4)> normal in V4 true in S4 false | agrees |
| x.grp.solvable.closure-properties.12 | nonsolvable groups above in which every proper quotient has an abelian normal subgroup | 0; C2xA5 has one true solvable false A5 has one false | agrees |
| x.grp.solvable.closure-properties.14 | groups of order 2m, m odd, 2m<=238 | 309, not solvable: 0; reflection by left multiplication [sign, #2-cycles]: D5 [ -1, 5 ] D15 [ -1, 15 ] | agrees |
| x.grp.solvable.closure-properties.15 | nonsolvable groups above without a non-trivial perfect subgroup | 0; groups of order <=48 (all solvable) with one: 0 | agrees |
| grp.solvable.closure-properties | dl bounds for subgroups, quotients, extensions, failures over orders 1..32 | 0 | agrees |
| grp.solvable.products-of-solvable-groups / grp.solvable.solvable-residual / grp.solvable.nonsolvable-section-criterion | dl(G x H) <> max for \|G\|,\|H\| <= 8 | 0; HK not a subgroup of the right order or dl(HK) > dl(H)+dl(K) (H subgroup class, K normal, \|G\| <= 20): 0; groups of order <= 24 and non-solvable groups of order 60, 120 where G^(inf) is not perfect, not the least normal N with G/N solvable, misses a perfect subgroup, or (solvable iff composition factors of prime order) fails: 0 | agrees |

### Discrepancies

None found.

## 05-orders-and-symmetric-groups.md

Checked: 33 claims in 34 units. Not CAS-checkable: 16 units (definitions, proofs, `prove` and `explore` exercises, false statements whose witness is an infinite group, and exercises read and found to be arguments only). Not examined: 0 units. No discrepancy found in 33 claims.

Units without a check (1 exercise/fill-step, 2 exercise/prove, 1 false-statement, 12 proof): `grp.solvable.p-groups-solvable.proof-induct-through-the-centre`, `grp.solvable.p-groups-solvable.proof-chain-of-normal-subgroups-of-every-order`, `grp.solvable.orders-pq-p2q-pqr-solvable.proof-normal-sylow-and-small-quotient`, `grp.solvable.solvable-orders-reduce-to-simple.proof-induct-on-the-order`, `grp.solvable.order-below-60-solvable.proof-composition-factors-have-smaller-order`, `grp.solvable.order-below-60-solvable.proof-minimal-counterexample-is-simple`, `grp.solvable.an-perfect.proof-three-cycle-identity`, `grp.solvable.sn-not-solvable.proof-derived-series-stalls-at-an`, `grp.solvable.sn-not-solvable.proof-an-is-a-simple-composition-factor`, `grp.solvable.sn-not-solvable.proof-three-cycles-survive-abelian-quotients`, `grp.solvable.smallest-nonsolvable-group.proof-reduce-to-a-simple-group-of-order-60`, `grp.solvable.odd-order-equivalent-forms.proof-apply-the-reduction`, `grp.solvable.false-infinite-p-group-is-solvable`, `x.grp.solvable.orders-and-symmetric-groups.02`, `x.grp.solvable.orders-and-symmetric-groups.09`, `x.grp.solvable.orders-and-symmetric-groups.14`.

Of these, false statements with an infinite witness (not CAS-checkable): `grp.solvable.false-infinite-p-group-is-solvable`.

Read and found to be arguments without a computation to check (counted as not CAS-checkable): `x.grp.solvable.orders-and-symmetric-groups.09` (exercise/fill-step): read; argument only (the facts it uses are printed under `grp.solvable.smallest-nonsolvable-group` and `grp.solvable.solvable-orders-reduce-to-simple`).

Not examined, though not excluded in principle: none.

| Unit | Claim (as computed) | GAP | Verdict |
|---|---|---|---|
| grp.solvable.pair-groups-of-order-20-and-42 | n_5 over all groups of order 20 | [ 1, 1, 1, 1, 1 ] all solvable true; F20: elements of order 5 = nonidentity translations true orders of the maps with a<>1 [ 2, 4 ] G/T C4 | agrees |
| grp.solvable.pair-groups-of-order-20-and-42 | order 42 | n_7 [ 1, 1, 1, 1, 1, 1 ] all solvable true series orders G>M>P>1 exist (n_3 of G/P = 1) true; affine F7: \|G\|=42 order-7 elements = translations true G/T C6 powers of 3 mod 7 [ 3, 2, 6, 4, 5, 1 ]; A5: n_5 6 | agrees |
| grp.solvable.order-below-60-solvable | orders in 1..59 with a non-solvable group | [  ] | agrees |
| grp.solvable.smallest-nonsolvable-group | non-solvable groups of order 60 | [ "A5" ]; orders n<200 with a non-solvable group (library filter): [ 60, 120, 168, 180 ] | agrees |
| grp.solvable.p-groups-solvable / grp.solvable.orders-pq-p2q-pqr-solvable / grp.solvable.burnside-paqb | orders n<=200 with at most two prime divisors or square-free with three, having a non-solvable group | 0 | agrees |
| grp.solvable.an-perfect | (a b c) = [(a b d),(a c e)] for all 5-tuples of distinct points in 1..7 | true A_n perfect n=5..9 [ true, true, true, true, true ] S_n'=A_n n=5..9 [ true, true, true, true, true ] | agrees |
| grp.solvable.sn-not-solvable | dl S_n n=1..8 | [ 0, 1, 2, 3, "none", "none", "none", "none" ] A_n n=1..8 solvable: [ true, true, true, true, false, false, false, false ]; SL(2,2)', SL(2,3)' orders: 3 8 SL(2,q) perfect q=4,5,7,8,9: [ true, true, true, true, true ] | agrees |
| grp.solvable.eg-derived-series-of-s5 |  | orders [ 120, 60 ] [(1,2,4),(1,3,5)]=(1,2,3) #3-cycles in one class 20 | agrees |
| grp.solvable.eg-orders-below-60-by-shape |  | [ [ "p^n", 25, [ 2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23, 25, 27, 29, 31, 32, 37, 41, 43, 47, 49, 53, 59 ] ], [ "pq", 17, [ 6, 10, 14, 15, 21, 22, 26, 33, 34, 35, 38, 39, 46, 51, 55, 57, 58 ] ], [ "p^2q", 8, [ 12, 18, 20, 28, 44, 45, 50, 52 ] ], [ "pqr", 2, [ 30, 42 ] ], [ "other", 6, [ 24, 36, 40, 48, 54, 56 ] ] ] orders <60 with 3 distinct primes [ 30, 42 ] first n>=1 not p^aq^b nor pqr: 60 | agrees |
| grp.solvable.false-three-primes-always-solvable |  | A5 class sizes [ 1, 12, 12, 15, 20 ] dl A5 none | agrees |
| grp.solvable.false-three-cycle-argument-with-four-points |  | #3-cycles in A4 8 commutators of pairs of 3-cycles [ [ true, 64 ] ] set = V4 true [(1,2,4),(1,3,4)]=(1,4)(2,3) | agrees |
| grp.solvable.false-solvable-proper-subgroups-imply-solvable |  | #subgroups of A5 59 orders [ 1, 2, 3, 4, 5, 6, 10, 12, 60 ] proper all solvable true | agrees |
| grp.solvable.false-nonsolvable-contains-a5 |  | \|GL(3,2)\|=168 class sizes [ 1, 21, 24, 24, 42, 56 ] simple true normal closures all G true perfect true 168 mod 5 = 3 | agrees |
| grp.solvable.false-reduction-without-divisor-closure | divisors of 60 mod 13 | [ 1, 2, 3, 4, 5, 6, 10, 12, 2, 7, 4, 8 ] n_13 over all groups of order 780: [ 1 ] #groups of order 780: 53 non-solvable ones: [ "C13 x A5" ] simple ones: 0 | agrees |
| grp.solvable.false-every-simple-group-has-even-order | C3 simple true; odd orders <= 2000 (library) with a non-solvable group | none checked here (see Ex 11 sweep) | agrees |
| x.grp.solvable.orders-and-symmetric-groups.01 |  | [ [ 1, [ 1 ], 0 ], [ 2, [ 2, 1 ], 1 ], [ 3, [ 6, 3, 1 ], 2 ], [ 4, [ 24, 12, 4, 1 ], 3 ], [ 5, [ 120, 60 ], "none" ], [ 6, [ 720, 360 ], "none" ] ] | agrees |
| x.grp.solvable.orders-and-symmetric-groups.03 | non-solvable groups of order 100, 120, 180, 1000 | [ 0, 3, 1, 0 ] n_5 values order 100, 1000: [ 1 ] [ 1 ] A5xC3 solvable false | agrees |
| x.grp.solvable.orders-and-symmetric-groups.04 | [(1,2,3),(1,2,4)]=(1,2)(3,4) [(1,2,3),(1,5)(2,4)]=(1,2,3,4,5) every element of A5 a commutator of A5 | true | agrees |
| x.grp.solvable.orders-and-symmetric-groups.05 |  | S4 n_2 3 n_3 4 Sylow 2 D8 | agrees |
| x.grp.solvable.orders-and-symmetric-groups.06 | n_5 order 40 [ 1 ] n_3 order 54 [ 1 ] order 56 | every group has a normal Sylow 7 or a normal Sylow 2: true n_7 values [ 1, 8 ] | agrees |
| x.grp.solvable.orders-and-symmetric-groups.07 | n_p sets | 24 [ 1, 3 ] 36 [ 1, 4 ] 48 [ 1, 3 ] groups with n_p>1: 42, kernel of the action on the Sylow p-subgroups a p-group in each: true S4 kernel = V4 true C3xA4: n_3 4 kernel order 3 | agrees |
| x.grp.solvable.orders-and-symmetric-groups.08 | groups of order p^2q^2 for (p,q) in (2,5),(2,7),(3,5),(2,11),(3,7) with n_q<>1 | 0; order 100 n_2 values [ 1, 5, 25 ]; order 36 n_3 values [ 1, 4 ] | agrees |
| x.grp.solvable.orders-and-symmetric-groups.10 | A5xC2 centre 2 Z(S5) 1 #involutions A5xC2 31 SL(2,5) | centre 2 #involutions 1 non-solvable groups of order 120 in the library: [ "SL(2,5)", "S5", "C2 x A5" ] | agrees |
| x.grp.solvable.orders-and-symmetric-groups.11 | groups of order 2m, m odd, 2m<=398 | 599, without a normal subgroup of index 2: 0; non-solvable groups of order 210: 0 of odd order <= 999 (library filter): 0 | agrees |
| x.grp.solvable.orders-and-symmetric-groups.12 | (a) true (b) A5 solvable false (c) #subgroups of S5 156 orders >24 | [ 60, 120 ] max order of a solvable subgroup of S5 24 (d) S4xS2 in S6 order 48 solvable true max solvable subgroup order in S6 72 | agrees |
| x.grp.solvable.orders-and-symmetric-groups.13 |  | \|SL(2,5)\|=120 Z={±I} true perfect true proper subgroups solvable true radical = Z true G/Z = A5 true | agrees |
| x.grp.solvable.orders-and-symmetric-groups.15 |  | see smallest-nonsolvable line; GL(3,2) order 168 simple true non-abelian simple orders <= 200 [ 60, 168 ] | agrees |
| x.grp.solvable.orders-and-symmetric-groups.16 | simple groups of order 120 | 0 orders of the composition factors of the non-solvable groups of order 120: [ [ 60, 2 ], [ 2, 60 ], [ 60, 2 ] ] A6 index of a subgroup of order 120 [  ] | agrees |
| x.grp.solvable.orders-and-symmetric-groups.17 | non-solvable groups of order 63,66,88,96,150,156,165,168 | [ 0, 0, 0, 0, 0, 0, 0, 1 ] n_11 order 88 [ 1 ] n_13 order 156 [ 1 ] n_2 order 96 [ 1, 3 ] n_7 order 168 [ 1, 8 ] | agrees |
| x.grp.solvable.orders-and-symmetric-groups.18 |  | S4 class of (1,2,3) 8 Sylow2 = <(1,2,3,4),(1,3)> centre Group( [ (1,3)(2,4) ] ) class of (1,3)(2,4) 3 A5 class sizes [ 1, 12, 12, 15, 20 ] | agrees |
| x.grp.solvable.orders-and-symmetric-groups.18 | (a) sweep orders <=200 with two prime divisors, both choices of q | failures 0 | agrees |
| grp.solvable.solvable-orders-reduce-to-simple | n <= 200 with a non-solvable group [ 60, 120, 168, 180 ], with a non-abelian simple group [ 60, 168 ]; S = divisors of N, N <= 200 | (1) <> (2) for 0 N; S = {1..m}, m <= 200: (1) <> (2) for 0 m | agrees |
| grp.solvable.feit-thompson / grp.solvable.odd-order-equivalent-forms | odd orders <= 999 (except 729) with a non-solvable group | [  ]; non-abelian simple groups of order <= 200: even order and an involution [ [ [ 60, true, true ] ], [ [ 168, true, true ] ] ] | agrees |

### Discrepancies

None found.

## 06-minimal-normal-and-maximal-subgroups.md

Checked: 33 claims in 35 units. Not CAS-checkable: 15 units (definitions, proofs, `prove` and `explore` exercises, false statements whose witness is an infinite group, and exercises read and found to be arguments only). Not examined: 0 units. No discrepancy found in 33 claims.

Units without a check (1 exercise/fill-step, 1 exercise/prove, 2 false-statement, 11 proof): `grp.solvable.abelian-minimal-normal-prime-exponent.proof-elements-of-order-dividing-p`, `grp.solvable.abelian-minimal-normal-prime-exponent.proof-pth-powers-form-a-proper-subgroup`, `grp.solvable.minimal-normal-elementary-abelian.proof-characteristic-subgroups-of-the-minimal-normal`, `grp.solvable.minimal-normal-elementary-abelian.proof-product-of-simple-groups`, `grp.solvable.nontrivial-normal-p-subgroup.proof-smallest-normal-subgroup-and-last-derived-term`, `grp.solvable.minimal-normal-irreducible-action.proof-invariant-subspaces-are-normal-subgroups`, `grp.solvable.chief-factors-elementary-abelian.proof-chief-factors-are-minimal-normal`, `grp.solvable.maximal-normal-prime-index.proof-simple-solvable-quotient`, `grp.solvable.maximal-subgroup-complements-minimal-normal.proof-intersection-is-normal`, `grp.solvable.maximal-subgroup-prime-power-index.proof-induct-through-a-minimal-normal-subgroup`, `grp.solvable.maximal-subgroup-prime-power-index.proof-pass-to-the-core`, `grp.solvable.false-infinite-abelian-minimal-normal-is-elementary`, `grp.solvable.false-solvable-group-has-normal-subgroup-of-prime-index`, `x.grp.solvable.minimal-normal-and-maximal-subgroups.08`, `x.grp.solvable.minimal-normal-and-maximal-subgroups.15`.

Of these, false statements with an infinite witness (not CAS-checkable): `grp.solvable.false-infinite-abelian-minimal-normal-is-elementary`, `grp.solvable.false-solvable-group-has-normal-subgroup-of-prime-index`.

Read and found to be arguments without a computation to check (counted as not CAS-checkable): `x.grp.solvable.minimal-normal-and-maximal-subgroups.08` (exercise/fill-step): read; argument only.

Not examined, though not excluded in principle: none.

| Unit | Claim (as computed) | GAP | Verdict |
|---|---|---|---|
| grp.solvable.pair-v4-in-s4-and-c7-in-affine-group |  | minimal normal subgroups of S4 [ 4 ] (1,3)u(1,3)^-1=(1,4)(2,3) (1,2)v(1,2)^-1=(1,4)(2,3) uv=(1,4)(2,3) S3=Stab(4) maximal true S3 cap V4 1 subgroups of order 12: 1 | agrees |
| grp.solvable.pair-v4-in-s4-and-c7-in-affine-group | F7 | \|G\|=42 T minimal normal true conj (ax+b) t_c (ax+b)^-1 = t_{ac} true \|G_0\|=6 cyclic gen m_3 true G_0 cap T 1 7 point stabilisers distinct, pairwise trivial intersection true | agrees |
| grp.solvable.minimal-normal-elementary-abelian / grp.solvable.abelian-minimal-normal-prime-exponent | minimal normal subgroups not elementary abelian, solvable groups of order <=48 | 0 | agrees |
| grp.solvable.maximal-subgroup-prime-power-index / grp.solvable.maximal-subgroup-complements-minimal-normal | over all maximal subgroups (one per class) of groups of order <=32 | non-prime-power index 0, a minimal normal subgroup of G/core(M) of order <> [G:M] 0, M missing a minimal normal N but M cap N <> 1 or [G:M] <> \|N\| 0 | agrees |
| grp.solvable.chief-factors-elementary-abelian / grp.solvable.maximal-normal-prime-index | failures over solvable groups of orders 2..48 (one chief series each; normal subgroup of prime index) | 0 A5: chief factors [ 2, 60 ] | agrees |
| grp.solvable.eg-minimal-normal-subgroups-of-s4-and-a4 |  | normal subgroup orders A4 [ 12, 4, 1 ] S4 [ 24, 12, 4, 1 ] (1,2,3)u(1,2,3)^-1=(1,4)(2,3) (1,2,3)w(1,2,3)^-1=(1,3)(2,4) (1,2,3)v(1,2,3)^-1=(1,2)(3,4) C_S4(V4)=V4 true C_A4(V4)=V4 true image S4 -> Aut(V4) 6 image A4 3 A4 subgroups of order 6 0 n_2(S4) 3 | agrees |
| grp.solvable.eg-maximal-subgroups-of-s4 | #subgroups 30 maximal | [ [ [ 2, "A4" ], 1 ], [ [ 3, "D8" ], 3 ], [ [ 4, "S3" ], 4 ] ] those missing V4: [ [ 4, 4 ] ] subgroups of order 12: 1 orders-4 subgroups each in a D4 true | agrees |
| grp.solvable.eg-maximal-subgroups-of-affine-group-of-order-42 | maximal | [ [ [ 2, true, "C7 : C3" ], 1 ], [ [ 3, true, "D14" ], 1 ], [ [ 7, false, "C6" ], 7 ] ] index-7 ones = point stabilisers true normal series with cyclic factors G > G21 > T > 1: orders [ 1, 7, 21, 42 ] | agrees |
| grp.solvable.eg-maximal-subgroups-of-a5 | #subgroups 59 #maximal 21 classes [index, size of class, structure] | [ [ 10, 10, "S3" ], [ 5, 5, "A4" ], [ 6, 6, "D10" ] ] order-6 ones are setwise stabilisers of pairs true | agrees |
| grp.solvable.false-minimal-normal-subgroup-is-cyclic | A4 minimal normal [ "C2 x C2" ] smallest solvable group with a minimal normal subgroup of non-prime order (sweep 1..12) | [ 12, "A4" ]; groups of order <=48 with a minimal normal subgroup of order 4 and 12 not dividing \|G\|: 0 | agrees |
| grp.solvable.false-minimal-normal-subgroup-is-abelian | S5 normal subgroup orders [ 120, 60, 1 ] Z(S5) 1 least order with a non-abelian minimal normal subgroup (sweep 1..60) | [ 60, "A5" ] | agrees |
| grp.solvable.false-maximal-subgroup-has-prime-index |  | A4 maximal [index, structure] [ [ [ 3, "C2 x C2" ], 1 ], [ [ 4, "C3" ], 4 ] ] smallest solvable group with a maximal subgroup of non-prime index (sweep 1..12): [ 12, "A4" ] | agrees |
| grp.solvable.false-prime-power-indices-imply-solvable |  | \|GL(3,2)\|=168 faithful on 7 vectors true #subgroups 179 maximal classes [index, number, solvable] [ [ 7, 7, true ], [ 7, 7, true ], [ 8, 8, true ] ] normal subgroups [ 1, 168 ] perfect true n_7 8 | agrees |
| grp.solvable.false-complement-theorem-without-abelian |  | M cap A5 = A4 true \|M A5\| 120 index 5 (1,2,3,4,5) A4 (1,2,3,4,5)^-1 = Stab(1) true | agrees |
| grp.solvable.false-solvable-has-normal-sylow-subgroup | S4 n_2, n_3 3 4 smallest solvable group without a normal Sylow subgroup (sweep 2..24) | [ 24, "S4" ] | agrees |
| x.grp.solvable.minimal-normal-and-maximal-subgroups.01 |  | minimal normal subgroups D4 [ 2 ] Q8 [ 2 ] C6 [ 2, 3 ] D6 [ [ 2, true ], [ 3, true ] ] Z(D6)=<r^3> true | agrees |
| x.grp.solvable.minimal-normal-and-maximal-subgroups.02 |  | D5 maximal [index,size] [ [ 2, 1 ], [ 5, 5 ] ] D6 maximal [ [ [ 2, "C6" ], 1 ], [ [ 2, "S3" ], 2 ], [ [ 3, "C2 x C2" ], 3 ] ] D6 index-2 ones are <r>,<r^2,s>,<r^2,rs> true index-3 ones {e,r^3,r^i s,r^{i+3} s} true | agrees |
| x.grp.solvable.minimal-normal-and-maximal-subgroups.03 |  | (a) abelian groups <=48 with a minimal normal subgroup of non-prime order 0 (b) C6 minimal normal orders [ 2, 3 ] (c) Z(S3) 1 (d) solvable groups 2..32 without a non-trivial abelian normal subgroup 0 | agrees |
| x.grp.solvable.minimal-normal-and-maximal-subgroups.04 | (c) orders in A5 of (1,2)(3,4),(1,2,3),(1,2,3,4,5) | [ 2, 3, 5 ] (1,2)(3,4)(2,3)(4,5)=(1,2,4,5,3) A5 minimal normal in S5 true | agrees |
| x.grp.solvable.minimal-normal-and-maximal-subgroups.05 | normal subgroups of order p (p smallest prime of \|G\|) not central, orders 2..48 | 0 S3: A3 central false | agrees |
| x.grp.solvable.minimal-normal-and-maximal-subgroups.09 | S4, M=Stab(4) | core 1 MV4=S4 true M cap V4 1 C(V4)=V4 true #minimal normal 1; AGL(1,7) with G_0: core 1 C(T)=T true #minimal normal 1 | agrees |
| x.grp.solvable.minimal-normal-and-maximal-subgroups.09 | sweep | core-free maximal M in groups of order <=32, failures of (a)-(c): 0 | agrees |
| x.grp.solvable.minimal-normal-and-maximal-subgroups.10 |  | S6, A6 2-transitive true true primitive true true AGL(1,5) primitive on 5 points true solvable true; solvable primitive groups of degree 2..30 of non-prime-power degree: 0 | agrees |
| x.grp.solvable.minimal-normal-and-maximal-subgroups.11 |  | C e1,e2,e3 = [ true, true, true ] orbit of e1 under C has 7 vectors, C^7=I true C(e1+e2+e3)=e1+e3 true \|G\|=56 solvable true T normal true minimal normal subgroups [ 8 ] T among them true | agrees |
| x.grp.solvable.minimal-normal-and-maximal-subgroups.12 |  | S4 [ [ [ 24, 12, 4, 1 ], [ "C2", "C3", "C2 x C2" ] ] ] AGL(1,7) [ [ [ 42, 14, 7, 1 ], [ "C3", "C2", "C7" ] ], [ [ 42, 21, 7, 1 ], [ "C2", "C3", "C7" ] ] ] SL(2,3) [ [ [ 24, 8, 2, 1 ], [ "C3", "C2 x C2", "C2" ] ] ] c i c^-1 = true | agrees |
| x.grp.solvable.minimal-normal-and-maximal-subgroups.13 | sweep groups of order <=32 | (a) normal maximal of non-prime index 0 (c) failures 0 (d) failures 0 (e') M normal <=> G' <= M failures 0; (b) S3 <(1,2)> normal false (1,3)(1,2)(1,3)=(2,3) (e) Stab(4) contains S4' false | agrees |
| x.grp.solvable.minimal-normal-and-maximal-subgroups.14 | [p, indices of maximal subgroups, count, p+omega(p-1)] | [ [ 3, [ [ 2, 1 ], [ 3, 3 ] ], 4, 4 ], [ 5, [ [ 2, 1 ], [ 5, 5 ] ], 6, 6 ], [ 7, [ [ 2, 1 ], [ 3, 1 ], [ 7, 7 ] ], 9, 9 ], [ 11, [ [ 2, 1 ], [ 5, 1 ], [ 11, 11 ] ], 13, 13 ], [ 13, [ [ 2, 1 ], [ 3, 1 ], [ 13, 13 ] ], 15, 15 ] ] p=2: \|G_2\|=2 #maximal 1 | agrees |
| x.grp.solvable.minimal-normal-and-maximal-subgroups.16 |  | SL(2,3) maximal [index, structure] [ [ [ 3, "Q8" ], 1 ], [ [ 4, "C6" ], 4 ] ] element orders [ [ 1, 1 ], [ 2, 1 ], [ 3, 8 ], [ 4, 6 ], [ 6, 8 ] ] minimal normal [ 2 ] subgroups of order 12 0 SL/Z maximal indices [ [ 3, 1 ], [ 4, 4 ] ] | agrees |
| x.grp.solvable.minimal-normal-and-maximal-subgroups.17 | (c) minimal normal N of order >= p^2 with [G:C_G(N)] a power of p (incl. 1), orders 2..48 | 0 (b) p-groups <=64 with a minimal normal subgroup not of order p or not central: 0 A4: [A4:C(V4)] 3 | agrees |
| x.grp.solvable.minimal-normal-and-maximal-subgroups.18 | groups 2..32, minimal normal N | 'in every maximal' and 'has a complement' both or neither: 0; Q8: {±1} in every maximal true; S4: V4 not in Stab(4) true | agrees |
| x.grp.solvable.minimal-normal-and-maximal-subgroups.06 |  | A5 minimal normal in S5 true M = Stab(5) maximal true M cap A5 = A4 true normal in A5 false [G:M] 5 \|N\| 60 | agrees |
| x.grp.solvable.minimal-normal-and-maximal-subgroups.07 | line D | C6' order 1 maximal normal subgroup orders of C6 [ 2, 3 ] | agrees |
| grp.solvable.nontrivial-normal-p-subgroup / grp.solvable.minimal-normal-irreducible-action | solvable groups of order 2..32 | G^(dl-1) not non-trivial abelian normal 0; elementary abelian normal N with (G acts irreducibly on N) <> (N minimal normal) 0 | agrees |

### Discrepancies

None found.

## 07-schur-zassenhaus.md

Checked: 42 claims in 29 units. Not CAS-checkable: 12 units (definitions, proofs, `prove` and `explore` exercises, false statements whose witness is an infinite group, and exercises read and found to be arguments only). Not examined: 0 units. No discrepancy found in 42 claims.

Units without a check (1 definition, 1 exercise/fill-step, 3 exercise/prove, 7 proof): `grp.solvable.hall-subgroup`, `grp.solvable.complement-of-normal-hall-subgroup-by-order.proof-squeeze-the-intersection`, `grp.solvable.normal-hall-subgroup-unique.proof-orders-in-the-quotient`, `grp.solvable.hall-subgroups-in-normal-subgroups-and-quotients.proof-the-index-divides-the-index`, `grp.solvable.schur-zassenhaus-abelian-case.proof-average-a-section`, `grp.solvable.schur-zassenhaus-abelian-case.proof-act-on-classes-of-transversals`, `grp.solvable.schur-zassenhaus.proof-reduce-to-abelian-by-frattini-argument`, `grp.solvable.schur-zassenhaus-conjugacy.proof-reduce-to-abelian-or-to-sylow`, `x.grp.solvable.schur-zassenhaus.07`, `x.grp.solvable.schur-zassenhaus.12`, `x.grp.solvable.schur-zassenhaus.13`, `x.grp.solvable.schur-zassenhaus.16`.

Read and found to be arguments without a computation to check (counted as not CAS-checkable): `x.grp.solvable.schur-zassenhaus.12` (exercise/fill-step): read; argument only (Dedekind's law).

Not examined, though not excluded in principle: none.

| Unit | Claim (as computed) | GAP | Verdict |
|---|---|---|---|
| grp.solvable.pair-complements-in-d5-and-a4 | D5 | #complements 5 = <r^i s> true r(r^i s)r^-1 = r^{i+2}s true classes 1 elements of N fixing <s>: 1 | agrees |
| grp.solvable.pair-complements-in-d5-and-a4 | A4 | #complements 4 = point stabilisers true Stab(4)=<(1,2,3)> true Stab(3)=<(1,2,4)> true Stab(2)=<(1,3,4)> true Stab(1)=<(2,3,4)> true images of 4 under V [ 4, 3, 2, 1 ] C_V(H)=1 1 C_N(H) in D5 1 | agrees |
| grp.solvable.schur-zassenhaus / grp.solvable.schur-zassenhaus-conjugacy / grp.solvable.normal-hall-subgroup-unique / x.grp.solvable.schur-zassenhaus.06 |  | groups of non-prime-power order 2..48, 232 proper non-trivial normal Hall subgroups; not exactly one class of complements 0, #complements <> [N:C_N(H)] 0, #complements not dividing \|N\| 0, another subgroup of the same order 0, N_G(H) <> H C_N(H) 0 | agrees |
| grp.solvable.hall-subgroups-in-normal-subgroups-and-quotients | failures (Hall H, normal K: H cap K Hall in K, HK/K Hall in G/K), groups of order <=40 | 0 | agrees |
| grp.solvable.eg-normal-hall-subgroups-of-small-groups | [\|N\|, #complements, #classes] S3 [ [ 3, 3, 1 ] ] A4 [ [ 4, 4, 1 ] ] S4 [  ] S4 | complements of V4 4 of A4 6 | agrees |
| grp.solvable.eg-normal-hall-subgroups-of-small-groups | D3 | [k, #complements, #classes] computed [ [ 3, 3, 1 ] ] predicted k [ 3 ] rotation subgroups true | agrees |
| grp.solvable.eg-normal-hall-subgroups-of-small-groups | D4 | [k, #complements, #classes] computed [  ] predicted k [  ] rotation subgroups true | agrees |
| grp.solvable.eg-normal-hall-subgroups-of-small-groups | D5 | [k, #complements, #classes] computed [ [ 5, 5, 1 ] ] predicted k [ 5 ] rotation subgroups true | agrees |
| grp.solvable.eg-normal-hall-subgroups-of-small-groups | D6 | [k, #complements, #classes] computed [ [ 3, 3, 1 ] ] predicted k [ 3 ] rotation subgroups true | agrees |
| grp.solvable.eg-normal-hall-subgroups-of-small-groups | D7 | [k, #complements, #classes] computed [ [ 7, 7, 1 ] ] predicted k [ 7 ] rotation subgroups true | agrees |
| grp.solvable.eg-normal-hall-subgroups-of-small-groups | D8 | [k, #complements, #classes] computed [  ] predicted k [  ] rotation subgroups true | agrees |
| grp.solvable.eg-normal-hall-subgroups-of-small-groups | D9 | [k, #complements, #classes] computed [ [ 9, 9, 1 ] ] predicted k [ 9 ] rotation subgroups true | agrees |
| grp.solvable.eg-normal-hall-subgroups-of-small-groups | D10 | [k, #complements, #classes] computed [ [ 5, 5, 1 ] ] predicted k [ 5 ] rotation subgroups true | agrees |
| grp.solvable.eg-normal-hall-subgroups-of-small-groups | D11 | [k, #complements, #classes] computed [ [ 11, 11, 1 ] ] predicted k [ 11 ] rotation subgroups true | agrees |
| grp.solvable.eg-normal-hall-subgroups-of-small-groups | D12 | [k, #complements, #classes] computed [ [ 3, 3, 1 ] ] predicted k [ 3 ] rotation subgroups true | agrees |
| grp.solvable.eg-normal-hall-subgroups-of-small-groups | D13 | [k, #complements, #classes] computed [ [ 13, 13, 1 ] ] predicted k [ 13 ] rotation subgroups true | agrees |
| grp.solvable.eg-normal-hall-subgroups-of-small-groups | D14 | [k, #complements, #classes] computed [ [ 7, 7, 1 ] ] predicted k [ 7 ] rotation subgroups true | agrees |
| grp.solvable.eg-normal-hall-subgroups-of-small-groups | D15 | [k, #complements, #classes] computed [ [ 3, 3, 1 ], [ 5, 5, 1 ], [ 15, 15, 1 ] ] predicted k [ 3, 5, 15 ] rotation subgroups true | agrees |
| grp.solvable.eg-averaging-a-section-in-a4 |  | aV [ (2,4,3), (1,2,3), (1,3,4), (1,4,2) ] a^2V [ (2,3,4), (1,2,4), (1,3,2), (1,4,3) ] cos of s(x),s(x^2) [ 1, 2 ] s(x)^2=(1,3,2) f(x,x),f(x,x2),f(x2,x),f(x2,x2) = [ (1,4)(2,3), (1,3)(2,4), (1,4)(2,3), (1,3)(2,4) ] d = [ (), (1,2)(3,4), (1,2)(3,4) ] x.u(x) = (1,4)(2,3) (*) all x,y,z true Step 4 true Step 5 true | agrees |
| grp.solvable.eg-averaging-a-section-in-a4 |  | corrected section t = [ (), (2,4,3), (2,3,4) ] t(x)^2=t(x^2) true t(x)t(x^2)=e true image = Stab(1) true | agrees |
| grp.solvable.eg-averaging-a-section-in-a4 |  | c = [ (), (1,2)(3,4), (1,3)(2,4) ] w = (1,4)(2,3) v H v^-1 = K true cosets of h,k agree [ [ 0, 0 ], [ 1, 1 ], [ 2, 2 ] ] | agrees |
| grp.solvable.eg-averaging-a-section-in-a4 | Proof B | #transversals 64 class sizes [ 16, 16, 16, 16 ] stabilisers [ 3, 3, 3, 3 ] = the 4 subgroups of order 3 true delta(nS,S)=n^3 true | agrees |
| grp.solvable.eg-sl2-f3-complement-of-q8 |  | i^2=j^2=-I true ij=-ji true \|Q\|=8 Q8 Q = {±I} + trace-0 true #subgroups of order 8 1 u^3=I true #elements of order 3 8 #complements 4 classes 1 Z(G)={±I} true G/Z A4 Q/Z C2 x C2 \|<u>Z\| 6 cyclic true order of -u 6 C_Q(<u>) 2 u permutes {±i},{±j},{±k} [ true, true, true ] <u> normal false | agrees |
| grp.solvable.eg-groups-of-order-42-are-semidirect |  | number of groups of order 42 6 [structure, \|Z\|, #involutions] [ [ "C7 : C6", 1, 7 ], [ "C2 x (C7 : C3)", 2, 1 ], [ "C7 x S3", 7, 3 ], [ "C3 x D14", 3, 7 ], [ "D42", 1, 21 ], [ "C42", 42, 1 ] ] every one has a normal Sylow 7 with a complement true | agrees |
| grp.solvable.false-normal-subgroup-has-complement | C4, N of order 2 | complements 0 Q8, N=Z: complements 0 smallest group with an uncomplemented normal subgroup [ 4, "C4" ] V4: every subgroup of order 2 complemented true | agrees |
| grp.solvable.false-complements-conjugate-without-coprimality | V4, N=<a> | complements 2 classes 2 D4, <r>: complements 4 classes 2 smallest group with non-conjugate complements [ 4, "C2 x C2" ] | agrees |
| grp.solvable.false-hall-subgroup-has-normal-complement | S4 P3 index 8 normal subgroup orders [ 24, 12, 4, 1 ] complements of P3 [ [ [ 8, false ], 3 ] ] S3, A3 | normal subgroups of order 2 0 smallest witness [ 6, "S3" ] N_S4(P3) S3 P3 central in it false | agrees |
| grp.solvable.false-complement-of-normal-hall-subgroup-is-normal |  | (1,3)(1,2)(1,3)^-1=(2,3) smallest witness [ 6, "S3" ] | agrees |
| grp.solvable.false-hall-subgroup-has-complement | A5 subgroup orders [ 1, 2, 3, 4, 5, 6, 10, 12, 60 ] complements of Sylow 3, 2, 5 | [ 0, 0, 5 ] smallest group with a Hall subgroup without complement (sweep 1..60): [ 60, "A5" ] | agrees |
| x.grp.solvable.schur-zassenhaus.01 | (a) C12, N order 4 | Hall true complements 1 classes 1 (b) S3xC3, A3xC3: Hall true normal true complements 3 classes 1 (c) D4, <r>: Hall false complements 4 classes 2 class sizes [ [ (2,4), (1,3) ], [ (1,2)(3,4), (1,4)(2,3) ] ] (d) AGL(1,5): \|G\|=20 Hall true complements 5 classes 1 = point stabilisers true | agrees |
| x.grp.solvable.schur-zassenhaus.02 | C4 subgroups of order 2 1 Q8 1 (statement false) normal subgroups unique of their order but not Hall, groups <=48 | 115 | agrees |
| x.grp.solvable.schur-zassenhaus.03 |  | V4 complements of <a> isomorphic, not conjugate [ "C2", "C2" ] classes 2 | agrees |
| x.grp.solvable.schur-zassenhaus.04 |  | [structure, #complements of P7] [ [ "C7 : C6", 7 ], [ "C2 x (C7 : C3)", 7 ], [ "C7 x S3", 1 ], [ "C3 x D14", 7 ], [ "D42", 7 ], [ "C42", 1 ] ] AGL(1,7) 7 | agrees |
| x.grp.solvable.schur-zassenhaus.05 | groups of order 12 with a normal subgroup of order 3 | [ [ "C3 : C4", [ [ 1, 1 ], [ 2, 1 ], [ 3, 2 ], [ 4, 6 ], [ 6, 2 ] ], 3 ], [ "C12", [ [ 1, 1 ], [ 2, 1 ], [ 3, 2 ], [ 4, 2 ], [ 6, 2 ], [ 12, 4 ] ], 1 ], [ "D12", [ [ 1, 1 ], [ 2, 7 ], [ 3, 2 ], [ 6, 2 ] ], 3 ], [ "C6 x C2", [ [ 1, 1 ], [ 2, 3 ], [ 3, 2 ], [ 6, 6 ] ], 1 ] ] A4 has one false | agrees |
| x.grp.solvable.schur-zassenhaus.08 | groups of order 255 | 1 cyclic true; 17 mod: divisors of 15 that are 1 mod 17 [ 1 ] | agrees |
| x.grp.solvable.schur-zassenhaus.09 | S3, H=<(1,2)> Hall true K=<(1,3)> | \|H cap K\| 1 vs 2-part of \|K\| 2 \|HK\| 4 | agrees |
| x.grp.solvable.schur-zassenhaus.11 | abelian normal subgroups without complement exist (C4) true; n -> n^m bijective on N iff gcd | true | agrees |
| x.grp.solvable.schur-zassenhaus.14 |  | smallest witness (sweep 1..24) [ 24, [ 24, 3 ], "SL(2,3)" ] all witnesses of order 24 [ "SL(2,3)" ] \|Aut(D8)\| 8 Aut(Q8) has order-3 elements true | agrees |
| x.grp.solvable.schur-zassenhaus.15 |  | (a) D4 [\|N\|, contains r, #complements, #classes] [ [ 2, false, 0, 0 ], [ 4, false, 2, 1 ], [ 4, false, 2, 1 ], [ 4, true, 4, 2 ] ] r(rs)r^-1 = r^3 s true (b) E8, N of order 2: complements 4 Hom(E8/N, N) 4 | agrees |
| x.grp.solvable.schur-zassenhaus.17 | S3xC3, H=<((1,2),0)> | normal false \|N_G(H)\| 6 N_G(H) = H x C3 true | agrees |
| x.grp.solvable.schur-zassenhaus.10 | line Y | G = C7 x S3 x C5, \|N\| 42 N = C7 x S3 C7 x S3 index 5 P normal in G true Z(P) = P true N/Z S3 abelian false | agrees |
| grp.solvable.complement-of-normal-hall-subgroup-by-order / grp.solvable.schur-zassenhaus-abelian-case | groups of non-prime-power order 2..36 | subgroups of order m that are not complements 0; abelian normal Hall N (103): not exactly one class of complements 0, complements not all N-conjugate 0 | agrees |

### Discrepancies

None found.

## 08-hall-theorems.md

Checked: 38 claims in 30 units. Not CAS-checkable: 14 units (definitions, proofs, `prove` and `explore` exercises, false statements whose witness is an infinite group, and exercises read and found to be arguments only). Not examined: 0 units. No discrepancy found in 38 claims.

Units without a check (2 definition, 1 exercise/order-lines, 4 exercise/prove, 7 proof): `grp.solvable.p-complement`, `grp.solvable.sylow-system`, `grp.solvable.hall-existence.proof-minimal-normal-subgroup-and-schur-zassenhaus`, `grp.solvable.hall-existence.proof-minimal-normal-subgroup-and-frattini-argument`, `grp.solvable.hall-containment.proof-conjugate-inside-km`, `grp.solvable.hall-frattini-argument.proof-conjugacy-in-n`, `grp.solvable.hall-subgroups-from-p-complements.proof-coprime-indices-multiply`, `grp.solvable.sylow-systems-exist.proof-intersect-p-complements`, `grp.solvable.hall-converse.proof-minimal-counterexample-from-burnside`, `x.grp.solvable.hall-theorems.04`, `x.grp.solvable.hall-theorems.13`, `x.grp.solvable.hall-theorems.14`, `x.grp.solvable.hall-theorems.15`, `x.grp.solvable.hall-theorems.17`.

Read and found to be arguments without a computation to check (counted as not CAS-checkable): `x.grp.solvable.hall-theorems.17` (exercise/order-lines): read; argument only (line b is the general fact that a Hall $\pi$-subgroup meets a normal $p$-subgroup trivially for $p \notin \pi$; line g refers to exercise 11).

Not examined, though not excluded in principle: none.

| Unit | Claim (as computed) | GAP | Verdict |
|---|---|---|---|
| grp.solvable.pair-hall-subgroups-of-d15-and-a4xc5 | d coprime to 30/d | [ 1, 2, 3, 5, 6, 10, 15, 30 ] D15 [pi, order, [number, classes]] [ [ [  ], 1, [ 1, 1 ] ], [ [ 2 ], 2, [ 15, 1 ] ], [ [ 2, 3 ], 6, [ 5, 1 ] ], [ [ 2, 3, 5 ], 30, [ 1, 1 ] ], [ [ 2, 5 ], 10, [ 3, 1 ] ], [ [ 3 ], 3, [ 1, 1 ] ], [ [ 3, 5 ], 15, [ 1, 1 ] ], [ [ 5 ], 5, [ 1, 1 ] ] ] order-6 ones are H_i true r H_i r^-1 = H_{i+2} true | agrees |
| grp.solvable.pair-hall-subgroups-of-d15-and-a4xc5 | A4xC5 | d coprime to 60/d: [ 1, 3, 4, 5, 12, 15, 20, 60 ] [pi, order, [number, classes]] [ [ [  ], 1, [ 1, 1 ] ], [ [ 2 ], 4, [ 1, 1 ] ], [ [ 2, 3 ], 12, [ 1, 1 ] ], [ [ 2, 3, 5 ], 60, [ 1, 1 ] ], [ [ 2, 5 ], 20, [ 1, 1 ] ], [ [ 3 ], 3, [ 4, 1 ] ], [ [ 3, 5 ], 15, [ 4, 1 ] ], [ [ 5 ], 5, [ 1, 1 ] ] ]; A5 [ [ [  ], 1, [ 1, 1 ] ], [ [ 2 ], 4, [ 5, 1 ] ], [ [ 2, 3 ], 12, [ 5, 1 ] ], [ [ 2, 3, 5 ], 60, [ 1, 1 ] ], [ [ 2, 5 ], 20, [ 0, 0 ] ], [ [ 3 ], 3, [ 10, 1 ] ], [ [ 3, 5 ], 15, [ 0, 0 ] ], [ [ 5 ], 5, [ 6, 1 ] ] ] | agrees |
| grp.solvable.eg-hall-subgroups-of-affine-group-of-order-42 |  | powers of 3 mod 7 [ 3, 2, 6, 4, 5, 1 ] [pi, order, [number, classes]] [ [ [  ], 1, [ 1, 1 ] ], [ [ 2 ], 2, [ 7, 1 ] ], [ [ 2, 3 ], 6, [ 7, 1 ] ], [ [ 2, 3, 7 ], 42, [ 1, 1 ] ], [ [ 2, 7 ], 14, [ 1, 1 ] ], [ [ 3 ], 3, [ 7, 1 ] ], [ [ 3, 7 ], 21, [ 1, 1 ] ], [ [ 7 ], 7, [ 1, 1 ] ] ] order 6 = point stabilisers true self-normalising true order 2 generated by x->-x+b true order 3 elements have a in {2,4}: [ 2, 4 ] order 14 = {±x+b} true order 21 = {a in 1,2,4} true fixed point c=b(1-a)^-1 true P2P3 = G_0 true \|P2P7\| 14 \|P3P7\| 21 | agrees |
| grp.solvable.eg-hall-subgroups-of-a5 | element orders [ [ 1, 1 ], [ 2, 15 ], [ 3, 20 ], [ 5, 24 ] ] order-12 subgroups = point stabilisers true subgroups of order 15, 20 | [ [ 0, 0 ], [ 0, 0 ] ] \|N(P5)\| 10 Sylow counts 2,3,5: [ [ 5, 1 ], [ 10, 1 ], [ 6, 1 ] ] | agrees |
| grp.solvable.eg-sylow-system-of-d15 |  | \|S2S3\|,\|S2S5\|,\|S3S5\| [ 6, 10, 15 ] S3S5 = <r> true H3 cap H5 = S2 true H2 cap H5 = S3 true H2 cap H3 = S5 true #Sylow systems 15 stabiliser of [S2,S3,S5] true | agrees |
| grp.solvable.false-hall-subgroups-exist-in-every-group |  | least order with a missing Hall subgroup (sweep 1..60) [ 60, "A5" ] | agrees |
| grp.solvable.false-hall-subgroups-conjugate-in-every-group |  | \|GL(3,2)\| 168 #planes 7 Hall {2,3} classes sizes [ 7, 7 ] 7 vector stabilisers distinct 7 7 plane stabilisers distinct 7 all order-24 subgroups are these 14 true the two classes are vectors / planes true orbit sizes of G_v on planes [ [ 3, 1 ], [ 4, 1 ] ] | agrees |
| grp.solvable.false-pi-subgroup-lies-in-hall-subgroup-in-every-group |  | y x y^-1 = x^-1 true \|K\| 6 fixed points of K [  ] K in some point stabiliser false A4 subgroups of order 6 0 K maximal among {2,3}-subgroups true | agrees |
| grp.solvable.false-solvable-has-subgroup-of-every-order |  | A4 subgroup orders [ 1, 2, 3, 4, 12 ] smallest solvable witness (1..12) [ 12, "A4" ] | agrees |
| grp.solvable.false-one-p-complement-implies-solvable | A5 p-complements for p=2,3,5 | [ 0, 0, 5 ] GL(3,2) for p=2,3,7: [ [ 8, 1 ], [ 0, 0 ], [ 14, 2 ] ] solvable false | agrees |
| grp.solvable.false-intersection-with-subgroup-is-hall |  | \|<(1,2)> cap <(1,3)>\| 1 \|HK\| as a set 4 | agrees |
| grp.solvable.false-hall-frattini-without-solvability | \|G\| 336 N normal true \|H\| 24 t (A,0) t^-1 = (tau A,0) true N_G(H) = H true \|N N_G(H)\| 168 tHt^-1 conjugate to H in N false tHt^-1 = {Y | first row (1,0,0)} true | agrees |
| x.grp.solvable.hall-theorems.01 |  | S4 [pi, order, [number, classes]] [ [ [  ], 1, [ 1, 1 ] ], [ [ 2 ], 8, [ 3, 1 ] ], [ [ 2, 3 ], 24, [ 1, 1 ] ], [ [ 3 ], 3, [ 4, 1 ] ] ] Hall subgroups among orders 4,6,12: [  ] | agrees |
| x.grp.solvable.hall-theorems.02 |  | D15 [ [ [  ], 1, 1 ], [ [ 2 ], 2, 15 ], [ [ 2, 3 ], 6, 5 ], [ [ 2, 3, 5 ], 30, 1 ], [ [ 2, 5 ], 10, 3 ], [ [ 3 ], 3, 1 ], [ [ 3, 5 ], 15, 1 ], [ [ 5 ], 5, 1 ] ] A4xC5 [ [ [  ], 1, 1 ], [ [ 2 ], 4, 1 ], [ [ 2, 3 ], 12, 1 ], [ [ 2, 3, 5 ], 60, 1 ], [ [ 2, 5 ], 20, 1 ], [ [ 3 ], 3, 4 ], [ [ 3, 5 ], 15, 4 ], [ [ 5 ], 5, 1 ] ] A5 [ [ [  ], 1, 1 ], [ [ 2 ], 4, 5 ], [ [ 2, 3 ], 12, 5 ], [ [ 2, 3, 5 ], 60, 1 ], [ [ 2, 5 ], 20, 0 ], [ [ 3 ], 3, 10 ], [ [ 3, 5 ], 15, 0 ], [ [ 5 ], 5, 6 ] ] number divides index whenever one class: true | agrees |
| x.grp.solvable.hall-theorems.03 | sweep groups <=48, Hall H | (b) failures 0 (d) failures in solvable groups (K up to conjugacy) 0 (c) failures (K Hall, L Hall pi-subgroup of K up to G-conjugacy) 0 (e) V4, <(1,2),(3,4)> conjugate in S4 false (f) D15 Hall orders 6,10,15 exist [ true, true, true ] | agrees |
| x.grp.solvable.hall-theorems.07 |  | #Sylow systems S4 12 A4 4 D15 15 S4 S2 as listed true \|S2a\| 8 stab of (S2a,S3a) Group( [ (1,2) ] ) N(S3a) = Stab(4) true A4 stab of (V4,<(1,2,3)>) true systems = index of stabiliser for all three groups true | agrees |
| x.grp.solvable.hall-theorems.08 | groups of order 30 | [structure, #subgroups of order 10] [ [ "C5 x S3", 3 ], [ "C3 x D10", 1 ], [ "D30", 3 ], [ "C30", 1 ] ] | agrees |
| x.grp.solvable.hall-theorems.09 | groups of order 60 not A5 | [structure, has element of order 15, has subgroup of order 20] [ [ 1, true ], [ 2, true ], [ 3, true ], [ 4, true ], [ 6, true ], [ 7, true ], [ 8, true ], [ 9, true ], [ 10, true ], [ 11, true ], [ 12, true ], [ 13, true ] ] A5: [ false, false ] | agrees |
| x.grp.solvable.hall-theorems.10 | GL(3,2) #subgroups of order 7 8 \|N(P7)\| 21 p-complements [number, classes] p=2 | [ 8, 1 ] p=3: [ 0, 0 ] p=7: [ 14, 2 ] | agrees |
| x.grp.solvable.hall-theorems.11 | S3, M=A3 only minimal normal [ 3 ] H=<(1,2)>, K=<(1,3)> | HM=KM=S3 true H<>K true | agrees |
| x.grp.solvable.hall-theorems.12 | S4 n_2, n_3 3 4; groups of order p^a q^b (a,b>=1) up to 200 without a normal Sylow subgroup | true | agrees |
| x.grp.solvable.hall-theorems.16 |  | D15 [pi, number, classes, formula] [ [ [  ], 1, 1, 1 ], [ [ 2 ], 15, 1, 15 ], [ [ 2, 3 ], 5, 1, 5 ], [ [ 2, 3, 5 ], 1, 1, 1 ], [ [ 2, 5 ], 3, 1, 3 ], [ [ 3 ], 1, 1, 1 ], [ [ 3, 5 ], 1, 1, 1 ], [ [ 5 ], 1, 1, 1 ] ] all match true self-normalising when 2 in pi true | agrees |
| x.grp.solvable.hall-theorems.16 |  | D21 [pi, number, classes, formula] [ [ [  ], 1, 1, 1 ], [ [ 2 ], 21, 1, 21 ], [ [ 2, 3 ], 7, 1, 7 ], [ [ 2, 3, 7 ], 1, 1, 1 ], [ [ 2, 7 ], 3, 1, 3 ], [ [ 3 ], 1, 1, 1 ], [ [ 3, 7 ], 1, 1, 1 ], [ [ 7 ], 1, 1, 1 ] ] all match true self-normalising when 2 in pi true | agrees |
| x.grp.solvable.hall-theorems.16 |  | D45 [pi, number, classes, formula] [ [ [  ], 1, 1, 1 ], [ [ 2 ], 45, 1, 45 ], [ [ 2, 3 ], 5, 1, 5 ], [ [ 2, 3, 5 ], 1, 1, 1 ], [ [ 2, 5 ], 9, 1, 9 ], [ [ 3 ], 1, 1, 1 ], [ [ 3, 5 ], 1, 1, 1 ], [ [ 5 ], 1, 1, 1 ] ] all match true self-normalising when 2 in pi true | agrees |
| x.grp.solvable.hall-theorems.16 |  | D4 [pi, number, classes, formula] [ [ [  ], 1, 1, 1 ], [ [ 2 ], 1, 1, 1 ] ] all match true self-normalising when 2 in pi true | agrees |
| x.grp.solvable.hall-theorems.16 |  | D6 [pi, number, classes, formula] [ [ [  ], 1, 1, 1 ], [ [ 2 ], 3, 1, 3 ], [ [ 2, 3 ], 1, 1, 1 ], [ [ 3 ], 1, 1, 1 ] ] all match true self-normalising when 2 in pi true | agrees |
| x.grp.solvable.hall-theorems.16 |  | D8 [pi, number, classes, formula] [ [ [  ], 1, 1, 1 ], [ [ 2 ], 1, 1, 1 ] ] all match true self-normalising when 2 in pi true | agrees |
| x.grp.solvable.hall-theorems.16 |  | D10 [pi, number, classes, formula] [ [ [  ], 1, 1, 1 ], [ [ 2 ], 5, 1, 5 ], [ [ 2, 5 ], 1, 1, 1 ], [ [ 5 ], 1, 1, 1 ] ] all match true self-normalising when 2 in pi true | agrees |
| x.grp.solvable.hall-theorems.16 |  | D12 [pi, number, classes, formula] [ [ [  ], 1, 1, 1 ], [ [ 2 ], 3, 1, 3 ], [ [ 2, 3 ], 1, 1, 1 ], [ [ 3 ], 1, 1, 1 ] ] all match true self-normalising when 2 in pi true | agrees |
| x.grp.solvable.hall-theorems.16 |  | D18 [pi, number, classes, formula] [ [ [  ], 1, 1, 1 ], [ [ 2 ], 9, 1, 9 ], [ [ 2, 3 ], 1, 1, 1 ], [ [ 3 ], 1, 1, 1 ] ] all match true self-normalising when 2 in pi true | agrees |
| x.grp.solvable.hall-theorems.16 |  | D20 [pi, number, classes, formula] [ [ [  ], 1, 1, 1 ], [ [ 2 ], 5, 1, 5 ], [ [ 2, 5 ], 1, 1, 1 ], [ [ 5 ], 1, 1, 1 ] ] all match true self-normalising when 2 in pi true | agrees |
| x.grp.solvable.hall-theorems.16 |  | D30 [pi, number, classes, formula] [ [ [  ], 1, 1, 1 ], [ [ 2 ], 15, 1, 15 ], [ [ 2, 3 ], 5, 1, 5 ], [ [ 2, 3, 5 ], 1, 1, 1 ], [ [ 2, 5 ], 3, 1, 3 ], [ [ 3 ], 1, 1, 1 ], [ [ 3, 5 ], 1, 1, 1 ], [ [ 5 ], 1, 1, 1 ] ] all match true self-normalising when 2 in pi true | agrees |
| x.grp.solvable.hall-theorems.18 | non-solvable groups of order 60 and 120, solvable N normal, G/N has a Hall pi-subgroup but G has none | 0 of 36 cases; A5, pi={3,5}: [ 0, 0 ] | agrees |
| grp.solvable.hall-existence / grp.solvable.hall-containment / grp.solvable.sylow-systems-exist | solvable groups of order 2..48 | Hall pi-subgroups not exactly one class 0, pi-subgroup in no Hall pi-subgroup 0, Sylow systems missing or not one orbit 0 | agrees |
| grp.solvable.hall-frattini-argument | failures G = N N_G(H), groups of order <=36 (all solvable) | 0 | agrees |
| grp.solvable.hall-converse / grp.solvable.hall-subgroups-from-p-complements | non-solvable groups of order 60,120,168,180 with the primes lacking a p-complement | [ [ 60, 5, [ 2, 3 ] ], [ 120, 5, [ 2, 3 ] ], [ 120, 34, [ 2, 3 ] ], [ 120, 35, [ 2, 3 ] ], [ 168, 42, [ 3 ] ], [ 180, 19, [ 2, 3 ] ] ]; solvable groups <=60 lacking some p-complement: 0 | agrees |
| x.grp.solvable.hall-theorems.05 | solvable groups of order 2..48, pairs p<q | [G : H_p cap H_q] <> n_p n_q in 0 of 173 | agrees |
| x.grp.solvable.hall-theorems.06 | line B | N = A4, H = <(1,2,3)> Hall {3}-subgroup of N true normal in S4 false G = N N_G(H) true | agrees |

### Discrepancies

None found.

## 09-supersolvable-groups.md

Checked: 34 claims in 35 units. Not CAS-checkable: 18 units (definitions, proofs, `prove` and `explore` exercises, false statements whose witness is an infinite group, and exercises read and found to be arguments only). Not examined: 0 units. No discrepancy found in 34 claims.

Units without a check (1 definition, 1 exercise/fill-step, 4 exercise/prove, 12 proof): `grp.solvable.supersolvable-group`, `grp.solvable.supersolvable-chief-factors.proof-restrict-and-project`, `grp.solvable.supersolvable-chief-factors.proof-refine-and-compare`, `grp.solvable.supersolvable-closure.proof-restrict-and-project-a-series`, `grp.solvable.p-groups-supersolvable.proof-induct-through-the-centre`, `grp.solvable.p-groups-supersolvable.proof-minimal-normal-subgroups-are-central`, `grp.solvable.supersolvable-derived-subgroup.proof-automorphisms-of-a-group-of-prime-order`, `grp.solvable.supersolvable-sylow-tower.proof-swap-neighbouring-factors`, `grp.solvable.supersolvable-sylow-tower.proof-induct-from-the-largest-prime`, `grp.solvable.supersolvable-maximal-subgroups-prime-index.proof-index-of-a-chief-factor`, `grp.solvable.supersolvable-maximal-subgroups-prime-index.proof-supplement-by-a-term-of-the-series`, `grp.solvable.supersolvable-subgroups-of-every-order.proof-normal-subgroup-of-prime-order-and-schur-zassenhaus`, `grp.solvable.supersolvable-subgroups-of-every-order.proof-sylow-tower-and-a-complement`, `x.grp.solvable.supersolvable-groups.02`, `x.grp.solvable.supersolvable-groups.05`, `x.grp.solvable.supersolvable-groups.10`, `x.grp.solvable.supersolvable-groups.14`, `x.grp.solvable.supersolvable-groups.15`.

Read and found to be arguments without a computation to check (counted as not CAS-checkable): `x.grp.solvable.supersolvable-groups.10` (exercise/fill-step): read; argument only.

Not examined, though not excluded in principle: none.

| Unit | Claim (as computed) | GAP | Verdict |
|---|---|---|---|
| grp.solvable.pair-normal-chains-in-d6-and-c7-c3 | D6 | <r^2>,<r>,<r^3> normal [ true, true, true ] Z(D6)=<r^3> true chief series bottom-up factor orders [ [ 3, 2, 2 ], [ 3, 2, 2 ], [ 2, 3, 2 ], [ 3, 2, 2 ] ] r<s,r^3>r^-1 = <r^2 s,r^3> true <s,r^3> Sylow 2 normal false | agrees |
| grp.solvable.pair-normal-chains-in-d6-and-c7-c3 | order 21 | \|G\| 21 normal subgroup orders [ 1, 7, 21 ] #subgroups of order 3 7 = point stabilisers true chief series [ [ 7, 3 ] ]; A4 chief series [ [ 4, 3 ] ] | agrees |
| grp.solvable.supersolvable-chief-factors / grp.solvable.supersolvable-maximal-subgroups-prime-index / grp.solvable.huppert-converse / grp.solvable.supersolvable-sylow-tower / grp.solvable.supersolvable-subgroups-of-every-order / grp.solvable.supersolvable-derived-subgroup / grp.solvable.p-groups-supersolvable | solvable groups of order 2..48 (232 supersolvable) | SS <> prime chief factors 0, SS <> all maximal of prime index 0, largest-prime Sylow not normal 0, tower normal subgroups missing 0, no normal subgroup of index smallest prime 0, a divisor without subgroup 0, G' not nilpotent 0, non-SS p-group 0 | agrees |
| grp.solvable.supersolvable-closure / grp.solvable.supersolvable-derived-subgroup | supersolvable groups 2..32 | non-SS subgroup 0, non-SS quotient 0, G' not in chief-factor centraliser or [G:C] not dividing p-1 0 | agrees |
| grp.solvable.supersolvable-closure | closure part 4 | cyclic normal N with G/N SS but G not SS, groups 2..48: 0 | agrees |
| grp.solvable.eg-dihedral-groups-supersolvable |  | D_n SS for n=3..30 true largest-prime Sylow normal true S3 #Sylow 2 3 | agrees |
| grp.solvable.eg-dihedral-groups-supersolvable | every subgroup of R is normal in D_n, n=3..20 | true | agrees |
| grp.solvable.eg-a4-not-supersolvable |  | SS false solvable true normal subgroups [ 12, 4, 1 ] subgroups of order 6 0 maximal [index, size] [ [ [ 3, 4 ], 1 ], [ [ 4, 3 ], 4 ] ] n_3 4 smallest non-SS group [ 12, "A4" ] | agrees |
| grp.solvable.eg-s4-has-subgroups-of-every-order |  | divisors with a subgroup [ 1, 2, 3, 4, 6, 8, 12, 24 ] Stab(4) order 6 <(1,2,3,4),(1,3)> D8 #subgroups 30 chief series [ [ 4, 3, 2 ] ] SS false | agrees |
| grp.solvable.false-supersolvable-closed-under-extensions |  | V4 SS true A4/V4 cyclic true A4 SS false (1,2,3)<(1,2)(3,4)>(1,2,3)^-1 = (1,4)(2,3) | agrees |
| grp.solvable.false-supersolvable-closed-under-extensions | smallest G with SS normal N, SS G/N, G not SS (1..30) | [ 12, "A4" ] | agrees |
| grp.solvable.false-cyclic-subnormal-series-is-supersolvable |  | <(1,2)(3,4)> normal in V4 true in A4 false | agrees |
| grp.solvable.false-subgroups-of-every-order-implies-supersolvable |  | C2xA4 divisors with a subgroup [ 1, 2, 3, 4, 6, 8, 12, 24 ] SS false smallest witness (1..24) [ 24, "S4" ] all witnesses of order 24 [ "S4", "C2 x A4" ] | agrees |
| grp.solvable.false-sylow-for-smallest-prime-is-normal |  | S3 SS true smallest witness [ 6, "S3" ] | agrees |
| grp.solvable.false-minimal-normal-prime-order-implies-supersolvable |  | SL(2,3) normal subgroup orders [ 1, 2, 8, 24 ] minimal normal [ 2 ] chief series [ [ 2, 4, 3 ] ] SS false smallest witness (1..24) [ 24, "SL(2,3)" ] | agrees |
| grp.solvable.false-supersolvable-has-normal-subgroup-of-every-order |  | S3 normal orders [ 6, 3, 1 ] smallest witness [ 6, "S3" ] | agrees |
| grp.solvable.false-converse-of-derived-subgroup-theorem |  | A4' = V4 true chief factors not centralised by A4' 0 smallest witness [ 12, "A4" ] (1,2,3) permutes involutions of V4 cyclically [ (1,4)(2,3), (1,2)(3,4), (1,3)(2,4) ] | agrees |
| grp.solvable.false-largest-prime-sylow-normal-in-solvable-group |  | n_3(A4), n_3(S4) [ 4, 4 ] smallest witness [ 12, "A4" ] \|Aut(V4)\| 6 | agrees |
| x.grp.solvable.supersolvable-groups.01 | SS of Q8, S3xC3, C2xA4 | [ true, true, false ] chief factor orders Q8 [ [ 2, 2, 2 ], [ 2, 2, 2 ], [ 2, 2, 2 ] ] S3xC3 [ [ 3, 2, 3 ], [ 3, 3, 2 ] ] C2xA4 [ [ 2, 4, 3 ], [ 4, 2, 3 ], [ 4, 3, 2 ] ] | agrees |
| x.grp.solvable.supersolvable-groups.03 | primes up to 13 | (a) non-SS groups of order pq 0 (b) failures 0 (c) non-SS groups of order p^2 q (exist) 4 A4 V4 normal true | agrees |
| x.grp.solvable.supersolvable-groups.04 |  | D6 #chief series 4 [orders of terms, bottom-up factors] [ [ [ 12, 6, 3, 1 ], [ 3, 2, 2 ] ], [ [ 12, 6, 3, 1 ], [ 3, 2, 2 ] ], [ [ 12, 6, 2, 1 ], [ 2, 3, 2 ] ], [ [ 12, 6, 3, 1 ], [ 3, 2, 2 ] ] ] non-increasing bottom-up 3 classes [ 1, 3, 3, 2, 2, 1 ] | agrees |
| x.grp.solvable.supersolvable-groups.06 |  | smallest minimal non-SS group [ 12, "A4" ] A4 subgroup counts by order [ [ 1, 1 ], [ 2, 3 ], [ 3, 4 ], [ 4, 1 ], [ 12, 1 ] ] | agrees |
| x.grp.solvable.supersolvable-groups.07 | order 12 | [structure, SS, Sylow 3 normal, has subgroup of order 6] [ [ "C3 : C4", true, true, true ], [ "C12", true, true, true ], [ "A4", false, false, false ], [ "D12", true, true, true ], [ "C6 x C2", true, true, true ] ] | agrees |
| x.grp.solvable.supersolvable-groups.11 |  | \|G\| 54 SS true G' = U true \|U\| 27 U abelian false DXD^-1 = Xm^-1 true [Xm,D] = Xm^2 true XY entries (a,b,c) [ Z(3)^0, Z(3)^0, Z(3)^0 ] YX [ Z(3)^0, Z(3)^0, 0*Z(3) ] [Xm,Ym]=Zm true Zm central true <Xm,Zm> normal true YXY^-1 = XZ^-1 true Xm^a Ym^b entries (a,b,ab) true | agrees |
| x.grp.solvable.supersolvable-groups.12 |  | [q, \|AGL1\|, SS] [ [ 2, 2, true ], [ 3, 6, true ], [ 4, 12, false ], [ 5, 20, true ], [ 7, 42, true ], [ 8, 56, false ], [ 9, 72, false ], [ 11, 110, true ], [ 13, 156, true ], [ 16, 240, false ], [ 25, 600, false ], [ 27, 702, false ] ] AGL1(4) = A4 A4 even true | agrees |
| x.grp.solvable.supersolvable-groups.13 | S4 (L), (S) | [ true, false ] A4 (R), (L): [ true, false ] A4 subgroups of order 6: 0; groups of order <=60: (S) without (L) 0, (L) without (R) 0 | agrees |
| x.grp.solvable.supersolvable-groups.16 |  | i^2=j^2=-I true ij true ji=-ij true <i,j> Q8 \|G\| 200 \|A\|,\|B\| [ 100, 100 ] normal [ true, true ] \|A cap B\| 50 SS A,B,G [ true, true, false ] minimal normal orders of G [ 25 ] j(1,2)=2(1,2) true | agrees |
| x.grp.solvable.supersolvable-groups.16 | groups of order 2..100 | [n, IdGroup, \|A\|, \|B\|] for ordered pairs (A,B) of proper normal SS subgroups with non-SS G = AB: [ [ 72, [ 72, 40 ], 36, 36 ], [ 72, [ 72, 40 ], 36, 36 ] ] (the lesson does not claim that its example of order 200 is the smallest) | agrees; see the observation under "Computations dropped or limited" |
| x.grp.solvable.supersolvable-groups.17 | SS subgroups of S4 | 28 of 30 counts by order [ [ 1, 1 ], [ 2, 9 ], [ 3, 4 ], [ 4, 7 ], [ 6, 4 ], [ 8, 3 ], [ 12, 1 ], [ 24, 1 ] ] | agrees |
| x.grp.solvable.supersolvable-groups.18 |  | (a) S3xS3 SS true (b) \|G36\| 36 SS false Sylow 3 normal true minimal normal [ 9 ] (c) order-36 groups with normal cyclic Sylow 3 all SS true order-36 groups with normal Sylow 3 not SS [ "(C3 x C3) : C4" ] | agrees |
| x.grp.solvable.supersolvable-groups.19 |  | groups of order 30 all SS true | agrees |
| x.grp.solvable.supersolvable-groups.20 | non-SS groups of order <24 | [ [ [ 12, 3 ], false, [ 4 ] ] ] | agrees |
| x.grp.solvable.supersolvable-groups.08 | subgroups of order 2 of V4 normal in A4 | 0 of 3; <(1,2)(3,4)> normal in V4 true A4 SS false | agrees |
| x.grp.solvable.supersolvable-groups.09 | S3 | <(1,2)> maximal true normal false contains A3 false | agrees |

### Discrepancies

None found.

## 10-mixed-sheet.md

Checked: 29 claims in 28 units. Not CAS-checkable: 5 units (definitions, proofs, `prove` and `explore` exercises, false statements whose witness is an infinite group, and exercises read and found to be arguments only). Not examined: 0 units. No discrepancy found in 29 claims.

Units without a check (1 exercise/prove, 4 proof): `grp.solvable.abelian-normal-subgroup-inside-normal.proof-last-term-of-the-derived-series-of-n`, `grp.solvable.abelian-normal-subgroup-inside-normal.proof-intersect-with-the-derived-series-of-g`, `grp.solvable.triangular-matrices-solvable.proof-filtration-by-superdiagonals`, `grp.solvable.triangular-matrices-solvable.proof-induct-on-the-size-through-the-last-column`, `x.grp.solvable.mixed-sheet.08`.

Not examined, though not excluded in principle: none.

| Unit | Claim (as computed) | GAP | Verdict |
|---|---|---|---|
| grp.solvable.abelian-normal-subgroup-inside-normal | solvable groups <=48, non-trivial normal N whose last non-trivial derived term is not (non-trivial, abelian, normal in G) | 0 | agrees |
| grp.solvable.triangular-matrices-solvable |  | [q, n, \|B_n\|, derived length, 1+ceil(log2 n)] [ [ 2, 1, 1, 0, 1 ], [ 2, 2, 2, 1, 2 ], [ 2, 3, 8, 2, 3 ], [ 2, 4, 64, 2, 3 ], [ 3, 1, 2, 1, 1 ], [ 3, 2, 12, 2, 2 ], [ 3, 3, 216, 3, 3 ], [ 3, 4, 11664, 3, 3 ], [ 4, 2, 36, 2, 2 ], [ 4, 3, 1728, 3, 3 ], [ 5, 2, 80, 2, 2 ], [ 5, 3, 8000, 3, 3 ] ] | agrees |
| grp.solvable.eg-solvable-not-supersolvable-of-order-24 | derived series orders S4 [ 24, 12, 4, 1 ] SL(2,3) [ 24, 8, 2, 1 ] Sylow 2 | S4 n_2 3 SL n_2 1 Q = elements of order 1,2,4 true involutions D8, Q8 [ 5, 1 ] subgroups of order 12 in SL 0 #order 3 / order 6 elements [ 8, 8 ] normal SL [ 1, 2, 8, 24 ] SS [ false, false ] Q/Z C2 x C2 centres [ 1, 2 ] maximal indices [ [ 2, 3, 4 ], [ 3, 4 ] ] | agrees |
| grp.solvable.false-abelian-normal-subgroup-without-solvability |  | A5 normal subgroups [ 60, 1 ] perfect true | agrees |
| grp.solvable.false-cyclic-normal-subgroup-inside-normal | A4 non-trivial normal subgroups in V4 that are cyclic | 0 (1,2,3)-conjugates of double transpositions [ (1,4)(2,3), (1,2)(3,4), (1,3)(2,4) ] | agrees |
| grp.solvable.false-cyclic-normal-subgroup-inside-normal | supersolvable groups <=48 | non-trivial normal N without non-trivial cyclic normal subgroup of G inside: 0 | agrees |
| grp.solvable.false-upper-and-lower-unitriangular-generate-solvable |  | [q, \|<U,L>\|, = SL(2,q), perfect, solvable] [ [ 2, 6, true, false, true ], [ 3, 24, true, false, true ], [ 4, 60, true, true, false ], [ 5, 120, true, true, false ] ] x^z over F5 true w swaps true | agrees |
| x.grp.solvable.mixed-sheet.01 |  | (a) failures <=48 0 (b) Stab_S5(5) solvable true S5 solvable false S5' = A5 true (c) failures <=48 0 (d) A5 proper subgroup orders [ 1, 2, 3, 4, 5, 6, 10, 12, 60 ] all proper solvable true (e) GL(2,3) solvable true derived series [ 48, 24, 8, 2, 1 ] | agrees |
| x.grp.solvable.mixed-sheet.02 |  | c = (0,0,1) true central true order 5 [x^4,y^9] = c^1 [x^-1,y^2] = c^3 (xy)^4 y^-4 x^-4 = c^4 xy=(1,1,1) true (xy)^4 = (4,4,0) true x^4y^4 = (4,4,1) true | agrees |
| x.grp.solvable.mixed-sheet.03 | derived series orders Aff(F_p), p=3,5,7 | [ [ 6, 3, 1 ], [ 20, 5, 1 ], [ 42, 7, 1 ] ] Aff(F_4), Aff(F_8), Aff(F_9) derived lengths [ 2, 2, 2 ] [(s,0),(1,b)] = (1,(s-1)b) over F_7 (maps composed as functions) true | agrees |
| x.grp.solvable.mixed-sheet.04 | minimal normal orders SL(2,3) [ 2 ] C3xS3 [ 3, 3 ] C2xA4 [ 2, 4 ] C3xS3 subgroups of order 3 in Sylow 3 | 4 of which normal 2 C2xA4 O_2 elementary abelian of order 8 true | agrees |
| x.grp.solvable.mixed-sheet.05 | groups of order 72 | 50 all solvable true n_3 values [ 1, 4 ] kernel orders of action on Sylow 3s when n_3=4 [ 3, 6 ] | agrees |
| x.grp.solvable.mixed-sheet.06 |  | S3 c = (1,3,2) = x^2 true commutes with x true y c y^-1 = c^-1 true smallest example [ 6, "S3" ] [x^2,y] = c^2 = x true; in S4, pairs with c commuting with x but [x^n,y] <> c^n for some n<=6: 0 | agrees |
| x.grp.solvable.mixed-sheet.07 | #homs to C6 (brute force on generator images) | SL(2,3), S4, GL(2,3), D6, Q8: [ 3, 2, 2, 4, 4 ] abelianisations [ [ 3 ], [ 2 ], [ 2 ], [ 2, 2 ], [ 2, 2 ] ] | agrees |
| x.grp.solvable.mixed-sheet.09 |  | S3xD5 [pi, order, number, classes] [ [ [  ], 1, 1, 1 ], [ [ 2 ], 4, 15, 1 ], [ [ 2, 3 ], 12, 5, 1 ], [ [ 2, 3, 5 ], 60, 1, 1 ], [ [ 2, 5 ], 20, 3, 1 ], [ [ 3 ], 3, 1, 1 ], [ [ 3, 5 ], 15, 1, 1 ], [ [ 5 ], 5, 1, 1 ] ] | agrees |
| x.grp.solvable.mixed-sheet.10 | groups of order 108 | 45 all solvable true divisors of 27 that are 1 mod 2 [ 1, 3, 9, 27 ] n_3 values [ 1, 4 ] gcd(108,24) 12 | agrees |
| x.grp.solvable.mixed-sheet.11 |  | B3(F3) derived series [ 216, 27, 3, 1 ] B3(F2) [ 8, 2, 1 ] D8 involutions 5 | agrees |
| x.grp.solvable.mixed-sheet.12 | SS of S3xS3, Dic3 (C3 : C4), C2xA4, SL(2,3) | [ true, true, false, false ] all solvable true | agrees |
| x.grp.solvable.mixed-sheet.13 |  | [#complements, #classes] (a) [ 4, 1 ] (b) [ 6, 1 ] (c) [ 4, 1 ] (d) [ 0, 0 ] (e) [ 2, 2 ] (f) [ 0, 0 ] orders a,b [ 2, 4 ] | agrees |
| x.grp.solvable.mixed-sheet.14 | groups of order 90 | 10; sign of regular image of an involution is -1 and index-2 subgroup exists for all true regular image of involution has 45 2-cycles true | agrees |
| x.grp.solvable.mixed-sheet.15 | dl(G/(M cap N)) > max(dl(G/M), dl(G/N)), groups <=24 | 0 | agrees |
| x.grp.solvable.mixed-sheet.16 |  | SL(2,3) maximal [index, #class, structure, \|core\|, minimal normal orders of quotient] [ [ 3, 1, "Q8", 8, [ 3 ] ], [ 4, 4, "C6", 2, [ 4 ] ] ] subgroup orders [ 1, 2, 3, 4, 6, 8, 24 ] | agrees |
| x.grp.solvable.mixed-sheet.17 | all solvable | order 105 true 132 true 200 true 210 true A5 order [ [ 2, 2 ], [ 3, 1 ], [ 5, 1 ] ]; order 200: n_5 = 1 in all true order 132: some Sylow normal in all true order 105: Sylow 5 or 7 normal in all true | agrees |
| x.grp.solvable.mixed-sheet.18 |  | V4 SS true A4 SS false (1,2,3)(1,2)(3,4)(1,2,3)^-1 = (1,4)(2,3) | agrees |
| x.grp.solvable.mixed-sheet.19 | S4 -> S3 | 10 by kernel order [ [ 4, 6 ], [ 12, 3 ], [ 24, 1 ] ]; SL(2,3) -> S3: 3 by kernel order [ [ 8, 2 ], [ 24, 1 ] ] | agrees |
| x.grp.solvable.mixed-sheet.20 | (a) solvable groups <=48, non-trivial normal N where the construction E = {a in A | a^p = e} (A last non-trivial derived term of N) fails to give a non-trivial elementary abelian p-group normal in G: 0 (b) V4: characteristic subgroups of order 2: 0 | agrees |
| x.grp.solvable.mixed-sheet.21 |  | (a) SL(2,3) maximal abelian normal [ 2 ] C(A) order [ 24 ] SL/Z A4 smallest solvable example [ 24, [ 24, 3 ], "SL(2,3)" ]; (b) supersolvable counterexamples <=48: 0 | agrees |
| x.grp.solvable.mixed-sheet.22 | S3 extension of abelian not abelian true (b) central N, cyclic G/N, G non-abelian, groups <=32 | 0 Q8/Z C2 x C2 | agrees |
| x.grp.solvable.mixed-sheet.23 |  | [n, q, SS] [ [ 1, 4, true ], [ 2, 2, true ], [ 2, 3, true ], [ 2, 4, false ], [ 2, 5, true ], [ 3, 2, true ], [ 3, 3, true ], [ 4, 2, true ], [ 2, 8, false ], [ 2, 9, false ], [ 3, 4, false ] ] \|B2(F4)\| 36 normal subgroup orders [ 1, 3, 4, 12, 12, 12, 12, 36 ] | agrees |

### Discrepancies

None found.
