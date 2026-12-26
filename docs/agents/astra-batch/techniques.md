# Lane techniques

Text by Opus 5.6 and Opus 5.6 subagents, 25 December 2026. No independent review and no Lean certificate exists for any of it. Branch claude/project-thread-qf44qw, merged into claude/inquiry-uniform-fibres.

## Independent review wanted
1. The 62 technique pages, library/atoms/techniques/tech.<name>.yaml, all names in library/techniques/situations.yaml (tech.move-a-pair-that-never-meets is older). Look first at "Where it fails": each example must break the step it names. Then the tables: each cell must say what the linked proof does. The writer of the lane read about 20 of the pages in full and the part "Where it fails" of nearly all the others; the rest was read only by the subagent that wrote it.
2. The field `techniques` on about 1,370 proofs: does the citation say something true about this proof? The site shows it beside the proof. A sample is enough at first. Distance 3 marks the weak likenesses; those named by the readers as doubtful:
   cat.bidual.split.proof, cat.group.functors.proof, cat.natural.equivalence-keeps, geo.plane.pappus, lin.bilinear.curry.proof, grp.sylow.sylow-of-subgroup.proof-containment-and-maximality, grp.order.choice-formulations.proof-choose-from-the-fibres, comb.heights.tree.proof, comb.heights.paving.proof, lin.coords.gather.proof, ana.plane-flows.predator.proof, logic.sentences.normal-form.proof, grp.presentations.relations.proof, comb.graphs.mantel.proof-by-moving-weights, top.simplicial.brouwer.proof-by-counting-modulo-two, ana.asymptotics.watson.proof, geo.lattice-polytopes.generating-functions.proof.
3. Sentences with no atom behind them: tech.enlarge-the-problem (no space can be put around the Moulton plane in which the proof of Desargues through space works; deduced from geo.projective.moulton (b)); tech.a-square-is-never-negative (Motzkin's polynomial); tech.split-the-one (square roots averaged on the unit circle).

## Certificates wanted (small claims made on the pages, exact statements)
### tech.average-forces-a-good-one
Let $S$ be a finite non-empty set, let $w:S\to\mathbb R$ have only positive values with $\sum_{s\in S}w(s)=1$, let $f:S\to\mathbb R$, and let $m=\sum_{s\in S}w(s)f(s)$.

(a) There are $s,t\in S$ with $f(s)\ge m$ and $f(t)\le m$.

(b) If $f(s)>m$ for some $s\in S$, there is $t\in S$ with $f(t)<m$.

(c) If all values of $f$ are integers that are not negative, and $m<1$, there is $t\in S$ with $f(t)=0$.

### tech.choose-coordinates-that-fit
1. Let $K$ be a field and $T:K^2\to K^2$, $T(x,y)=(y,0)$. There is no basis of $K^2$ in which the matrix of $T$ is diagonal. (The linked atom states it only for diagonal matrices with entries 0 and 1.)

### tech.deform-and-watch
1. Let $\gamma:[0,1]\to M_2(\mathbb R)$ be continuous with $\gamma(0)=\operatorname{diag}(1,-1)$ and $\gamma(1)=\operatorname{diag}(1,1)$. Then $\det\gamma(t)=0$ for some $t\in(0,1)$. (The determinant is a polynomial in the entries, so it is continuous along $\gamma$, and it goes from $-1$ to $1$.)

### tech.differ-from-each-on-the-list
Let $q_1,q_2,\ldots$ be a sequence that contains every rational number in $(0,1)$ and no other number. For each $n$ let $a_{n,1},a_{n,2},\ldots\in\{0,\ldots,9\}$ be digits with $q_n=\sum_{k\ge1}a_{n,k}10^{-k}$. Let $d_n\in\{4,5\}$ with $d_n\ne a_{n,n}$ for each $n\ge1$, and $d=\sum_{n\ge1}d_n10^{-n}$. Then $d\ne q_n$ for all $n$, and $d$ is irrational.
(A number with an expansion that uses only the digits 4 and 5 has no other decimal expansion.)

### tech.find-an-invariant-of-the-moves
Let $x_0,x_1,\ldots,x_n$ be a finite sequence in a set $X$ with $n\ge0$, and let $f:X\to\mathbb Z$.

1. If $f(x_{i+1})\le f(x_i)$ for all $0\le i<n$, then $f(x_n)\le f(x_0)$.
2. If $|f(x_{i+1})-f(x_i)|\le1$ for all $0\le i<n$, then $|f(x_n)-f(x_0)|\le n$.
3. If $|f(x_{i+1})-f(x_i)|=1$ for all $0\le i<n$, then $n\equiv f(x_n)-f(x_0)\pmod2$.

### tech.iterate-until-it-settles
1. For every real number $x_0$ the sequence $x_{n+1}=\cos x_n$ converges to the only real solution $c$ of $\cos c=c$, and $0.739<c<0.740$. (After one step all terms lie in $[-1,1]$, where $|\sin|\le\sin1<1$.)

2. Let $T(x)=\sqrt{1+x^2}$ on $\mathbb R$. Then $T^n(0)=\sqrt n$ for all $n\ge0$. So $T^{n+1}(0)-T^n(0)\to0$, and $T^n(0)\to\infty$.

### tech.open-and-closed
1. (The interval form.) Let $a<b$ be real numbers, and let $P(x)$ be a claim about the points $x\in[a,b]$. Suppose that
   (i) $P(a)$ is true;
   (ii) if $a\le x<b$ and $P$ is true on all of $[a,x]$, then there is $y$ with $x<y\le b$ such that $P$ is true on $[a,y]$;
   (iii) if $a<x\le b$ and $P$ is true on $[a,x)$, then $P(x)$ is true.
   Then $P$ is true on all of $[a,b]$.
   Reason: let $s$ be the supremum of the $x\in[a,b]$ for which $P$ is true on $[a,x]$. Then $P$ is true on $[a,s)$, so on $[a,s]$ by (iii), or by (i) if $s=a$. If $s<b$, then (ii) gives a larger $y$, against the choice of $s$.

2. (The form for graphs.) Let $G$ be a connected graph and $A$ a nonempty set of vertices such that every neighbour of a vertex in $A$ is in $A$. Then $A$ contains all vertices. (This is contained in comb.walks.connected.)

3. (Falling apart.) Let $f$ be $0$ on $(0,1)$ and $1$ on $(2,3)$. Then $f$ is differentiable on $(0,1)\cup(2,3)$ with the derivative $0$, and $f$ is not constant. The set where $f=0$ is not empty, not everything, and it is open and closed in $(0,1)\cup(2,3)$.

### tech.prove-it-with-room
1. For every real $\varepsilon>0$ we have $\sum_{n\ge1}n^{-1-\varepsilon}\le1+\frac1\varepsilon$. The sum $\sum_{n\ge1}\frac1n$ diverges.

2. Let $n\ge1$ and $C=\{x\in\mathbb R^n:|x_i|<1\text{ for all }i\}$. For every integer $k\ge1$ the set $(1+\frac1k)C$ contains $(1,0,\ldots,0)$, and $C\cap\mathbb Z^n=\{0\}$.

### tech.put-in-the-case-that-tells-all
1. Let $m,n\ge2$ be whole numbers such that $m$ divides $\binom ni$ for all $0<i<n$. Then $(a+b)^n=a^n+b^n$ for all $a,b$ in every commutative ring with $1$ of characteristic $m$. (The page says for the sixth row of the table that the condition follows back from the case. For the third and the fifth row this is stated by set.maps.there-and-back and top.filters.filters-suffice.)

### tech.replace-a-thing-by-what-it-does
1. On the set $\{0,1\}$ let $xy=0$ for all $x,y$. This operation is associative, it has no neutral element, and the maps $x\mapsto0x$ and $x\mapsto1x$ are equal although $0\ne1$ in the set.

### tech.split-into-few-and-small
1. For every integer $N\ge0$ the series $\sum_{n>N}\frac{(-1)^{n+1}}n$ converges, and its sum has absolute value at most $\frac1{N+1}$.

### tech.split-off-one-piece
1. In Z/8 the solutions of x^2 = 1 are 1, 3, 5, 7, and the only solution of x + 1 = 0 is 7.
2. For T(x,y) = (x+y, y) on R^2 the only line through 0 that T maps into itself is {(x,0)}. (Stated and proved in lin.invariant.false-complement.witness for a complement of this line.)

### tech.split-the-one
None that is not a one-line computation. Two that a checker may like to see:
1. 10 ≡ 1 (mod 3), 10 ≡ 0 (mod 5), 6 ≡ 0 (mod 3), 6 ≡ 1 (mod 5), 44 ≡ 2 (mod 3), 44 ≡ 4 (mod 5).
2. In a ring R (associative, with 1) let 1 = e_1 + ... + e_n with e_i e_j = 0 for i ≠ j. Then each r in R has exactly one form r = r_1 + ... + r_n with r_i in R e_i.
   If moreover all e_i are central, then r ↦ (r e_i)_i respects products. (For n = 2 this is ring.split.coordinates and ring.split.product.)
   Conversely, if 1 = e_1 + ... + e_n and every r in R has only one form r = r_1 + ... + r_n with r_i in R e_i, then e_i e_j = 0 for i ≠ j
   (compare e_i = e_i with e_i = e_i e_1 + ... + e_i e_n). If moreover (rs)e_i = (r e_i)(s e_i) for all r, s, i, then each e_i is central.

### tech.strengthen-the-statement-to-induct
1. For every integer n ≥ 1: 1/1^2 + 1/2^2 + ... + 1/n^2 ≤ 2 - 1/n.
2. Let c be real and n ≥ 2 an integer. Then 2 - c/(n-1) + 1/n^2 ≤ 2 - c/n holds if and only if c ≥ 1 - 1/n.
   Hence: it holds for all n ≥ 2 if and only if c ≥ 1. (And 1 ≤ 2 - c if and only if c ≤ 1.)

### tech.take-a-maximal-object-by-zorn
Claim (after the table: "the maximal Y need not be all of X").
Let X be an infinite set, p an element of X, Y = X \ {p}, and f : Y -> Y x Y a bijection. Then there is no set Z with Y ⊊ Z ⊆ X and no bijection g : Z -> Z x Z with g(y) = f(y) for all y in Y.
Reason: Z = X. As g extends f, the elements of Y have exactly the pairs in Y x Y as values. So the single element p would have to have all pairs of (X x X) \ (Y x Y) as values, and there are at least two, for example (p,p) and (p,y) with y in Y.
(Such a bijection f exists for every infinite X by set.size.square, since Y is infinite.)

Hints: all are elementary. cos: contraction on [-1,1] with constant sin 1. Diagonal number: digits 4 and 5 only, so no second expansion. Interval form of open-and-closed: Mathlib has `IsClosed.Icc_subset_of_forall_exists_gt`. Sum of 1/k^2: induction. Weighted average: `Finset.exists_le_of_sum_le` and its relatives.
No `lean:` entry was written on any of these pages. When a claim is certified, add it to the atom.

## Noticed, not changed
- grp.foundations.finite-cancellative-semigroup.proof-idempotent-power-is-identity: the existence of an idempotent is not justified.
- grp.extensions.prime-power-class says "Stated, not proved" though a proof is attached.
- grp.foundations.generator-test.proof-a-proper-divisor-divides-a-maximal-one: a passage about another theorem after the proof.
- grp.linear.eigenvalue-over-algebraically-closed-field.proof-root-of-the-characteristic-polynomial: the root is "in F" but the field is K; T, A, d are not introduced.
- ana.line.equivalent-forms.proof, Remarks: the example supports the need for the Archimedean property only for (d), not (c).
- comb.graphs.ore.proof is tagged as a smallest counterexample, with size read as the number of missing edges.
- grp.solvable.false-solvable-proper-subgroups-imply-solvable and grp.zoo.false-all-proper-subgroups-solvable-means-solvable refute the same claim with the same witness.
