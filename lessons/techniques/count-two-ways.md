---
id: lesson.tech.count-two-ways
title: Count one set in two ways
technique: tech.count-two-ways
state: draft
near:
  - tech.partition-and-compare-sizes
  - tech.count-orbits-by-averaging
  - tech.orbit-sizes-divide-the-order
  - tech.evaluate-a-product-two-ways
  - tech.count-by-successive-choices
  - tech.count-fixed-points-mod-p
checks:
  scripts: [checks/count-two-ways.py]
  attack: {date: 2026-12-05, objections: 16, open: 0}
---

# Count one set in two ways

Notation used throughout. Permutations compose right to left: $(\sigma\tau)(i) = \sigma(\tau(i))$. For $n \ge 3$, $D_n$ is the group of the $2n$ symmetries of a regular $n$-gon; $r$ is the rotation through one $n$-th of a turn and $s$ is a reflection, so that $s r s = r^{-1}$, and the elements are $r^k$ and $r^k s$ for $0 \le k < n$. When a group $G$ acts on a set $X$, $\operatorname{fix}(g)$ is the set of points of $X$ fixed by the element $g$, $G_x$ is the stabiliser of $x$ and $G \cdot x$ its orbit. $C_p^n$ is the direct product of $n$ copies of the cyclic group of prime order $p$; written additively it is the vector space $\mathbb{F}_p^n$, and its subgroups are its subspaces ([[grp.pgroups.elementary-abelian]]). $\varphi(d)$ is Euler's function: the number of integers from $1$ to $d$ that are coprime to $d$.

## Three problems first

Try each problem before opening its solution.

**Problem 1** (from [[grp.cosets.factorisation-criterion]]). Let $H$ and $K$ be subgroups of $S_4$ of orders $8$ and $6$. Show that every element of $S_4$ can be written as $hk$ with $h \in H$ and $k \in K$. In how many ways can each element be so written?

<details>
<summary>Solution</summary>

Every element is $hk$ in exactly two ways.

Count the set $H \times K$ of pairs $(h, k)$. It has $8 \times 6 = 48$ elements. Now sort the pairs by their product $hk$, which is an element of the set $HK$ of all such products.

Fix one pair $(h, k)$ and ask which pairs $(h', k')$ have the same product. If $h'k' = hk$, put $x = h^{-1}h'$. Then $x = k k'^{-1}$ as well, so $x$ lies in $H$ (by the first expression) and in $K$ (by the second), and $(h', k') = (hx,\ x^{-1}k)$. Conversely, for each $x \in H \cap K$ the pair $(hx, x^{-1}k)$ lies in $H \times K$ and has product $hk$, and different $x$ give different pairs. So each element of $HK$ is the product of exactly $|H \cap K|$ pairs, and counting $H \times K$ by products gives

$$48 = |HK| \cdot |H \cap K|.$$

The subgroup $H \cap K$ lies in $H$ and in $K$, so by [[grp.cosets.lagrange]] its order divides $8$ and $6$, hence divides $2$. If it were $1$, the set $HK$ would have $48$ elements, but $HK$ lies inside $S_4$, which has $24$. So $|H \cap K| = 2$ and $|HK| = 24$, that is, $HK = S_4$, and every element is a product $hk$ in exactly $2$ ways.

The solution never decided which subgroups $H$ and $K$ are (one choice is $H = \langle (1\,2\,3\,4), (1\,3) \rangle$ and $K$ the permutations fixing $4$). The numbers alone force the answer.

</details>

**Problem 2** (from [[grp.permutations.cycle-decomposition]]). For each of the $24$ permutations of $\lbrace 1, 2, 3, 4 \rbrace$, count the points it fixes, and add up the $24$ counts. Then do the same for the $n!$ permutations of $\lbrace 1, \dots, n \rbrace$.

<details>
<summary>Solution</summary>

The total is $24$, and in general $n!$.

For $n = 4$ one can go through the cycle types. The identity fixes $4$ points; the $6$ transpositions fix $2$ each; the $8$ three-cycles fix $1$ each; the $3$ products of two disjoint transpositions and the $6$ four-cycles fix none. The total is $4 + 12 + 8 = 24$.

For general $n$ that list is long. Count instead the set $P$ of pairs $(\sigma, i)$ with $\sigma \in S_n$, $i \in \lbrace 1, \dots, n \rbrace$ and $\sigma(i) = i$. Sorting $P$ by $\sigma$ gives exactly the sum asked for. Sorting $P$ by $i$: for a fixed $i$, the permutations with $\sigma(i) = i$ are the permutations of the other $n - 1$ points, and there are $(n-1)!$ of them. So

$$\sum_{\sigma \in S_n} |\operatorname{fix}(\sigma)| = |P| = n \cdot (n-1)! = n!.$$

On average a permutation fixes exactly one point, whatever $n$ is.

</details>

**Problem 3** (from [[grp.pgroups.elementary-abelian]]). How many subgroups of order $4$ has the group $C_2 \times C_2 \times C_2$?

<details>
<summary>Solution</summary>

Seven.

Write $G = C_2 \times C_2 \times C_2$. It is abelian and every element other than $e$ has order $2$. Let $S$ be the set of ordered pairs $(u, v)$ of distinct elements of $G$ other than $e$. Choosing $u$ and then $v$ gives $|S| = 7 \times 6 = 42$.

Each pair $(u, v)$ in $S$ generates the set $\lbrace e, u, v, uv \rbrace$. These are four different elements: $uv \ne e$ because $v \ne u = u^{-1}$, and $uv \ne u$, $uv \ne v$ because $v \ne e$ and $u \ne e$. The set is closed under products because $u^2 = v^2 = e$ and $uv = vu$, so it is a subgroup of order $4$. Conversely, a subgroup $L$ of order $4$ consists of $e$ and three elements of order $2$, and any two different ones of these generate a subgroup of $L$ of order $4$, which is $L$. So each subgroup of order $4$ is generated by exactly $3 \times 2 = 6$ pairs of $S$. Sorting $S$ by the subgroup each pair generates, with $N$ the number of subgroups of order $4$:

$$42 = 6N, \qquad N = 7.$$

The same count works in $C_p^3$ for subgroups of order $p^2$. Let $S$ be the set of pairs $(u, v)$ with $u \ne e$ and $v \notin \langle u \rangle$; there are $(p^3 - 1)(p^3 - p)$ of them. Each pair generates $\langle u \rangle \langle v \rangle$, a subgroup of order $p^2$ by the product formula, since $\langle u \rangle \cap \langle v \rangle = \lbrace e \rbrace$. A subgroup of order $p^2$ contains $(p^2 - 1)(p^2 - p)$ such pairs, all of which generate it. So the number of subgroups of order $p^2$ is

$$\frac{(p^3 - 1)(p^3 - p)}{(p^2 - 1)(p^2 - p)} = \frac{(p^3 - 1) \cdot p(p^2 - 1)}{(p^2 - 1) \cdot p(p - 1)} = p^2 + p + 1.$$

</details>

**What did the three solutions share?**

<details>
<summary>Answer</summary>

Each solution chose one finite set of pairs and counted it twice: the pairs $(h, k)$ in $H \times K$; the pairs $(\sigma, i)$ with $\sigma(i) = i$; the pairs $(u, v)$ that generate a subgroup of order $4$. The first count was easy: $8 \times 6$, then $n \cdot (n-1)!$, then $7 \times 6$. The second count sorted the same pairs by the thing the problem was about (the product $hk$, the permutation $\sigma$, the subgroup generated), and in Problems 1 and 3 each sort had the same known size: $|H \cap K|$ pairs for each product, $6$ pairs for each subgroup. Setting the two totals equal gave an equation, and the answer was read off from it.

In none of the three was the thing counted the thing asked about. The useful set was a set of pairs that joins the unknown to something easy to count.

</details>

## The move

Choose a finite set $S$ whose elements join two kinds of object: pairs $(a, b)$ with $a$ in a set $A$, $b$ in a set $B$, and $a$ related to $b$. Count $S$ by sorting on $a$, and again by sorting on $b$:

$$\sum_{a \in A} \bigl|\lbrace b : (a, b) \in S \rbrace\bigr| = |S| = \sum_{b \in B} \bigl|\lbrace a : (a, b) \in S \rbrace\bigr|.$$

The commonest form is the one in which each $a$ is related to the same number $r$ of elements $b$ and each $b$ to the same number $s$ of elements $a$. Then $|A| \cdot r = |B| \cdot s$, and any one of the four numbers is found from the other three. A set $S$ with a map $f \colon S \to B$ is the same thing, with $(x, f(x))$ as the pairs: $|S|$ is the sum of the sizes of the fibres of $f$.

**What you need.** A finite set. Exact knowledge of the sizes of the pieces on at least one side; in group theory this usually comes from a group, because the pieces are cosets of one subgroup and so all have the same size ([[tech.fibres-are-cosets]]). And, above all, the choice of $S$: that is where the idea lies.

**What it gives.** An equation between numbers: an exact count, an exact average, or an inequality when one side is estimated. It does not give divisibility or a congruence by itself, though the equation often has one as a consequence.

## The cue

Reach for the move when:

- **A formula has a product on one side and a quotient on the other**, such as $|HK| = |H||K| / |H \cap K|$ or $|G \cdot x| = |G| / |G_x|$. A product of two sizes is the size of a set of pairs; dividing by a third size means that the pairs come in batches of that size.
- **A sum over the group of something that is itself a count**: $\sum_g |\operatorname{fix}(g)|$, $\sum_x |C_G(x)|$, the number of solutions of an equation summed over a parameter. Such a sum is the size of a set of pairs, and the other order of summation may be easier.
- **An average or a probability**: "on average", "the proportion of pairs that commute". An average over $G$ is a sum over $G$ divided by $|G|$.
- **Objects of one kind that each contain the same number of objects of another kind**: subgroups and their elements, subspaces and their bases, Sylow subgroups and their elements of order $p$, permutations and the ways of writing them. Count the pairs (big object, small object inside it).
- **The direct count is of ordered or labelled things, and the question is about unordered or unlabelled ones**: ordered bases and subspaces, fillings of a cycle pattern and permutations.

What looks like the cue and is not:

- **Only a divisibility is wanted**, as in Lagrange's theorem. Splitting the set into pieces of equal size is enough, and it works for indices in infinite groups, where nothing can be counted: [[tech.partition-and-compare-sizes]].
- **A congruence modulo $p$ is wanted, or a single fixed point**, and a $p$-group acts: [[tech.count-fixed-points-mod-p]]. A count of pairs gives the total number of fixed points of all elements, not a point fixed by all of them.
- **A group of known order acts on a set of known size and the two fit badly**: the useful fact is that the orbit sizes divide the order, [[tech.orbit-sizes-divide-the-order]].
- **Objects to be counted up to symmetry.** The move proves the averaging formula once; after that, quote it and compute fixed points: [[tech.count-orbits-by-averaging]].
- **The objects are fixed by an ordered list of choices with no overcount**: multiply, [[tech.count-by-successive-choices]]. The present move enters when the list overcounts by a known factor.
- **Two elements are to be shown equal**: "two ways" there means two bracketings of one product, [[tech.evaluate-a-product-two-ways]].

## Worked instances

The five instances are in order of increasing disguise. In the first the set counted is the group itself and the second count is a sort by an image. In the last the question is about subgroups of a matrix group and the answer comes from counting matrices.

<!-- unit: kind=example id=tech.count-two-ways.eg-orbit-stabiliser check=attacked,script -->
**The orbit–stabiliser theorem.** *Serves* [[grp.actions.orbit-stabiliser]].

Let a finite group $G$ act on a set $X$ and let $x \in X$. Count the elements of $G$ by where they send $x$. For each $y$ in the orbit $G \cdot x$ choose $g_y$ with $g_y \cdot x = y$. Then $g \cdot x = y$ holds exactly when $g_y^{-1} g \cdot x = x$, that is, when $g \in g_y G_x$. So the elements sending $x$ to $y$ form the coset $g_y G_x$, which has $|G_x|$ elements. Every element of $G$ sends $x$ to some point of the orbit, so

$$|G| = |G \cdot x| \cdot |G_x|.$$

*Example.* The rotations of a cube act on its $6$ faces. A quarter turn about a vertical axis carries the front face to each of the four side faces in turn, and quarter turns about a horizontal axis carry it to the top and the bottom, so the orbit of the front face has $6$ elements. A rotation that carries the front face to itself also carries the back face to itself, so it is a rotation about the axis through the centres of these two faces, and four such rotations carry the square face to itself. So the rotation group has $6 \times 4 = 24$ elements.

<!-- unit: kind=example id=tech.count-two-ways.eg-orbit-counting check=attacked,script -->
**Counting orbits.** *Serves* [[grp.actions.orbit-counting]].

Let a finite group $G$ act on a finite set $X$, and let $F$ be the set of pairs $(g, x)$ in $G \times X$ with $g \cdot x = x$. Sorting $F$ by $g$ gives $\sum_{g \in G} |\operatorname{fix}(g)|$. Sorting by $x$ gives $\sum_{x \in X} |G_x|$, and by the previous instance $|G_x| = |G| / |G \cdot x|$. Group the points by orbit: an orbit $O$ has $|O|$ points, each contributing $|G| / |O|$, so each orbit contributes $|G|$ in all. Hence

$$\sum_{g \in G} |\operatorname{fix}(g)| = |G| \cdot (\text{number of orbits}).$$

Problem 2 is the case of $S_n$ acting on $\lbrace 1, \dots, n \rbrace$, which has one orbit.

*Example.* $S_3$ acts on the $9$ ordered pairs $(i, j)$ of elements of $\lbrace 1, 2, 3 \rbrace$ by $\sigma \cdot (i, j) = (\sigma(i), \sigma(j))$. The identity fixes all $9$. A transposition $(a\,b)$ fixes only the pair $(c, c)$, where $c$ is the third point. A three-cycle fixes no pair. The sum is $9 + 3 \times 1 + 2 \times 0 = 12 = 6 \times 2$, so there are two orbits: the pairs with $i = j$ and the pairs with $i \ne j$.

<!-- unit: kind=example id=tech.count-two-ways.eg-totient-sum check=attacked -->
**Euler's function summed over the divisors.** *Serves* [[grp.foundations.totient-sum]].

*For every $n \ge 1$, $\sum_{d \mid n} \varphi(d) = n$.* The statement is about integers, and there is no set in sight. The set to count is a cyclic group $C_n = \langle g \rangle$ of order $n$: once directly, giving $n$, and once sorted by the order of each element.

The order of every element divides $n$ ([[grp.cosets.order-of-element-divides]]). For each divisor $d$ of $n$, $C_n$ has exactly one subgroup of order $d$, and it is cyclic ([[grp.foundations.subgroups-of-cyclic]]). An element of order $d$ generates a subgroup of order $d$, so the elements of order $d$ are the generators of that one subgroup. A cyclic group $\langle c \rangle$ of order $d$ has $\varphi(d)$ generators, because $c^k$ has order $d / \gcd(d, k)$ ([[grp.foundations.order-of-power]]), which is $d$ exactly when $\gcd(d, k) = 1$. So $C_n$ has $\varphi(d)$ elements of order $d$ for each $d$ dividing $n$, and counting $C_n$ by orders gives $n = \sum_{d \mid n} \varphi(d)$.

For $n = 12$: $\varphi(1) + \varphi(2) + \varphi(3) + \varphi(4) + \varphi(6) + \varphi(12) = 1 + 1 + 2 + 2 + 2 + 4 = 12$.

<!-- unit: kind=example id=tech.count-two-ways.eg-commuting-probability check=attacked -->
**At most five-eighths of the pairs commute.** *Serves* [[grp.actions.commuting-pairs]] and [[grp.cosets.commuting-probability]].

*Let $G$ be a finite group with $k$ conjugacy classes. The number of ordered pairs $(x, y)$ in $G \times G$ with $xy = yx$ is $k|G|$. If $G$ is not abelian, this is at most $\tfrac{5}{8}|G|^2$.*

Let $P$ be the set of commuting pairs. Sorting by $x$, the pairs with first entry $x$ are the $(x, y)$ with $y \in C_G(x)$, so $|P| = \sum_{x \in G} |C_G(x)|$. Now sort the $x$ by conjugacy class. The class of $x$ has $[G : C_G(x)] = |G| / |C_G(x)|$ elements ([[grp.actions.class-size-is-centraliser-index]]), and conjugate elements have centralisers of the same order, so each class contributes $|G|$ to the sum. Hence $|P| = k|G|$.

For the bound, suppose $G$ is not abelian. Then $G / Z(G)$ is not cyclic ([[grp.cosets.quotient-by-centre-cyclic]]), so $[G : Z(G)]$ is neither $1$ nor a prime, and $[G : Z(G)] \ge 4$, that is, $|Z(G)| \le |G|/4$. The elements of $Z(G)$ are the classes of size $1$; every other class has at least $2$ elements. So

$$k \le |Z(G)| + \frac{|G| - |Z(G)|}{2} = \frac{|G| + |Z(G)|}{2} \le \frac{1}{2}\Bigl(|G| + \frac{|G|}{4}\Bigr) = \frac{5}{8}|G|,$$

and $|P| = k|G| \le \tfrac{5}{8}|G|^2$. Equality holds for $D_4$ and $Q_8$: each has order $8$ and $5$ classes, and $5 \times 8 = 40 = \tfrac{5}{8} \cdot 64$.

The disguise is that the statement is a probability. The set of commuting pairs is the event, and its second count, by classes, turns a question about pairs into a question about the number of classes, which the class sizes then bound.

<!-- unit: kind=example id=tech.count-two-ways.eg-sylow-count-in-gl2 check=attacked -->
**How many Sylow $p$-subgroups has $GL_2(\mathbb{F}_p)$?** *Serves* [[grp.sylow.elements-of-order-p]] and [[grp.sylow.sylow-of-gl]].

*For a prime $p$, the group $GL_2(\mathbb{F}_p)$ has exactly $p + 1$ Sylow $p$-subgroups.*

The order of $GL_2(\mathbb{F}_p)$ is $(p^2 - 1)(p^2 - p) = p(p-1)^2(p+1)$ ([[grp.linear.order-of-gl]]), so $p$ divides it exactly once and the Sylow $p$-subgroups have order $p$. Count the pairs $(A, P)$ with $P$ a Sylow $p$-subgroup and $A$ an element of order $p$ in $P$. Sorted by $P$: each $P$ is cyclic of order $p$ and has $p - 1$ elements of order $p$, so there are $n_p (p-1)$ pairs. Sorted by $A$: a Sylow $p$-subgroup containing $A$ has order $p$ and contains $\langle A \rangle$, which also has order $p$, so it is $\langle A \rangle$; each $A$ lies in exactly one. Hence

$$n_p \cdot (p - 1) = \text{the number of elements of order } p.$$

It remains to count the matrices of order $p$, and this is where the work moves. Write $A = I + N$. If $A^p = I$ then $N^p = (A - I)^p = A^p - I = 0$: the binomial expansion applies because $A$ and $I$ commute, the middle binomial coefficients are divisible by $p$, and for $p = 2$ the signs do not matter. The minimal polynomial of $N$ divides $t^p$, so it is a power of $t$; it also divides the characteristic polynomial, which has degree $2$ (the Cayley–Hamilton theorem). So it is $t$ or $t^2$, and in either case $N^2 = 0$. Conversely, if $N^2 = 0$ and $N \ne 0$, then $(I + N)^p = I + pN = I$ and $I + N \ne I$, so $I + N$ has order $p$. So the elements of order $p$ correspond to the non-zero $N$ with $N^2 = 0$. These are the non-zero matrices of trace $0$ and determinant $0$. By the Cayley–Hamilton theorem $N^2 = (\operatorname{tr} N) N - (\det N) I$, so trace $0$ and determinant $0$ give $N^2 = 0$. Conversely, if $N^2 = 0$ and $N \ne 0$, the minimal polynomial of $N$ is $t^2$; it divides the characteristic polynomial $t^2 - (\operatorname{tr} N) t + \det N$, and both are monic of degree $2$, so they are equal and $\operatorname{tr} N = \det N = 0$. Writing $N$ with rows $(a, b)$ and $(c, -a)$, the condition is $a^2 + bc = 0$. If $b \ne 0$, then $a$ is arbitrary and $c = -a^2/b$: $(p - 1)p$ solutions. If $b = 0$, then $a = 0$ and $c$ is arbitrary: $p$ solutions. That is $p^2$ solutions, and $p^2 - 1$ of them non-zero. So

$$n_p = \frac{p^2 - 1}{p - 1} = p + 1.$$

One of the $p + 1$ is the group of upper unitriangular matrices, with rows $(1, b)$ and $(0, 1)$, which is the Sylow $p$-subgroup that [[grp.sylow.sylow-of-gl]] names for $n = 2$ (it is $I + N$ for the $N$ with $a = c = 0$); the others are its conjugates ([[grp.sylow.conjugacy]]). For $p = 2$ this gives the $3$ subgroups of order $2$ of $GL_2(\mathbb{F}_2) \cong S_3$; for $p = 3$ it gives $4$ subgroups of order $3$ in a group of order $48$. The answer agrees with $n_p \equiv 1 \pmod p$, as [[grp.sylow.counting]] requires, and it says more.

## Where it fails

<!-- unit: kind=false-statement id=tech.count-two-ways.false-double-coset-size check=attacked,script -->
**False: "a double coset $HgK$ has $|H||K| / |H \cap K|$ elements."**

*The claim.* Let $H$ and $K$ be subgroups of a finite group $G$ and let $g \in G$. Then the double coset $HgK = \lbrace hgk : h \in H,\ k \in K \rbrace$ has $|H||K| / |H \cap K|$ elements.

*Why it is tempting.* It is the count of Problem 1, applied to the map $(h, k) \mapsto hgk$ from $H \times K$ onto $HgK$, and for $g = e$ it is the product formula.

*A witness.* $G = S_3$, $H = K = \langle (1\,2) \rangle$ and $g = (1\,3)$. The formula gives $2 \times 2 / 2 = 2$. But $HgK$ contains $(1\,3)$, $(1\,2)(1\,3) = (1\,3\,2)$, $(1\,3)(1\,2) = (1\,2\,3)$ and $(1\,2)(1\,3)(1\,2) = (2\,3)$: four elements. No smaller witness exists: in an abelian group $gKg^{-1} = K$ and the formula holds, and $S_3$ is the smallest group that is not abelian.

*The step that breaks.* The size of the fibres. If $h'gk' = hgk$ then $h^{-1}h' = g\,(k k'^{-1})\,g^{-1}$, which lies in $H \cap gKg^{-1}$, not in $H \cap K$. Each element of $HgK$ is hit by exactly $|H \cap gKg^{-1}|$ pairs, so $|HgK| = |H||K| / |H \cap gKg^{-1}|$ ([[grp.cosets.double-coset-size]]). In the witness $gKg^{-1} = \langle (2\,3) \rangle$ meets $H$ only in $e$, and the correct count is $4/1 = 4$. The move is only as good as the count of one fibre.

<!-- unit: kind=false-statement id=tech.count-two-ways.false-sylows-share-no-elements check=attacked,script -->
**False: "the number of elements of order $p$ is $n_p$ times the number in one Sylow $p$-subgroup."**

*The claim.* Let $p$ be a prime dividing $|G|$, let $n_p$ be the number of Sylow $p$-subgroups of $G$ and let $m$ be the number of elements of order $p$ in one of them. Then $G$ has exactly $n_p m$ elements of order $p$.

*Why it is tempting.* It is the count of the last worked instance, and the Sylow subgroups are all conjugate, so each contains the same number $m$ of elements of order $p$. When $p$ divides $|G|$ exactly once the claim is true.

*A witness.* $G = D_6$, of order $12$, and $p = 2$. The Sylow $2$-subgroups have order $4$; they are the three subgroups $\lbrace e, r^3, r^j s, r^{j+3} s \rbrace$ for $j = 0, 1, 2$, and each contains $3$ elements of order $2$. The claim gives $3 \times 3 = 9$. But $D_6$ has $7$ elements of order $2$: the half turn $r^3$ and the six reflections. No group of smaller order is a witness: the claim holds when $p$ divides $|G|$ only once and when $G$ is a $p$-group, and $12$ is the smallest order that is neither.

*The step that breaks.* The count sorted by elements. The pairs $(A, P)$ with $A$ of order $2$ in a Sylow $2$-subgroup $P$ number $3 \times 3 = 9$ when sorted by $P$, but sorted by $A$ they are not one per element: $r^3$ lies in all three Sylow $2$-subgroups and each reflection in one, giving $3 + 6 \times 1 = 9$. Equating $9$ with the number of elements assumed that each element lies in exactly one $P$, which used that $P$ has prime order.

<!-- unit: kind=false-statement id=tech.count-two-ways.false-average-over-classes check=attacked,script -->
**False: "the number of orbits is the average number of fixed points, taking one element from each conjugacy class."**

*The claim.* Let a finite group $G$ act on a finite set $X$, and let $g_1, \dots, g_k$ be representatives of the conjugacy classes of $G$. Then the number of orbits is $\frac{1}{k}\sum_{i=1}^{k} |\operatorname{fix}(g_i)|$.

*Why it is tempting.* Conjugate elements fix the same number of points ([[grp.actions.fixed-points-constant-on-classes]]), so one element per class seems to carry all the information, and computing one fixed-point count per class is how the averaging formula is used in practice.

*A witness.* $S_3$ acting on $\lbrace 1, 2, 3 \rbrace$. The classes are those of $e$, $(1\,2)$ and $(1\,2\,3)$, which fix $3$, $1$ and $0$ points. The claim gives $4/3$, which is not even an integer; there is one orbit. No smaller witness exists: in an abelian group every class has one element, and then the claim is the averaging formula itself.

*The step that breaks.* In the set of pairs $(g, x)$ with $g \cdot x = x$, every element $g$ contributes $|\operatorname{fix}(g)|$ pairs, so a class $C$ contributes $|C|$ times the count of its representative. The correct average weights each class by its size: $(3 + 3 \times 1 + 2 \times 0)/6 = 1$. Sorting by classes is a regrouping of the sum over $G$, and a regrouping keeps every term.

## Near techniques

**[[tech.partition-and-compare-sizes]].** Both prove the product formula $|HK| \, |H \cap K| = |H||K|$. Counting pairs, as in Problem 1: $H \times K$ sorted by products, each fibre of size $|H \cap K|$. Partitioning: $HK$ is the union of the left cosets $hK$ with $h \in H$, and $hK = h'K$ exactly when $h^{-1}h' \in H \cap K$, so $HK$ is a disjoint union of $[H : H \cap K]$ cosets, each of size $|K|$. The partition gives divisibility at once ($|K|$ divides $|HK|$) and survives in infinite groups as a statement about indices. The count of pairs does not need the pieces to be the same size: in the averaging formula the points $x$ contribute $|G_x|$, which differs from orbit to orbit, and no partition into equal pieces is in sight.

**[[tech.count-orbits-by-averaging]].** Problem: in how many ways can the four faces of a regular tetrahedron be coloured with two colours, up to rotation? The averaging formula, quoted: the identity fixes all $16$ colourings, each of the $8$ rotations of order $3$ fixes $4$ (the face crossed by its axis is free, the other three must agree), and each of the $3$ half turns fixes $4$ (it swaps the faces in two pairs). The answer is $(16 + 32 + 12)/12 = 5$. Re-deriving the formula by counting pairs each time would be wasted work: the averaging formula is this lesson's move done once, in general ([[tech.count-two-ways.eg-orbit-counting]]). In Problem 3 the averaging formula applies but adds nothing. The subgroups of order $4$ correspond to the orbits of $GL_2(\mathbb{F}_2)$, of order $6$, acting on the $42$ generating pairs by change of basis: each orbit is the set of $6$ generating pairs of one subgroup. The action is this: $(u, v)$ goes to $(v, u)$, $(u, uv)$, $(uv, v)$, $(v, uv)$, $(uv, u)$ or stays. No element other than the identity fixes a pair, so the average number of fixed pairs is $42/6 = 7$, which is the division of Problem 3 again. When an action is free, averaging fixed points collapses to dividing by the order of the group, and the bare move says the same thing with less apparatus.

**[[tech.orbit-sizes-divide-the-order]].** Problem: a group of order $21$ acts on a set of $11$ points; must some point be fixed by the whole group? The orbit sizes divide $21$, so they are $1$, $3$, $7$ or $21$. No orbit has size $21$, since $21 > 11$, and $11$ cannot be written as a sum of $3$s and $7$s: with no $7$ or one $7$ (two would make $14 > 11$) the rest is $11$ or $4$, neither a multiple of $3$. So some orbit has size $1$. The count of pairs gives the equation $\sum_g |\operatorname{fix}(g)| = 21 \times (\text{number of orbits})$, which holds whatever the action is and does not see that the numbers fit badly. Conversely, orbit sizes alone cannot give the exact number of orbits; the count of pairs can.

**[[tech.evaluate-a-product-two-ways]].** The names are alike and the moves are not. Problem: an element $a$ of a group has a left inverse $b$ and a right inverse $c$; show $b = c$. Evaluate $bac$ in two bracketings: $(ba)c = c$ and $b(ac) = b$. Nothing is counted, and the group may be infinite. Problem 2 is the reverse: there is no product to rebracket, only a number to compute. One move equates two evaluations of an element, the other two evaluations of a size.

**[[tech.count-by-successive-choices]].** In Problem 3 both were used. The $42$ ordered pairs were counted by successive choices ($7$ for $u$, then $6$ for $v$), and so were the $6$ pairs inside one subgroup. Turning ordered pairs into subgroups needed the division, which is the present move. Successive choices alone count ordered or labelled objects such as ordered bases or matrices: the order of $GL_2(\mathbb{F}_p)$ is $(p^2 - 1)(p^2 - p)$ with nothing to divide by. Unlabelled objects such as subspaces need the second count.

**[[tech.count-fixed-points-mod-p]].** Both bear on the number of Sylow $p$-subgroups of $GL_2(\mathbb{F}_p)$. The congruence $n_p \equiv 1 \pmod p$ comes from letting one Sylow $p$-subgroup act on all of them by conjugation and reducing modulo $p$; it needs nothing about matrices and does not decide between $1$, $p + 1$, $2p + 1$ and so on. The count of pairs in the last worked instance gives exactly $p + 1$, at the price of counting matrices of order $p$. The reverse also happens: when a group of order $8$ acts on $5$ points, the congruence says that some point is fixed by the whole group, while the count of pairs gives only the total number of fixed points of all elements, which says nothing about a point fixed by every one of them.

## Choose the technique

Fifteen exercises. Some are solved by the move of this lesson and some are not; deciding which is part of each exercise.

<!-- unit: kind=exercise id=x.tech.count-two-ways.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** How many elements of $S_5$ are products of two disjoint transpositions?

<details>
<summary>Solution</summary>

*How the choice could be made.* Such an element is fixed by a short list of choices: the point it fixes, and how the other four points are split into two pairs. If the pairs are chosen as an unordered split, nothing is counted twice, and multiplying is enough.

**Answer.** $15$.

An element of $S_5$ that is a product of two disjoint transpositions fixes exactly one point, and swaps the other four in two pairs. Choose the fixed point: $5$ ways. Split the remaining four points into two pairs: the partner of the smallest of them can be any of the other three, and then the last two form the second pair, so $3$ ways. Different choices give different permutations, and every such permutation arises. So there are $5 \times 3 = 15$.

**Techniques.** [[tech.count-by-successive-choices]].

**Where else.** [[grp.permutations.count-by-cycle-type]], which counts every cycle type; [[grp.linear.order-of-gl]].

</details>

<!-- unit: kind=exercise id=x.tech.count-two-ways.02 form=example-hunt marking=rule level=1 check=attacked,script -->
**Exercise 2.** Find two subgroups $H$ and $K$ of $S_5$, both different from $S_5$, such that every element of $S_5$ can be written as $hk$ with $h \in H$ and $k \in K$ in exactly one way, or show that there are none.

<details>
<summary>Solution</summary>

*How the choice could be made.* "In exactly one way" says that the map $(h, k) \mapsto hk$ from $H \times K$ to $S_5$ is a bijection. Its domain has $|H||K|$ elements, and how many of them land on one element is the size of a fibre. Counting $H \times K$ once directly and once sorted by products turns the condition into a condition on orders.

**Answer.** For example $H$ the $24$ permutations that fix $5$, and $K = \langle (1\,2\,3\,4\,5) \rangle$. Another answer is $H = A_5$ and $K = \langle (1\,2) \rangle$.

Count $H \times K$, with $|H||K|$ pairs, by the product $hk$. By the argument of Problem 1, which works in any group, if $h'k' = hk$ then $x = h^{-1}h'$ lies in $H \cap K$ and $(h', k') = (hx, x^{-1}k)$, and each $x \in H \cap K$ gives such a pair; so each element of $HK$ is the product of exactly $|H \cap K|$ pairs, and $|H||K| = |HK| \cdot |H \cap K|$. Every element of $S_5$ is $hk$ in exactly one way exactly when $HK = S_5$ and the fibres have one element, that is, when $H \cap K = \lbrace e \rbrace$ and $|H||K| = 120$.

For the first answer, $|H||K| = 24 \times 5 = 120$. The elements of $K$ other than $e$ are the powers $(1\,2\,3\,4\,5)^j$ with $1 \le j \le 4$, each a five-cycle, which moves $5$; so none lies in $H$, and $H \cap K = \lbrace e \rbrace$. For the second, $|H||K| = 60 \times 2 = 120$, and $(1\,2)$ is odd, so it is not in $A_5$.

The orders alone do not decide it. With $H = A_5$ and $K = \langle (1\,2)(3\,4) \rangle$ the product of the orders is again $120$, but $(1\,2)(3\,4)$ is even, so $|H \cap K| = 2$ and $HK = A_5$ has only $60$ elements.

**Techniques.** [[tech.count-two-ways]].

**Where else.** [[grp.cosets.product-formula]]; [[grp.cosets.intersection-lower-bound]]; [[grp.cosets.factorisation-criterion]].

</details>

<!-- unit: kind=exercise id=x.tech.count-two-ways.03 form=true-false marking=rule level=1 check=attacked -->
**Exercise 3.** True or false? In every finite group of even order, the number of elements of order $2$ is odd.

<details>
<summary>Solution</summary>

*How the choice could be made.* Only the parity of a count is asked for, and nothing about its exact size. An element of order $2$ is an element equal to its own inverse, and inversion matches every other element with a partner. Pairing elements off settles parity without counting anything twice.

**Answer.** True.

Let $G$ have even order. The map $x \mapsto x^{-1}$ is a bijection of $G$ that undoes itself, so it splits $G$ into sets $\lbrace x, x^{-1} \rbrace$, of two elements when $x \ne x^{-1}$ and of one element when $x = x^{-1}$. So the number of elements with $x = x^{-1}$ has the same parity as $|G|$, which is even. These elements are those with $x^2 = e$: the identity and the elements of order $2$. So the number of elements of order $2$ is odd; in particular there is at least one.

**Techniques.** [[tech.pair-off-with-an-involution]].

**Where else.** [[grp.actions.cauchy]], whose usual proof pairs off $p$-tuples in the same way with a cyclic shift in place of inversion; [[grp.actions.solutions-of-x-to-the-p]].

</details>

<!-- unit: kind=exercise id=x.tech.count-two-ways.04 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 4.** How many invertible $2 \times 2$ matrices are there over the field $\mathbb{F}_5$ with five elements? How many of them are upper triangular?

<details>
<summary>Solution</summary>

*How the choice could be made.* A matrix is fixed by its entries, chosen one row or one entry at a time, and the condition of invertibility can be imposed step by step. Nothing is counted twice, so there is nothing to divide by.

**Answer.** $480$, of which $80$ are upper triangular.

A $2 \times 2$ matrix is invertible exactly when its rows are linearly independent. The first row can be any non-zero vector of $\mathbb{F}_5^2$: $25 - 1 = 24$ choices. The second row can be any vector outside the line spanned by the first, which has $5$ elements: $25 - 5 = 20$ choices. So there are $24 \times 20 = 480$ invertible matrices.

An upper triangular matrix with diagonal entries $a, d$ and top right entry $b$ has determinant $ad$, so it is invertible exactly when $a \ne 0$ and $d \ne 0$: $4 \times 5 \times 4 = 80$ choices.

**Techniques.** [[tech.count-by-successive-choices]].

**Where else.** [[grp.linear.order-of-gl]]; [[grp.sylow.sylow-of-gl]], where the unitriangular matrices are counted the same way.

</details>

<!-- unit: kind=exercise id=x.tech.count-two-ways.05 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 5.** How many elements of $S_6$ have cycle type $(3, 3)$, that is, are products of two disjoint three-cycles? What is the order of the centraliser of $(1\,2\,3)(4\,5\,6)$ in $S_6$?

<details>
<summary>Solution</summary>

*How the choice could be made.* The number $40$ can be found by successive choices, normalised as in Exercise 1: write the three-cycle that contains $1$ starting at $1$, and nothing is counted twice. The centraliser is the part that calls for more. Its elements are the $\sigma$ with $\sigma \pi \sigma^{-1} = \pi$, so they form one batch when all of $S_6$ is sorted by the conjugate of $\pi$ that each element gives; the number of batches is the number just found, and all batches have the same size. So count $S_6$ directly, and again sorted by conjugates.

**Answer.** $40$; the centraliser has order $18$.

*The number $40$.* A permutation of type $(3, 3)$ has a three-cycle containing $1$, which can be written in exactly one way as $(1\,b\,c)$: $5$ choices for $b$ and then $4$ for $c$, so $20$ three-cycles. The other three points, say $d < e < f$, then form one of exactly two three-cycles, $(d\,e\,f)$ or $(d\,f\,e)$. Different choices give different permutations, by the uniqueness of the cycle decomposition ([[grp.permutations.cycle-decomposition]]), and every permutation of the type arises. So there are $20 \times 2 = 40$.

*The centraliser.* Put $\pi = (1\,2\,3)(4\,5\,6)$. Sort the $720$ elements $\sigma$ of $S_6$ by the conjugate $\sigma \pi \sigma^{-1}$ that each gives. Two permutations are conjugate in $S_6$ exactly when they have the same cycle type ([[grp.permutations.conjugacy-is-cycle-type]]), so the conjugates of $\pi$ are exactly the $40$ permutations of type $(3, 3)$, and each of them is $\sigma \pi \sigma^{-1}$ for at least one $\sigma$. Fix one of them, $\tau = \sigma_0 \pi \sigma_0^{-1}$. Then $\sigma \pi \sigma^{-1} = \tau$ holds exactly when $\sigma_0^{-1} \sigma \pi \sigma^{-1} \sigma_0 = \pi$, that is, when $\sigma_0^{-1}\sigma \in C_{S_6}(\pi)$, that is, when $\sigma \in \sigma_0 C_{S_6}(\pi)$. So the elements giving $\tau$ form a left coset of $C_{S_6}(\pi)$, with $|C_{S_6}(\pi)|$ elements, as in [[tech.count-two-ways.eg-orbit-stabiliser]] for the action of $S_6$ on itself by conjugation. Counting $S_6$ in the two ways,

$$720 = 40 \cdot |C_{S_6}(\pi)|, \qquad |C_{S_6}(\pi)| = 18.$$

*An independent check, which also gives generators.* Let $S$ be the set of sequences $(a, b, c, d, e, f)$ listing the six points in some order, and let each sequence give the permutation $(a\,b\,c)(d\,e\,f)$. Since $\sigma (a\,b\,c) \sigma^{-1} = (\sigma(a)\,\sigma(b)\,\sigma(c))$, the sequence $(\sigma(1), \dots, \sigma(6))$ gives $\sigma \pi \sigma^{-1}$, and every sequence is of this form for exactly one $\sigma$. So the sequences giving $\pi$ are those $(\sigma(1), \dots, \sigma(6))$ with $\sigma \in C_{S_6}(\pi)$, one for each element of the centraliser. Count them directly: a sequence gives $\pi$ exactly when its two halves write the two cycles of $\pi$, by uniqueness of the cycle decomposition; either cycle can be written first ($2$ ways), and each can be started at any of its three points ($3 \times 3$ ways). That is $18$ sequences, as found above. The rotations of each cycle and the exchange of the two cycles correspond to $(1\,2\,3)$, $(4\,5\,6)$ and $(1\,4)(2\,5)(3\,6)$; each of the $18$ sequences is reached from $(1, \dots, 6)$ by an exchange or none followed by rotations of the two cycles, so these three permutations generate the centraliser.

**Techniques.** [[tech.count-two-ways]] for the centraliser: $S_6$ counted directly and sorted by the conjugate of $\pi$ each element gives. [[tech.count-by-successive-choices]] for $40$ and for the $18$ sequences of the check.

**Where else.** [[grp.permutations.count-by-cycle-type]]; [[grp.actions.class-size-is-centraliser-index]]; [[x.grp.permutations.cycles.15]].

</details>

<!-- unit: kind=exercise id=x.tech.count-two-ways.06 form=fill-step marking=rule level=2 check=attacked,script -->
**Exercise 6.** The following proof, that a group $G$ of order $12$ whose Sylow $3$-subgroups are not normal has a normal Sylow $2$-subgroup, has one step missing. Supply it.

1. By [[grp.sylow.counting]], $n_3 \equiv 1 \pmod 3$ and $n_3$ divides $4$, so $n_3$ is $1$ or $4$. A Sylow $3$-subgroup is normal exactly when $n_3 = 1$ ([[grp.sylow.normal-iff-unique]]), so here $n_3 = 4$.
2. (Missing.) $G$ has exactly $8$ elements of order $3$.
3. A Sylow $2$-subgroup $P$ has $4$ elements, and their orders divide $4$, so none of them has order $3$.
4. So $P$ lies inside the set of the $12 - 8 = 4$ elements of $G$ whose order is not $3$. Both have $4$ elements, so $P$ is that set.
5. Every Sylow $2$-subgroup is therefore the same set: $n_2 = 1$, and the Sylow $2$-subgroup is normal.

<details>
<summary>Solution</summary>

*How the choice could be made.* Step 2 passes from a number of subgroups ($n_3 = 4$) to a number of elements, and the elements of order $3$ sit inside those subgroups. That is a count of pairs (element, subgroup containing it), and the only question is whether each element lies in exactly one of the subgroups.

**The missing step.** Count the pairs $(x, Q)$ with $Q$ a Sylow $3$-subgroup and $x$ an element of order $3$ in $Q$. Sorted by $Q$: each $Q$ has order $3$, so it is cyclic and contains $2$ elements of order $3$; there are $4 \times 2 = 8$ pairs. Sorted by $x$: an element $x$ of order $3$ generates a subgroup $\langle x \rangle$ of order $3$, which is a Sylow $3$-subgroup; any Sylow $3$-subgroup containing $x$ contains $\langle x \rangle$ and has the same order, so it equals $\langle x \rangle$. Each element of order $3$ lies in exactly one $Q$, so the number of elements of order $3$ is $8$.

The group $A_4$ shows the situation occurs: its four Sylow $3$-subgroups contain the eight three-cycles, and the other four elements form its normal Klein subgroup.

**Techniques.** [[tech.count-two-ways]] for step 2; [[tech.count-elements-until-no-room]] for steps 2 to 5 together, in a variant. The registry's form of that move assumes that no Sylow subgroup is normal and shows that the elements the Sylow subgroups force exceed $|G|$. Here the count of step 2, which is the counting half of that move, leaves exactly $4$ elements, and steps 3 to 5 fit $P$ into them; in the contradiction form, two different Sylow $2$-subgroups would together contain at least $5$ elements whose order is not $3$, and there are only $4$.

**Where else.** [[grp.sylow.elements-of-order-p]]; [[grp.sylow.order-12]]; [[tech.count-two-ways.eg-sylow-count-in-gl2]].

</details>

<!-- unit: kind=exercise id=x.tech.count-two-ways.07 form=prove marking=judged level=2 check=attacked -->
**Exercise 7.** Let $a$ and $b$ be elements of a group such that $a b a^{-1} = b^2$ and $b a b^{-1} = a^2$. Show that $a = b = e$.

<details>
<summary>Solution</summary>

*How the choice could be made.* The group may be infinite and nothing is to be counted. What is given is two equations, each telling how one element looks after conjugation by the other. Both can be fed into a single product, the commutator $a b a^{-1} b^{-1}$, by grouping its factors in two ways.

Evaluate $a b a^{-1} b^{-1}$ in two ways. Grouping the first three factors and using the first equation:

$$(a b a^{-1})\, b^{-1} = b^2 b^{-1} = b.$$

Grouping the last three and using the second equation, in the form $b a^{-1} b^{-1} = (b a b^{-1})^{-1} = a^{-2}$:

$$a\, (b a^{-1} b^{-1}) = a \cdot a^{-2} = a^{-1}.$$

So $b = a^{-1}$. Put this into the first equation: $a \cdot a^{-1} \cdot a^{-1} = a^{-2}$, that is, $a^{-1} = a^{-2}$, and multiplying by $a^2$ gives $a = e$. Then $b = a^{-1} = e$.

**Techniques.** [[tech.evaluate-a-product-two-ways]].

**Where else.** [[grp.foundations.exponent-two-abelian]]; [[grp.foundations.group]], where the uniqueness of inverses is the same move.

</details>

<!-- unit: kind=exercise id=x.tech.count-two-ways.08 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 8.** Let $G$ be a group of order $21$ that is not abelian. How many conjugacy classes has $G$, and what are their sizes?

<details>
<summary>Solution</summary>

*How the choice could be made.* The number of classes could be found by counting commuting pairs, but that needs the centralisers, which are not known. What is known is the order $21$, which has few divisors, and the class sizes are such divisors. The arithmetic of $21$ may force the sizes.

**Answer.** $5$ classes, of sizes $1, 3, 3, 7, 7$.

First, $Z(G)$ is trivial. Its order divides $21$. It is not $21$, since $G$ is not abelian. It is not $3$ or $7$: then $G/Z(G)$ would have prime order $7$ or $3$, hence be cyclic, and $G$ would be abelian ([[grp.cosets.quotient-by-centre-cyclic]]). So $Z(G) = \lbrace e \rbrace$, and $\lbrace e \rbrace$ is the only class of size $1$.

Every other class has size $[G : C_G(x)]$ ([[grp.actions.class-size-is-centraliser-index]]), a divisor of $21$ greater than $1$. It is not $21$, because the class of $e$ is separate. So each other class has size $3$ or $7$, and if there are $a$ classes of size $3$ and $b$ of size $7$, then $1 + 3a + 7b = 21$, that is, $3a + 7b = 20$. Trying $b = 0, 1, 2$: $3a = 20$, $13$, $6$, and only $b = 2$, $a = 2$ works ($b \ge 3$ is too large). So the class equation is $21 = 1 + 3 + 3 + 7 + 7$, with $5$ classes.

Such a group exists: the maps $x \mapsto ux + v$ of $\mathbb{Z}/7$ with $u \in \lbrace 1, 2, 4 \rbrace$ and $v \in \mathbb{Z}/7$ ([[grp.zoo.c7-c3]]).

**Techniques.** [[tech.orbit-sizes-divide-the-order]].

**Where else.** [[grp.actions.class-equation]]; [[grp.pgroups.centre-nontrivial]]; [[grp.actions.few-classes]].

</details>

<!-- unit: kind=exercise id=x.tech.count-two-ways.09 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 9.** Let $K$ be the subgroup of $S_4$ of the six permutations that fix $4$. The double cosets $KgK = \lbrace k g k' : k, k' \in K \rbrace$, for $g \in S_4$, partition $S_4$. How many double cosets are there, and what are their sizes?

<details>
<summary>Solution</summary>

*How the choice could be made.* A double coset is the image of the map $(k, k') \mapsto k g k'$ on $K \times K$, a set of $36$ pairs. Its size is $36$ divided by the size of a fibre, if the fibres all have one size; the false statement on double cosets above warns that the fibre is not $K \cap K$.

**Answer.** Two double cosets, of sizes $6$ and $18$.

Fix $g$, and suppose $k_1 g k_1' = k g k'$. Put $x = k^{-1} k_1$. Then $x = g\, k' k_1'^{-1}\, g^{-1}$, so $x$ lies in $K \cap gKg^{-1}$, and $(k_1, k_1') = (kx,\ g^{-1} x^{-1} g\, k')$. Conversely, for each $x \in K \cap gKg^{-1}$ this pair lies in $K \times K$ and gives the same product, and different $x$ give different pairs. So every element of $KgK$ is hit by exactly $|K \cap gKg^{-1}|$ pairs, and

$$|KgK| = \frac{36}{|K \cap gKg^{-1}|}.$$

If $g \in K$ then $KgK = K$, with $6$ elements. If $g \notin K$, let $j = g(4) \ne 4$. The subgroup $gKg^{-1}$ is the set of permutations fixing $j$, so $K \cap gKg^{-1}$ is the set of permutations fixing both $4$ and $j$, which has $2$ elements. So $|KgK| = 18$. The double cosets partition $S_4$, and $6 + 18 = 24$, so there is exactly one double coset of each size.

**Techniques.** [[tech.count-two-ways]].

**Where else.** [[grp.cosets.double-coset-size]]; [[grp.cosets.double-coset-counting]]; [[tech.count-two-ways.false-double-coset-size]].

</details>

<!-- unit: kind=exercise id=x.tech.count-two-ways.10 form=prove marking=judged level=2 check=attacked -->
**Exercise 10.** Let a finite group $G$ act transitively on a finite set $X$ with at least two elements. Show that some element of $G$ fixes no point of $X$.

<details>
<summary>Solution</summary>

*How the choice could be made.* The statement is about the fixed points of individual elements, and the action has exactly one orbit. The averaging formula gives the average number of fixed points exactly, and an average that the identity alone exceeds forces some element below it.

By [[grp.actions.orbit-counting]], the average of $|\operatorname{fix}(g)|$ over $g \in G$ is the number of orbits, which is $1$ because the action is transitive. So $\sum_{g \in G} |\operatorname{fix}(g)| = |G|$. Suppose every element fixes at least one point. The identity fixes all of $X$, so

$$\sum_{g \in G} |\operatorname{fix}(g)| \ge |X| + (|G| - 1) \ge 2 + |G| - 1 > |G|,$$

a contradiction. So some $g$ fixes no point.

The hypotheses on finiteness can be weakened. $X$ is finite automatically, since it is one orbit and $|X| = [G : G_x] \le |G|$. If $X$ is finite and $G$ is not, the action gives a homomorphism from $G$ to the group of permutations of $X$; its image is a finite group acting transitively on $X$, so some element of the image fixes no point, and so does any element of $G$ mapped to it. If both are infinite the statement fails: the group $SO(3)$ of rotations of space acts transitively on the unit sphere, and every rotation fixes the two points where its axis meets the sphere (the identity fixes them all).

**Techniques.** [[tech.count-orbits-by-averaging]].

**Where else.** [[grp.actions.orbits-on-pairs]]; [[grp.actions.necklace-count]]; [[grp.actions.class-equation]].

</details>

<!-- unit: kind=exercise id=x.tech.count-two-ways.11 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 11.** The following computation claims that there are $5$ ways to colour the four corners of a square black or white, when two colourings that differ by a symmetry of the square (a rotation or a reflection) count as the same. Exactly one step is wrong. Which one, and why?

1. The colourings up to symmetry are the orbits of $D_4$, of order $8$, on the $16$ colourings, and by [[grp.actions.orbit-counting]] their number is the average number of colourings fixed by an element of $D_4$.
2. The identity fixes all $16$ colourings.
3. Each of the two quarter turns fixes $2$ colourings: all four corners must have one colour.
4. The half turn fixes $4$: opposite corners must agree.
5. Each of the two reflections in a diagonal fixes $4$ colourings.
6. Each of the two reflections in a line through the midpoints of opposite sides swaps the corners in two pairs, and fixes $4$ colourings.
7. The total is $16 + 2 + 2 + 4 + 4 + 4 + 4 + 4 = 40$, and $40 / 8 = 5$.

<details>
<summary>Solution</summary>

*How the choice could be made.* The method is the right one for counting up to symmetry; the check is in the fixed-point counts, and each can be redone by looking at how the symmetry permutes the corners.

**Answer.** Step 5.

A reflection in a diagonal fixes the two corners on that diagonal and swaps the other two. A colouring is fixed exactly when the two swapped corners have the same colour, and the two corners on the axis are free: $2 \times 2 \times 2 = 8$ colourings, not $4$. Steps 2, 3, 4 and 6 are right. The total is $16 + 2 + 2 + 4 + 8 + 8 + 4 + 4 = 48$, and there are $48 / 8 = 6$ colourings up to symmetry. They can be listed by the number of black corners: none, one, two adjacent, two opposite, three, four.

**Techniques.** [[tech.count-orbits-by-averaging]].

**Where else.** [[grp.actions.necklace-count]]; [[grp.actions.colouring-count]]; [[grp.actions.cube-colourings]].

</details>

<!-- unit: kind=exercise id=x.tech.count-two-ways.12 form=prove marking=judged level=2 check=attacked -->
**Exercise 12.** Let $K \le H \le G$ be groups, where $G$ may be infinite, with $[G : H] = m$ and $[H : K] = n$ finite. Show that $[G : K] = mn$.

<details>
<summary>Solution</summary>

*How the choice could be made.* The groups may be infinite, so their elements cannot be counted and no equation between orders is available. What is finite is the number of cosets. The left cosets of $K$ in $G$ fall into blocks, one for each coset of $H$, and the blocks can be matched with one another.

Let $g_1 H, \dots, g_m H$ be the left cosets of $H$ in $G$. Each left coset $gK$ of $K$ lies inside the coset $gH$, because $K \le H$, and so inside exactly one of the $g_i H$, since these are disjoint. So the left cosets of $K$ in $G$ are split into $m$ blocks: the block $B_i$ consists of the cosets of $K$ contained in $g_i H$.

Each block has $n$ cosets. The map $hK \mapsto g_i hK$, from the left cosets of $K$ in $H$ to $B_i$, is well defined and injective, because $g_i h K = g_i h' K$ exactly when $hK = h'K$. It is onto: a coset $gK$ in $B_i$ has $g \in g_i H$, so $g = g_i h$ with $h \in H$, and $gK$ is the image of $hK$. So each $B_i$ has $[H : K] = n$ elements, and $[G : K] = mn$.

**Techniques.** [[tech.partition-and-compare-sizes]].

**Where else.** [[grp.cosets.lagrange]]; [[grp.cosets.product-formula]], whose second proof ([[grp.cosets.product-formula.proof-count-cosets-of-k-in-hk]]) writes $HK$ as the disjoint union of $[H : H \cap K]$ left cosets of $K$; [[grp.order.equivalence-and-partition]].

</details>

<!-- unit: kind=exercise id=x.tech.count-two-ways.13 form=explore marking=judged level=3 check=attacked -->
**Exercise 13.** Let $n \ge 3$.

(a) For $n = 3, 4, 5, 6$, count the ordered pairs $(x, y)$ of elements of $D_n$ with $xy = yx$.

(b) Find a formula for the number of commuting pairs in $D_n$, and prove it.

(c) How many conjugacy classes has $D_n$?

(d) For which $n$ do at least half of the ordered pairs of elements of $D_n$ commute?

<details>
<summary>Solution</summary>

*How the choice could be made.* The set of commuting pairs is counted easily by its first entry, once the centralisers in $D_n$ are known. Part (c) asks for something else, the number of classes, and the link is the count of the same set sorted by classes, which gives $k|G|$ ([[tech.count-two-ways.eg-commuting-probability]]). That second count is what makes listing the classes unnecessary.

*Centralisers.* From $s r^k s = r^{-k}$ one gets $r^k \cdot r^j s = r^{j+k} s$ and $r^j s \cdot r^k = r^{j-k} s$, and $r^j s \cdot r^i s = r^{j-i}$. So:

- the rotation $r^k$ commutes with every rotation, and with a reflection exactly when $r^{2k} = e$;
- the reflection $r^j s$ commutes with $r^k$ exactly when $r^{2k} = e$, and with $r^i s$ exactly when $r^{2(j-i)} = e$.

For $n$ odd, $r^{2k} = e$ only for $r^k = e$. So $C(e) = D_n$ has $2n$ elements, each of the $n - 1$ non-trivial rotations has centraliser $\langle r \rangle$ of order $n$, and each of the $n$ reflections has centraliser $\lbrace e, r^j s \rbrace$ of order $2$.

For $n$ even, $r^{2k} = e$ for $r^k = e$ and $r^k = r^{n/2}$. So $e$ and $r^{n/2}$ have centraliser $D_n$, the other $n - 2$ rotations have centraliser $\langle r \rangle$, and the reflection $r^j s$ has centraliser $\lbrace e, r^{n/2}, r^j s, r^{j + n/2} s \rbrace$ of order $4$.

**(b)** Sorting the commuting pairs by the first entry:

$$n \text{ odd:}\quad 2n + (n-1)n + 2n = n(n+3); \qquad n \text{ even:}\quad 2 \cdot 2n + (n-2)n + 4n = n(n+6).$$

**(a)** $n = 3$: $18$; $n = 4$: $40$; $n = 5$: $40$; $n = 6$: $72$.

**(c)** The number of commuting pairs is $k \cdot |D_n| = 2nk$, where $k$ is the number of classes. So $k = (n+3)/2$ for $n$ odd and $k = (n+6)/2$ for $n$ even: $3$, $5$, $4$, $6$ classes for $n = 3, 4, 5, 6$.

**(d)** The proportion is $n(n+3)/(4n^2) = (n+3)/(4n)$ for $n$ odd, which is at least $\tfrac12$ exactly when $n + 3 \ge 2n$, that is, $n \le 3$; and $(n+6)/(4n)$ for $n$ even, which is at least $\tfrac12$ exactly when $n \le 6$. So $n = 3, 4, 6$, with proportions $\tfrac12$, $\tfrac58$ and $\tfrac12$. The value $\tfrac58$ at $n = 4$ is the largest possible for a group that is not abelian.

*What else a reader might find.* As $n$ grows the proportion tends to $\tfrac14$: almost every commuting pair is a pair of rotations. The classes themselves are $\lbrace r^k, r^{-k} \rbrace$ and, for $n$ odd, one class of all reflections, for $n$ even two classes of $n/2$ reflections each; the count in (c) confirms this list without the work of conjugating.

**Techniques.** [[tech.count-two-ways]].

**Where else.** [[grp.actions.commuting-pairs]]; [[grp.zoo.dn]]; [[x.grp.permutations.conjugacy.13]].

</details>

<!-- unit: kind=exercise id=x.tech.count-two-ways.14 form=prove marking=judged level=3 check=attacked -->
**Exercise 14.** Let $G$ be a finite group of order $n$ such that, for every divisor $d$ of $n$, the equation $x^d = e$ has at most $d$ solutions in $G$. Show that $G$ is cyclic.

<details>
<summary>Solution</summary>

*How the choice could be made.* A finite group is cyclic when it has an element of order $n$. The hypothesis bounds the number of elements of each order, and the elements of $G$ are sorted by order with every order dividing $n$. So count $G$ by orders, and compare with the same count for the cyclic group $C_n$, which is the identity $\sum_{d \mid n} \varphi(d) = n$ of the worked instance.

For each divisor $d$ of $n$ let $\psi(d)$ be the number of elements of $G$ of order $d$. The order of every element divides $n$ ([[grp.cosets.order-of-element-divides]]), so counting $G$ by orders gives

$$n = \sum_{d \mid n} \psi(d).$$

*Claim: $\psi(d) \le \varphi(d)$ for every $d$.* If $\psi(d) = 0$ this holds. Otherwise take $x$ of order $d$. The $d$ elements of $\langle x \rangle$ all satisfy $y^d = e$, and by hypothesis there are at most $d$ solutions, so the solutions of $y^d = e$ are exactly the elements of $\langle x \rangle$. Every element of order $d$ is a solution, so it lies in $\langle x \rangle$, and it generates $\langle x \rangle$. A cyclic group of order $d$ has $\varphi(d)$ generators, so $\psi(d) = \varphi(d)$.

By [[tech.count-two-ways.eg-totient-sum]], $\sum_{d \mid n} \varphi(d) = n$. So

$$n = \sum_{d \mid n} \psi(d) \le \sum_{d \mid n} \varphi(d) = n,$$

and equality holds term by term. In particular $\psi(n) = \varphi(n) \ge 1$: $G$ has an element of order $n$, and is cyclic.

**Techniques.** [[tech.count-two-ways]]: $G$ is counted by orders, and compared with $C_n$ counted the same way.

**Where else.** [[grp.foundations.totient-sum]], where $C_n$ is counted by orders in the same way; [[grp.abelian.finite-subgroup-of-field-cyclic]], which applies this exercise to a field, where $x^d = 1$ has at most $d$ roots; [[grp.sylow.elements-of-order-p]].

</details>

<!-- unit: kind=exercise id=x.tech.count-two-ways.15 form=prove marking=judged level=3 check=attacked -->
**Exercise 15.** Let $p$ be a prime and $n \ge 1$. Show that the group $C_p^n$ has as many subgroups of order $p^{n-1}$ as of order $p$, and find that number.

<details>
<summary>Solution</summary>

*How the choice could be made.* Subgroups of order $p$ and of index $p$ are both unlabelled objects, each described by labelled data: a subgroup of order $p$ by any of its $p - 1$ generators, a subgroup of index $p$ by any of the homomorphisms onto $C_p$ that have it as kernel. Count the labelled data directly and again sorted by the subgroup.

Write $E = C_p^n$ additively.

*Subgroups of order $p$.* Count the pairs $(x, L)$ with $L$ a subgroup of order $p$ and $x \ne 0$ in $L$. Sorted by $L$: each $L$ is cyclic of order $p$ with $p - 1$ non-zero elements. Sorted by $x$: each $x \ne 0$ has order $p$ and lies in exactly one such $L$, namely $\langle x \rangle$. So $p^n - 1 = N_1 (p - 1)$, where $N_1$ is the number of subgroups of order $p$.

*Subgroups of order $p^{n-1}$.* These are the subgroups $H$ of index $p$. For such $H$, the quotient $E/H$ has order $p$, so it is cyclic, and composing $E \to E/H$ with an isomorphism $E/H \to C_p$ gives a homomorphism onto $C_p$ with kernel $H$. Conversely, a non-zero homomorphism $f \colon E \to C_p$ is onto, since its image is a non-trivial subgroup of $C_p$, and its kernel has index $p$ ([[grp.homs.first-isomorphism]]).

Count the pairs $(f, H)$ with $f \colon E \to C_p$ a non-zero homomorphism and $H = \ker f$. Sorted by $f$: a homomorphism $E \to C_p$ is determined by the images $c_1, \dots, c_n$ of the $n$ standard generators, and every choice of images gives one, namely $(x_1, \dots, x_n) \mapsto x_1 c_1 + \dots + x_n c_n$; so there are $p^n$ homomorphisms and $p^n - 1$ non-zero ones. Sorted by $H$: the homomorphisms with kernel exactly $H$ are the composites of $E \to E/H$ with the injective homomorphisms $E/H \to C_p$ ([[grp.homs.quotient-universal-property]]), and an injective homomorphism between two groups of order $p$ is an isomorphism; there are $p - 1$ of them ([[grp.homs.aut-of-cyclic]]). So $p^n - 1 = N_{n-1}(p - 1)$.

Hence

$$N_{n-1} = N_1 = \frac{p^n - 1}{p - 1} = 1 + p + \dots + p^{n-1}.$$

For $n = 1$ both numbers are $1$: the subgroup of order $p^0 = 1$ is $\lbrace 0 \rbrace$, the subgroup of order $p$ is $E$ itself, and the argument above goes through unchanged. For $n = 3$ and $p = 2$ the number is $7$, the answer to Problem 3.

**Techniques.** [[tech.count-two-ways]], twice; [[tech.pin-down-a-map-by-generator-images]] for the number of homomorphisms.

**Where else.** [[grp.pgroups.elementary-abelian-subgroup-count]]; [[grp.pgroups.maximal-subgroup-count]]; [[grp.linear.counting-subspaces]].

</details>

## Where it lives

The move is [[tech.count-two-ways]] in the registry. Places where it is used, or where the plan of the library calls for it:

- **Products and cosets of subgroups.** [[grp.cosets.product-formula]] (Proof A, [[grp.cosets.product-formula.proof-fibres-of-multiplication]]), resting on [[grp.cosets.product-fibres]]; [[grp.cosets.intersection-lower-bound]]; [[grp.cosets.double-coset-size]], [[grp.actions.double-coset-size]] and [[grp.cosets.double-coset-counting]].
- **Actions.** [[grp.actions.orbit-stabiliser]] (Proof B there); [[grp.actions.orbit-counting]] and its uses, [[grp.actions.orbits-on-pairs]], [[grp.actions.derangement-exists]] and the colouring counts; [[x.grp.actions.orbit-stabiliser.07]].
- **Commuting pairs and classes.** [[grp.actions.commuting-pairs]], [[grp.cosets.commuting-probability]], [[x.grp.permutations.conjugacy.13]] and [[x.grp.linear.order-of-gl.15]].
- **Elements against subgroups.** [[grp.sylow.elements-of-order-p]], and through it the arguments of [[grp.sylow.order-12]] and [[tech.count-elements-until-no-room]]; [[grp.pgroups.counting-subgroups]] (by pairs of a subgroup and a maximal subgroup containing it, [[grp.pgroups.counting-subgroups.proof-count-pairs-with-maximal-subgroups]]); [[x.grp.abelian.converse-of-lagrange.02]].
- **Subspaces and bases.** [[grp.zoo.elementary-abelian-subgroup-count]], [[grp.pgroups.elementary-abelian-subgroup-count]], [[grp.linear.counting-subspaces]]; and in a different setting, the poles of a finite group of rotations, [[grp.linear.pole-counting-equation]].
- **Permutations.** [[grp.permutations.count-by-cycle-type]], where fillings of a pattern are sorted by the permutation they give; [[x.grp.permutations.cycles.15]].
- **Counting a group by element orders.** [[grp.foundations.totient-sum]] and [[grp.foundations.cyclic-by-counting]].
- **Existence of Sylow subgroups.** Wielandt's proof of [[grp.sylow.existence]] lets $G$ act on its subsets of size $p^n$ and reads the order of a stabiliser from orbit–stabiliser, the first instance above.
- **In this lesson.** Problems 1 to 3; the five worked instances; Exercises 2, 5, 6, 9, 13, 14 and 15. Exercises 1, 3, 4, 7, 8, 10, 11 and 12 are solved by near techniques or by another idea.

## Check record

**State.** This lesson was attacked twice on 2026-12-05, each time by a separate agent given only the lesson file. The first attacker examined every unit, re-derived all the problems and exercises and recomputed the witnesses (all the minimality claims held), and raised $10$ objections (one error, one gap, two unclear, six nits). After they were fixed, a second attacker examined the changed units, including the new Exercise 2, recomputed them ($GL_2(\mathbb{F}_p)$ for $p \le 7$, $D_n$ for $n \le 12$, Exercises 2, 5, 6 and 15, the action of $GL_2(\mathbb{F}_2)$ on the $42$ pairs), confirmed the ten fixes and the check attributes, and raised $6$ more objections (one gap, two unclear, three nits). All $16$ objections were accepted and fixed; none is open, and no unit is disputed. Every unit is marked `attacked`. Nothing here has been read by a mathematician.

**First attack, 5 December 2026.**

1. [[x.tech.count-two-ways.05]], error. The solution said that, unlike Exercise 1, there is no natural way to choose that avoids the overcount. False: writing the three-cycle containing $1$ starting at $1$ gives $5 \times 4 = 20$ choices, and the other three points form $2$ three-cycles, so $40$ by successive choices. *Fixed* (verified by computation): the solution now gets $40$ by successive choices, and uses the count of sequences in two ways for the centraliser, matching the $18$ sequences that give one permutation with the elements of its centraliser through the action of $S_6$ on sequences; $720 = 40 \times 18$ is then a check. The script asserts the successive-choice count and the bijection between the fibre and the centraliser.
2. [[tech.count-two-ways.eg-sylow-count-in-gl2]], gap. "A $2 \times 2$ matrix $N$ with $N^p = 0$ has characteristic polynomial $t^2$" had no reason. *Fixed*: the minimal polynomial divides $t^p$ and the characteristic polynomial, of degree $2$, so it is $t$ or $t^2$, and $N^2 = 0$.
3. Near techniques, [[tech.count-orbits-by-averaging]], unclear. The text said the subgroups of order $4$ in Problem 3 are not the orbits of any action at hand. They are the orbits of $GL_2(\mathbb{F}_2)$, of order $6$, acting freely on the $42$ generating pairs by change of basis, and averaging gives $42/6 = 7$. *Fixed* (verified by computation): the paragraph now says so, and that for a free action the averaging formula collapses to the same division and adds nothing. The script asserts that this is an action, that it is free, that it has $7$ orbits and that each orbit generates one subgroup.
4. [[x.tech.count-two-ways.02]] and [[x.tech.count-two-ways.13]](c), unclear: both cued the move. Exercise 2 was Problem 1 again in the same group with orders $4$ and $6$; part (c) said "without listing the classes". *Fixed*: Exercise 2 is now a different question in $S_5$ (two proper subgroups giving every element as $hk$ in exactly one way), with two answers and a non-example, all asserted by the script; part (c) now asks only how many classes $D_n$ has.
5. Near techniques, [[tech.orbit-sizes-divide-the-order]], nit. "$11$, $8$ and $4$ are not multiples of $3$": the $8$ was spurious, and the exclusion of orbits of size $21$ was not stated. *Fixed*: the cases are $11 - 7b$ for $b = 0, 1$, giving $11$ and $4$, and orbits of size $21$ are excluded since $21 > 11$.
6. [[tech.count-two-ways.eg-orbit-stabiliser]], nit. Marked `script`, but the script did not assert that quarter turns about the vertical axis carry the front face to the four side faces, or that turns about a horizontal axis carry it to the top and the bottom. *Fixed*: the script now asserts both, and that the rotations fixing the front face are the four rotations about the front–back axis.
7. [[x.tech.count-two-ways.06]], Techniques, nit. The registry's [[tech.count-elements-until-no-room]] ends by showing that the count exceeds $|G|$; steps 3 to 5 instead fit $P$ into the $4$ elements left, and the missing step 2 is itself the counting half of that move. *Fixed*: the solution now tags that technique for steps 2 to 5 together and states the variant, with the contradiction form beside it.
8. [[tech.count-two-ways.eg-sylow-count-in-gl2]], nit. It cited [[grp.sylow.sylow-of-gl]], whose statement (the unitriangular matrices form a Sylow $p$-subgroup) the instance never used. *Fixed*: a sentence now says that the unitriangular group is one of the $p + 1$ and the others are its conjugates; the script asserts both for $p = 2, 3, 5$.
9. [[x.tech.count-two-ways.15]], nit. The hypothesis $n \ge 2$ was not needed. *Fixed*: the exercise now allows $n \ge 1$, the solution says what happens for $n = 1$, and the script checks $n = 1$ for $p = 2, 3, 5$.
10. "Where else" in Exercises 10, 12 and 14, nit. Each listed the statement the exercise proves. *Fixed*: each now lists only other places where the move appears.

**Second attack, 5 December 2026.**

1. [[tech.count-two-ways.eg-sylow-count-in-gl2]], gap. "The non-zero $N$ with $N^2 = 0$, which are the non-zero matrices of trace $0$ and determinant $0$" gave no reason. *Fixed* (verified): the instance now argues both directions. By Cayley–Hamilton $N^2 = (\operatorname{tr} N)N - (\det N)I$, so trace and determinant $0$ give $N^2 = 0$; if $N^2 = 0$ and $N \ne 0$ the minimal polynomial is $t^2$, which divides the characteristic polynomial and has the same degree, so they are equal and $\operatorname{tr} N = \det N = 0$. The script now asserts, for $p = 2, 3, 5$, that the $N$ with $N^2 = 0$ are exactly those of trace and determinant $0$, and the two counts $(p-1)p$ and $p$ of solutions of $a^2 + bc = 0$.
2. [[x.tech.count-two-ways.05]], unclear. The solution got $|C(\pi)| = 18$ from a bijection between a fibre and the centraliser and a direct count of $18$ sequences; the count in two ways, $720 = 40 \times 18$, appeared only as a check, so the choice text and the Techniques line claimed a move the solution did not need. *Fixed* (verified by computation): the centraliser is now derived by the move. $S_6$ is sorted by the conjugate $\sigma\pi\sigma^{-1}$; the conjugates are the $40$ permutations of type $(3, 3)$ ([[grp.permutations.conjugacy-is-cycle-type]]) and each batch is a left coset of $C(\pi)$, as in [[tech.count-two-ways.eg-orbit-stabiliser]], so $720 = 40 \cdot |C(\pi)|$. The $18$ sequences remain as an independent check and as the source of the generators. The choice text and the Techniques line now describe this. The script asserts that the sort gives $40$ batches, each a left coset of the centraliser of size $18$.
3. [[x.tech.count-two-ways.10]], unclear. "Both finiteness hypotheses are used" misled: $X$ is finite automatically, and the result holds for any group acting transitively on a finite set. *Fixed* (verified): the sentence is replaced. $X$ is finite since $|X| = [G : G_x] \le |G|$; if $X$ is finite and $G$ is not, apply the result to the finite image of $G$ in the permutations of $X$ and lift; if both are infinite the statement fails, since every rotation in $SO(3)$, acting transitively on the unit sphere, fixes the two points where its axis meets the sphere.
4. [[x.tech.count-two-ways.12]], Where else, nit. [[grp.cosets.index-splits-across-a-subgroup]] does not make the partition move: its planned proof divides two product formulas. *Fixed*: replaced by [[grp.cosets.product-formula]], whose planned second proof writes $HK$ as the disjoint union of $[H : H \cap K]$ left cosets of $K$.
5. Near techniques, [[tech.orbit-sizes-divide-the-order]], nit. "With no $7$ or one $7$" did not say why two or more are excluded. *Fixed*: "(two would make $14 > 11$)"; the script asserts it.
6. Near techniques, [[tech.count-orbits-by-averaging]], nit. "The subgroups of order $4$ are the orbits of $GL_2(\mathbb{F}_2)$" was loose, since an orbit is a set of $6$ pairs. *Fixed*: the subgroups now "correspond to" the orbits, each orbit being the set of $6$ generating pairs of one subgroup; the script asserts that the orbits are exactly these sets.

**Script.** `checks/count-two-ways.py` runs in a few seconds and prints one line for each unit it checks. It builds each finite group concretely, as permutations or as matrices over $\mathbb{F}_p$, and counts by brute force; it does not use the formulas the lesson derives, so it tests their conclusions.

**Units marked `script`** (as well as `attacked`). Every concrete claim in the unit is asserted. [[tech.count-two-ways.eg-orbit-stabiliser]]: the rotation group of the cube, generated by two quarter turns acting on the faces, has order $24$; quarter turns about the vertical axis carry the front face to the four side faces and quarter turns about a horizontal axis carry it to the top and the bottom; the orbit of a face has $6$ elements, and its stabiliser consists of the $4$ rotations about the front–back axis, which fix the back face. [[tech.count-two-ways.eg-orbit-counting]]: the fixed-point counts of $S_3$ on ordered pairs, their sum $12$ and the $2$ orbits. The three false statements: each claim is shown false on its witness, and the correct count holds. For the double coset, the script also confirms that the formula with $H \cap gKg^{-1}$ holds for all subgroups $H, K$ and elements $g$ of $S_3$ and $S_4$, and that the false formula holds in every abelian group of order at most $12$. For the Sylow count, it confirms the witness $D_6$, and that the false claim holds for every prime in a list of all groups of order less than $12$ up to isomorphism. For the classes, it confirms the witness and that $S_3$ is the smallest group that is not abelian. Exercises 1, 2, 4, 5, 6, 8, 9 and 11: Exercise 2 by checking that both answers give every element of $S_5$ exactly once and that the non-example gives $A_5$, and the fibre count of $H \times K$ for all pairs of subgroups of $S_4$; Exercise 5 by listing the permutations of type $(3, 3)$, building them by successive choices, sorting $S_6$ by the conjugate of $(1\,2\,3)(4\,5\,6)$ and checking that each of the $40$ batches is a left coset of the centraliser, of order $18$, checking that the sequences giving $(1\,2\,3)(4\,5\,6)$ are the images of $(1, \dots, 6)$ under the centraliser, and that the three generators generate it; Exercise 6 by computing $n_3$, $n_2$ and the number of elements of order $3$ in all five groups of order $12$ (only $A_4$ has $n_3 = 4$); Exercise 8 by the class sizes of the group of maps $x \mapsto ux + v$ of $\mathbb{Z}/7$ and by solving $3a + 7b = 20$. The three opening problems and the comparisons under "Near techniques" are not units; their concrete claims are asserted as well (Problem 1 for all subgroups of orders $8$ and $6$ of $S_4$; Problem 2 for $n \le 7$; Problem 3 for $C_2^3$, and the formula $p^2 + p + 1$ for $p = 2, 3$; the tetrahedron count $5$; the arithmetic for a group of order $21$ on $11$ points and of order $8$ on $5$ points; the free action of $GL_2(\mathbb{F}_2)$ on the $42$ generating pairs of $C_2^3$, whose orbits are exactly the sets of $6$ pairs generating one subgroup).

**Units not marked `script`, for which the script checks instances only.** Each of these makes a claim for all $n$, all $p$ or all groups, which a script cannot assert in full. [[tech.count-two-ways.eg-totient-sum]]: $n \le 300$, and the count of elements of $C_n$ by order for $n \le 60$. [[tech.count-two-ways.eg-commuting-probability]]: the count $k|G|$ in eighteen groups of order at most $24$, and the bound $\tfrac58$ in the sixteen of them that are not abelian, with equality exactly for $D_4$ and $Q_8$ among them. [[tech.count-two-ways.eg-sylow-count-in-gl2]]: $p = 2, 3, 5$, checking the number of elements of order $p$, the number of non-zero $N$ with $N^2 = 0$, that these are exactly the non-zero $N$ of trace and determinant $0$, the two counts of solutions of $a^2 + bc = 0$, $n_p = p + 1$ by listing the subgroups, and that the unitriangular group is one of them with the others its conjugates. Exercise 3: the twenty groups of even order in the script's list, each with an odd number of elements of order $2$. Exercise 7: every pair $(a, b)$ in $S_4$, $D_6$, $Q_8$ and $A_5$ satisfying the two equations is $(e, e)$. Exercise 10: every transitive subgroup of $S_n$, for $n \le 5$, has an element without fixed points; the remarks on weakening the finiteness hypotheses, and the example of $SO(3)$, are not checked. Exercise 12: finite instances in $S_4$. Exercise 13: $n = 3, \dots, 12$, including the formulas, the class counts and the proportions; the inequalities in (d) are checked for $n \le 60$. Exercise 14: each of $33$ groups of order at most $24$ (every group of order less than $12$, the five of order $12$, and nine more) satisfies the hypothesis exactly when it is cyclic. Exercise 15: the numbers of subgroups of orders $p$ and $p^{n-1}$ in $C_p^n$ for $(p, n) = (2, 1), (3, 1), (5, 1), (2, 2), (2, 3), (2, 4), (3, 2), (3, 3), (5, 2)$.

**Not checked by the script.** The general arguments: the fibre counts, the bounds and the proofs in the exercises marked `judged`.
