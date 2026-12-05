---
id: lesson.tech.count-fixed-points-mod-p
title: Count fixed points modulo p
technique: tech.count-fixed-points-mod-p
state: draft
near:
  - tech.count-two-ways
  - tech.orbit-sizes-divide-the-order
  - tech.interpret-the-fixed-points
  - tech.pair-off-with-an-involution
  - tech.count-orbits-by-averaging
  - tech.act-on-subsets-of-fixed-size
  - tech.restrict-the-action-to-a-subgroup
checks:
  scripts: [checks/count-fixed-points-mod-p.py]
  attack: {date: 2026-12-05, objections: 25, open: 0}
---

# Count fixed points modulo p

Notation used throughout. $p$ is a prime. A *$p$-group* is a group whose order is a power of $p$, $p^0 = 1$ included. When a group $P$ acts on a set $X$, $\operatorname{Fix}_P(X)$ is the set of points of $X$ fixed by every element of $P$. $D_n$ is the group of the $2n$ symmetries of a regular $n$-gon, with $r$ the rotation through one $n$-th of a turn and $s$ a reflection, so that $s r s = r^{-1}$. Permutations compose right to left. $\mathbb{F}_p$ is the field $\mathbb{Z}/p$, and $n_p(G)$ is the number of Sylow $p$-subgroups of a finite group $G$.

## Three problems first

Try each problem before opening its solution.

**Problem 1** (from [[grp.pgroups.centre-nontrivial]]). A group $G$ has $81$ elements. Show that some element of $G$ other than $e$ commutes with every element of $G$.

<details>
<summary>Solution</summary>

Let $G$ act on itself by conjugation, $g \cdot x = g x g^{-1}$ ([[grp.actions.conjugation-action]]). An element $x$ is fixed by every $g$ exactly when $g x g^{-1} = x$ for all $g$, that is, when $x$ commutes with every element of $G$. So $\operatorname{Fix}_G(G) = Z(G)$.

Every orbit of this action has size dividing $|G| = 3^4$ ([[grp.actions.orbit-stabiliser]]), so an orbit of more than one point has size $3$, $9$, $27$ or $81$, a multiple of $3$. The set $G$ is the disjoint union of its orbits, so

$$81 = |Z(G)| + (\text{a sum of multiples of } 3), \qquad |Z(G)| \equiv 81 \equiv 0 \pmod 3.$$

The identity commutes with everything, so $|Z(G)| \ge 1$; being a multiple of $3$, it is at least $3$. So $Z(G)$ holds at least two elements other than $e$.

</details>

**Problem 2** (from [[grp.sylow.counting]]). Let $G$ be a finite group and $P$ a Sylow $p$-subgroup of $G$. Show that the number of Sylow $p$-subgroups of $G$ is congruent to $1$ modulo $p$.

<details>
<summary>Solution</summary>

Let $\Omega$ be the set of Sylow $p$-subgroups of $G$. Conjugation sends a subgroup of order $|P|$ to a subgroup of the same order, so $P$ acts on $\Omega$ by $x \cdot Q = x Q x^{-1}$. Since $P$ is a $p$-group, every orbit of more than one point has size a multiple of $p$, and $|\Omega| \equiv |\operatorname{Fix}_P(\Omega)| \pmod p$.

Which $Q$ are fixed? $P$ itself is. Suppose $Q \in \Omega$ is fixed, so $x Q x^{-1} = Q$ for all $x \in P$; that is, $P \le N_G(Q)$. Inside $N_G(Q)$ the subgroup $Q$ is normal, so $PQ$ is a subgroup, and its order $|P||Q|/|P \cap Q|$ is a power of $p$ ([[grp.cosets.product-formula]]). It contains $Q$, whose order is the largest power of $p$ dividing $|G|$, so $PQ = Q$; likewise $PQ = P$. Hence $Q = P$.

So $P$ is the only fixed point, and $|\Omega| \equiv 1 \pmod p$.

</details>

**Problem 3** (from [[grp.actions.cauchy]]). Let $G$ be a finite group whose order is divisible by $p$. Show that $G$ has an element of order $p$.

<details>
<summary>Solution</summary>

Let $X$ be the set of $p$-tuples $(x_1, \dots, x_p)$ of elements of $G$ with $x_1 x_2 \cdots x_p = e$. The first $p - 1$ entries can be chosen freely and then $x_p = (x_1 \cdots x_{p-1})^{-1}$ is forced, so $|X| = |G|^{p-1}$, a multiple of $p$.

Let the cyclic group $\mathbb{Z}/p$ act on $X$ by rotating the entries: $k$ sends $(x_1, \dots, x_p)$ to $(x_{1+k}, \dots, x_{p+k})$, subscripts read modulo $p$. A rotated tuple is again in $X$: rotating by one place gives the product $x_2 \cdots x_p x_1 = x_1^{-1}(x_1 x_2 \cdots x_p) x_1 = e$. Rotating by $k$ and then by $l$ is rotating by $k + l$, so this is an action of a group of order $p$.

A tuple is fixed by the rotation through one place exactly when $x_1 = x_2 = \dots = x_p$, so the fixed points are the tuples $(x, x, \dots, x)$ with $x^p = e$. Every orbit of more than one point has size $p$, so the number of such $x$ is congruent to $|X| \equiv 0 \pmod p$. One of them is $x = e$. So there are at least $p$ of them, and an element $x \ne e$ with $x^p = e$ has order $p$ ([[grp.foundations.order-of-element]]).

</details>

**What did the three solutions share?**

<details>
<summary>Answer</summary>

In each, a group of prime-power order acted on a finite set: $G$ on itself ($3^4$ elements), $P$ on the Sylow subgroups, $\mathbb{Z}/p$ on tuples. In each, the size of the set was known modulo $p$ ($81 \equiv 0$, $|G|^{p-1} \equiv 0$) or the fixed points were known exactly (only $P$). And in each, the one fact used about the orbits was that an orbit with more than one point has size a multiple of $p$, so that modulo $p$ only the fixed points count.

The conclusions came out in two shapes. In Problems 1 and 3 the set had size $0$ modulo $p$ and one fixed point was known in advance ($e$, and the tuple $(e, \dots, e)$), so there had to be at least $p$; the unknown fixed points were the objects wanted. In Problem 2 the fixed points were found exactly, and the congruence was read in the other direction, as a statement about the size of the set.

In none of them was any orbit found or any class equation written out.

</details>

## The move

Let a group $P$ of order $p^k$ act on a finite set $X$. Each orbit has size $[P : P_x]$, a divisor of $p^k$ ([[grp.actions.orbit-stabiliser]]), so it has size $1$ or a multiple of $p$. The orbits of size $1$ are the fixed points, and $X$ is the disjoint union of its orbits. Hence

$$|X| \equiv |\operatorname{Fix}_P(X)| \pmod p.$$

This is [[grp.actions.fixed-point-congruence]].

**What you need.** A group of prime-power order: often not the group of the problem but a subgroup of it (a Sylow subgroup, a cyclic group of order $p$ that you add). A finite set it acts on. One of two pieces of knowledge: the size of the set modulo $p$, or the set of fixed points.

**What it gives.** In one direction, a fixed point: if $p \nmid |X|$ there is one ([[grp.actions.fixed-point-exists]]), and if $p \mid |X|$ and one fixed point is known there are at least $p$, so at least $p - 1$ others. In the other direction, a congruence: if the fixed points can be counted, the size of the set is known modulo $p$.

**What it does not give.** It says nothing about which points are fixed; turning a fixed point into a statement about the group is a separate step ([[tech.interpret-the-fixed-points]]). It gives no information modulo $p^2$, and none at all when the acting group is not a $p$-group.

## The cue

Reach for the move when a group of prime-power order is in sight, or can be put in sight, and what is wanted is either one object of a certain kind or a count modulo $p$. The object wanted is usually something that a symmetry would leave in place:

- an element that commutes with everything, or with everything in a $p$-subgroup: a fixed point of conjugation;
- a containment $Q \le g H g^{-1}$: a coset $gH$ fixed by $Q$;
- a subgroup normalised by a $p$-group: a fixed point of conjugation on subgroups;
- a vector, a line or a flag fixed by a group of matrices over $\mathbb{F}_p$;
- an element of order $p$: a constant tuple $(x, \dots, x)$ fixed by rotation;
- a congruence such as $n_p \equiv 1$, or $a^p \equiv a$, or $p \mid \binom{p}{k}$: the size of a set on which a $p$-group acts with fixed points that can be listed.

Two numbers to look for: a set whose size is prime to $p$ (an index $[G : P]$ for $P$ a Sylow subgroup, the $p + 1$ lines of $\mathbb{F}_p^2$, an odd number of points for a $2$-group), and a set whose size is a multiple of $p$ together with one point known to be fixed (a $p$-group with $e$, a vector space with $0$).

What looks like the cue and is not:

- **A prime that divides the order of a group that is not a $p$-group.** The congruence fails for such groups (see the first false statement below). Either restrict the action to a Sylow $p$-subgroup ([[tech.restrict-the-action-to-a-subgroup]]) or use the sizes of the orbits as divisors of the order ([[tech.orbit-sizes-divide-the-order]]).
- **A question about how many orbits there are.** The move counts fixed points of the whole group, and only modulo $p$; the number of orbits is an average of fixed points of single elements ([[tech.count-orbits-by-averaging]]). (When the acting group has prime order $p$ the move does give the number of orbits, as for the necklaces of $5$ beads below, but averaging gives it as well.)
- **A question about one permutation or one element.** Its cycles or its powers can be read off, and nothing needs counting.
- **A wish for the fixed points to be exactly the obvious ones.** The move says how many there are modulo $p$, not which they are; Problem 2 needed a separate argument to show that $P$ was the only one.
- **A prime in the statement that is not the prime of the acting group.** The prime that matters is the one whose power is the order of the acting group, not a prime in the statement: Exercise 2 below is a statement about elements of order $3$ that turns on the prime $2$.

## Worked instances

The five instances go from a set handed over with the problem to a set that has to be invented, and from a conclusion that names a fixed point to one that does not mention it.

<!-- unit: kind=example id=tech.count-fixed-points-mod-p.eg-three-pairings check=attacked,script -->
**A $2$-group fixes one of three pairings.** *Serves* [[grp.actions.fixed-point-exists]].

$S_4$ permutes the three ways of splitting $\lbrace 1, 2, 3, 4 \rbrace$ into two pairs,

$$X = \lbrace\, 12|34,\ 13|24,\ 14|23 \,\rbrace,$$

by applying a permutation to the four numbers. Let $P$ be any subgroup of $S_4$ of order $1$, $2$, $4$ or $8$. Since $|X| = 3$ is odd, $|\operatorname{Fix}_P(X)|$ is odd, so it is $1$ or $3$: *every $2$-subgroup of $S_4$ fixes at least one of the three pairings.*

The three cases can be seen. $D_4 = \langle (1\,2\,3\,4), (1\,3) \rangle$, the symmetries of a square with corners $1, 2, 3, 4$ in order, fixes $13|24$, the pairing by diagonals, and exchanges the other two: $(1\,2\,3\,4)$ sends $12|34$ to $23|41 = 14|23$. The subgroup $\langle (1\,2) \rangle$ fixes $12|34$ and exchanges the others. The subgroup $\langle (1\,2)(3\,4), (1\,3)(2\,4) \rangle$ fixes all three.

*A consequence.* $S_4$ moves any pairing to any other ($(2\,3)$ and $(3\,4)$ carry $13|24$ to $12|34$ and to $14|23$), so the stabiliser of each pairing has order $24/3 = 8$. A subgroup $P$ of order $8$ fixes some pairing, so it lies in that pairing's stabiliser, and having the same order it equals it. The three stabilisers are different (only the stabiliser of $12|34$ contains $(1\,2)$), so $S_4$ has exactly three subgroups of order $8$. No subgroup was searched for.

<!-- unit: kind=example id=tech.count-fixed-points-mod-p.eg-fixed-vector-and-flag check=attacked -->
**A $p$-group of matrices over $\mathbb{F}_p$ fixes a vector.** *Serves* [[grp.linear.p-subgroups-fix-a-vector]] and [[grp.pgroups.p-subgroups-of-gl-are-unitriangular]].

Let $P$ be a subgroup of $GL_n(\mathbb{F}_p)$, $n \ge 1$, whose order is a power of $p$. *Then there is a non-zero vector $v \in \mathbb{F}_p^n$ with $A v = v$ for every $A \in P$.*

$P$ acts on the set $V = \mathbb{F}_p^n$ by $A \cdot v = Av$. The set has $p^n$ elements, a multiple of $p$, so the number of fixed vectors is a multiple of $p$. The zero vector is fixed. So at least $p - 1 \ge 1$ non-zero vectors are fixed.

For instance with $p = 3$, $n = 2$ and $P$ generated by $A = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$, which has order $3$: $A(x, y) = (x, x + y)$, so the fixed vectors are the three vectors $(0, y)$.

*Where it leads.* $P$ also acts on the quotient space $V / \langle v \rangle$, of dimension $n - 1$, through a group of $p$-power order, so by induction it fixes a vector there too; continuing builds a basis $v_1, \dots, v_n$ such that each $A \in P$ sends $v_j$ to $v_j$ plus a combination of $v_1, \dots, v_{j-1}$. In that basis every element of $P$ is upper triangular with $1$ on the diagonal. So every $p$-subgroup of $GL_n(\mathbb{F}_p)$ is conjugate into the group of upper unitriangular matrices, which therefore is a Sylow $p$-subgroup ([[grp.sylow.sylow-of-gl]]). The statement is about the shape of matrices; the move enters only through the count of vectors.

<!-- unit: kind=example id=tech.count-fixed-points-mod-p.eg-normal-subgroup-meets-centre check=attacked -->
**A normal subgroup of a $p$-group meets the centre.** *Serves* [[grp.pgroups.normal-meets-centre]].

Let $G$ be a finite $p$-group and $N \ne \lbrace e \rbrace$ a normal subgroup. *Then $N \cap Z(G)$ has at least $p$ elements.*

Since $N$ is normal, $g n g^{-1} \in N$ for $g \in G$ and $n \in N$, so $G$ acts on the set $N$ by conjugation. An element $n$ of $N$ is fixed by all of $G$ exactly when it commutes with every element of $G$, so $\operatorname{Fix}_G(N) = N \cap Z(G)$. The order of $N$ divides $|G|$ ([[grp.cosets.lagrange]]) and is not $1$, so it is a positive power of $p$, and

$$|N \cap Z(G)| \equiv |N| \equiv 0 \pmod p.$$

The identity lies in $N \cap Z(G)$, so this multiple of $p$ is at least $p$.

In $D_4$ with $N = \langle r \rangle$: the fixed points are $e$ and $r^2$, and $r, r^3 = s r s^{-1}$ form one orbit of size $2$. Here the set acted on is a subgroup, and the point known in advance is $e$; Problem 1 is the case $N = G$.

<!-- unit: kind=example id=tech.count-fixed-points-mod-p.eg-fixed-coset-of-a-sylow check=attacked -->
**A $p$-subgroup fixes a coset of a Sylow subgroup.** *Serves* [[grp.sylow.containment]] and [[grp.sylow.conjugacy]].

Let $G$ be finite, $P$ a Sylow $p$-subgroup of $G$, so that $p \nmid [G : P]$, and $Q$ any $p$-subgroup. *Then $Q \le g P g^{-1}$ for some $g \in G$.*

Let $Q$ act on the set $G/P$ of left cosets of $P$ by $x \cdot gP = xgP$. The set has $[G : P]$ elements, which is not a multiple of $p$, so the number of fixed cosets is not a multiple of $p$ either; in particular it is not $0$. Let $gP$ be fixed. Then for every $x \in Q$ we have $xgP = gP$, that is, $g^{-1} x g \in P$, that is, $x \in g P g^{-1}$. So $Q \le g P g^{-1}$. If $Q$ is itself a Sylow $p$-subgroup the two have the same order and $Q = g P g^{-1}$: any two Sylow $p$-subgroups are conjugate.

*In $S_4$ with $p = 2$.* Take $P = D_4$ from the first instance, the stabiliser of $13|24$; its three cosets correspond to the three pairings, $gP$ to $g(13|24)$. The subgroup $Q = \langle (1\,2) \rangle$ fixes the pairing $12|34 = (2\,3)(13|24)$, so it fixes the coset $(2\,3)P$, and indeed $(1\,2) \in (2\,3) P (2\,3)$, the stabiliser of $12|34$.

The move found the coset; the containment came from reading what it means for a coset to be fixed ([[grp.actions.cosets-fixed-by-a-subgroup]]).

<!-- unit: kind=example id=tech.count-fixed-points-mod-p.eg-normaliser-grows check=attacked -->
**A subgroup of $p$-power order and its normaliser.** *Serves* [[grp.actions.p-subgroup-normaliser-congruence]] and [[grp.pgroups.normalisers-grow]].

Let $G$ be finite and $H \le G$ of order $p^m$. *Then $[N_G(H) : H] \equiv [G : H] \pmod p$. In particular, if $G$ is a $p$-group and $H \ne G$, then $H \ne N_G(H)$.*

Here the acting group and the set are cut from the same subgroup: let $H$ act on its own left cosets, $h \cdot gH = hgH$. A coset $gH$ is fixed exactly when $g^{-1} h g \in H$ for every $h \in H$, that is, when $g^{-1} H g \le H$, which for finite subgroups of the same order means $g^{-1} H g = H$, that is, $g \in N_G(H)$. So the fixed cosets are the cosets of $H$ that lie in $N_G(H)$, and there are $[N_G(H) : H]$ of them. The move gives the congruence.

If $G$ is a $p$-group and $H \ne G$, then $[G : H]$ is a positive power of $p$, so $p$ divides $[N_G(H) : H]$. That index is at least $1$, so it is at least $p$, and $N_G(H)$ is strictly larger than $H$.

In $D_4$ with $H = \langle s \rangle$: $N_{D_4}(H) = \lbrace e, r^2, s, r^2 s \rbrace$, and $[N_{D_4}(H) : H] = 2 \equiv 4 = [D_4 : H] \pmod 2$.

The disguise is that the conclusion is a strict containment, and nothing in it mentions a fixed point. The known fixed point is the coset $H$ itself.

## Where it fails

<!-- unit: kind=false-statement id=tech.count-fixed-points-mod-p.false-any-prime-divisor check=attacked,script -->
**False: "if $p$ divides $|G|$, then $|\operatorname{Fix}_G(X)| \equiv |X| \pmod p$ for every action of $G$ on a finite set $X$."**

*Why it is tempting.* The congruence is usually quoted beside Sylow's theorems, where $p$ is any prime dividing $|G|$, and the proof seems to use only that orbit sizes divide $|G|$.

*A witness.* $G = S_3$ acting on $X = \lbrace 1, -1 \rbrace$ by $\sigma \cdot x = \operatorname{sgn}(\sigma)\, x$, with $p = 3$. A transposition exchanges the two points, so no point is fixed by all of $G$: $|\operatorname{Fix}_G(X)| = 0$, while $|X| = 2$, and $0 \not\equiv 2 \pmod 3$. This is as small as a witness can be. Each of $1, 2, 3, 4, 5$ is a power of every prime that divides it, so a group of order at most $5$ is a $p$-group for each prime $p$ dividing its order, and the congruence holds for it; and an action on a set of at most one point fixes every point, so the two sides of the congruence are equal.

*The step that breaks.* The orbit $X$ has size $2 = [S_3 : A_3]$, which divides $6$ and is not a multiple of $3$. For a $p$-group every divisor of the order other than $1$ is a multiple of $p$; for any other group some divisor is not. The repair is to restrict to a Sylow $p$-subgroup: $A_3$ fixes both points, and $2 \equiv 2 \pmod 3$.

<!-- unit: kind=false-statement id=tech.count-fixed-points-mod-p.false-a-fixed-point-for-free check=attacked,script -->
**False: "a $p$-group acting on a finite set whose size is a multiple of $p$ has at least $p$ fixed points."**

*Why it is tempting.* In Problems 1 and 3, and in the instances above on normal subgroups and on vectors, the set had size $0$ modulo $p$ and the conclusion was "at least $p$ fixed points". It is easy to remember the conclusion without the ingredient that produced it.

*A witness.* The group $C_2 = \lbrace e, t \rbrace$ acting on itself by left multiplication: $t$ exchanges the two points, so no point is fixed, and $|X| = 2$ is a multiple of $2$. More generally, a non-trivial $p$-group acting on itself by left multiplication fixes nothing.

There is a degenerate witness as well: any $p$-group, the trivial group included, acting on the empty set. There $|X| = 0$ is a multiple of $p$, and there is no point to fix. Among actions on non-empty sets, the one on $C_2$ is as small as a witness can be: the trivial group fixes every point, and so does any group acting on a set of one point, so an action on a non-empty set without fixed points needs a group with more than one element and a set with at least two points.

*The step that breaks.* The congruence gives $|\operatorname{Fix}| \equiv 0 \pmod p$, and $0$ is a multiple of $p$. The conclusion "at least $p$" needs one fixed point known beforehand: $e$ under conjugation, the zero vector, the tuple $(e, \dots, e)$. Left multiplication has no such point, and the empty set has no point at all.

<!-- unit: kind=false-statement id=tech.count-fixed-points-mod-p.false-only-itself-is-fixed check=attacked,script -->
**False: "for any $p$-subgroup $Q$ of a finite group, the number of conjugates of $Q$ is congruent to $1$ modulo $p$."**

*Why it is tempting.* It is the argument of Problem 2 with "Sylow" left out: let $Q$ act by conjugation on its conjugates, note that $Q$ is fixed, and conclude that the count is $1$ modulo $p$.

*A witness.* $G = D_4$, $p = 2$, $Q = \langle s \rangle$. Its conjugates are $\langle s \rangle$ and $\langle r^2 s \rangle$, since $r s r^{-1} = r^2 s$; there are $2$ of them, and $2 \not\equiv 1 \pmod 2$. No group of order less than $8$ gives a witness: those groups are abelian, where every subgroup is its only conjugate, except $S_3$, whose subgroups of order $2$ are Sylow subgroups (three conjugates) and whose subgroup of order $3$ is normal.

*The step that breaks.* The congruence itself holds: $Q$ acting on the two conjugates fixes both, because $r^2$ is central and so $s$ commutes with $r^2 s$; and $2 \equiv 2$. What fails is the identification of the fixed points. In Problem 2 a fixed $Q'$ forced $Q Q'$ to be a $p$-subgroup containing $Q'$, and maximality of the order of $Q'$ gave $Q Q' = Q'$. Here $Q Q' = \lbrace e, s, r^2 s, r^2 \rbrace$ has order $4$, and nothing forbids it. The count was right; the list of fixed points was wrong.

## Near techniques

**[[tech.count-two-ways]].** Both prove that $p$ divides $\binom{p}{k}$ for $0 < k < p$. *Two ways:* count the pairs $(S, s)$ with $S$ a $k$-element subset of a $p$-element set and $s \in S$. Choosing $S$ first gives $k \binom{p}{k}$; choosing $s$ first gives $p \binom{p-1}{k-1}$. So $p$ divides $k \binom{p}{k}$, and since $p \nmid k$ it divides $\binom{p}{k}$. *Fixed points:* let $\mathbb{Z}/p$ act on the $k$-element subsets of $\mathbb{Z}/p$ by translation. A subset fixed by $S \mapsto S + 1$ contains, with any element, all the others, so it is empty or everything; for $0 < k < p$ there is no fixed subset, and $\binom{p}{k} \equiv 0$. In fact the move is itself a count in two ways (the set point by point, and orbit by orbit) followed by reduction modulo $p$. Counting two ways reaches equalities that have nothing to do with a prime, such as $|HK| = |H||K| / |H \cap K|$ ([[grp.cosets.product-formula]]); the move reaches existence statements, such as Problem 3, where the second count, orbit by orbit, is exact only modulo $p$ and is useful only because some fixed points are known in advance.

**[[tech.orbit-sizes-divide-the-order]].** Both show that a group of order $9$ acting on $7$ points fixes a point: the move says the number of fixed points is $1$, $4$ or $7$; the orbit sizes, from $\lbrace 1, 3, 9 \rbrace$, cannot make $7$ without a $1$. For a group $G$ of order $15$ on $7$ points the orbit sizes settle it in one line: they lie in $\lbrace 1, 3, 5, 15 \rbrace$, and $7$ is not a sum of $3$s and $5$s, so some orbit has size $1$. The move does not apply to $G$ itself, since $15$ is not a prime power. It can be rescued, at a cost: two restrictions and a normality argument. The number of Sylow $5$-subgroups divides $3$ and is $1$ modulo $5$, so there is one, $N$, and it is normal. $N$ fixes $2$ or $7$ of the points, since $7 \equiv 2 \pmod 5$. The set $F$ of points fixed by $N$ is carried to itself by $G$: if $x \in F$, $g \in G$ and $n \in N$, then $n g x = g (g^{-1} n g) x = g x$. A Sylow $3$-subgroup $R$ acting on $F$ fixes one of its points, since $|F|$ is $2$ or $7$, neither a multiple of $3$. That point is fixed by $N$ and by $R$, so by $NR$, which has order $15$ by the product formula and so is $G$. For $p$-groups the two give the same information, because every divisor of $p^k$ other than $1$ is a multiple of $p$; the move is the special case in which the arithmetic of orbit sizes collapses to one congruence.

**[[tech.interpret-the-fixed-points]].** In the instance on cosets of a Sylow subgroup the work divides cleanly: the move produces a fixed coset $gP$, and interpretation turns "$Q$ fixes $gP$" into "$Q \le g P g^{-1}$". Interpretation can be needed without any count. *Let $P$ be a Sylow $p$-subgroup and $Q$ a $p$-subgroup with $Q \le N_G(P)$; show $Q \le P$.* Here $P$ is given as a fixed point of $Q$ acting on the Sylow subgroups, and only the second half of the argument of Problem 2 is needed: $QP$ is a $p$-subgroup containing $P$, so $QP = P$. Conversely, in Problem 3 the fixed points needed only a line of interpreting (a fixed tuple is constant, so it is $(x, \dots, x)$ with $x^p = e$); the whole idea was the count.

**[[tech.pair-off-with-an-involution]].** *A group of even order has an element of order $2$* ([[grp.foundations.even-order-involution]]). Pair each $g$ with $g^{-1}$: the elements paired with themselves are those with $g^2 = e$, and their number has the parity of $|G|$, which is even; $e$ is one of them, so there is another. This is the move for $p = 2$, with the group $\lbrace \text{identity}, \text{inversion} \rbrace$ of order $2$ acting on $G$. It is also Problem 3 for $p = 2$: the pairs $(x_1, x_2)$ with $x_1 x_2 = e$ are the pairs $(x, x^{-1})$, and swapping the entries is inversion. The two part company in both directions. For odd $p$ there is no pairing, and the move needs a group of order $p$, such as the rotations of Problem 3. For $p = 2$ the pairing does not need a group in sight, only a map that is its own inverse, and some of its uses compare two such maps on one set ([[grp.actions.two-squares-by-involutions]]). Where a single pairing does the work, as in Exercise 2, the two are the same argument in two languages, and the choice to be made is of the prime.

**[[tech.count-orbits-by-averaging]].** Both count the necklaces of $5$ beads in $2$ colours, up to rotation. *The move:* the rotation group has order $5$, so every orbit has size $1$ or $5$; the fixed colourings are the $2$ one-colour ones; so $32 = 2 + 5m$ with $m = 6$ orbits of size $5$, and there are $2 + 6 = 8$ necklaces. *Averaging:* the identity fixes $32$ colourings and each of the other four rotations fixes $2$, so there are $(32 + 4 \cdot 2)/5 = 8$. For $4$ beads the move fails: the rotation group has order $4$, orbits of size $2$ and $4$ both occur, and the congruence $16 \equiv 2 \pmod 2$ says nothing about the number of orbits. Averaging gives $(16 + 2 + 4 + 2)/4 = 6$. The move counts orbits only when the acting group has prime order.

**[[tech.act-on-subsets-of-fixed-size]].** In the existence proof of Sylow subgroups ([[grp.sylow.existence]]) the two are used one after the other. Let $|G| = p^a m$ with $p \nmid m$, and let $G$ act by left translation on its subsets of size $p^a$. The number of such subsets, $\binom{p^a m}{p^a}$, is congruent to $m$ modulo $p$ ([[grp.actions.lucas-congruence]]); that congruence is the present move, with a cyclic group of order $p^a$ rotating, all at once, each row of an array of $m$ rows of $p^a$ cells: the subsets of $p^a$ cells that it fixes are the $m$ single rows. The group-theoretic step is not the move: when $m > 1$, $G$ is not a $p$-group and fixes no subset of size $p^a$, so instead one finds an orbit of size prime to $p$; its stabiliser has order divisible by $p^a$, and it acts freely on a subset of $p^a$ elements, so its order is exactly $p^a$. The move needs a $p$-group to act; the subset move is how one gets a $p$-group out of a group that is not one.

**[[tech.restrict-the-action-to-a-subgroup]].** In the instance on cosets of a Sylow subgroup, $G$ acts transitively on $G/P$, so $G$ itself fixes nothing (unless $G = P$, that is, unless $G$ is itself a $p$-group); the move only applies after the action is restricted to the $p$-subgroup $Q$. The same repair rescues the first false statement above. Restriction is often used with no prime in sight: a conjugacy class of $S_n$ inside $A_n$ is one orbit of $S_n$ and splits into at most two orbits of the subgroup $A_n$ of index $2$ ([[grp.permutations.class-splitting-in-an]]). Restriction chooses who acts; the move is one thing to do once a $p$-group is acting.

## Choose the technique

Sixteen exercises. Some are solved by the move of this lesson and some are not; deciding which is part of each exercise.

<!-- unit: kind=exercise id=x.tech.count-fixed-points-mod-p.01 form=true-false marking=rule level=1 check=attacked,script -->
**Exercise 1.** True or false? Whenever a group of order $25$ acts on a set of $12$ points, at least two of the points are fixed by the whole group.

<details>
<summary>Solution</summary>

*How the choice could be made.* The group has prime-power order $5^2$, the set has a known size, and the question is about points fixed by the whole group.

**Answer.** True.

Every orbit has size dividing $25$, so size $1$, $5$ or $25$, and the orbits of size $1$ are the fixed points. Hence the number of fixed points is congruent to $12$, that is to $2$, modulo $5$, and it lies between $0$ and $12$. So it is $2$, $7$ or $12$, and at least $2$.

All three values occur: let $C_{25} = \langle g \rangle$ act on $\mathbb{Z}/5 \sqcup \mathbb{Z}/5 \sqcup \lbrace a, b \rbrace$ by letting $g$ add $1$ in each copy of $\mathbb{Z}/5$ and fix $a$ and $b$ (two fixed points); use one copy of $\mathbb{Z}/5$ and seven fixed points; or let the whole group act as the identity.

**Techniques.** [[tech.count-fixed-points-mod-p]].

**Where else.** [[x.grp.actions.fixed-point-congruence.05]] asks which counts of fixed points are possible for a group of order $27$ on $10$ points; [[grp.actions.fixed-point-exists]].

</details>

<!-- unit: kind=exercise id=x.tech.count-fixed-points-mod-p.02 form=true-false marking=rule level=1 check=attacked -->
**Exercise 2.** True or false? In every finite group the number of elements of order $3$ is even.

<details>
<summary>Solution</summary>

*How the choice could be made.* The prime $3$ in the statement invites a count modulo $3$, but no group of order $3$ is acting on anything, and the group is arbitrary. The question is about parity, and inversion is a map of order at most $2$ on the set of elements of order $3$. So the move is available, but with the prime $2$: a pairing by an involution is the move for $p = 2$.

**Answer.** True.

If $x$ has order $3$ then so does $x^{-1}$, since $x^{-1} = x^2$ and $(x^{-1})^k = e$ exactly when $x^k = e$. And $x^{-1} \ne x$, since $x^{-1} = x$ would give $x^2 = e$, and $3 \nmid 2$. So $x \mapsto x^{-1}$ splits the elements of order $3$ into pairs $\lbrace x, x^{-1} \rbrace$ of two different elements, and their number is even. (It may be $0$, as in $C_2$.)

**Techniques.** [[tech.pair-off-with-an-involution]], [[tech.count-fixed-points-mod-p]]. The same argument in the language of this lesson: the group of order $2$ generated by inversion acts on the elements of order $3$ with no fixed point, so their number is congruent to $0$ modulo $2$. The relevant prime is $2$, not $3$.

**Where else.** [[grp.foundations.even-order-involution]], whose planned proof pairs each element with its inverse. For any prime $p$, the elements of order $p$ fall into the subgroups of order $p$, $p - 1$ in each, and two different such subgroups share only $e$; so their number is a multiple of $p - 1$, which for $p = 3$ is the present statement. That count appears in the proof of [[grp.actions.solutions-of-x-to-the-p]], which is the rotation argument of Problem 3: it reads the number of solutions of $x^p = e$ off the fixed tuples.

</details>

<!-- unit: kind=exercise id=x.tech.count-fixed-points-mod-p.03 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 3.** An element $\sigma$ of $S_{13}$ has order $3$. Which numbers can occur as the number of points of $\lbrace 1, \dots, 13 \rbrace$ that $\sigma$ fixes?

<details>
<summary>Solution</summary>

*How the choice could be made.* A group of order $3$, namely $\langle \sigma \rangle$, acts on $13$ points, so the move gives a congruence. But the question is about one permutation, whose cycle type answers it completely.

**Answer.** $1$, $4$, $7$ and $10$.

The order of a permutation is the least common multiple of its cycle lengths ([[grp.permutations.order-from-cycle-type]]), so $\sigma$ has order $3$ exactly when all its cycles have length $1$ or $3$ and at least one has length $3$. With $k$ cycles of length $3$, where $1 \le k$ and $3k \le 13$, the number of fixed points is $13 - 3k$, which for $k = 1, 2, 3, 4$ is $10, 7, 4, 1$. Each occurs, for instance with the $3$-cycles $(1\,2\,3)$, $(4\,5\,6)$, $(7\,8\,9)$, $(10\,11\,12)$ taken $k$ at a time.

The move alone gives only "congruent to $13 \equiv 1$ modulo $3$", which leaves $13$ in the list; excluding it needs $\sigma \ne e$, and showing that each remaining value occurs needs a construction. The cycle type does all three at once.

**Techniques.** None from the registry. The solution reads off the cycle type.

**Where else.** [[grp.permutations.cycle-decomposition]]; [[grp.permutations.conjugacy-is-cycle-type]], where cycle types also decide conjugacy.

</details>

<!-- unit: kind=exercise id=x.tech.count-fixed-points-mod-p.04 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 4.** The $6$ beads of a necklace are each coloured black or white. Two colourings are the same necklace if one is a rotation of the other. How many necklaces are there?

<details>
<summary>Solution</summary>

*How the choice could be made.* The rotations form a group of order $6$, not a prime power, and the question asks for a number of orbits, not for fixed points. Both point away from the move and towards averaging.

**Answer.** $14$.

The rotation group $C_6 = \langle \rho \rangle$ acts on the $2^6 = 64$ colourings. The rotation $\rho^k$ fixes a colouring exactly when the colouring is constant on each cycle of $\rho^k$ on the six positions; $\rho^k$ has $\gcd(k, 6)$ cycles, so it fixes $2^{\gcd(k, 6)}$ colourings. For $k = 0, \dots, 5$ these are $64, 2, 4, 8, 4, 2$, with sum $84$. By [[grp.actions.orbit-counting]] the number of orbits is $84 / 6 = 14$.

A count modulo $2$ or $3$ would say little: orbits of sizes $1$, $2$, $3$ and $6$ all occur (for instance black–white–black–white–black–white has an orbit of size $2$, and black–black–white–black–black–white one of size $3$).

**Techniques.** [[tech.count-orbits-by-averaging]].

**Where else.** [[grp.actions.necklace-count]]; [[grp.actions.colouring-count]].

</details>

<!-- unit: kind=exercise id=x.tech.count-fixed-points-mod-p.05 form=true-false marking=rule level=2 check=attacked -->
**Exercise 5.** True or false?

(a) Every subgroup of $S_9$ of order $16$ fixes at least one of the points $1, \dots, 9$.

(b) Every subgroup of $S_6$ of order $9$ fixes at least one of the points $1, \dots, 6$.

<details>
<summary>Solution</summary>

*How the choice could be made.* A subgroup of a symmetric group acts on the points, and here its order is a prime power. Compare the number of points with the prime.

**Answer.** (a) True. (b) False.

(a) A subgroup $H$ of order $2^4$ acts on $\lbrace 1, \dots, 9 \rbrace$, and the number of points it fixes is congruent to $9$ modulo $2$, so it is odd, and not $0$.

(b) Now $6 \equiv 0 \pmod 3$, so the congruence allows no fixed point, and there is none in $H = \langle (1\,2\,3), (4\,5\,6) \rangle$. The two $3$-cycles are disjoint, so they commute, and $H = \lbrace (1\,2\,3)^i (4\,5\,6)^j : 0 \le i, j \le 2 \rbrace$ has $9$ elements. Its orbits are $\lbrace 1, 2, 3 \rbrace$ and $\lbrace 4, 5, 6 \rbrace$.

**Techniques.** [[tech.count-fixed-points-mod-p]] for (a). For (b) the move only fails to rule out a witness, and the witness is built directly.

**Where else.** [[grp.sylow.sylow-of-sn]], where Sylow subgroups of $S_n$ are built from disjoint cycles as in (b); [[tech.count-fixed-points-mod-p.eg-three-pairings]].

</details>

<!-- unit: kind=exercise id=x.tech.count-fixed-points-mod-p.06 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 6.** A group $G$ has order $48$. Which values do the conditions of Sylow's theorems allow for $n_2(G)$ and for $n_3(G)$?

<details>
<summary>Solution</summary>

*How the choice could be made.* The congruence $n_p \equiv 1 \pmod p$ was proved by the move (Problem 2), but here it is a known theorem to be applied, together with the divisibility of the index. Nothing needs to act.

**Answer.** $n_2 \in \lbrace 1, 3 \rbrace$ and $n_3 \in \lbrace 1, 4, 16 \rbrace$.

$48 = 2^4 \cdot 3$. By [[grp.sylow.counting]], $n_2$ divides $3$ and is odd: $1$ or $3$. And $n_3$ divides $16$ and is $1$ modulo $3$: of $1, 2, 4, 8, 16$ the ones that qualify are $1$, $4$ ($= 1 + 3$) and $16$ ($= 1 + 15$); $2$ and $8$ are $2$ modulo $3$.

**Techniques.** [[tech.narrow-the-sylow-count]].

**Where else.** [[grp.sylow.arithmetic-condition]]; [[grp.sylow.eg-order-twenty]].

</details>

<!-- unit: kind=exercise id=x.tech.count-fixed-points-mod-p.07 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 7.** The argument below sets out to prove that every normal subgroup of order $p^2$ of a finite $p$-group $G$ lies in the centre $Z(G)$. Exactly one step is wrong. Which, and why? Is the claim true?

1. Since $N$ is normal, $g n g^{-1} \in N$ for all $g \in G$, $n \in N$, so $G$ acts on $N$ by conjugation.
2. An element of $N$ is fixed by all of $G$ exactly when it commutes with every element of $G$, so the fixed points are the elements of $N \cap Z(G)$.
3. $G$ is a $p$-group and $|N| = p^2$, so $|N \cap Z(G)| \equiv 0 \pmod p$.
4. $e \in N \cap Z(G)$, so $|N \cap Z(G)| \ge p$.
5. $N \cap Z(G)$ is a subgroup of $N$ whose elements commute with all of $N$, so it is normal in $N$; by step 4 and Lagrange's theorem $N / (N \cap Z(G))$ has order $1$ or $p$, and so it is cyclic.
6. A group whose quotient by a central subgroup is cyclic is abelian. Since $N / (N \cap Z(G))$ is cyclic, every element of $N$ commutes with every element of $G$, so $N \le Z(G)$.

<details>
<summary>Solution</summary>

*How the choice could be made.* Steps 1 to 4 are the move, made correctly: a $p$-group, a set of size $0$ modulo $p$, one known fixed point. The move can only give "at least $p$ central elements in $N$"; any step claiming more must have another source, so look there.

**Answer.** Step 6. The claim is false.

The quoted fact is about a group and its own centre: if $K \le Z(N)$ and $N/K$ is cyclic, then $N$ is abelian. Here $K = N \cap Z(G)$ does lie in $Z(N)$, so step 6 proves that $N$ is abelian, which says that elements of $N$ commute with elements of $N$. It says nothing about elements of $G$ outside $N$. (The fact misapplied is the one behind [[tech.rule-out-cyclic-central-quotient]].)

*Witness.* In $D_4$, $N = \langle r \rangle$ has order $4 = 2^2$ and is normal (it has index $2$). It is abelian, as step 6 correctly shows, but $s r s^{-1} = r^{-1} \ne r$, so $r \notin Z(D_4)$. Here $N \cap Z(D_4) = \lbrace e, r^2 \rbrace$ has exactly $p = 2$ elements, as steps 3 and 4 allow.

**Techniques.** None from the registry. The solution locates a misapplied fact; steps 1 to 4, which it checks, are [[tech.count-fixed-points-mod-p]].

**Where else.** [[grp.pgroups.false-normal-of-order-p-squared-central]]; [[grp.pgroups.normal-of-order-p-central]], the true statement for order $p$, where step 4 already forces $N \cap Z(G) = N$.

</details>

<!-- unit: kind=exercise id=x.tech.count-fixed-points-mod-p.08 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 8.** For each part, give an example or show that none exists.

(a) A group of order $12$ and an action of it on a set of $5$ points in which no point is fixed by the whole group.

(b) A group of order $20$ and an action of it on a set of $3$ points in which no point is fixed by the whole group.

<details>
<summary>Solution</summary>

*How the choice could be made.* Neither $12$ nor $20$ is a prime power, so the move does not apply to the group itself. What is available is that every orbit has size dividing the order of the group, and the set is the disjoint union of the orbits.

**Answer.** (a) Exists. (b) Does not exist.

(a) Orbit sizes must divide $12$, and $5 = 2 + 3$. So look for orbits of sizes $2$ and $3$. Let $C_{12} = \mathbb{Z}/12$ act on the set $\mathbb{Z}/2 \sqcup \mathbb{Z}/3$ by $k \cdot a = a + k$, the sum taken in $\mathbb{Z}/2$ or $\mathbb{Z}/3$ according to where $a$ lies. This is an action because reduction from $\mathbb{Z}/12$ to $\mathbb{Z}/2$ and to $\mathbb{Z}/3$ respects addition, and the element $1$ moves every point.

The group matters, not only its order: $A_4$ has no action on $5$ points without a fixed point. An orbit of size $2$ would have a stabiliser of index $2$, and $A_4$ has no subgroup of order $6$; so the orbits have sizes among $1, 3, 4, 6, 12$, and $5$ cannot be made from $3$, $4$, $6$, $12$.

(b) Orbit sizes must divide $20$ and be at most $3$, so they are $1$ or $2$. A set of $3$ points cannot be split into orbits of size $2$ alone, so some orbit has size $1$: some point is fixed.

The move can be brought into (b), but only through the image of the group. An action of $G$ on the $3$ points is a homomorphism from $G$ to the group of their permutations, which has order $6$; its image has order dividing both $20$ and $6$ ([[grp.homs.first-isomorphism]], [[grp.cosets.lagrange]]), so $1$ or $2$. That image is a $2$-group acting on an odd number of points, so it fixes one, and a point fixed by the image is fixed by $G$. The orbit sizes need neither the homomorphism nor the isomorphism theorem. In (a) there is no such rescue: the image of $C_{12}$ in the permutations of the $5$ points is generated by a transposition times a disjoint $3$-cycle, and has order $6$.

**Techniques.** [[tech.orbit-sizes-divide-the-order]].

**Where else.** [[grp.actions.decomposition-into-orbits]]; [[grp.permutations.a4-no-subgroup-of-order-6]], used in the remark on $A_4$.

</details>

<!-- unit: kind=exercise id=x.tech.count-fixed-points-mod-p.09 form=prove marking=judged level=2 check=attacked -->
**Exercise 9.** Let $G$ be a finite group, $P$ a Sylow $p$-subgroup of $G$, and $H$ a subgroup of $G$ whose index $[G : H]$ is not divisible by $p$. Prove that some conjugate of $P$ lies in $H$, and that it is a Sylow $p$-subgroup of $H$.

<details>
<summary>Solution</summary>

*How the choice could be made.* A containment of a conjugate is wanted, which is what a fixed coset gives; a $p$-group is at hand ($P$), and a set of size prime to $p$ is at hand ($G/H$).

Let $P$ act on the left cosets of $H$ by $x \cdot gH = xgH$. There are $[G : H]$ cosets, a number not divisible by $p$, and $P$ is a $p$-group, so the number of fixed cosets is not divisible by $p$ and is therefore not $0$. Let $gH$ be fixed. Then $xgH = gH$ for every $x \in P$, so $g^{-1} x g \in H$ for every $x \in P$, that is, $g^{-1} P g \le H$.

The subgroup $g^{-1} P g$ has order $|P|$, the largest power of $p$ dividing $|G|$. Since $|H| = |G| / [G : H]$ and $p \nmid [G : H]$, that same power of $p$ is the largest dividing $|H|$. So $g^{-1} P g$ is a Sylow $p$-subgroup of $H$.

**Techniques.** [[tech.count-fixed-points-mod-p]], [[tech.interpret-the-fixed-points]].

**Where else.** [[tech.count-fixed-points-mod-p.eg-fixed-coset-of-a-sylow]] uses the same argument, with the cosets those of a Sylow subgroup and any $p$-subgroup acting on them; [[grp.sylow.containment.proof-fixed-coset]]; [[grp.sylow.sylow-of-subgroup]].

</details>

<!-- unit: kind=exercise id=x.tech.count-fixed-points-mod-p.10 form=prove marking=judged level=2 check=attacked -->
**Exercise 10.** Let $G$ be a finite group and $N$ a normal subgroup of $G$ whose index $[G : N]$ is not divisible by $p$. Prove that every subgroup of $G$ of $p$-power order lies in $N$.

<details>
<summary>Solution</summary>

*How the choice could be made.* The statement resembles Exercise 9, but $N$ is normal, so there is a quotient group $G/N$, and the conclusion is about $N$ itself rather than a conjugate. A quotient whose order is prime to $p$ leaves no room for an image of a $p$-group.

Let $Q \le G$ with $|Q| = p^a$, and let $\pi \colon G \to G/N$ be the quotient map. The image $\pi(Q) = QN/N$ is a subgroup of $G/N$, so its order divides $[G : N]$ ([[grp.cosets.lagrange]]). It is also the image of $Q$ under a homomorphism, so its order divides $|Q| = p^a$ ([[grp.homs.first-isomorphism]]). A number dividing both $p^a$ and a number prime to $p$ is $1$. So $\pi(Q)$ is the identity subgroup of $G/N$, that is, $Q \le N$.

The move of this lesson would also work, letting $Q$ act on the cosets of $N$ as in Exercise 9; normality then turns $g^{-1} Q g \le N$ into $Q \le N$. The quotient argument needs no action.

**Techniques.** [[tech.work-in-a-quotient]].

**Where else.** [[grp.sylow.normal-sylow-index.proof-p-element-from-the-quotient]], which follows an element into $G/N$ and compares orders there; [[grp.sylow.product-with-normal-p-subgroup.proof-second-isomorphism]], which bounds the order of $NT/N$ by that of $T$.

</details>

<!-- unit: kind=exercise id=x.tech.count-fixed-points-mod-p.11 form=prove marking=judged level=2 check=attacked -->
**Exercise 11.** Let $G$ be a group of order $p^n$ and $0 \le k \le n$. You may use that the number of subgroups of $G$ of order $p^k$ is congruent to $1$ modulo $p$. Prove that the number of *normal* subgroups of $G$ of order $p^k$ is also congruent to $1$ modulo $p$.

<details>
<summary>Solution</summary>

*How the choice could be made.* The normal subgroups are a part of a set whose size is known modulo $p$, and they are exactly the members of that set that conjugation leaves in place. The acting group, $G$ itself, is a $p$-group.

Let $\mathcal{S}$ be the set of subgroups of $G$ of order $p^k$. Conjugation by $g$ sends a subgroup of order $p^k$ to a subgroup of order $p^k$, and $g \cdot K = g K g^{-1}$ is an action of $G$ on $\mathcal{S}$ ([[grp.actions.conjugation-on-subgroups]]). A subgroup $K$ is fixed by every $g$ exactly when $g K g^{-1} = K$ for all $g$, that is, when $K$ is normal. Since $G$ is a $p$-group, the number of normal subgroups of order $p^k$ is congruent to $|\mathcal{S}|$ modulo $p$, and $|\mathcal{S}| \equiv 1$ by the fact allowed.

For example, $D_4$ has five subgroups of order $2$, of which one, $\langle r^2 \rangle$, is normal; and three subgroups of order $4$, all normal.

**Techniques.** [[tech.count-fixed-points-mod-p]], [[tech.act-by-conjugation-on-subgroups]].

**Where else.** [[grp.pgroups.counting-normal-subgroups]]; [[grp.pgroups.counting-subgroups.proof-conjugation-then-induct-through-the-centre]], which makes the same reduction from all subgroups to the normal ones and then counts the normal ones by induction; [[x.grp.actions.fixed-point-congruence.15]].

</details>

<!-- unit: kind=exercise id=x.tech.count-fixed-points-mod-p.12 form=order-lines marking=rule level=2 check=attacked,script -->
**Exercise 12.** The lines below, put in the right order, prove that every group $G$ of order $p^2$ is abelian. Two lines do not belong. Give the order and name the two lines that do not belong.

- A. Then $G / Z(G)$ has order $p$, so it is cyclic.
- B. So $|Z(G)|$ is $p$ or $p^2$, by Lagrange's theorem.
- C. Every element of $G$ other than $e$ has order $p$, so $G$ is a vector space over $\mathbb{F}_p$.
- D. Hence $|Z(G)| = p^2$, so $Z(G) = G$, and $G$ is abelian.
- E. $Z(G) \ne \lbrace e \rbrace$, because $G$ is a non-trivial $p$-group.
- F. A group whose quotient by its centre is cyclic is abelian; so $G$ would be abelian and $Z(G) = G$, of order $p^2$, contradicting $|Z(G)| = p$.
- G. A subgroup of order $p$ has index $p$, the smallest prime dividing $|G|$, so it is normal, and $G$ is the direct product of two such subgroups.
- H. Suppose $|Z(G)| = p$.

<details>
<summary>Solution</summary>

*How the choice could be made.* The group is a $p$-group, which suggests the move; but the move gives only that the centre is non-trivial, which is a known theorem (line E). The real work is to show that the centre cannot be exactly of order $p$, and that is an argument about the quotient by the centre.

**Answer.** E, B, H, A, F, D. Lines C and G do not belong.

Line C is false: $C_{p^2}$ has elements of order $p^2$. Line G asserts that $G$ is a direct product of two subgroups of order $p$, which is false for $C_{p^2}$ (it has only one subgroup of order $p$); and it is not needed.

**Techniques.** [[tech.rule-out-cyclic-central-quotient]]. Line E cites [[grp.pgroups.centre-nontrivial]], whose proof is the argument of Problem 1 of this lesson; here it is used, not proved.

**Where else.** [[grp.pgroups.order-p-squared.proof-quotient-by-centre-cyclic]]; [[grp.pgroups.centre-index-at-least-p-squared]].

</details>

<!-- unit: kind=exercise id=x.tech.count-fixed-points-mod-p.13 form=prove marking=judged level=2 check=attacked -->
**Exercise 13.** Let $G$ be a group of order $12$. Prove that $G$ has a normal Sylow $2$-subgroup or a normal Sylow $3$-subgroup.

<details>
<summary>Solution</summary>

*How the choice could be made.* A question about normal Sylow subgroups of a group of a given order: the Sylow counts narrow the possibilities, and when a Sylow subgroup has prime order its elements can be counted. Fixed points play no part beyond what is already in Sylow's theorems.

By [[grp.sylow.counting]], $n_3$ divides $4$ and is $1$ modulo $3$, so $n_3 \in \lbrace 1, 4 \rbrace$. If $n_3 = 1$, the Sylow $3$-subgroup is normal ([[grp.sylow.normal-iff-unique]]). Suppose $n_3 = 4$. The four Sylow $3$-subgroups have order $3$, so two different ones meet only in $e$ (their intersection is a proper subgroup of a group of prime order). Each holds $2$ elements of order $3$, so $G$ has $4 \cdot 2 = 8$ elements of order $3$. That leaves $12 - 8 = 4$ elements whose order is not $3$. A Sylow $2$-subgroup has $4$ elements, none of order $3$, so it consists of exactly those $4$ elements. Hence there is only one Sylow $2$-subgroup, and it is normal.

$A_4$ shows that the second case occurs: it has four Sylow $3$-subgroups and the normal Sylow $2$-subgroup $\lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$.

**Techniques.** [[tech.narrow-the-sylow-count]], [[tech.count-elements-until-no-room]].

**Where else.** [[grp.sylow.order-12]]; [[grp.sylow.order-p2q]].

</details>

<!-- unit: kind=exercise id=x.tech.count-fixed-points-mod-p.14 form=prove marking=judged level=3 check=attacked -->
**Exercise 14.** Let $G$ be a finite group and $Q$ a subgroup of $p$-power order. Prove that the number of Sylow $p$-subgroups of $G$ that contain $Q$ is congruent to $1$ modulo $p$.

<details>
<summary>Solution</summary>

*How the choice could be made.* A count modulo $p$ is wanted, the Sylow subgroups form a set whose size is known modulo $p$ (Problem 2), and a $p$-group, $Q$, can act on it by conjugation. The question is then whether the fixed points are exactly the Sylow subgroups containing $Q$.

Let $\Omega$ be the set of Sylow $p$-subgroups of $G$, so $|\Omega| \equiv 1 \pmod p$ by [[grp.sylow.counting]]. Let $Q$ act on $\Omega$ by conjugation. Since $Q$ is a $p$-group, $|\operatorname{Fix}_Q(\Omega)| \equiv |\Omega| \equiv 1 \pmod p$. It remains to show that $R \in \Omega$ is fixed by $Q$ exactly when $Q \le R$.

If $Q \le R$ then $x R x^{-1} = R$ for every $x \in Q$, so $R$ is fixed. Conversely, let $R$ be fixed, so $Q \le N_G(R)$. In $N_G(R)$ the subgroup $R$ is normal, so $QR$ is a subgroup of order $|Q||R| / |Q \cap R|$ ([[grp.cosets.product-formula]]), a power of $p$. It contains $R$, whose order is the largest power of $p$ dividing $|G|$, so $QR = R$, and $Q \le R$.

Taking $Q = \lbrace e \rbrace$ recovers $n_p \equiv 1$; taking $Q$ a Sylow subgroup gives $1$, since a Sylow subgroup lies in no Sylow subgroup but itself. In $S_4$ with $p = 2$: $\langle (1\,2) \rangle$ lies in one of the three Sylow $2$-subgroups, and $\langle (1\,2)(3\,4) \rangle$ in all three.

The argument needs $R$ to be a Sylow subgroup; with $p$-subgroups of a smaller order in place of Sylow subgroups the identification of the fixed points fails (the third false statement above).

**Techniques.** [[tech.count-fixed-points-mod-p]], [[tech.interpret-the-fixed-points]].

**Where else.** [[grp.sylow.conjugacy.proof-fixed-point-among-conjugates]]; [[grp.sylow.counting.proof-orbit-stabiliser-on-sylows]], where a Sylow subgroup acts on the Sylow subgroups and its fixed points are identified in the same way.

</details>

<!-- unit: kind=exercise id=x.tech.count-fixed-points-mod-p.15 form=prove marking=judged level=3 check=attacked -->
**Exercise 15.** Let $A$ be an $m \times m$ matrix whose entries are non-negative integers. Prove that $\operatorname{tr}(A^p) \equiv \operatorname{tr}(A) \pmod p$. Then deduce the same congruence for every $m \times m$ matrix with integer entries.

<details>
<summary>Solution</summary>

*How the choice could be made.* No group is in the statement, but a congruence modulo a prime between a $p$-th power and its base is the shape of Fermat's little theorem, which is the case $m = 1$. The trace of $A^p$ is a sum of products of $p$ entries arranged in a cycle, and a cyclic group of order $p$ can rotate a cycle of length $p$.

*Part 1.* By the definition of the matrix product,

$$\operatorname{tr}(A^p) = \sum_{i_1, \dots, i_p} a_{i_1 i_2} a_{i_2 i_3} \cdots a_{i_{p-1} i_p} a_{i_p i_1},$$

the sum over all $p$-tuples of indices in $\lbrace 1, \dots, m \rbrace$. Each product counts something. Let $X$ be the set of pairs $(i, c)$ where $i = (i_1, \dots, i_p)$ is a tuple of indices and $c = (c_1, \dots, c_p)$ is a tuple of integers with $1 \le c_j \le a_{i_j i_{j+1}}$ for each $j$, subscripts read modulo $p$ (so $i_{p+1} = i_1$). For a fixed $i$ there are $a_{i_1 i_2} \cdots a_{i_p i_1}$ choices of $c$, so $|X| = \operatorname{tr}(A^p)$. (Picture $a_{jk}$ arrows from $j$ to $k$, numbered $1, \dots, a_{jk}$; then $X$ is the set of closed walks of $p$ steps, with a starting point.)

Let $\mathbb{Z}/p$ act on $X$ by rotating both tuples together: $1$ sends $(i, c)$ to $((i_2, \dots, i_p, i_1), (c_2, \dots, c_p, c_1))$. The condition $c_j \le a_{i_j i_{j+1}}$ is the same list of conditions in a new order, so $X$ is mapped to itself; and rotating $p$ times returns every pair to itself, so this is an action of a group of order $p$. A pair is fixed exactly when $i_1 = \dots = i_p = i$ and $c_1 = \dots = c_p$, with $1 \le c_1 \le a_{ii}$; there are $\sum_i a_{ii} = \operatorname{tr}(A)$ such pairs. So $\operatorname{tr}(A^p) \equiv \operatorname{tr}(A) \pmod p$.

*Part 2.* Let $A$ have integer entries, and let $B$ be the matrix whose $(j, k)$ entry is the remainder of $a_{jk}$ on division by $p$, so that $B$ has non-negative entries and $B \equiv A$ entry by entry modulo $p$. The entries of $A^p$ are sums of products of entries of $A$, built by additions and multiplications only, and congruences modulo $p$ survive additions and multiplications; so $A^p \equiv B^p$ entry by entry, and $\operatorname{tr}(A^p) \equiv \operatorname{tr}(B^p)$. Likewise $\operatorname{tr}(A) \equiv \operatorname{tr}(B)$. Part 1 for $B$ gives $\operatorname{tr}(B^p) \equiv \operatorname{tr}(B)$, and so $\operatorname{tr}(A^p) \equiv \operatorname{tr}(A) \pmod p$.

(Adding a multiple of the identity to $A$ would not do instead: it changes only the diagonal, and a negative entry off the diagonal stays negative.)

**Techniques.** [[tech.build-a-set-to-act-on]], [[tech.count-fixed-points-mod-p]].

**Where else.** [[grp.actions.fermat-and-wilson]] is the case $m = 1$; [[grp.actions.cauchy.proof-rotate-tuples-with-product-e]] rotates tuples in the same way; [[x.grp.actions.fixed-point-congruence.06]].

</details>

<!-- unit: kind=exercise id=x.tech.count-fixed-points-mod-p.16 form=explore marking=judged level=3 check=attacked -->
**Exercise 16.** Let $G = GL_2(\mathbb{F}_p)$, which has order $(p^2 - 1)(p^2 - p)$, act on the $p + 1$ lines through the origin of $\mathbb{F}_p^2$.

(a) For $p = 2$ and $p = 3$, let $U$ be the group of matrices $\begin{pmatrix} 1 & b \\ 0 & 1 \end{pmatrix}$, $b \in \mathbb{F}_p$. Find the lines fixed by $U$.

(b) Find the order of a Sylow $p$-subgroup of $G$, and state a conjecture about the number of lines fixed by such a subgroup.

(c) Prove the conjecture, and use it to find $n_p(G)$ for every prime $p$.

<details>
<summary>Solution</summary>

*How the choice could be made.* A $p$-group of matrices acts on a set of size $p + 1 \equiv 1 \pmod p$; that alone gives a fixed line. Turning "at least one" into "exactly one", and then into a count of subgroups, is the rest of the work.

(a) $U$ has order $p$. The line spanned by $(x, y)$ is sent to the line spanned by $(x + by, y)$. If $y = 0$ this is the same line. If $y \ne 0$ and $(x + by, y) = \lambda (x, y)$ then comparing second entries gives $\lambda = 1$ and then $b y = 0$, so $b = 0$. So the only line fixed by all of $U$ is the line spanned by $(1, 0)$, for $p = 2$ and for $p = 3$ (and for every $p$).

(b) $|G| = (p - 1)^2 p (p + 1)$, and $p$ divides neither $p - 1$ nor $p + 1$, so a Sylow $p$-subgroup has order $p$; $U$ is one. *Conjecture:* every Sylow $p$-subgroup fixes exactly one line.

(c) *At least one.* A Sylow $p$-subgroup $P$ is a $p$-group acting on $p + 1$ lines, so the number of lines it fixes is congruent to $p + 1 \equiv 1 \pmod p$, and is not $0$.

*At most one.* Suppose $P$ fixed two different lines, spanned by $v_1$ and $v_2$. These form a basis, and each $A \in P$ sends $v_1$ to a multiple of $v_1$ and $v_2$ to a multiple of $v_2$; so in this basis $P$ consists of diagonal matrices with entries in $\mathbb{F}_p^\times$. The diagonal matrices form a group of order $(p - 1)^2$, which is prime to $p$, so by [[grp.cosets.lagrange]] it has no subgroup of order $p$. Contradiction.

*The count.* Send each Sylow $p$-subgroup $P$ to the line $\ell(P)$ it fixes. Every line is $\ell(P)$ for some $P$. Let $\ell$ be a line, spanned by $v \ne 0$, and choose $w$ outside $\ell$; then $v, w$ is a basis, so the matrix $g$ with columns $v$ and $w$ is invertible, and it sends $(1, 0)$ to $v$, so the line of $(1, 0)$ to $\ell$. Then $g U g^{-1}$, a subgroup of order $p$ and so a Sylow $p$-subgroup, fixes $\ell$. And only one $P$ fixes a given line. For the line $\ell_0$ of $(1, 0)$, the matrices fixing it are the upper triangular ones, a group $B$ of order $(p - 1)^2 p$; the map sending an upper triangular matrix to its pair of diagonal entries is a homomorphism onto $\mathbb{F}_p^\times \times \mathbb{F}_p^\times$ with kernel $U$, so $U$ is normal in $B$, and it is the only Sylow $p$-subgroup of $B$ ([[grp.sylow.normal-iff-unique]]). A $P$ fixing $\ell_0$ lies in $B$, so $P = U$. Any other line is $g \ell_0$ for some $g$, and $P$ fixes $g \ell_0$ exactly when $g^{-1} P g$ fixes $\ell_0$, so again only one $P$ does. Hence $P \mapsto \ell(P)$ is a bijection, and

$$n_p(GL_2(\mathbb{F}_p)) = p + 1.$$

For $p = 2$ this is $3$, the number of subgroups of order $2$ of $GL_2(\mathbb{F}_2) \cong S_3$; for $p = 3$ it is $4$. It satisfies $n_p \equiv 1 \pmod p$ and divides $(p - 1)^2 (p + 1)$, as it must.

*What else a reader might find.* In $GL_n(\mathbb{F}_p)$ a Sylow $p$-subgroup fixes exactly one complete flag (a chain of subspaces of dimensions $1, 2, \dots, n - 1$), and the same argument shows that $n_p$ is the number of complete flags, $\prod_{j=1}^{n} (p^j - 1)/(p - 1)$. The same count shows that the Sylow $p$-subgroups of $SL_2(\mathbb{F}_p)$ are the same $p + 1$ groups.

**Techniques.** [[tech.act-on-lines]], [[tech.count-fixed-points-mod-p]], [[tech.interpret-the-fixed-points]].

**Where else.** [[grp.sylow.sylow-of-gl]]; [[grp.linear.borel-subgroup]]; [[grp.linear.sylow-subgroups-of-sl2]].

</details>

## Where it lives

The move is [[tech.count-fixed-points-mod-p]] in the registry. Places where it is used, or where the plan of the library calls for it:

- **Its theorem.** [[grp.actions.fixed-point-congruence]], proved in [[grp.actions.fixed-point-congruence.proof-orbit-sizes-are-powers-of-p]], and its corollary [[grp.actions.fixed-point-exists]].
- **Actions.** [[grp.actions.p-subgroup-normaliser-congruence]] (a subgroup acting on its own cosets); [[grp.actions.cauchy]] through [[grp.actions.cauchy.proof-rotate-tuples-with-product-e]], and its count [[grp.actions.solutions-of-x-to-the-p]]; the number-theoretic congruences [[grp.actions.fermat-and-wilson]] and [[grp.actions.lucas-congruence]]; [[grp.actions.fixed-vector]].
- **$p$-groups.** [[grp.pgroups.centre-nontrivial.proof-fixed-points-of-conjugation]]; [[grp.pgroups.normal-meets-centre.proof-fixed-points-of-conjugation]]; [[grp.pgroups.normalisers-grow.proof-h-acts-on-its-own-cosets]]; [[grp.pgroups.counting-subgroups.proof-conjugation-then-induct-through-the-centre]] and [[grp.pgroups.counting-normal-subgroups]]; [[grp.pgroups.p-subgroups-of-gl-are-unitriangular]]; and two planned proofs, [[grp.pgroups.counting-elements-of-order-p.proof-cyclic-shift-on-p-tuples]] (rotating $p$-tuples, as in Problem 3) and [[grp.pgroups.subgroups-of-every-order.proof-conjugation-fixes-a-subgroup]] (conjugation on the subgroups of order $p^k$, whose number is $1$ modulo $p$, fixes one of them).
- **Sylow theory.** [[grp.sylow.counting.proof-orbit-stabiliser-on-sylows]] and [[grp.sylow.counting.proof-fixed-cosets-of-the-sylow]]; [[grp.sylow.conjugacy.proof-fixed-point-among-conjugates]] and [[grp.sylow.conjugacy.proof-fixed-coset]]; [[grp.sylow.containment.proof-fixed-coset]].
- **Linear groups.** [[grp.linear.p-subgroups-fix-a-vector]].
- **Exercises in the cluster lessons**, each tagged with the move. Actions: [[x.grp.actions.fixed-point-congruence.01]], [[x.grp.actions.fixed-point-congruence.02]], [[x.grp.actions.fixed-point-congruence.04]], [[x.grp.actions.fixed-point-congruence.05]], [[x.grp.actions.fixed-point-congruence.06]], [[x.grp.actions.fixed-point-congruence.07]], [[x.grp.actions.fixed-point-congruence.08]], [[x.grp.actions.fixed-point-congruence.10]], [[x.grp.actions.fixed-point-congruence.12]], [[x.grp.actions.fixed-point-congruence.13]], [[x.grp.actions.fixed-point-congruence.15]], [[x.grp.actions.fixed-point-congruence.16]], [[x.grp.actions.cauchy.01]], [[x.grp.actions.cauchy.03]]. $p$-groups: [[x.grp.pgroups.centre.07]], [[x.grp.pgroups.centre.08]], [[x.grp.pgroups.centre.09]], [[x.grp.pgroups.centre.11]], [[x.grp.pgroups.centre.15]], [[x.grp.pgroups.subgroups-of-every-order.09]], [[x.grp.pgroups.normalisers-grow.02]], [[x.grp.pgroups.normalisers-grow.15]]. Sylow theory: [[x.grp.sylow.existence.15]], [[x.grp.sylow.conjugacy-and-counting.06]], [[x.grp.sylow.conjugacy-and-counting.11]], [[x.grp.sylow.conjugacy-and-counting.13]], [[x.grp.sylow.conjugacy-and-counting.14]], [[x.grp.sylow.conjugacy-and-counting.19]]. Nilpotent groups: [[x.grp.nilpotent.p-groups-nilpotent.16]], [[x.grp.nilpotent.normaliser-condition.04]]. Solvable groups: [[x.grp.solvable.minimal-normal-and-maximal-subgroups.17]].
- **In this lesson.** Problems 1 to 3; the five worked instances; Exercises 1, 2 (for the prime $2$), 5, 9, 11, 14, 15 and 16.

## Check record

**State.** This lesson has been written, scripted and attacked twice. On 5 December 2026 a separate agent, given only the lesson file, solved every problem and exercise first, examined every unit, and raised 14 objections (1 error, 2 gaps, 5 unclear, 6 nits); all 14 were fixed. The same day a second attacker re-derived every changed unit, confirmed the 14 fixes, and raised 11 more (1 gap, 1 unclear, 9 nits, no mathematical error); each was checked independently and found right, and all 11 are fixed. Of the 25 objections none is open, and no unit is disputed. Every unit is marked `attacked`. Nothing here has been read by a mathematician.

**Script.** `checks/count-fixed-points-mod-p.py` runs in a few seconds and prints one line for each unit it checks. It builds the groups concretely (permutations, matrices over $\mathbb{F}_p$, small products), computes actions, orbits and fixed points by brute force, and does not assume the congruence it is testing.

**Units marked `script`.** Every concrete claim in the unit is asserted.

- [[tech.count-fixed-points-mod-p.eg-three-pairings]]: the action of $S_4$ on the three pairings; the fixed pairings of $D_4$, $\langle (1\,2) \rangle$ and the Klein subgroup; that every $2$-subgroup of $S_4$ fixes $1$ or $3$ pairings; that $S_4$ has exactly three subgroups of order $8$, each the stabiliser of a pairing, and that only one contains $(1\,2)$.
- [[tech.count-fixed-points-mod-p.false-any-prime-divisor]]: the witness; that $A_3$ fixes both points; for the minimality, that each of $1, \dots, 5$ is a power of every prime dividing it and that a set of at most one point has only the identity permutation, and, as instances, the congruence for every action of $C_1, \dots, C_5$ and $C_2 \times C_2$ on at most $5$ points.
- [[tech.count-fixed-points-mod-p.false-a-fixed-point-for-free]]: the witness $C_2$; that $C_4$, $C_9$, $C_2^3$, $D_4$, $Q_8$ and a group of order $27$ fix nothing under left multiplication; the empty-set witness; that one point admits only the identity permutation.
- [[tech.count-fixed-points-mod-p.false-only-itself-is-fixed]]: the witness in $D_4$, that both conjugates are fixed and that their product has order $4$; and that no group of order less than $8$ is a witness. For the last, the script lists every subgroup of $S_n$ of order $n$, for $n < 8$, generated by a permutation of each cycle type together with any second permutation. By Cayley's theorem and because every group of order less than $8$ is generated by two elements (a strictly increasing chain of subgroups at least doubles the order at each step), this meets every group of order less than $8$ up to isomorphism. In each it checks that the group is abelian or has the element orders of $S_3$, and that every subgroup of order $p^a > 1$ has a number of conjugates congruent to $1$ modulo $p$.
- Exercise 1: every way of writing $12$ as a sum of orbit sizes $1$, $5$ and $25$, and the three actions. Exercise 3: every cycle type of $S_{13}$ of order $3$. Exercise 4: the $64$ colourings and their orbits under rotation, and the two orbits of sizes $2$ and $3$. Exercise 6: the allowed values. Exercise 7: the witness $\langle r \rangle$ in $D_4$. Exercise 8: the action of $C_{12}$ and its image of order $6$, the subgroup orders of $A_4$ and the impossibility of $5$ from its orbit sizes, the arithmetic for order $20$, and that the subgroups of $S_3$ of order at most $2$ fix a point. Exercise 12: the distractors refuted in $C_4$ and $C_9$.

**Units marked `attacked` only, for which the script checks instances.** Each of these makes a claim about all groups, all actions or all primes, which a script cannot assert in full. [[tech.count-fixed-points-mod-p.eg-fixed-vector-and-flag]]: every $p$-subgroup of $GL_2(\mathbb{F}_p)$ generated by one element, for $p = 2, 3, 5$, and of $GL_3(\mathbb{F}_2)$ generated by at most two, fixes a non-zero vector; the example; the order of the unitriangular group against the $p$-part of $|GL_n(\mathbb{F}_p)|$ for $n \le 4$, $p \le 5$. [[tech.count-fixed-points-mod-p.eg-normal-subgroup-meets-centre]]: every normal subgroup of $D_4$, $Q_8$ and two non-abelian groups of order $27$, and the $D_4$ example. [[tech.count-fixed-points-mod-p.eg-fixed-coset-of-a-sylow]]: in $S_4$ and $S_5$, every $p$-subgroup generated by at most two elements lies in a conjugate of a chosen Sylow subgroup; the $S_4$ example. [[tech.count-fixed-points-mod-p.eg-normaliser-grows]]: the congruence for every $p$-subgroup of $S_4$ generated by at most two elements and every proper subgroup of $D_4$; the $D_4$ example. Exercise 2: every group in the script. Exercise 5: the witness of (b), and that a Sylow $2$-subgroup of $S_9$ (order $128$) fixes a point. Exercise 9: $S_4$ and $S_5$, every subgroup $H$ of index prime to $p$ generated by at most two elements. Exercise 11: $D_4$, $Q_8$, $C_2^3$, $C_4 \times C_2$ and two non-abelian groups of order $27$, every $k$, including the $D_4$ example. Exercise 13: $A_4$, $D_6$, $C_{12}$, $C_6 \times C_2$ and the dicyclic group of order $12$. Exercise 14: $S_4$ and $S_5$ for $p = 2, 3$, every $Q$ generated by at most two elements, and the $S_4$ examples. Exercise 15: random matrices for $p = 2, 3, 5, 7$ and $m \le 4$, with negative entries, and the count of closed walks by enumeration for small matrices. Exercise 16: part (a); for $p = 2, 3, 5$ that each Sylow $p$-subgroup fixes exactly one line, that there are $p + 1$ of them, and that the matrix with columns $v, w$ carries the line of $(1, 0)$ to each line; the number of complete flags for $GL_3(\mathbb{F}_2)$.

**Not checked by the script.** Exercise 10, a general argument with no concrete claim of its own. The three opening problems are not units, but their concrete claims are asserted: Problem 1 in two groups of order $81$, Problem 2 in $S_4$, $S_5$ and $A_5$, Problem 3 in $S_3$, $A_4$ and $D_5$. The comparisons under "Near techniques" are asserted where they are numerical: the binomial coefficients, the actions of orders $9$ and $15$ on $7$ points (including, for order $15$, every action of $C_{15}$ and the arithmetic of the rescue through the subgroups of orders $5$ and $3$), the other order of that rescue, through the subgroup of order $3$ first, for every action of $C_{15}$ on $7$ points; that a group acting by left translation on its subsets of size $p^a$ fixes one exactly when $m = 1$, in eight small cases; the necklaces of $4$ and $5$ beads, and the subgroups of $D_4$ named there.

### Attack of 5 December 2026

The attacker confirmed every value and witness it re-derived: the $2$-subgroups of $S_4$ fix $1$ or $3$ pairings; the $D_4$ witness; the answers to Exercises 1, 3, 4, 6, 8, 11, 14, 15 and 16. Its objections, and what was done:

1. [[tech.count-fixed-points-mod-p.false-a-fixed-point-for-free]], error. "No smaller witness exists" was false: the lesson counts the trivial group as a $p$-group, and it, or $C_2$, acting on the empty set has $|X| = 0$ and no fixed point. Verified. Fixed: the empty set is now named as a degenerate witness, and the minimality of $C_2$ on itself is stated among non-empty sets, with its reason; the step that breaks now mentions the empty set. The script asserts both.
2. [[tech.count-fixed-points-mod-p.false-any-prime-divisor]], [[tech.count-fixed-points-mod-p.false-a-fixed-point-for-free]], [[tech.count-fixed-points-mod-p.false-only-itself-is-fixed]], gap. The units were marked `script` though the script asserted only the witnesses, not the minimality sentences. Verified. Fixed in the script: it now asserts the arithmetic on which the first minimality rests, the empty set and one-point cases of the second, and, for the third, lists every group of order less than $8$ inside a symmetric group and checks the count of conjugates in each (see "Units marked `script`" for why the search is complete). The minimality sentence of the first unit was also reworded to give its reason.
3. "Near techniques", the paragraph on [[tech.orbit-sizes-divide-the-order]], unclear. "Only the second works for a group of order $15$ on $7$ points" overstated the case: the move does work after restricting to the normal subgroup of order $5$ and then to a subgroup of order $3$. Verified by hand and, for every action of $C_{15}$ on $7$ points, by script. Fixed: the paragraph now says the move does not apply to $G$ itself, gives the rescue through two restrictions and a normality argument, and says that the orbit sizes settle it in one line.
4. [[x.tech.count-fixed-points-mod-p.08]], unclear. "No congruence modulo a prime is available" was wrong for (b): the image of a group of order $20$ in the permutations of $3$ points has order dividing $\gcd(20, 6) = 2$, and a $2$-group on $3$ points fixes one. Verified. Fixed: the choice paragraph now says the move does not apply to the group itself, and a paragraph after (b) gives the route through the image, says what it costs, and notes that (a) has no such rescue ($C_{12}$ acts through an image of order $6$). The script asserts both.
5. "Worked instances", the opening sentence and the order, unclear. The instance on vectors, whose set is handed over and whose conclusion is a fixed vector, came last, against the order of increasing disguise. Agreed. Fixed: [[tech.count-fixed-points-mod-p.eg-fixed-vector-and-flag]] is now the second instance, and the opening sentence also names the second axis (whether the conclusion mentions a fixed point).
6. [[x.tech.count-fixed-points-mod-p.02]], unclear. The exercise was tagged only [[tech.pair-off-with-an-involution]] and counted among those the move does not solve, though the lesson itself calls that pairing the move for $p = 2$ and the solution restates it as the move. Verified. Fixed: the exercise is tagged with both, its choice paragraph says that the move is available with the prime $2$, "Where it lives" counts it, and the paragraph on the pairing under "Near techniques" no longer cites it as a case where the two part company. The split is now nine exercises solved by the move (1, 2, 5, 7, 9, 11, 14, 15, 16) and seven not, still about half.
7. [[x.tech.count-fixed-points-mod-p.09]], "Where else", unclear. The worked instance on cosets of a Sylow subgroup is not the case $H = P$ of the exercise, which needs the acting group to be Sylow. Verified. Fixed: it now says the instance uses the same argument with the cosets those of a Sylow subgroup and any $p$-subgroup acting.
8. [[x.tech.count-fixed-points-mod-p.16]] (c), gap. The count assumed without reason that $GL_2(\mathbb{F}_p)$ carries the line of $(1, 0)$ to every line. Verified. Fixed: the solution extends a spanning vector $v$ of the line to a basis $v, w$ and uses the matrix with columns $v, w$. The script asserts this for $p = 2, 3, 5$.
9. "Near techniques", the paragraph on [[tech.restrict-the-action-to-a-subgroup]], nit. "$G$ itself fixes nothing" is false when $G = P$. Verified. Fixed: "unless $G = P$, that is, unless $G$ is itself a $p$-group" added.
10. [[x.tech.count-fixed-points-mod-p.07]], "Techniques", nit. [[tech.rule-out-cyclic-central-quotient]] was tagged as the fact misapplied, though the format tags only moves the solution makes. Agreed. Fixed: the tag is removed, and the solution names that technique in prose where it explains what the fact does prove.
11. [[x.tech.count-fixed-points-mod-p.02]], "Where else", nit. The citation of [[grp.actions.solutions-of-x-to-the-p]] for divisibility by $p - 1$ was loose: that unit states other things, and $p - 1$ appears only in its proof. Verified against the plan of the actions cluster. Fixed: the sentence now gives the count itself (the elements of order $p$ fall into subgroups of order $p$, $p - 1$ in each) and says that it appears in the proof of that unit.
12. [[x.tech.count-fixed-points-mod-p.10]], "Where else", nit. [[grp.sylow.normal-sylow-of-normal-subgroup]] uses neither a comparison of orders in a quotient nor the move. Agreed. Fixed: replaced by [[grp.sylow.normal-sylow-index.proof-p-element-from-the-quotient]], which follows an element into $G/N$, and the second citation now names the proof that bounds $|NT/N|$ by $|T|$, [[grp.sylow.product-with-normal-p-subgroup.proof-second-isomorphism]].
13. [[x.tech.count-fixed-points-mod-p.14]], "Where else", nit. [[grp.pgroups.counting-subgroups-containing]] is planned to be proved by a double count with maximal subgroups, not by the move. Verified against the plan of the $p$-groups cluster. Fixed: replaced by [[grp.sylow.counting.proof-orbit-stabiliser-on-sylows]], where a Sylow subgroup acts on the Sylow subgroups and the fixed points are identified in the same way.
14. "The cue", last bullet, nit. "The prime that matters is the order of the acting group" was wrong when that order is a higher power of $p$. Agreed. Fixed: "the one whose power is the order of the acting group".

**Changed after the first attack.** The text of these units changed: [[tech.count-fixed-points-mod-p.eg-fixed-vector-and-flag]] (moved only), [[tech.count-fixed-points-mod-p.false-any-prime-divisor]], [[tech.count-fixed-points-mod-p.false-a-fixed-point-for-free]], and Exercises 2, 7, 8, 9, 10, 14 and 16. So did the sections "The cue", "Near techniques" and "Where it lives", the opening sentence of "Worked instances", the front matter and this record. All of these were examined by the second attack.

### Second attack of 5 December 2026

The second attacker re-derived every unit in scope and recomputed the claims ($GL_2(\mathbb{F}_p)$ for $p \le 7$, $GL_3(\mathbb{F}_2)$, $A_4$, $D_4$, $S_4$, the arithmetic under "Near techniques"). It found that all 14 fixes of the first attack hold, including the new order of the worked instances, and that the `check` attributes were truthful. Its objections, and what was done:

1. "Where it lives", gap. Written exercises in other clusters that are tagged with the move were missing, as were two planned proofs that use it. Verified: the five exercises named ([[x.grp.sylow.existence.15]], [[x.grp.pgroups.subgroups-of-every-order.09]], [[x.grp.nilpotent.p-groups-nilpotent.16]], [[x.grp.nilpotent.normaliser-condition.04]], [[x.grp.solvable.minimal-normal-and-maximal-subgroups.17]]) are each tagged with the move, and the blueprint of the $p$-groups cluster plans [[grp.pgroups.counting-elements-of-order-p.proof-cyclic-shift-on-p-tuples]] and [[grp.pgroups.subgroups-of-every-order.proof-conjugation-fixes-a-subgroup]] as proofs by the move. Fixed: the two proofs are added under "$p$-groups", and a new bullet lists every exercise in the cluster lessons whose "Techniques" line tags the move, found by a search of the lessons; besides the five, it adds the exercises of the actions, $p$-groups and Sylow lessons that the old list left out.
2. "Where it lives", the Sylow bullet, nit. The planned proofs of [[grp.sylow.sylow-of-gl]] (an order count and a flag stabiliser) do not use the move. Verified against the plan of the Sylow cluster. Fixed: dropped from the bullet.
3. "Near techniques", the paragraph on [[tech.act-on-subsets-of-fixed-size]], nit. "$G$ is not a $p$-group and fixes no subset" is false when $m = 1$, where $G$ itself is the one subset and is fixed. Verified. Fixed: "when $m > 1$, $G$ is not a $p$-group and fixes no subset of size $p^a$". The script asserts both cases in eight small examples.
4. "Near techniques", the paragraph on [[tech.interpret-the-fixed-points]], nit. "The fixed points of Problem 3 needed no interpreting at all" overstated: a fixed tuple must be seen to be constant, with $x^p = e$. Agreed. Fixed: "needed only a line of interpreting", with that line.
5. "Near techniques", the paragraph on [[tech.pair-off-with-an-involution]], nit. "Its typical uses compare two such maps on one set" is wrong for this library, where most uses take one map. Verified against the blueprint ([[grp.foundations.even-order-involution]], [[grp.foundations.product-of-all-elements]]). Fixed: "some of its uses compare two such maps", and the opening statement now cites [[grp.foundations.even-order-involution]].
6. "Near techniques", the paragraph on [[tech.count-two-ways]], unclear. Calling the move a count in two ways and then saying it works where "no second count of the same set is in sight" was contradictory. Agreed. Fixed: the move reaches existence statements where the second count, orbit by orbit, is exact only modulo $p$ and is useful only because some fixed points are known in advance.
7. "Near techniques", the paragraph on [[tech.orbit-sizes-divide-the-order]], nit. "It can be rescued only through two restrictions and a normality argument": the "only" was unsupported, since one can restrict first to the subgroup of order $3$, also normal. Verified, and asserted by the script for every action of $C_{15}$ on $7$ points. Fixed: "It can be rescued, at a cost: two restrictions and a normality argument."
8. "The cue", second bullet under "What looks like the cue and is not", nit. It called a question about the number of orbits not the cue, while "Near techniques" counts the necklaces of $5$ beads by the move. Agreed. Fixed: a parenthesis says that for an acting group of prime order the move does give the number of orbits, as averaging also does.
9. [[tech.count-fixed-points-mod-p.false-only-itself-is-fixed]], nit. A missing blank line ran the minimality sentence and "The step that breaks" into one paragraph. Fixed.
10. [[x.tech.count-fixed-points-mod-p.07]], "Techniques", nit. By the rule applied to objection 10 of the first attack, the move should not be tagged: the solution's answer locates a misapplied fact in step 6, and only checks that steps 1 to 4 make the move. Agreed. Fixed: "None from the registry", with a sentence naming the move in steps 1 to 4; the exercise is dropped from the list in "Where it lives". The split is now eight exercises solved by the move (1, 2, 5, 9, 11, 14, 15, 16) and eight not.
11. [[x.tech.count-fixed-points-mod-p.02]], "Where else", nit. [[grp.foundations.order-of-element]] is not a place where either tagged move appears. Verified. Fixed: replaced by [[grp.foundations.even-order-involution]], whose planned proof pairs elements with their inverses; the sentence on [[grp.actions.solutions-of-x-to-the-p]] now says that its proof is the rotation argument of Problem 3.

**Changed after the second attack.** The text of these units changed: [[tech.count-fixed-points-mod-p.false-only-itself-is-fixed]] (a blank line only), and Exercises 2 and 7. So did the sections "The cue", "Near techniques" and "Where it lives", the front matter and this record; the script gained the checks named under items 3 and 7. These changes have not been attacked.
