---
id: dev.grp.classification.cyclic-orders.only-one-group
title: Which orders allow only one group?
status: draft
commission: only-one in docs/proposals/levels/designs/small-groups.yaml
purpose: >-
  For a reader who knows the groups of order pq: the numbers n for which every group with n elements is cyclic. Two
  constructions give a second group in all other cases. That nothing else can happen is proved with a smallest
  counterexample, and the reader sees how much such a group must satisfy.
assumes:
  - {atom: grp.sylow.order-pq, capability: apply}
  - {atom: grp.homs.aut-of-cyclic, capability: apply}
  - {atom: grp.cosets.quotient-by-centre-cyclic, capability: apply}
  - {atom: grp.foundations.commuting-coprime-orders, capability: apply}
---

There is only one group with $15$ elements, the cyclic one. The same is true for $33$, $35$ and $51$. But there is more than one group with $21$ elements, and with $39$ and $55$.

:::pause
All these numbers are products of two different odd primes. What do $21$, $39$ and $55$ have that the others have not?
+++
$21 = 3 \cdot 7$, and $3$ divides $7 - 1$. In the same way $3$ divides $13 - 1$, and $5$ divides $11 - 1$.

For $15 = 3 \cdot 5$ the number $3$ does not divide $5 - 1$. Also $3$ does not divide $11 - 1$, $5$ does not divide $7 - 1$, and $3$ does not divide $17 - 1$.
:::

There is a cyclic group with $n$ elements for every $n$. So if there is only one group, it is cyclic. For which $n$ is this so?

## Two ways to get a second group

Write $C_n$ for a cyclic group with $n$ elements.

*First way.* Suppose that the square of a prime $p$ divides $n$. Then $C_p \times C_{n/p}$ has $n$ elements. As $p$ divides $n/p$, each element $x$ of it satisfies $x^{n/p} = e$. So no element has order $n$, and the group is not cyclic.

*Second way.* Suppose that $p$ and $q$ are prime factors of $n$ and that $p$ divides $q - 1$. Then there is a number $u$ of order $p$ modulo $q$, by Cauchy's theorem for the group of the $q - 1$ residues other than $0$ under multiplication. The maps $x \mapsto u^ix + k$ modulo $q$, with $p$ choices for $u^i$ and $q$ for $k$, form a group with $pq$ elements. It is not commutative, since first adding $1$ and then multiplying by $u$ is not the same as the other way round. Its product with $C_{n/(pq)}$ has $n$ elements, and it is not commutative either.

:::pause
Find a group with $18$ elements by the first way, and one with $42$ elements by the second. Neither shall be cyclic.
+++
$3^2$ divides $18$. So $C_3 \times C_6$ is such a group.

$42 = 2 \cdot 3 \cdot 7$, and one can choose among several pairs. For instance $2$ divides $7 - 1$. This gives the product of the symmetry group of a regular polygon with seven corners and $C_3$. Or $3$ divides $7 - 1$, and one gets the product of $C_2$ and the group of the maps $x \mapsto 2^ix + k$ modulo $7$.
:::

Is there a third way? If not, the answer to our question is known. It can be said with one number. Let $\varphi(n)$ be the number of the residues modulo $n$ that have no common divisor with $n$ except $1$. If $p^a$ is the highest power of the prime $p$ that divides $n$, then $p$ contributes the factor $p^{a-1}(p - 1)$ to $\varphi(n)$, and $\varphi(n)$ is the product of these factors.

:::atom grp.classification.cyclic-orders | The orders with one group
For $n \ge 1$ the following three statements say the same.

1. Every group with $n$ elements is cyclic.

2. $n$ and $\varphi(n)$ have no common divisor except $1$.

3. No square of a prime divides $n$, and for no two prime factors $p$ and $q$ of $n$ does $p$ divide $q - 1$.
:::

The second and the third statement are compared factor by factor. If a prime $p$ divides $n$ and $\varphi(n)$, it divides one of the factors $q^{a-1}(q - 1)$. Then $p^2$ divides $n$, or $p$ divides $q - 1$. Conversely, in both cases $p$ divides $n$ and $\varphi(n)$. And we have just seen that the third statement follows from the first.

:::pause
$15 = 3 \cdot 5$ and $16 = 2^4$ are neighbours. Calculate the greatest common divisor of $n$ and $\varphi(n)$ for both.
+++
$\varphi(15) = 2 \cdot 4 = 8$, and $8$ and $15$ have no common divisor except $1$. $\varphi(16) = 8$, since the odd residues are counted, and the greatest common divisor is $8$.
:::

:::atom grp.classification.pair-order-15-and-order-16 | Neighbours
There is one group with $15$ elements.

There are many with $16$. Already five of them are commutative, for example $C_{16}$, $C_8 \times C_2$ and $C_4 \times C_4$. Others are the symmetry group of a regular octagon and the product of $C_2$ and the quaternion group.

It is known that there are $14$ in all.
:::

So the size of a number says little about how many groups there are. What matters is [how it is composed][^sixty].

[^sixty]: ![sixty]
  The numbers from $1$ to $60$. For the shaded ones there is only one group.

## The smallest one that fails

It remains to show: if $n$ satisfies the third condition, every group with $n$ elements is cyclic. Suppose that this is false. Among all groups that contradict it, choose one with as few elements as possible. Call it $G$, and let $n$ be its order.

So $G$ is not cyclic, and $n$ satisfies the condition. But a group that is smaller than $G$ and whose order satisfies the condition is cyclic. This gives us a lot of information.

:::pause
Why is every subgroup $H$ of $G$ with $H \neq G$ cyclic? And why is $G/K$ cyclic for a normal subgroup $K \neq \lbrace e \rbrace$?
+++
The orders of $H$ and of $G/K$ are divisors of $n$ and smaller than $n$. If a divisor of $n$ were divisible by the square of a prime, so would be $n$, and the prime factors of the divisor are prime factors of $n$. So the divisor satisfies the condition too. As $G$ was the smallest group that contradicts the claim, $H$ and $G/K$ are cyclic.
:::

We shall see that such a $G$ has too many elements. For this, look at its *maximal* subgroups. These are the subgroups $M \neq G$ for which there is no subgroup strictly between $M$ and $G$.

:::atom grp.classification.cyclic-orders.proof-minimal-counterexample | No room for a counterexample
*$G$ is not commutative.* Suppose it is. For each prime factor $p$ of $n$ there is an element of order $p$, by Cauchy's theorem. These elements commute, and their orders have no common divisor except $1$ in pairs. So their product has the order $n$, since $n$ is the product of its different prime factors. Then $G$ is cyclic, which it is not.

*$G$ has no normal subgroup besides $\lbrace e \rbrace$ and $G$.* Suppose that $K$ is another one, with $d$ elements. It is cyclic. Conjugation gives a homomorphism from $G$ to $\operatorname{Aut}(K)$, which has $\varphi(d)$ elements. The number of elements in its image divides $n$, and it divides $\varphi(d)$. As $d$ divides $n$, $\varphi(d)$ divides $\varphi(n)$. So this number divides both $n$ and $\varphi(n)$, and it is $1$. This means that all elements of $G$ commute with those of $K$. So $K$ lies in the centre. And $G/K$ is cyclic, generated by some $gK$. So every element of $G$ is $g^ik$ with $k$ in $K$, and such elements commute. Then $G$ is commutative, which it is not.

*The centre of $G$ is $\lbrace e \rbrace$.* It is a normal subgroup, and it is not $G$.

*Two different maximal subgroups have only $e$ in common.* Let $x$ lie in both. Both are cyclic, so $x$ commutes with all elements of both. The elements that commute with $x$ form a subgroup. It contains one maximal subgroup and an element outside it, so it is $G$. So $x$ lies in the centre, and $x = e$.

*Now count.* Let $M$ be a maximal subgroup with $m$ elements. We have $m > 1$, since a group without subgroups besides $\lbrace e \rbrace$ and itself is cyclic. As $M$ is not normal, the elements $g$ with $gMg^{-1} = M$ form a subgroup that is not $G$. It contains $M$, so it is $M$. So $M$ has $\frac nm$ conjugates. They are maximal too, and in pairs they have only $e$ in common. So [together they contain][^sheaves]
$$\frac nm(m - 1) = n - \frac nm$$
elements other than $e$. This is at least $\frac n2$, since $m \ge 2$. And it is less than $n - 1$, since $\frac nm > 1$.

So there is an element $g \neq e$ that they do not contain. As $G$ is not cyclic, $\langle g \rangle \neq G$. So $g$ lies in some maximal subgroup $M'$. This is not a conjugate of $M$. The conjugates of $M'$ contain again at least $\frac n2$ elements other than $e$, and all these are new.

Together these are at least $n$ elements other than $e$. But $G$ has only $n - 1$.
:::

[^sheaves]: ![sheaves]
  A sketch. The conjugates of $M$ (dark dots) and of $M'$ (light dots) meet only in $e$. Each of the two families would contain at least $\frac n2$ elements other than $e$.

## Reading the proof again

Where did we use the condition on $n$? First, the divisors of $n$ inherit it, so that all smaller groups in question are cyclic. Secondly, conjugation by an element of $G$ fixes every element of a normal cyclic subgroup. And thirdly, elements of different prime orders that commute give an element of order $n$.

:::pause
Follow the proof with $n = 21$ and the group of the maps $x \mapsto 2^ix + k$ modulo $7$. Its subgroups other than itself are cyclic. Which is the first step that fails?
+++
The group is not commutative, so the first step says nothing false. The second step fails. The seven maps $x \mapsto x + k$ form a normal subgroup $K$. Its automorphisms form a group with $\varphi(7) = 6$ elements, and $3$ divides both $21$ and $6$. So the image of $G$ need not have only one element, and in fact it has three.
:::

The way of proof is worth a second look. We did not build anything. We took a smallest group that contradicts the claim. All smaller groups then obey it, and this says something about every subgroup and every quotient. In this way one collects properties until they contradict each other.

:::pause
Which even numbers $n$ allow only one group?
+++
Only $n = 2$. If $n > 2$ is even, it is divisible by $4$ or by an odd prime $q$. In the first case the square of $2$ divides $n$. In the second case $2$ divides $q - 1$.
:::

## What to take with you

- To show that something is not determined, build a second example. A direct product carries a small example to larger orders.
- To prove a statement about all finite groups of some kind, assume a smallest group that contradicts it. Its subgroups and quotients then satisfy the statement, if they are of the same kind.
- Subgroups that meet only in $e$ need much room. Count the elements in all their conjugates.

## Problems

A number is *squarefree* if no square of a prime divides it, and $\operatorname{gnu}(n)$ is the number of groups with $n$ elements, up to isomorphism. *Abelian* means commutative, and a *witness* is an example that refutes a claim. In the third problem $Z(G)$ is the centre, and $\operatorname{Aut}(P)$ is the group of the automorphisms of $P$. The *class equation* says that $|G|$ is the sum of the sizes of the conjugacy classes.

::problem x.grp.classification.orders-16-to-31-and-counting.07

::problem x.grp.classification.orders-16-to-31-and-counting.04

::problem x.grp.classification.orders-16-to-31-and-counting.10

::problem x.grp.classification.orders-16-to-31-and-counting.09
