---
id: dev.grp.classification.cyclic-orders.only-one-group
title: Which orders allow only one group?
status: draft
commission: only-one in docs/proposals/levels/designs/small-groups.yaml
purpose: >-
  For a reader who knows the groups of order pq: the numbers n for which every group with n elements is cyclic. Two
  constructions give a second group in all other cases. That nothing else can happen is proved with a smallest
  counterexample, and the reader sees how much such a group must satisfy.
raised: 2026-12-27
mathematics-changed: yes
assumes:
  - {atom: grp.sylow.order-pq, capability: apply}
  - {atom: grp.homs.aut-of-cyclic, capability: apply}
  - {atom: grp.cosets.quotient-by-centre-cyclic, capability: apply}
  - {atom: grp.foundations.commuting-coprime-orders, capability: apply}
  - {atom: grp.foundations.totient-multiplicative, capability: apply}
  - {atom: grp.actions.cauchy, capability: apply}
  - {atom: grp.cosets.lagrange, capability: apply}
---

There is only one group with $15$ elements, the cyclic one, if isomorphic groups count as one. We shall count in this way on the whole page. And $n$ is always a positive integer, as are the divisors of which we speak. The same is true for $33$, $35$ and $51$. But there is more than one group with $21$ elements, and with $39$ and $55$.

:::pause
All these numbers are products of two different odd primes. What do $21$, $39$ and $55$ have that the others have not?
+++
$21 = 3 \cdot 7$, and $3$ divides $7 - 1$. In the same way $3$ divides $13 - 1$, and $5$ divides $11 - 1$.

For $15 = 3 \cdot 5$ the number $3$ does not divide $5 - 1$. Also $3$ does not divide $11 - 1$, $5$ does not divide $7 - 1$, and $3$ does not divide $17 - 1$.
:::

For every $n$ there is a cyclic group with $n$ elements, the residues modulo $n$ under addition. Every other cyclic group with $n$ elements is isomorphic to it: if $g$ generates the group, send the residue of $i$ to $g^i$. So there is only one group with $n$ elements exactly if every group with $n$ elements is cyclic. For which $n$ is this so?

:::write guess short | A guess
Write down a condition on $n$ that could be the answer. Test it with $15$, $21$, $4$ and $30$.
:::

## Two ways to get a second group

Write $C_n$ for a cyclic group with $n$ elements.

*First way.* Suppose that the square of a prime $p$ divides $n$. Then $C_p \times C_{n/p}$ has $n$ elements. As $p$ divides $n/p$, each element $x$ of it satisfies $x^{n/p} = e$. So no element has order $n$, and the group is not cyclic.

*Second way.* Suppose that $p$ and $q$ are prime factors of $n$ and that $p$ divides $q - 1$. Then there is a number $u$ of order $p$ modulo $q$, by Cauchy's theorem for the group of the $q - 1$ residues other than $0$ under multiplication. The maps $x \mapsto u^ix + k$ modulo $q$, with $p$ choices for $u^i$ and $q$ for $k$, form a group with $pq$ elements. For different choices give different maps, since $0$ goes to $k$ and $1$ to $u^i + k$. The map $x \mapsto u^ix + k$ after $x \mapsto u^jx + l$ is $x \mapsto u^{i+j}x + (k + u^il)$, and $x \mapsto u^{-i}x - u^{-i}k$ undoes the first one. The group is not commutative. If one first adds $1$ and then multiplies by $u$, $0$ goes to $u$. The other way round it goes to $1$. As $p < q$, the two primes are different, so $pq$ divides $n$. The product of the group with $C_{n/(pq)}$ has $n$ elements, and it is not commutative either.

:::pause
Find a group with $18$ elements by the first way, and one with $42$ elements by the second. Neither shall be cyclic.
+++
$3^2$ divides $18$. So $C_3 \times C_6$ is such a group.

$42 = 2 \cdot 3 \cdot 7$, and one can choose among several pairs. For instance $2$ divides $7 - 1$. With $u = -1$ the maps $x \mapsto \pm x + k$ are the $14$ symmetries of a regular polygon with seven corners. For number the corners in turn by the residues modulo $7$. Then adding $k$ is a rotation, and $x \mapsto -x$ is a reflection. The product of this group and $C_3$ has $42$ elements. Or $3$ divides $7 - 1$. Here $u$ must have order $3$, and $u = 2$ is right, since $2^3 = 8$ leaves the rest $1$. So the factors $2^i$ are $1$, $2$ and $4$, and one gets the product of $C_2$ and the group of the $21$ maps $x \mapsto 2^ix + k$ modulo $7$.
:::

::drills a-second-group

Can there be a group that is not cyclic if neither of the two ways applies to its order? If not, the answer to our question is known. It can be said with one number. Let $\varphi(n)$ be the number of the residues modulo $n$ that have no common divisor with $n$ except $1$. We use a [known formula](/atom/grp.foundations.totient-multiplicative). Let $p$ be a prime factor of $n$, and let $p^a$ be the highest power of $p$ that divides $n$. Of the residues modulo $p^a$ exactly $p^{a-1}$ are multiples of $p$. So $p^{a-1}(p - 1)$ are not. And $\varphi(n)$ is the product of these numbers, one for each prime factor of $n$, since by the Chinese remainder theorem one can choose the residues for the different primes independently. For $n = 1$ there is no factor, and $\varphi(1) = 1$.

:::atom grp.classification.cyclic-orders | The orders with one group
For $n \ge 1$ the following three statements say the same.

1. Every group with $n$ elements is cyclic.

2. $n$ and $\varphi(n)$ have no common divisor except $1$.

3. No square of a prime divides $n$, and for no two prime factors $p$ and $q$ of $n$ does $p$ divide $q - 1$.
:::

The second and the third statement are compared factor by factor. If a prime $p$ divides $n$ and $\varphi(n)$, it divides one of the factors $q^{a-1}(q - 1)$. If it does not divide $q - 1$, it divides $q^{a-1}$. Then $p = q$ and $a \ge 2$, so $p^2$ divides $n$. Conversely, in both cases $p$ divides $n$ and $\varphi(n)$. And we have just seen that the third statement follows from the first. It remains to show that the first follows from the third. This is the work of the rest of the page.

:::recall guess
Compare your condition with the third statement. Did you think of [repeated primes][^arrows] as well as of pairs of primes?
:::

[^arrows]: ![arrows]
  The odd primes up to $31$. A line goes from $p$ up to $q$ if $p$ divides $q - 1$. Every group with $n$ elements is cyclic if $n$ is a product of different primes from this figure and no line joins two of them directly. For example $3$ and $29$ are both joined to $7$, but not to each other. So $87$ is such a number.

:::pause yes
Every group with $n$ elements is cyclic, and $d$ divides $n$. Must every group with $d$ elements be cyclic?
+++
Yes. When the theorem is proved, one will be able to read this from the third statement. But one can see it directly already now. Let $D$ have $d$ elements. Then $D \times C_{n/d}$ has $n$ elements, so it is cyclic. So its subgroup of the pairs $(x, e)$ is cyclic, and this is a copy of $D$.
:::

:::pause
$15 = 3 \cdot 5$ and $16 = 2^4$ are neighbours. Calculate the greatest common divisor of $n$ and $\varphi(n)$ for both.
+++
$\varphi(15) = 2 \cdot 4 = 8$, and $8$ and $15$ have no common divisor except $1$. $\varphi(16) = 8$, since the odd residues are counted, and the greatest common divisor is $8$.
:::

:::atom grp.classification.pair-order-15-and-order-16 | Neighbours
There is one group with $15$ elements, up to isomorphism.

There are many with $16$. Already five of them are commutative, for example $C_{16}$, $C_8 \times C_2$ and $C_4 \times C_4$. Two others are the group of the $16$ symmetries of a regular octagon, reflections included, and the product of $C_2$ and the group of the eight symmetries of a square. Neither is commutative. They are not isomorphic, since the first contains a rotation of order $8$, and in the second every fourth power is $e$.

It is known that there are $14$ in all, up to isomorphism.
:::

So two neighbouring numbers can behave quite differently. What matters is [how they are composed][^sixty] of prime factors. The greatest common divisor of $n$ and $\varphi(n)$ shows whether there is more than one group. It does not show how many there are. For $6$ and for $30$ it is $2$, but there are two groups with $6$ elements and four with $30$.

[^sixty]: ![sixty]
  The numbers from $1$ to $60$. For the shaded ones there is only one group, up to isomorphism.

::drills decide

::live grp-classification/primes

## The smallest one that fails

It remains to show: if $n$ satisfies the third condition, every group with $n$ elements is cyclic. Suppose that this is false. Among all groups that contradict it, choose one with as few elements as possible. Call it $G$, and let $n$ be its order.

So $G$ is not cyclic, and $n$ satisfies the condition. But a group that is smaller than $G$ and whose order satisfies the condition is cyclic. This gives us a lot of information.

:::pause
Why is every subgroup $H$ of $G$ with $H \neq G$ cyclic? And why is $G/K$ cyclic for a normal subgroup $K \neq \lbrace e \rbrace$?
+++
The orders of $H$ and of $G/K$ are divisors of $n$, by Lagrange's theorem, and they are smaller than $n$. If a divisor of $n$ were divisible by the square of a prime, so would be $n$, and the prime factors of the divisor are prime factors of $n$. So the divisor satisfies the condition too. As $G$ was the smallest group that contradicts the claim, $H$ and $G/K$ are cyclic.
:::

We shall see that such a $G$ has too many elements. For this, look at its *maximal* subgroups. These are the subgroups $M \neq G$ for which there is no subgroup strictly between $M$ and $G$.

:::atom grp.classification.cyclic-orders.proof-minimal-counterexample | No room for a counterexample
*$G$ is not commutative.* Suppose it is. We have $n > 1$, and for each prime factor $p$ of $n$ there is an element of order $p$, by Cauchy's theorem. Multiply these elements one after another. The product so far commutes with the next element, and its order, the product of the primes so far, has no common divisor with the next prime except $1$. So the orders are multiplied in each step. In the end the order is $n$, since $n$ is the product of its different prime factors. Then $G$ is cyclic, which it is not.

*$G$ has no normal subgroup besides $\lbrace e \rbrace$ and $G$.* Suppose that $K$ is another one, with $d$ elements. It is cyclic. As $K$ is normal, conjugation by an element $g$ of $G$ maps $K$ to itself, and this gives a homomorphism from $G$ to $\operatorname{Aut}(K)$, which has $\varphi(d)$ elements. The number of elements in its image divides $n$, since the image is isomorphic to a quotient of $G$. It also divides $\varphi(d)$, since the image is a subgroup of $\operatorname{Aut}(K)$. As $n$ is a product of different primes and $d$ divides $n$, $\varphi(d)$ is a product of some of the factors $r - 1$ of $\varphi(n)$, and so it divides $\varphi(n)$. So the number of elements in the image divides both $n$ and $\varphi(n)$, and it is $1$. This means that all elements of $G$ commute with those of $K$. So $K$ lies in the centre, which consists of the elements that commute with all of $G$. And $G/K$ is cyclic, generated by some $gK$. So every element of $G$ is $g^ik$ with $k$ in $K$. Such elements commute, since $k$ and $l$ from $K$ commute with everything: $g^ik \cdot g^jl = g^{i+j}kl = g^jl \cdot g^ik$. Then $G$ is commutative, which it is not.

*The centre of $G$ is $\lbrace e \rbrace$.* It is a normal subgroup, and it is not $G$, since $G$ is not commutative.

*Two different maximal subgroups have only $e$ in common.* Let [$x$ lie in both][^between]. Both are cyclic, so $x$ commutes with all elements of both. The elements that commute with $x$ form a subgroup: $e$ is one, and with $a$ and $b$ also $ab^{-1}$ commutes with $x$. It contains one of the two and an element outside it, since neither lies in the other. So it is $G$. So $x$ lies in the centre, and $x = e$.

*Now count.* Let $M$ be a maximal subgroup with $m$ elements. We have $m > 1$, since a group without subgroups besides $\lbrace e \rbrace$ and itself is cyclic. As $M$ is neither $\lbrace e \rbrace$ nor $G$, it is not normal. So the elements $g$ with $gMg^{-1} = M$ form a subgroup that is not $G$. It contains $M$, so it is $M$. Now $gMg^{-1} = hMh^{-1}$ says that $h^{-1}g$ lies in $M$, that is, $gM = hM$. So $M$ has $\frac nm$ conjugates, one for each left coset of $M$. They are maximal too, since conjugation by $g^{-1}$ would carry a subgroup between $gMg^{-1}$ and $G$ to one between $M$ and $G$. So in pairs they have only $e$ in common. So [together they contain][^sheaves]
$$\frac nm(m - 1) = n - \frac nm$$
elements other than $e$. This is at least $\frac n2$, since $m \ge 2$. And it is less than $n - 1$, since $\frac nm > 1$.

So there is an element $g \neq e$ that they do not contain. As $G$ is not cyclic, $\langle g \rangle \neq G$. Among the subgroups that contain $g$ and are not $G$, choose one with as many elements as possible. It is a maximal subgroup $M'$. It is not a conjugate of $M$, since it contains $g$. So no conjugate of $M'$ is a conjugate of $M$, for otherwise $M'$ would be one too. So a conjugate of the one and a conjugate of the other have only $e$ in common. The conjugates of $M'$ contain again at least $\frac n2$ elements other than $e$, and all these are new.

Together these are at least $n$ elements other than $e$. But $G$ has only $n - 1$.
:::

[^between]: ![between]
  Suppose that $x \ne e$ lies in both. The elements that commute with $x$ form a subgroup. It contains all of $M$ and all of $M'$, and there is no room for it below $G$.

[^sheaves]: ![sheaves]
  A sketch, not a real group: the numbers of petals and of dots mean nothing. Each petal is one conjugate, of $M$ (dark dots) or of $M'$ (light dots). They meet only in $e$, the point in the middle, which belongs to all of them. Each of the two families would contain at least $\frac n2$ elements other than $e$.

## Reading the proof again

Where did we use the condition on $n$? First, the divisors of $n$ inherit it, so that the subgroups other than $G$ and the quotients $G/K$ with $K \neq \lbrace e \rbrace$ are cyclic. Secondly, $n$ and $\varphi(n)$ have no common divisor except $1$, so conjugation by an element of $G$ fixes every element of a normal cyclic subgroup other than $G$. And thirdly, $n$ is the product of its different prime factors. So commuting elements, one of each of these prime orders, have a product of order $n$.

There is also [another way](/atom/grp.classification.cyclic-orders.proof-minimal-counterexample) to exclude the normal subgroup $K$. Instead of using that $G/K$ is cyclic to show that $G$ is commutative, one takes an element of $G$ whose order is that of $G/K$. It commutes with a generator of $K$, and the product of the two generates $G$.

:::pause
Follow the proof with $n = 21$ and the group of the maps $x \mapsto 2^ix + k$ modulo $7$. Its subgroups other than itself have $1$, $3$ or $7$ elements, so they are cyclic. Which of the steps with a heading in italics is the first whose conclusion is false here?
+++
The group is not commutative, so the first step says nothing false. The second is the first that fails. Let $f(x) = 2^ix + k$. If one undoes $f$, adds $c$ and then applies $f$, the result is $x \mapsto x + 2^ic$. So the seven maps $x \mapsto x + c$ form a normal subgroup $K$. Its automorphisms form a group with $\varphi(7) = 6$ elements, and $3$ divides both $21$ and $6$. So the argument does not show that the image of $G$ has only one element. In fact it has three, since conjugation multiplies $c$ by $1$, $2$ or $4$.
:::

The method of this proof is worth a second look. Here, unlike in the two ways above, we did not build anything. We took a smallest group that contradicts the claim. Then every smaller group whose order satisfies the condition is cyclic. The subgroups and quotients that are smaller than the group are of this kind, since their orders divide $n$. In this way one collects properties until they contradict each other. This is the method of the [smallest counterexample](/atom/tech.take-a-minimal-counterexample). It is induction on the number of elements, told backwards.

::drills too-many-elements

:::pause
Which even numbers $n$ allow only one group?
+++
Only $n = 2$. A group with two elements is generated by the one that is not $e$. If $n > 2$ is even, it is divisible by $4$ or by an odd prime $q$, or by both. In the first case the square of $2$ divides $n$. In the second case $2$ divides $q - 1$.
:::

## What to take with you

- To show that something is not determined, build a second example. A direct product carries an example with $d$ elements to every multiple of $d$: if $D$ is not cyclic, neither is $D \times C_{n/d}$, since it contains a copy of $D$.
- To prove a statement about all finite groups of some kind, assume a smallest group that contradicts it. All smaller groups of that kind then satisfy the statement. Use this for its smaller subgroups and quotients, after checking that they are of the same kind.
- Subgroups that meet only in $e$ need much room. If any two different conjugates of $M$ meet only in $e$, one can add up their elements other than $e$. For the conjugates of a second subgroup, check that they meet those of $M$ only in $e$ too.

:::write whole-proof proof | Two proofs from memory
(a) Suppose that $p^2$ divides $n$ for a prime $p$, or that $p$ divides $q - 1$ for two prime factors $p$ and $q$ of $n$. Find a group with $n$ elements that is not cyclic.

(b) Let $G$ be a finite group in which only $e$ commutes with all elements, and suppose that all its maximal subgroups are cyclic. Prove that two different maximal subgroups have only $e$ in common.
+++ hint
For (b) let $x$ lie in both. Which elements commute with $x$?
+++
(a) If $p^2$ divides $n$, take $C_p \times C_{n/p}$. As $p$ divides $n/p$, every element $x$ satisfies $x^{n/p} = e$. So no element has order $n$.

If $p$ divides $q - 1$, there is a residue $u$ of order $p$ modulo $q$, by Cauchy's theorem. The maps $x \mapsto u^ix + k$ modulo $q$ are $pq$ in number, since the images of $0$ and $1$ show $k$ and $u^i$. One after another gives a map of the same form, and so does undoing one, so they form a group. It is not commutative: first adding $1$ and then multiplying by $u$ takes $0$ to $u$, and the other way round takes it to $1$. As $p < q$, $pq$ divides $n$. The product of the group with $C_{n/(pq)}$ has $n$ elements and is not commutative. So it is not cyclic.

(b) Let $x$ lie in the different maximal subgroups $M$ and $M'$. Both are cyclic, so $x$ commutes with every element of $M$ and of $M'$. The elements that commute with $x$ form a subgroup $C$ of $G$ that contains $M$ and $M'$. As $M'$ is maximal and not $M$, it does not lie in $M$. So $C$ is larger than $M$, and since $M$ is maximal, $C = G$. So $x$ commutes with all elements of $G$, and $x = e$.
:::

## Problems

A number is *squarefree* if no square of a prime divides it, and $\operatorname{gnu}(n)$ is the number of groups with $n$ elements, up to isomorphism. *Abelian* means commutative, and a *witness* is an example that refutes a claim. In the third problem $Z(G)$ is the centre, and $\operatorname{Aut}(P)$ is the group of the automorphisms of $P$. The *class equation* says that $|G|$ is the sum of the sizes of the conjugacy classes. The classes with one element form the centre, and each class with more elements has $[G : C_G(x)]$ elements, where $x$ is one of them and $C_G(x)$ consists of the elements that commute with $x$.

::problem x.grp.classification.orders-16-to-31-and-counting.07

::problem x.grp.classification.orders-16-to-31-and-counting.04

::problem x.grp.classification.orders-16-to-31-and-counting.10

::problem x.grp.classification.orders-16-to-31-and-counting.09
