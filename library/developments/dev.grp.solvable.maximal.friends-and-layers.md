---
id: dev.grp.solvable.maximal.friends-and-layers
title: How large can the step to a maximal subgroup be?
status: draft
commission: the reading "what-chief-factors-maximal-subgroups" of the inquiry "solvable" in docs/proposals/levels/designs/solvable.yaml
mathematics: dev.grp.solvable.maximal.friends-and-layers/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

A group acts on finitely many points, let us say $m \ge 2$, and can bring every point to every other one. The points shall not fall into groups of friends that stay together. More exactly, the only ways to divide the points into sets that the group [permutes as wholes][^blocks] are the two trivial ones: each point alone, or all in one set. For $m = 4$ the group $S_4$ does this. For $m = 5$ the $20$ maps $x \mapsto ax + b$ with $a \ne 0$ do it, on the numbers modulo $5$. *Both groups are solvable.*

[^blocks]: ![blocks]
  The symmetries of a hexagon do not do it. They keep opposite corners together.

:::write guess line
Look for a solvable group that does this with $6$ points. If you do not find one, try $7, 8, 9$ and $10$. The points may also be pairs or triples of numbers. Which numbers work, do you think?
:::

For $7$ take the maps $x \mapsto ax + b$ with $a \ne 0$ modulo $7$, as for $5$. For $9$ take pairs of numbers modulo $3$, moved by translations and by quarter turns $(x, y) \mapsto (-y, x)$. For $8$ take the maps $x \mapsto ax + b$ with $a \ne 0$ over the field with $8$ elements. One can write these elements as triples of numbers modulo $2$. With $6$ and $10$ one does not succeed. So a guess is that $m$ has to be a power of a prime.

## From points to subgroups

[The points of such an action are the cosets of a stabiliser](/read/dev.grp.actions.coset-action.every-transitive-action). Let $M$ be the subgroup of the elements that fix one point $x$. A set of friends that contains $x$ belongs to a subgroup between $M$ and $G$, namely to those elements that carry the set to itself. And each subgroup $H$ between them gives such a set, [the points $hx$ with $h$ in $H$][^bridge].

[^bridge]: *Why.* If $gHx$ and $Hx$ have a point in common, $ghx = h'x$, then $h'^{-1}gh$ lies in $M \subseteq H$, so $g$ lies in $H$. So the sets $gHx$ are equal or have no point in common.

:::atom grp.linear.primitive-iff-maximal-stabiliser | Friends and subgroups
Let $G$ act on at least two points and bring each to every other one. The points fall into sets that $G$ permutes as wholes only in the two trivial ways if and only if the stabiliser $M$ of a point is a [*maximal* subgroup][^maximal]. The number of points is the index of $M$.
:::

[^maximal]: A subgroup $M \ne G$ is maximal if no subgroup lies strictly between $M$ and $G$.

If only the two trivial ways exist, the action is called *primitive*.

So the question is: *how large can the index of a maximal subgroup of a finite solvable group be?*

A quick answer would be this. [A finite solvable group has a chain with quotients of prime order](/atom/grp.solvable.solvable-equivalent-definitions), so the last step to $G$ should have prime index too.

:::pause
Test this with the group $A_4$ and the subgroup $M = \{e, (1\,2\,3), (1\,3\,2)\}$. You may use that $A_4$ has no subgroup with six elements.
+++
A subgroup strictly between them would have a number of elements that is a multiple of $3$ and divides $12$, so $6$. There is none. So $M$ is maximal. Its index is $4$, and this is not a prime.
:::

:::atom grp.solvable.false-maximal-subgroup-has-prime-index | Is the last step always a prime?
Every maximal subgroup of a finite solvable group has prime index.
:::

This is false. If the group has more than one element, the chain with prime quotients gives *one* maximal subgroup of prime index, and it is normal. [Others need not be][^others].

[^others]: In $A_4$ the normal subgroup $V$ with four elements has the index $3$. It is maximal too.

## Only what is normal in the whole group

If one wants to say something about *all* maximal subgroups, one may only divide by subgroups that are normal in the whole group. So look at a normal subgroup $N \ne \{e\}$ of $G$ that contains no smaller normal subgroup of $G$ except $\{e\}$. It is called a *minimal normal subgroup*. In $A_4$ this is $V$. The subgroup $\{e, (1\,2)(3\,4)\}$ of $V$ is not normal in $A_4$, because conjugating with $(1\,2\,3)$ carries it to another one.

What does $N$ look like if $G$ is finite and solvable?

:::pause
[Show that $N$ is commutative.][^hint] Then show that there is a prime $p$ with $x^p = e$ for all $x$ in $N$.
+++
Conjugating with an element of $G$ carries $N$ to itself, and commutators of elements of $N$ to commutators of elements of $N$. So $N'$ is normal in $G$. As a subgroup of a solvable group $N$ is solvable, so $N' \ne N$. Hence $N' = \{e\}$, and $N$ is commutative.

Let $p$ be a prime that divides the number of elements of $N$. The elements $x$ of $N$ with $x^p = e$ form a subgroup, since $N$ is commutative. It is carried to itself by conjugating, so it is normal in $G$. By Cauchy's theorem it is not $\{e\}$. So it is all of $N$.
:::

[^hint]: Look at the derived subgroup $N'$. *Is it normal in $G$?*

:::atom grp.solvable.minimal-normal-elementary-abelian | The smallest layer is a space
Let $G$ be a finite solvable group and $N$ a minimal normal subgroup. Then $N$ is commutative, and there is a prime $p$ with $x^p = e$ for all $x$ in $N$. The number of elements of $N$ is a power of $p$.
:::

Write such a group with $+$. Then one can multiply its elements by numbers modulo $p$. So $N$ is a vector space over the field with $p$ elements. [Conjugating with $g$ is a linear map of it.](/atom/grp.solvable.minimal-normal-irreducible-action) And that $N$ is minimal says that no subspace except $0$ and $N$ is carried into itself by all of $G$. *The layer can be a plane, and not a line, if $G$ turns the lines into each other.* In $A_4$ and $S_4$ the layer $V$ is a plane [with four points][^plane].

[^plane]: ![plane]
  $V$ as a plane over the field with two elements. Conjugating with $(1\,2\,3)$ turns its three lines round.

If one divides by $N$ and goes on, one gets a chain in which every term is normal in $G$, and which cannot be refined by normal subgroups of $G$. It is called a [*chief series*](/atom/grp.series.chief-series), and its quotients are the *layers*. By the theorem, applied to each quotient, every layer of a finite solvable group is a vector space over the field with $p$ elements, where $p$ depends on the layer.

::drills minimal

## Who misses a layer

Now let $M$ be a maximal subgroup and $N$ a minimal normal subgroup that is commutative. Either $M$ contains $N$, or it does not.

:::pause
Let $M$ not contain $N$. What is the subgroup $MN$? Show that $M \cap N$ is normal in $G$. [What follows][^product] for the index of $M$?
+++
$MN$ is a subgroup, because $N$ is normal. It contains $M$ and is larger. So $MN = G$, since $M$ is maximal.

Conjugating with an element of $M$ carries $M$ and $N$ to themselves, so also $M \cap N$. Conjugating with an element of $N$ does not move the elements of $M \cap N$ at all, because $N$ is commutative. As $G = MN$, the subgroup $M \cap N$ is normal in $G$. It is not $N$. So it is $\{e\}$.

Now let $n$ run through $N$. As $G = NM$, the cosets $nM$ are all cosets of $M$. And $nM = n'M$ means that $n^{-1}n'$ lies in $M \cap N$, so $n = n'$. Hence there are $|N|$ cosets, and the index of $M$ is $|N|$.
:::

[^product]: For finite groups one can also count: [the product of two subgroups](/read/dev.grp.cosets.product-formula.size) has $|M| \cdot |N| / |M \cap N|$ elements.

:::atom grp.solvable.maximal-subgroup-complements-minimal-normal | A maximal subgroup misses all or nothing
Let $N$ be a commutative minimal normal subgroup of a group $G$, and let $M$ be a maximal subgroup that does not contain $N$. Then $G = MN$ and $M \cap N = \{e\}$. If $G$ is finite, the index of $M$ is $|N|$.
:::

What if $M$ contains $N$? Then divide by $N$. The subgroup $M/N$ of $G/N$ is again maximal and [has the same index](/read/dev.grp.homs.correspondence.subgroups-of-a-quotient). It is faster to divide at once by the largest normal subgroup $K$ of $G$ that lies in $M$. It is the intersection of all conjugates of $M$. In $G/K$ the image of $M$ contains no normal subgroup except $\{e\}$. Now let $G$ be finite and solvable. Then every minimal normal subgroup $L/K$ of $G/K$ is commutative, and $M/K$ does not contain it. So the index of $M$ is the size of $L/K$. And this is a layer of $G$: no normal subgroup of $G$ lies strictly between $K$ and $L$, so one can refine the chain $G \supseteq L \supset K \supseteq \{e\}$ to a chief series in which $L/K$ is a layer.

:::atom grp.solvable.maximal-subgroup-prime-power-index | The index is the size of a layer
Let $G$ be a finite solvable group and $M$ a maximal subgroup. Then the index of $M$ is a power of a prime. It is the number of elements of a layer of a chief series of $G$.
:::

*So a solvable group can do what the opening asks only if the number of points is a power of a prime.* (If the group is infinite, look at the permutations of the $m$ points that it gives. They form a finite quotient of it, which is solvable too.) For $6$ and $10$ points there is none.

::live grp-solvable/layers

The group $S_4$ shows it all. Its layers have $2$, $3$ and $4$ elements, and [its maximal subgroups][^missing] are $A_4$, three subgroups with eight elements and four with six. $A_4$ misses the top layer, those with eight elements miss the middle one, and those with six miss the plane at the bottom. The indices are $2$, $3$ and $4$.

[^missing]: ![missing]
  Three layers, and three kinds of maximal subgroups. Each misses one layer and meets every coset of the other two.

::drills index

## The other way round

If all maximal subgroups have an index that is a power of a prime, is the group solvable? For $A_5$ the test works. [Its maximal subgroups](/atom/grp.solvable.eg-maximal-subgroups-of-a5) are those that fix a letter, those that carry a subgroup with five elements to itself, and those that carry a pair of letters to itself. They have the indices $5$, $6$ and $10$.

:::atom grp.solvable.false-prime-power-indices-imply-solvable | Do the indices prove it?
Let $G$ be a finite group in which the index of every maximal subgroup is a power of a prime. Then $G$ is solvable.
:::

This is false. The invertible matrices with three rows and columns over the field with two elements form [a simple group with $168$ elements](/read/dev.grp.small-simple.one-six-eight.eight-points). Up to conjugation it has three maximal subgroups, with the indices $7$, $7$ and $8$. *The proof above needs a commutative normal subgroup, and a simple group that is not commutative has none except $\{e\}$.*

:::write whole-proof proof | The index, with nothing in front of you
Let $G$ be a finite solvable group and $M$ a maximal subgroup. Prove that the index of $M$ is a power of a prime. You may use that $G/K$ is solvable for each normal subgroup $K$, and that a minimal normal subgroup of a finite solvable group is commutative with a prime power as number of elements.
+++ hint
Divide by the largest normal subgroup of $G$ in $M$.
+++
Let $K$ be the intersection of all conjugates of $M$. It is normal in $G$ and lies in $M$, and each normal subgroup of $G$ in $M$ lies in $K$. The subgroups of $G/K$ correspond to the subgroups of $G$ that contain $K$. So $M/K$ is maximal in $G/K$ and has the same index. A normal subgroup of $G/K$ in $M/K$ has the form $L/K$ with $L$ normal in $G$ and $L \subseteq M$, so $L = K$.

We may therefore replace $G$ by $G/K$ and suppose that $M$ contains no normal subgroup of $G$ except $\{e\}$. As $M \ne G$, the group $G$ is not trivial. Let $N$ be a minimal normal subgroup. It is commutative, and $|N|$ is a power of a prime. It does not lie in $M$. So $MN$ is a subgroup that is larger than $M$, and $MN = G$.

Let $D = M \cap N$. For $m$ in $M$ we have $mDm^{-1} = D$, since $m$ carries $M$ and $N$ to themselves. For $n$ in $N$ and $d$ in $D$ we have $ndn^{-1} = d$. So $D$ is normal in $MN = G$. As $D \subseteq M$, it is $\{e\}$. So $|G| = |M| \cdot |N|$, and the index of $M$ is $|N|$.
:::

:::recall guess
These were your numbers:
:::

Only powers of primes are possible, so $6$ and $10$ drop out. And each power $q > 1$ of a prime occurs: take the maps $x \mapsto ax + b$ with $a \ne 0$ over a field with $q$ elements. (There is one for each such $q$.) They form a solvable group. For sending such a map to $a$ is a homomorphism to a commutative group, and its kernel consists of the translations, which commute. And the points have no friends. For $x \ne y$ and $u \ne v$ the map with $a = \frac{v - u}{y - x}$ and $b = u - ax$ sends $x$ to $u$ and $y$ to $v$. So if a set of friends contains $x$ and $y$, one can hold $x$ fixed and bring $y$ to any other point, and all points are friends.

For $8$ and $9$ the elements of the field can be written as the triples modulo $2$ and the pairs modulo $3$.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Let a group bring each of at least two points to every other one. It keeps no sets of friends exactly if the stabiliser of a point is maximal.
- For statements on all maximal subgroups of a group divide only by subgroups that are normal in the whole group.
- A minimal normal subgroup of a finite solvable group is a vector space over a field with $p$ elements. It can have more than one dimension.
- A maximal subgroup contains a commutative minimal normal subgroup, or it meets it only in $e$. In the second case its index is the size of this layer.
- So in a finite solvable group the index of a maximal subgroup is a power of a prime. The converse is false.
:::

## Problems

::problem x.grp.solvable.minimal-normal-and-maximal-subgroups.09

:::write nine-points proof | Nine points
Let $X$ be the set of the pairs of numbers modulo $3$. Let $G$ consist of the maps $v \mapsto A^kv + w$, where $A(x, y) = (-y, x)$, $k = 0, 1, 2, 3$ and $w$ is in $X$. Show that $G$ is solvable, and that the points of $X$ fall into sets that $G$ permutes as wholes only in the two trivial ways.
+++ hint
Which lines through $0$ does $A$ carry into themselves?
+++
The translations $v \mapsto v + w$ form a normal subgroup $T$, which is commutative, and $G/T$ is generated by the class of $A$, so it is cyclic. So $G$ is solvable. And $G$ brings $0$ to every point.

The stabiliser of $0$ consists of the maps $A^k$. Let $B$ be a set of friends that contains $0$ and another point. Let $b$ be in $B$. The translation by $b$ carries $0$ to $b$, and so $B$ to itself. So $B$ contains the sum of any two of its points, and $B$ is a subgroup of $X$. The map $A$ fixes $0$, so it carries $B$ to itself. If $B$ were a line, it would contain some $v = (x, y) \ne 0$ and $Av = (-y, x)$ as a multiple of it, $Av = cv$. Then $A^2v = c^2v$, and $A^2v = -v$. But $c^2 = -1$ has no solution modulo $3$. So $B$ has more than three elements. Its number of elements divides $9$. So $B = X$.
:::

::problem x.grp.solvable.minimal-normal-and-maximal-subgroups.11

::problem x.grp.solvable.minimal-normal-and-maximal-subgroups.18
