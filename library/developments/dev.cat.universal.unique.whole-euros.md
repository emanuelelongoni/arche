---
id: dev.cat.universal.unique.whole-euros
title: What makes a solution the best one?
status: draft
commission: the reading "best-approximation" of the inquiry "best-solution" in docs/proposals/levels, lane categories of docs/commissions/first-readings/README.md
checks: dev.cat.universal.unique.whole-euros/checks/
mathematics: dev.cat.universal.unique.whole-euros/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

You owe somebody $3.40$ euros, and you have only coins of one euro. What do you put on the table?

Four coins. Five would be enough too, and so would a hundred. But everybody who pays enough has put these four coins on the table first, and then perhaps some more. Four is not just one solution. All the others come from it.

Now a group $H$ is to be paid in commutative coin. We look for a commutative group $B$ and a homomorphism $f : H \to B$. There are always solutions. One can take the group with a single element and send everything to it. But is this a good one? One would not call it a payment.

What is the *best* solution here? And what is it that the four euros and the best commutative group have in common?

:::write best line
What should "best" mean for a homomorphism from $H$ to a commutative group? Write down a first idea.
:::

## First with numbers

We begin where one can compare. Let $P$ be an [ordered set][^order], and let $C$ be a part of $P$: the elements that are allowed, like the amounts that one can pay in whole euros. For $p$ in $P$ we look for the best $c$ in $C$ with $p \le c$. This means two things.

- It is a solution: $p \le c$.
- Every solution lies above it: if $x$ is in $C$ and $p \le x$, then $c \le x$.

So $c$ is the smallest element of $C$ that lies above $p$. There is at most one, for if there were two, each would lie below the other.

[^order]: Two elements need not be comparable. But from $x \le y$ and $y \le x$ it follows that $x = y$.

You know many examples. If $P$ consists of all subsets of the plane, and $C$ of the convex ones, the best solution for a set of nails is [the region inside a rubber band](/read/dev.grp.order.closure-operator.rubber-band). If $P$ consists of the subsets of a group, and $C$ of its subgroups, it is [the subgroup that they generate](/read/dev.grp.foundations.generated-subgroup.what-you-can-reach). In both cases one takes the intersection of all solutions.

But a best solution does not always exist.

::drills smallest

::live cat-universal/payment

## Then with groups

A homomorphism $f : H \to B$ is not larger or smaller than another one. What takes the place of "lies above"?

Look at the coins once more. A hundred coins come from four by adding some. A solution $f' : H \to B'$ *comes from* $f : H \to B$ if one gets it by going on: there is a homomorphism $h : B \to B'$ with $f' = h \circ f$.

Now one sees what is wrong, for most groups, with the group with one element. From there one can only go on to the homomorphism that sends everything to the neutral element. If $H$ has any other homomorphism to a commutative group, too much has been forgotten. The best solution must forget nothing without need. And we know it. Let $H^{\mathrm{ab}}$ be the quotient of $H$ by the subgroup that all $xyx^{-1}y^{-1}$ generate. It is commutative, and [every homomorphism from $H$ to a commutative group](/read/dev.cat.natural.preserves.through-and-back) is the projection $\pi : H \to H^{\mathrm{ab}}$, followed by exactly one homomorphism from $H^{\mathrm{ab}}$.

:::aloud
$H^{\mathrm{ab}}$ | H ab
:::

Why "exactly one"? In an order there is no question *how* one comes from $c$ to $x$. Between groups there is.

:::pause
Send $x$ in $H$ to the pair $(\pi(x), 0)$ in $H^{\mathrm{ab}} \times \mathbb{Z}/2$. This group is commutative too. Does every other solution come from this one? What is wrong with it?
+++
Every solution comes from it. If $f = h \circ \pi$, then $f$ is also this map followed by $(a, b) \mapsto h(a)$. But there is something superfluous in it, and one can do with it what one likes. Take for $f$ the homomorphism to $\mathbb{Z}/2$ that sends everything to $0$. One gets it with $(a, b) \mapsto 0$ and also with $(a, b) \mapsto b$.

"At least one" says that nothing was forgotten that is needed. "At most one" says that nothing superfluous was added.
:::

## One sentence for all

Here is a third task. Somebody wants a group together with one marked element. The best solution is $\mathbb{Z}$ with the element $1$: for each group $B$ and each element $b$ of it [there is exactly one homomorphism](/read/dev.cat.natural.power-maps.a-rule-for-everyone) $h : \mathbb{Z} \to B$ with $h(1) = b$.

In all three tasks something is given in one category, and the solutions are made of objects of another one. A [functor][^functor] leads from the second category to the first, where the two can be compared.

:::atom cat.universal.arrow | Universal arrows
Let $F : \mathcal D \to \mathcal C$ be a functor and $A$ an object of $\mathcal C$. A *universal arrow* from $A$ to $F$ is an object $X$ of $\mathcal D$ with an arrow $u : A \to F(X)$, such that the following holds.

For every object $B$ of $\mathcal D$ and [every arrow $f : A \to F(B)$][^fan] there is exactly one arrow $h : X \to B$ with

$$f = F(h) \circ u .$$

One says that $X$, with $u$, has a *universal property*.
:::

[^functor]: It sends objects to objects and arrows to arrows, and keeps identities and composites. [More about it](/read/dev.cat.natural.preserves.through-and-back).

[^fan]: ![fan]
  Every arrow $f_k$ from $A$ to an $F(B_k)$ is $u$, followed by $F(h_k)$ for exactly one $h_k$. The arrows $F(h_k)$ are dashed. The arrow $f_2$ is not drawn.

:::aloud
$F(h) \circ u$ | F of h, after u
:::

- **Coins.** An order is a category with one arrow $x \to y$ if $x \le y$, and none otherwise. $F$ is the inclusion of the whole numbers in the real numbers, $A$ is $3.40$, and $X$ is $4$.
- **Commutative groups.** $F$ is the inclusion of the commutative groups in all groups, $A$ is $H$, and $X$ is $H^{\mathrm{ab}}$ with the projection.
- **Marked elements.** $F$ sends each group to the set of its elements, and $A$ is a set with one element. An arrow from $A$ to $F(B)$ is a map that picks one element of $B$. $X$ is $\mathbb{Z}$, and $u$ picks $1$.

:::pause
Now let $A$ be a set with two elements. What is asked for? Which group is the best solution?
+++
One wants a group with two marked elements, a first and a second one. Every such group has to come from the best one in exactly one way. So in the best one the two may satisfy no equation that does not hold for all pairs of elements in all groups. And they must generate the group, so that nothing is left free. This is [the free group with two generators](/atom/grp.free.universal-property) $a$ and $b$. Its elements are the words in $a$, $b$ and their inverses, in which no letter stands next to its inverse.
:::

:::atom cat.universal.closure | In an order
Let $C$ be a part of an ordered set $P$, and let $F$ be the inclusion of $C$ in $P$. There is a universal arrow from $p$ to $F$ with the object $c$ exactly if $c$ is the smallest element of $C$ with $p \le c$.
:::

For $p \to F(c)$ is an arrow exactly if $p \le c$, and an arrow $c \to x$ exists exactly if $c \le x$. That there is only one, and that the equation holds, needs no proof here.

::drills universal

## How much is unique?

We speak of *the* best solution. Are we allowed to?

:::atom cat.universal.unique | What two best solutions have to do with each other
Let $X$ with $u : A \to F(X)$ be a universal arrow.

- The only arrow $h : X \to X$ with $F(h) \circ u = u$ is the identity.
- If $Y$ with $v$ is also a universal arrow from $A$ to $F$, there is exactly one arrow $k : X \to Y$ with $F(k) \circ u = v$, and $k$ is an isomorphism.
- If $k : X \to Y$ is any isomorphism, then $Y$ with $F(k) \circ u$ is a universal arrow too.
:::

:::write round proof | There and back
Prove the three sentences.
+++ hint
For the first one: the identity does it. How many arrows do it?
+++ hint
For the second one go from $X$ to $Y$ and back. For the third one write $f = F(h) \circ u$, and put $k^{-1}$ and $k$ in between.
+++
The identity satisfies $F(1_X) \circ u = u$. Since $X$ with $u$ is universal, there is exactly one $h$ with $F(h) \circ u = u$. So it is the identity.

Since $X$ with $u$ is universal, there is exactly one $k : X \to Y$ with $F(k) \circ u = v$. Since $Y$ with $v$ is universal, there is an $l : Y \to X$ with $F(l) \circ v = u$. Then $F(l \circ k) \circ u = F(l) \circ v = u$, and by the first sentence $l \circ k = 1_X$. In the same way $F(k \circ l) \circ v = v$, and so $k \circ l = 1_Y$.

Now let $k : X \to Y$ be any isomorphism, and let $f : A \to F(B)$. An arrow $m : Y \to B$ satisfies $F(m) \circ F(k) \circ u = f$ exactly if $m \circ k$ is the one arrow $h$ with $F(h) \circ u = f$. So $m = h \circ k^{-1}$, and no other arrow does it.
:::

So two people who solve the same task best can compare their solutions, and there is only one isomorphism that carries the arrow $u$ of the one to the arrow $v$ of the other. This is why one may say "the".

But one must not say too much.

:::atom cat.universal.false-rigid | Does the best solution have no symmetries?
*"If $X$ with $u$ is a universal arrow, then the identity is the only isomorphism from $X$ to $X$."*

This is false. $\mathbb{Z}$ with the element $1$ is universal. And $n \mapsto -n$ is an isomorphism from $\mathbb{Z}$ to $\mathbb{Z}$.
:::

It does not keep $u$. It sends $1$ to $-1$. And $\mathbb{Z}$ with the element $-1$ is another best solution, just as good.

How many are there with the same object $X$? Let us call an isomorphism from $X$ to $X$ a *symmetry* of $X$. For each symmetry $k$ the arrow $F(k) \circ u$ is universal, by the third sentence. By the second one there are no others with this object, and from each to each other one leads exactly one symmetry. So the best solutions with the object $X$ lie among themselves [like points without an origin](/read/dev.grp.actions.torsor.points-without-origin). There are as many of them as $X$ has symmetries, and in general none is marked.

::drills marked

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- The best solution is the one from which every solution comes, in exactly one way.
- "At least one way" says for groups that nothing was forgotten that is needed. "At most one way" says that nothing superfluous was added.
- In an order this is the smallest *allowed* element above the given one. It need not exist.
- The arrow $u$ belongs to the solution. Between two best solutions there is exactly one isomorphism that respects these arrows. The object alone can have many symmetries.
:::

## Problems

:::write surjective proof | Without looking inside
Let $H$ be a group, let $Q$ be a commutative group and $p : H \to Q$ a homomorphism, and suppose that this is a best solution: every homomorphism from $H$ to a commutative group is $p$, followed by exactly one homomorphism from $Q$.

Show that $p$ is surjective. Use only this property. Do not use how $H^{\mathrm{ab}}$ is made.
+++ hint
Let $M$ be the image of $p$. It is a subgroup of the commutative group $Q$. Find two homomorphisms from $Q$ to $Q/M$.
+++
Let $M = p(H)$. The projection $Q \to Q/M$ and the homomorphism $Q \to Q/M$ that sends everything to the neutral element agree after $p$, because both send $M$ to the neutral element. The homomorphism $H \to Q/M$ that sends everything to the neutral element is $p$, followed by exactly one homomorphism. So the two are equal. So the projection sends everything to the neutral element. But it is surjective. So $Q/M$ has a single element, and $M = Q$.
:::

:::write monoid proof | Best groups on both sides
A *monoid* is a set with an associative multiplication and a neutral element. Inverses need not exist. Its homomorphisms keep products and the neutral element. Every group is a monoid.

There are two tasks for a monoid $M$. The first asks for a group $X$ and a homomorphism $u : M \to X$ from which every homomorphism from $M$ to a group comes, in exactly one way. The second turns the arrows round. It asks for a group $Y$ and a homomorphism $v : Y \to M$, such that every homomorphism from a group to $M$ is exactly one homomorphism to $Y$, followed by $v$.

1. Solve both tasks for the numbers $0, 1, 2, \dots$ with addition.
2. Solve the second task for every monoid.
3. Solve both tasks for the real matrices with two rows and two columns, with multiplication.
+++ hint
For the third part: what does a homomorphism to a group do with the zero matrix?
+++
1. The first solution is $\mathbb{Z}$, with the inclusion. A homomorphism $f$ from the numbers $0, 1, 2, \dots$ to a group sends $n$ to $b^n$ with $b = f(1)$. There is exactly one homomorphism $\mathbb{Z} \to B$ that does the same, $n \mapsto b^n$ for all integers. The second solution is the group with the single element $0$. For let $f$ be a homomorphism from a group to these numbers. For each $g$ in the group $f(g) + f(g^{-1}) = 0$, and so $f(g) = 0$.
2. Let $Y$ be the set of all elements of $M$ that have an inverse. The neutral element belongs to it. If $a$ has an inverse, so has $a^{-1}$, namely $a$. And if $a$ and $b$ have inverses, so has $ab$, namely $b^{-1} a^{-1}$. So $Y$ is a group. Let $v$ be the inclusion. If $f : B \to M$ is a homomorphism and $B$ is a group, then $f(g)$ has the inverse $f(g^{-1})$. So $f$ goes into $Y$. In this way $f$ is a homomorphism to $Y$, followed by $v$, and there is no other such homomorphism, because $v$ is injective.
3. By the second part the second solution consists of the matrices that have an inverse. The first solution is the group with one element. For let $O$ be the zero matrix and $f$ a homomorphism to a group. Then $S O = O$ for each matrix $S$, so $f(S) f(O) = f(O)$, and so $f(S)$ is the neutral element. So $f$ comes from the group with one element, in exactly one way.

One task looks for a group that $M$ can be sent into, the other one for a group inside $M$. The answers can be far apart. A single element that swallows everything, like the matrix $O$, makes the first one trivial, while the second one can still be large.
:::
