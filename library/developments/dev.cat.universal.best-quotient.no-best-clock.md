---
id: dev.cat.universal.best-quotient.no-best-clock
title: When is there no best solution?
status: draft
commission: the reading "no-best" of the inquiry "best-solution" in docs/proposals/levels, lane categories of docs/commissions/first-readings/README.md
checks: dev.cat.universal.best-quotient.no-best-clock/checks/
mathematics: dev.cat.universal.best-quotient.no-best-clock/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

A clock with twelve hours counts, but it forgets. After twelve hours it stands where it stood before, and it does not know how often it has gone round. A clock with twenty-four hours forgets less. One can also build [clocks with three or five hours, or with a million][^clocks].

Such a clock is a homomorphism from the integers to a finite group, $\mathbb{Z} \to \mathbb{Z}/n$. The integers are infinite, and nobody can build an infinite clock. So let us ask for the best one: a finite group $X$ and a homomorphism $u : \mathbb{Z} \to X$, from which every other homomorphism from $\mathbb{Z}$ to a finite group [comes, in exactly one way](/read/dev.cat.universal.unique.whole-euros).

For commutative groups it worked. Every group has a best commutative quotient. Why should it not work for finite ones?

[^clocks]: ![clocks]
  Clocks with three, five and twelve hours. The full dot is $0$, and the hand points to $1$.

:::write clock line
What could go wrong with the clocks?
:::

## Always one more

Suppose that $u : \mathbb{Z} \to X$ is a best one. $X$ is finite, so the element $u(1)$ has some finite order $n$. It reaches only the $n$ multiples of $u(1)$. So it is a clock with $n$ hours.

:::pause
Which clock does not come from this one?
+++
For instance the one with $n + 1$ hours, $f : \mathbb{Z} \to \mathbb{Z}/(n + 1)$ with $f(1) = 1$. If $f = h \circ u$, then $n f(1) = h(n u(1)) = 0$. But in $\mathbb{Z}/(n + 1)$ one needs $n + 1$ steps to come back to $0$.
:::

:::atom cat.universal.false-finite | Is there a best finite quotient?
*"For every group $G$ there is a best homomorphism to a finite group: one from which every other one comes, by exactly one homomorphism."*

This is false for $G = \mathbb{Z}$.
:::

It was enough to show each candidate *one* example that does not come from it. A candidate can also fail in another way: some example comes from it, but in more than one way.

## How one builds the best one

To understand what went wrong, let us look at how it is done when it goes well. Let a condition on groups be given, such as "commutative", or "$x^6 = e$ for all $x$". It should not depend on names: if a group satisfies it, so do all groups that are isomorphic to it. Let $\mathcal P$ be the collection of all groups that satisfy it.

Let $G$ be any group. Look at *all* quotients $G/M$ of $G$ that lie in $\mathcal P$. Each of them remembers a part of $G$, some more and some less. Now put them side by side. Send $x$ to the family of all its classes $xM$, one in each of these quotients. This is a homomorphism from $G$ to the product of all these $G/M$. Its kernel is the intersection $N$ of all the $M$. So [the image is $G/N$](/read/dev.grp.homs.first-isomorphism.dividing-out-the-kernel), up to an isomorphism.

:::aloud
$G/M$ | G modulo M
$xM$ | the class of x modulo M
:::

:::pause
$G/N$ remembers as much as all these quotients together. What is it enough to know of $\mathcal P$, so that $G/N$ lies in it?
+++
$G/N$ is isomorphic to a subgroup of a product of groups in $\mathcal P$. So it is enough that $\mathcal P$ contains the product of every family of its members, also of infinite families and of the empty one, and with a group also its subgroups. (The product of the empty family is the group with one element.)
:::

:::atom cat.universal.best-quotient | Which conditions have best quotients?
Let $\mathcal P$ be a collection of groups that contains with a group all groups isomorphic to it.

- Suppose that $\mathcal P$ contains every subgroup of its members, and the product of every family of its members, also of infinite families and of the empty one. Then for each group $G$ the projection $G \to G/N$ is a universal arrow from $G$ to $\mathcal P$, where $N$ is the intersection of all normal subgroups $M$ of $G$ with $G/M$ in $\mathcal P$.
- Conversely, if every group has a surjective universal arrow to $\mathcal P$, then $\mathcal P$ contains all subgroups and all products of its members.
- If $\mathcal P$ contains all subgroups of its members, then every universal arrow from a group to $\mathcal P$ is surjective.
:::

For the first point only one thing is still missing. Let $f : G \to B$ be a homomorphism to a group in $\mathcal P$. The quotient of $G$ by the kernel of $f$ is isomorphic to a subgroup of $B$, so it lies in $\mathcal P$. So the kernel is one of the $M$, and $N$ lies in it. Hence $f$ is the projection $G \to G/N$, followed by exactly one homomorphism. (The product of the empty family is the group with one element. It is a quotient of $G$, so there is at least one $M$.)

The second point is a problem at the end, for subgroups. For products it goes in the same way. For the third point let $u : G \to X$ be universal, and let $Y$ be its image. $Y$ lies in $\mathcal P$. So $u$, as a homomorphism to $Y$, is $h \circ u$ for some $h : X \to Y$. Let $i : Y \to X$ be the inclusion. Then $i \circ h$ is a homomorphism from $X$ to $X$ that keeps $u$, and the only one of this kind is the identity. So $i$ is surjective, and $Y = X$.

Now look at the finite groups again. Subgroups of finite groups are finite, and so are products of two, or of a hundred. But *an infinite product* of groups with at least two elements is infinite. By the second and the third point, then, some group has no best finite quotient. For $\mathbb{Z}$ the $M$ are the $n\mathbb{Z}$ with $n \ge 1$, and their intersection contains only $0$. All clocks together forget nothing of an integer. The image of $\mathbb{Z}$ in the product of all clocks is $\mathbb{Z}$ itself, and this is no clock.

::live cat-universal/clocks

::drills conditions

## What an equation can do

Why do some conditions pass to subgroups and products? Look at $x^6 = e$. If it holds for all elements of a group, it holds for all elements of a subgroup. And in a product one can check it in each place. The same is true for $xy = yx$, and for every other equation that is to hold for all elements.

"Finite" is no such condition. And there are other words that make trouble.

:::atom cat.universal.false-free-field | Is there a field with an element for which one can put anything?
*"There are a field $K$ and an element $t$ in it, such that for every field $L$ and every $l$ in $L$ there is exactly one homomorphism $h : K \to L$ of rings with $h(1) = 1$ and $h(t) = l$."*

This is false.
:::

For commutative rings there is such an element, [the letter $T$ in the polynomials with integer coefficients](/read/dev.ring.free.universal.what-goes-for-x). One can put anything for it.

:::pause
Suppose that $K$ and $t$ are as claimed. Send $t$ to $0$ in $\mathbb{Q}$, and then to $1$ in $\mathbb{Q}$. What do you conclude?
+++
Let $h : K \to \mathbb{Q}$ with $h(t) = 0$. If $t$ were not $0$, it would have an inverse $s$, and $1 = h(1) = h(t) h(s) = 0$. So $t = 0$. But then every homomorphism sends $t$ to $0$, and none sends it to $1$.
:::

What is it in the definition of a field that spoils everything? "Every element has an inverse, *except zero*." This is not an equation. It says that each element is zero *or* has an inverse. An unknown element would have to know in advance which of the two it will be. And in a product the "or" is lost: in $\mathbb{Q} \times \mathbb{Q}$ the element $(1, 0)$ is not zero, and it has no inverse.

::drills words

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To refute a best solution, show to each candidate one example that does not come from it in exactly one way.
- For groups: if a condition passes to subgroups and to all products, one finds the best quotient by putting side by side all quotients that satisfy it. The intersection of the kernels is what one has to forget.
- The finite groups fail at the infinite products.
- Equations for all elements pass to subgroups and products. Words like "finite", "or" and "except" often do not.
:::

## Problems

:::write classes proof | Two conditions
For which of these conditions does every group have a universal arrow to the groups that satisfy it?

1. The group is cyclic.
2. No element except $e$ has finite order.
+++ hint
For the first one try $\mathbb{Z}/2 \times \mathbb{Z}/2$, and count its homomorphisms to $\mathbb{Z}/2$.
+++
1. Not every group has one. Let $V = \mathbb{Z}/2 \times \mathbb{Z}/2$, and suppose that $u : V \to X$ is universal, with $X$ cyclic. Then there are as many homomorphisms from $V$ to the cyclic group $\mathbb{Z}/2$ as from $X$ to it. From $V$ there are at least three, the two projections and the one that sends everything to $0$. But a homomorphism from the cyclic group $X$ is known by the image of one generator, so there are at most two. That is a contradiction.
2. Every group has one. The condition holds in each subgroup if it holds in the group. And if an element of a product has finite order, so has each of its entries. So each entry is neutral, and so is the element.

The second condition is not an equation. It says: *if* $x^n = e$ for some $n \ge 1$, *then* $x = e$. A sentence of this kind, "if these equations hold, then that one holds", required of all elements, still passes to subgroups and products. In a subgroup one calculates as in the group. And if the first equations hold in a product, they hold in each place, so the last one holds in each place too.
:::

:::write subgroup proof | What a surjective arrow needs
Let $\mathcal P$ be a collection of groups that makes no difference between isomorphic groups. Suppose that every group $G$ has a universal arrow $u : G \to Q$ to $\mathcal P$ that is surjective. Show that $\mathcal P$ contains every subgroup of its members.
+++ hint
Let $H$ be a subgroup of $B$, with $B$ in $\mathcal P$. Which homomorphism from $H$ to a group in $\mathcal P$ do you know?
+++
Let $u : H \to Q$ be the surjective universal arrow. The inclusion $i : H \to B$ is a homomorphism to a group in $\mathcal P$, so $i = h \circ u$ for some $h : Q \to B$. If $u(x) = u(y)$, then $i(x) = i(y)$, and so $x = y$. So $u$ is injective, and it is surjective. Hence $H$ is isomorphic to $Q$, and lies in $\mathcal P$.
:::

:::write factorials proof | Factorials on every clock
There is no best clock. But one can use all clocks at once. Suppose that a position $a_n$ in $\mathbb{Z}/n$ is given for each $n \ge 1$. We say that they *agree* if the following holds: whenever $m$ divides $n$, then $a_n$, reduced modulo $m$, is $a_m$. Each integer gives such a family.

Let $a_n$ be the class of $1! + 2! + 3! + \dots + n!$ modulo $n$. Show that these $a_n$ agree. Is there an integer that gives this family?
+++ hint
Which factorials are $0$ modulo $m$?
+++ hint
For the second question look at the clock with $N!$ hours, and at the sum $s_N = 1! + 2! + \dots + (N-1)!$. How large is it?
+++
If $k \ge m$, then $m$ divides $k!$. So modulo $m$ only the first $m - 1$ terms count, whether one adds up to $m!$ or to $n!$ for a larger $n$. If $m$ divides $n$, then $n \ge m$, and so $a_n$ reduced modulo $m$ is $a_m$.

There is no such integer. For $N \ge 2$ let $s_N = 1! + \dots + (N-1)!$. Then $0 < s_N < N!$. For $N = 2$ this says $0 < 1 < 2$. And from $s_N < N!$ it follows that $s_{N+1} = s_N + N! < 2 \cdot N! \le (N+1)!$. In the clock with $N!$ hours the hand stands at $s_N$, since the later factorials are multiples of $N!$.

Suppose that the integer $z$ gives the family. Then $N!$ divides $z - s_N$ for every $N \ge 2$. Let $N$ be so large that $|z| < N!$. If $z \ge 0$, both $z$ and $s_N$ lie between $0$ and $N! - 1$, so $z = s_N$. This would hold for all larger $N$ too, but the $s_N$ grow. If $z < 0$, then $z + N!$ and $s_N$ lie between $0$ and $N! - 1$, so $-z = N! - s_N$. For the next $N$ the right side is $(N+1)! - s_N - N!$, and this is larger by $(N+1)! - 2 \cdot N! = (N - 1) N!$. So it cannot stay the same.

So the integers give only some of the families that agree. All these families form a group, in which one calculates place by place. It is not finite, since it contains a copy of $\mathbb{Z}$, but it is made of nothing but finite ones.
:::
