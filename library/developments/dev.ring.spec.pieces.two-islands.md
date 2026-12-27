---
id: dev.ring.spec.pieces.two-islands
title: When does the space of primes fall into two pieces?
status: draft
commission: the reading "when-does-it-fall-in-two" of the inquiry "spectrum" in docs/proposals/levels/designs/spectrum.yaml (issue 1632)
mathematics: dev.ring.spec.pieces.two-islands/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

The ring $\mathbb{Z}/72$ has two [points][^points], the multiples of $2$ and the multiples of $3$, and neither [touches][^touchfirst] the other. They lie there like two islands. So there ought to be a function that is $1$ on the first island and $0$ on the second.

[^points]: The points of a commutative ring are its prime ideals. An element has at the point $P$ its class modulo $P$ as value, and it is zero there if it lies in $P$. [Which primes touch a given set of primes?](/read/dev.ring.spec.touching.what-odd-primes-know)

[^touchfirst]: A point touches a set of points if every element that is zero on the set is zero at the point too. Here $2$ is zero at the first point and not at the second, and $3$ the other way round.

There is one. The number $3$ is odd, so it has the value $1$ at the first point, and it has the value $0$ at the second. An ordinary function with no other values than $0$ and $1$ is equal to its own square. So let us check whether $3$ is:

$$3 \cdot 3 = 9 .$$

This is not $3$. But go on: $9 \cdot 9 = 81 = 72 + 9 = 9$. And $9$ has the same values as $3$. Was this luck?

:::write guess line
In $\mathbb{Z}/72$ find a number that is $0$ on the first island and $1$ on the second, and that is equal to its square. Then guess: if the points of a commutative ring form two islands, is there always such an element?
:::

## What two islands should mean

We say that a space *falls into two pieces* if it is the union of two closed sets that are not empty and have no point in common. Each is then the complement of the other, so both are also open. These are the islands. Otherwise the space is [*in one piece*][^connected].

[^connected]: The usual word is *connected*, for a space that is not empty and does not fall into two pieces. The line is connected. The line without $0$ is not.

It is easy to make a ring whose points fall into two pieces. Take a product $S \times T$ of two commutative rings. Its elements $e = (1, 0)$ and $f = (0, 1)$ satisfy

$$ef = 0 , \qquad e + f = 1 .$$

At each point the product $ef$ is zero, so $e$ or $f$ is zero there. They are not both zero, because their sum is $1$. So the points at which $e$ is zero and the points at which $f$ is zero are two closed sets without a common point, and together they are everything.

:::pause
When could one of the two sets be empty?
+++
If $e$ is zero at no point, then [$e$ has an inverse][^nowhere]. From $ef = 0$ it follows that $f = 0$, so $1 = 0$ in $T$, and $T$ is the ring with one element. In the same way $f$ is zero somewhere unless $S$ is this ring.
:::

[^nowhere]: If an element of a commutative ring lies in no prime ideal, then some multiple of it is $1$. Otherwise its multiples would form an ideal other than the whole ring, and this would lie in a maximal ideal.

So the space of a product of two rings, neither of them the ring with one element, falls into two pieces. Is this the only reason for which it can happen?

From an earlier page we know [how a product can be seen from inside][^split]: by one element $e$ with $e^2 = e$, an *idempotent*. If such an $e$ is neither $0$ nor $1$, the ring is a product of two rings with more than one element. So the question is this. Given two islands, is there an idempotent that is $1$ on one and $0$ on the other?

[^split]: The ring is then isomorphic to $Re \times Re'$ with $e' = 1 - e$. In a product $e = (1, 0)$. [What inside a ring shows that it is a product?](/read/dev.ring.splitting.idempotent.one-element)

::drills find

## A function with the right values

Let $R$ be a commutative ring, and let its points be the union of two closed sets $A$ and $B$ without a common point. All elements that are zero on $A$ form an ideal, and so do those that are zero on $B$. At no point are they all zero, for such a point would [touch both sets][^touch]. And [if the elements of a set have no common zero, then some finite sum of multiples of them is $1$](/atom/ring.spec.cover). So there is an equation

$$a + b = 1$$

where $a$ is zero on $A$ and $b$ is zero on $B$.

[^touch]: A point touches a set if every element that is zero on the set is zero at the point. A closed set contains every point that touches it. In the finite sum we have put the terms that are zero on $A$ together, and the others.

So $a$ has the right values: it is $0$ on $A$, and on $B$, where $b$ is zero, it is $1$. In $\mathbb{Z}/72$, with the multiples of $3$ as the only point of $A$, we may take $a = 3$ and $b = -2$.

:::pause no
The function $a$ has only the values $0$ and $1$. Does it follow that $a^2 = a$?
+++
No, as $3$ in $\mathbb{Z}/72$ shows. The difference $a - a^2 = a(1 - a) = ab$ is zero at every point. But [an element can be zero at every point](/read/dev.ring.spec.radical.zero-everywhere) and not be $0$. Here $ab = -6$.
:::

To conclude $a^2 = a$ from the values would be [a tempting mistake](/atom/ring.spec.naive). But it shows what remains to be done. The error $a - a^2 = ab$ is zero at every point. So we know something about it: it is nilpotent. In $\mathbb{Z}/72$ we have $(-6)^3 = -216 = 0$. *The error is so small that a power of it is gone.* Can one correct $a$?

## Cut a power of one

We look for a new $e$ and a new $f$ with $e + f = 1$, but with $ef = 0$, where $ab$ was only nilpotent. From $a + b = 1$ we get other sums equal to $1$ for free. We take powers. In $\mathbb{Z}/72$ let us expand

$$\begin{aligned} 1 &= (3 - 2)^5 \\ &= \underbrace{243 - 810 + 1080}_{513} \; \underbrace{{} - 720 + 240 - 32}_{-512} . \end{aligned}$$

We have [cut the sum in the middle][^cut]. Modulo $72$ the halves are $513 = 9$ and $-512 = 64$. And $9$ is the idempotent that we found by luck.

[^cut]: ![cut]
  The six terms of $(a + b)^5$ without their coefficients. On the left of the cut there are at least three factors $a$, and on the right at least three factors $b$.

:::pause
Let $a + b = 1$ and $(ab)^3 = 0$ in a commutative ring. Let $e$ be the sum of the first three terms of $(a + b)^5$ and $f$ the sum of the last three. Why is $ef = 0$? Why does this give $e^2 = e$?
+++
Every term of $e$ contains $a^3$, and every term of $f$ contains $b^3$. So $ef$ is a multiple of $a^3b^3 = 0$. And $e = e \cdot 1 = e(e + f) = e^2 + ef = e^2$.
:::

If $(ab)^n = 0$, one takes the exponent $2n - 1$. There are $2n$ terms, and in each of them $a$ or $b$ occurs at least $n$ times, but not both. So one can always cut in the middle.

And the values? Where $a$ is zero, every term of $e$ is zero. Where $b$ is zero, $f$ is zero, and $e = 1 - f$ is $1$. So the corrected function has the same values as the old one.

:::atom ring.spec.realise | Every island has its idempotent
Let $R$ be a commutative ring, and let $U$ be a set of points of $R$ that is open and closed. Then there is an $e$ in $R$ with $e^2 = e$ that is not zero at the points of $U$ and is zero at all others.
:::

An idempotent is $0$ or $1$ in every domain, since $x(x - 1) = 0$. And the values at a point $P$ lie in the domain $R/P$. So at the points of $U$ its value is $1$.

:::recall guess
For the second island take $1 - 9 = -8 = 64$, and this is the number that was asked for. Indeed $64 \cdot 64 = 4096 = 56 \cdot 72 + 64$.
:::

::drills repair

::live ring-spec/cut

## Would squaring have been enough?

In $\mathbb{Z}/72$ we needed no expansion. We squared $3$ once, and the result was idempotent. Will it always do to take a power?

Take the ring $\mathbb{Z}[X]/((X^2 - X)^2)$, where the only rule is that $(X^2 - X)^2$ counts as $0$. Let $a = X$ and $b = 1 - X$. Then $(ab)^2 = 0$, so $n = 2$, and the recipe takes two terms of $(a + b)^3$:

$$e = X^3 + 3X^2(1 - X) = 3X^2 - 2X^3 .$$

No power of $X$ would do. If $X^k$ with $k \ge 1$ were idempotent, then $X^{2k} - X^k = X^k(X^k - 1)$ would be divisible by $(X - 1)^2$. But $1$ is [only a simple zero][^simple] of $X^k - 1$, and it is no zero of $X^k$.

[^simple]: The derivative of $X^k - 1$ at $1$ is $k \ne 0$. At a zero that occurs twice the derivative is $0$ as well.

Now look at $3x^2 - 2x^3$ [as a function of a real number $x$][^smooth]. It is $0$ at $0$ and $1$ at $1$, as $x$ is. But it is flat at both places. If $x$ is a little wrong, that is, near $0$ or near $1$, then $3x^2 - 2x^3$ is much less wrong. One uses the same curve in drawing programs, to let a movement begin and end softly.

[^smooth]: ![smooth]
  The straight line is $x$, the curve is $3x^2 - 2x^3$. Near $0$ and near $1$ the curve is flat.

This is a calculation. For $e = 3a^2 - 2a^3$ and $u = a - a^2$ one has

$$e - e^2 = 3u^2 + 4u^3 .$$

So the new error is a multiple of the square of the old one. One can apply the recipe again and again, and if $u$ is nilpotent, then after a few steps the error is $0$.

::live ring-spec/soft

## No choice is left

The equation $a + b = 1$ can be chosen in many ways. Does the idempotent depend on the choice?

:::pause
Let $e$ and $e'$ be idempotents of a commutative ring that are zero at the same points. Show that $d = e - e'$ is zero at every point. Then calculate $d^3$.
+++
At a point where both are zero, $d$ is zero. At every other point both have the value $1$, and $d$ is zero again. So $d$ is nilpotent. And

$$\begin{aligned} d^3 &= e^3 - 3e^2e' + 3ee'^2 - e'^3 \\ &= e - 3ee' + 3ee' - e' = d . \end{aligned}$$

So $d = d^3 = d^9 = d^{27}$ and so on. These are arbitrarily high powers of $d$, and some power of $d$ is $0$. So $d = 0$.
:::

:::atom ring.primary.spectrum-topology | Idempotents and islands
Let $R$ be a commutative ring. To each $e$ in $R$ with $e^2 = e$ belongs the set $D(e)$ of the points at which $e$ is not zero. This is a bijection from the idempotents of $R$ to the sets of points that are both open and closed.
:::

:::aloud
$D(e)$ | D of e, the points at which e is not zero
$S \times T$ | S times T
:::

The set $D(e)$ is open, and it is closed too, because it is the set where $1 - e$ is zero. That every such set occurs, we have seen before, and that it occurs only once, just now.

The empty set belongs to $0$, and the whole space to $1$. So we have the answer to the question of the title.

:::atom ring.spec.pieces | In two pieces
Let $R$ be a commutative ring with $1 \ne 0$. The following three statements say the same.

- The space of the points of $R$ falls into two pieces.
- There is an $e$ in $R$ with $e^2 = e$ that is neither $0$ nor $1$.
- $R$ is isomorphic to a product of two rings, both with more than one element.
:::

What the space looks like, and what kind of ring one has, are here [the same question][^translate].

[^translate]: ![islands]
  On the left the points, with the idempotent as a step. On the right the ring, as a product.

It can be easier in the one language or in the other. In a domain $e(1 - e) = 0$ gives $e = 0$ or $e = 1$. So the space of a domain is in one piece, which would be hard to guess for $\mathbb{Z}$ with its infinitely many closed points. In the other direction, let $R$ have exactly one maximal ideal $M$. Every point is contained in $M$, so $M$ touches the set of any one point. A closed set that is not empty then contains $M$, and two of them always meet. So such a ring has no idempotents other than $0$ and $1$, and not a single product had to be calculated.

::drills pieces

::live ring-spec/islands

:::write whole-proof proof | From two islands to an idempotent
Let $R$ be a commutative ring whose points are the union of two closed sets $A$ and $B$ without a common point. Prove, without looking back, that there is an $e$ with $e^2 = e$ that has the value $0$ on $A$ and $1$ on $B$. You may use that elements without a common zero have a combination equal to $1$, and that an element that is zero at every point is nilpotent.
+++ hint
First find $a$ and $b$ with $a + b = 1$, with $a$ zero on $A$ and $b$ zero on $B$.
+++ hint
What do you know about $ab$?
+++
Let $I$ be the set of the elements that are zero on $A$, and $J$ the set of those that are zero on $B$. If all elements of $I$ and of $J$ were zero at a point $P$, then $P$ would touch $A$ and $B$. As both are closed, $P$ would lie in both, which is impossible. So a finite sum of multiples of elements of $I$ and $J$ is $1$. As $I$ and $J$ are ideals, this gives $a + b = 1$ with $a$ in $I$ and $b$ in $J$.

At each point $a$ or $b$ is zero, so $ab$ is zero everywhere. So $(ab)^n = 0$ for some $n \ge 1$. Expand $1 = (a + b)^{2n - 1}$. Let $e$ be the sum of the terms with at least $n$ factors $a$, and $f$ the sum of the others. These have at most $n - 1$ factors $a$, so at least $n$ factors $b$. Then $ef$ is a multiple of $a^nb^n = 0$, and $e = e(e + f) = e^2$.

On $A$ the element $a$ is zero, and so is $e$. On $B$ the element $b$ is zero, and so is $f$. So $e = 1 - f$ has the value $1$ there.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- The space of the primes of a commutative ring falls into two pieces exactly if the ring is a product of two rings with more than one element.
- An element with no values other than $0$ and $1$ need not be equal to its square. But the difference is nilpotent, and then the element can be corrected without changing its values.
- To get new sums equal to $1$, take powers of an old one, and cut them where it suits you.
- When something seems to depend on a choice, compare two choices. Here the difference was equal to its own cube, and nilpotent.
- Translate. A statement about products of rings can be obvious as a statement about points, and the other way round.
:::

## Problems

::problem x.ring.spec.idempotents-modulo

:::write projection proof | Almost a projection
A linear map $P$ of a real vector space to itself with $P^2 = P$ is called a projection. Somebody has measured a projection and has found a square matrix $T$ for which $T^2$ is not quite $T$. But at least $(T^2 - T)^2 = 0$.

(a) Show that $P = 3T^2 - 2T^3$ is a projection and that $PT = TP$.

(b) Let $v$ be a vector with $Tv = v$ or $Tv = 0$. Show that $Pv = Tv$.

(c) Calculate $P$ for the matrix $T$ with the rows $(1, 1)$ and $(0, 1)$, and for the matrix with the rows $(0, 1)$ and $(0, 0)$. What has the correction done?
+++ hint
All matrices that occur are polynomials in $T$, so they commute with each other. Use the formula for $e - e^2$.
+++
(a) The polynomials in $T$ form a commutative ring. In it $P - P^2 = 3U^2 + 4U^3$ with $U = T - T^2$. As $U^2 = 0$, we get $P^2 = P$. And $P$ is a polynomial in $T$, so it commutes with $T$.

(b) If $Tv = v$, then $Pv = 3v - 2v = v$. If $Tv = 0$, then $Pv = 0$.

(c) In the first case $T = 1 + N$, where $1$ is the matrix that changes nothing and $N$ has the rows $(0, 1)$ and $(0, 0)$. So $N^2 = 0$, and $T^2 = 1 + 2N$ and $T^3 = 1 + 3N$. This gives $P = 3 + 6N - 2 - 6N = 1$. In the second case $T^2 = 0$, so $P = 0$. In the first case $N$ has been taken away, and in the second $T$ itself, which is nilpotent.
:::

:::write old-pieces proof | The old pieces
Let $X$ be a topological space that is not empty, and let $C$ be the ring of all continuous functions from $X$ to the real numbers. Show that $X$ is the union of two non-empty closed sets without a common point if and only if $C$ has an element $e$ with $e^2 = e$ other than $0$ and $1$. What is the ring $C$ then a product of?
+++ hint
Which values can such a function have? Which sets do the values cut out?
+++
Let $e^2 = e$ with $e \ne 0$ and $e \ne 1$. At each $x$ the number $e(x)$ satisfies $e(x)^2 = e(x)$, so it is $0$ or $1$. Let $A$ be the set where it is $0$ and $B$ the set where it is $1$. Both are closed, since $e$ is continuous and $\lbrace 0 \rbrace$ and $\lbrace 1 \rbrace$ are closed in the line. They have no common point, together they are $X$, and neither is empty, because $e$ is neither $1$ nor $0$.

Conversely let $X$ be the union of two such sets $A$ and $B$. Let $e$ be $0$ on $A$ and $1$ on $B$. For every set of real numbers, the points that $e$ sends there form one of the sets $\varnothing$, $A$, $B$, $X$, and all four are open. So $e$ is continuous.

As $A$ and $B$ are open, a continuous function on $X$ is the same as one on $A$ and one on $B$. So $C$ is a product of the rings of continuous functions on $A$ and on $B$. Here a function with the values $0$ and $1$ *is* equal to its square, because a function is known from its values.
:::
