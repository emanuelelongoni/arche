---
id: dev.ring.factors.carlitz.black-beads
title: If the factors can differ, is at least their number the same?
status: draft
commission: the reading "how-many-factors" of the inquiry "unique-factorisation" in docs/proposals/levels/designs/unique-factorisation.yaml (issue 1597)
mathematics: dev.ring.factors.carlitz.black-beads/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

Let $w = \sqrt{-14}$, and take the numbers $a + bw$ with integers $a$ and $b$. There

$$\begin{aligned} 81 &= 3 \cdot 3 \cdot 3 \cdot 3 , \\ 81 &= (5 + 2w)(5 - 2w) . \end{aligned}$$

None of these factors can be split. So here are four factors, and there are two.

Among the numbers $a + b\sqrt{-5}$ we have $21 = 3 \cdot 7 = (1 + 2\sqrt{-5})(1 - 2\sqrt{-5})$, again two different factorisations. But there one never finds two factorisations of the same number with a different *number* of factors.

:::write guess line
What could be the difference between $-5$ and $-14$? One line. It is all right to have no idea.
:::

First we check that nothing can be split. The [norm][^norm] of $a + bw$ is $a^2 + 14b^2$.

[^norm]: $N(\alpha) = \alpha\bar\alpha$, and $N(\alpha\beta) = N(\alpha)N(\beta)$. Here only $1$ and $-1$ have the norm $1$, and they are the only units. [What does a prime split into if there is no number to divide it?](/read/dev.nt.whole.splitting.no-number-to-divide)

:::pause
Which norms do $3$ and $5 + 2w$ have? Show that neither can be split.
+++
$N(3) = 9$ and $N(5 + 2w) = 25 + 56 = 81$.

A proper factor of $3$ would have the norm $3$. But $a^2 + 14b^2 = 3$ has no solution.

If $5 + 2w = \alpha\beta$ without units, the norms are $3$ and $27$, or $9$ and $9$. The norm $3$ does not occur. And $a^2 + 14b^2 = 9$ holds only for $\pm3$. But $3$ does not divide $5 + 2w$.
:::

The norms say something about the number of factors, since they are multiplied. But they do not fix it: the norm $81 \cdot 81$ belongs to four factors with the norm $9$, or to two with the norm $81$.

## Beads on a string

We begin where one can see everything: with the polynomials in $\cos t$ and $\sin t$ with real coefficients, as functions of $t$. [Every function of degree $n \ge 1$ has $2n$ zeros][^zeros], some of them on the circle, and the others in pairs beside it. An irreducible function has degree $1$. It belongs to one pair of zeros: either to a pair beside the circle, which always stays together, or to *any* two points of the circle.

[^zeros]: Put $u = e^{it}$ and allow all complex $u \ne 0$. Multiplied by $u^n$, the function becomes a polynomial in $u$ of degree $2n$ with a constant term other than $0$. Its roots are what we call zeros here, each counted as often as it occurs. A zero $a$ beside the circle comes with $1/\bar a$, equally often. So $3 + \cos t$ has two zeros, though it is never $0$ for real $t$. [The theorem on zeros](/atom/ring.circle.zeros), and [why irreducible means degree $1$](/atom/ring.circle.primes)

So think of the zeros as beads. A white bead stands for a pair beside the circle. It is a factor by itself. A black bead stands for a point of the circle. It cannot stand alone, and any two black beads together give a factor.

:::pause
Let all $2n$ zeros of a function lie on the circle, and let them be different. How many factors has a factorisation? How many factorisations are there, up to order and units?
+++
There are always $n$ factors, because the beads are joined in pairs.

The first bead has $2n - 1$ possible partners. The next bead that is left has $2n - 3$, and so on. This gives $(2n - 1)(2n - 3) \cdots 3 \cdot 1$.
:::

:::atom ring.circle.lengths | The number of factors is the degree
Let $f$ be a polynomial in $\cos t$ and $\sin t$ with real coefficients, of degree $n \ge 1$ as a function of $t$.

- Every factorisation of $f$ into irreducible factors has exactly $n$ factors.
- Up to order and units, the factorisations belong to the ways to join the zeros on the circle in pairs. A multiple zero counts as several points that cannot be told apart.
- If all $2n$ zeros lie on the circle and are different, there are $1 \cdot 3 \cdot 5 \cdots (2n - 1)$ factorisations.
:::

So $\sin 3t$, with its six zeros, has $15$ factorisations, and each has three factors. The factors can differ very much, and their number cannot.

::drills pairs

## More than one colour

Now we want beads for numbers. In many rings some elements, neither $0$ nor units, are not products of prime elements, and they may have several factorisations into irreducible ones. But often [every ideal other than $\{0\}$ is a product of prime ideals][^dedekind], in only one way. An integral domain with this property is called a *Dedekind domain*. The numbers $a + b\sqrt{-14}$ and $a + b\sqrt{-5}$ and the functions of the last section are of this kind. We use this and do not prove it here.

[^dedekind]: The product may also have no factor, which gives the whole ring. In such a ring $IJ = IK$ with $I \ne \{0\}$ implies $J = K$. [What stands in the place of a missing divisor?](/read/dev.ring.circle.ideals.three-points)

So the beads are prime ideals other than $\{0\}$, and an element $\alpha \ne 0$ is the string of the prime ideals whose product is $(\alpha)$. *From now on all ideals are other than $\{0\}$, and all elements that we factor are other than $0$.*

Which strings belong to elements? The product of the ideals must have a single generator. For this we give the ideals *colours*. Two ideals have the same colour if they differ only by numbers: $\alpha I = \beta J$ with some $\alpha, \beta \ne 0$ in the ring. The colours are called [*classes*][^group].

[^group]: The class of $IJ$ depends only on the classes of $I$ and $J$. In a Dedekind domain the classes form an abelian group: for every $I$ there is a $J$ such that $IJ$ has a single generator.

*So the colours can be multiplied, and an ideal has a single generator exactly if its colour is the identity.* We call this colour white.

:::pause
Let a string of beads belong to an element $\alpha$ that is not a unit. When is $\alpha$ irreducible? Say it with colours.
+++
$\alpha = \beta\gamma$ says that the string of $\alpha$ is divided into the strings of $\beta$ and $\gamma$. Each of these two must have the product white.

So $\alpha$ is irreducible exactly if the product of the colours of the whole string is white, and no part of the string has a white product, except the empty part and the whole.
:::

So the question on factors has become one on a group: *into how many minimal white strings can a string be divided?* Minimal means that the string is not empty and that no proper nonempty part of it is white. The numbers have disappeared.

:::pause
Suppose that there are at most two colours, white and perhaps black. Which strings belong to irreducible elements? What follows for the number of factors?
+++
Black times black is white, because the group has two elements. So an irreducible element is one white bead or two black ones.

If an element has $r$ white beads and $s$ black ones, every factorisation has $r + \tfrac s2$ factors.
:::

This is the case of the functions on the circle, and also of the numbers $a + b\sqrt{-5}$.

:::recall guess
Compare with your guess.
:::

## Three colours are enough for a difference

Now suppose that there are more than two colours, and that *every colour has a prime ideal*. For numbers like ours [this is always true](/atom/nt.dedekind-zeta.class-primes), by a deep theorem. We look for an element with factorisations of different length.

First let some colour $c$ have an order $n \ge 3$: the powers $c, c^2, \dots, c^{n - 1}$ are not white, and $c^n$ is. Let $P$ be a prime ideal of the colour $c$, and $Q$ one of the colour $c^{-1}$.

:::pause
Which strings of beads $P$ and $Q$ belong to irreducible elements? Take $n$ beads $P$ and $n$ beads $Q$, and [divide them in two ways][^strings].
+++
$P^n$, $Q^n$ and $PQ$ are white, and no proper nonempty part of them is. So $P^n = (\alpha)$, $Q^n = (\beta)$ and $PQ = (\gamma)$ with irreducible elements $\alpha$, $\beta$ and $\gamma$.

$P^nQ^n$ belongs to $\alpha\beta$ and also to $\gamma^n$. So $\alpha\beta$ is a unit times $\gamma^n$. There are two factors and $n$ factors, and $n \ge 3$.
:::

[^strings]: ![strings]
  The same eight beads, divided into four pairs and into two groups of four. This is the case of the number $81$ from the beginning.

This explains the opening. The numbers $a + b\sqrt{-14}$ have [four classes, the powers of one colour $c$ of order $4$](/atom/nt.dedekind-zeta.eg-four-colours). The ideal $(3)$ is $PQ$ with two prime ideals of the colours $c$ and $c^{-1}$. And $(5 + 2w)$ is $P^4$ or $Q^4$.

Next let some colour $c$ have infinite order: no power $c^n$ with $n \ge 1$ is white. Take prime ideals $P$, $Q$, $S$, $U$ of the colours $c$, $c^{-1}$, $c^2$, $c^{-2}$. Then $P^2U$ and $Q^2S$ are white, and so are $PQ$ and $SU$. No proper nonempty part of any of these four strings is white. So all four belong to irreducible elements. And $P^2U \cdot Q^2S$ consists of the same beads as $PQ \cdot PQ \cdot SU$. There are two factors and three factors.

One case is left.

:::pause
Suppose that every colour other than white has the order $2$, and that there are at least two such colours $a \ne b$. Find an element with a factorisation into two factors and another one into three.
+++
The product $ab$ is a third colour. It is not white, since $b$ is the inverse of $b$ and $a \ne b$. Let $P$, $Q$, $R$ be prime ideals with the colours $a$, $b$, $ab$. The product of the three colours is $a^2b^2$, so it is white. No single bead is white, and no two different ones have a white product.

So $PQR$ belongs to an irreducible element $\alpha$, and $P^2$, $Q^2$ and $R^2$ belong to irreducible elements $\beta_1$, $\beta_2$, $\beta_3$. And $\alpha^2$ is a unit times $\beta_1\beta_2\beta_3$.
:::

::live ring-factors/own-string

:::atom ring.factors.carlitz | When every factorisation has the same length
Let $R$ be a Dedekind domain, and let $G$ be the group of its classes of ideals.

- If $G$ has at most two elements, any two factorisations of an element into irreducible factors have the same number of factors.
- If $G$ has more than two elements, and every class contains a prime ideal other than $\{0\}$, then some element has factorisations with different numbers of factors.
:::

*So a question on multiplication of numbers is answered by the size of a group.* The case of one class is the one where factorisation is unique.

::drills colours

:::write whole-proof proof | Two colours, more colours, from memory
Let $R$ be a Dedekind domain in which every class contains a prime ideal other than $\{0\}$.

(a) Let there be at most two classes. Prove that all factorisations of an element into irreducible factors have the same number of factors.

(b) Let there be a class $c$ of order $n \ge 3$. Find an element with factorisations into $2$ and into $n$ irreducible factors, and prove it.
+++ hint
When does a product of prime ideals belong to an irreducible element?
+++
Let $\alpha \ne 0$, and let $(\alpha)$ be the product of the prime ideals $P_1, \dots, P_k$. If $\alpha = \beta\gamma$, then $(\alpha) = (\beta)(\gamma)$, and as ideals factor in only one way, the $P_i$ are divided between $(\beta)$ and $(\gamma)$. Conversely, if some of the $P_i$ have a product $(\beta)$, then $\alpha = \beta\gamma$ for some $\gamma$, and $(\gamma)$ is the product of the others. So $\alpha$ is irreducible exactly if $k \ge 1$ and no proper nonempty part of the $P_i$ has a product with a single generator.

(a) A prime ideal with a single generator belongs to an irreducible element. The product of two others has a single generator, because the group has at most two elements. So an irreducible element consists of one prime ideal of the first kind or of two of the second kind. If $(\alpha)$ has $r$ factors of the first kind and $s$ of the second, every factorisation of $\alpha$ has $r + \tfrac s2$ factors.

(b) Let $P$ be a prime ideal in $c$ and $Q$ one in $c^{-1}$. The class of $P^i$ is $c^i$, which is the identity for $i = n$ and not for $0 < i < n$. So $P^n = (\alpha)$ with an irreducible $\alpha$, and in the same way $Q^n = (\beta)$. The class of $PQ$ is the identity, and $P$ and $Q$ have no single generators. So $PQ = (\gamma)$ with an irreducible $\gamma$. As $(\alpha\beta) = P^nQ^n = (\gamma^n)$, the element $\alpha\beta$ is a unit times $\gamma^n$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If ideals other than $\{0\}$ factor in only one way, an element other than $0$ is a string of prime ideals with the total colour white.
- It is irreducible if it is not a unit and no proper nonempty part of the string is white.
- With at most two classes the number of irreducible factors is always the same, although the factors can differ.
- With more than two classes, each of which contains a prime ideal other than $\{0\}$, the number can differ, too.
:::

## Problems

:::write partial-sums proof | At most as many beads as colours
Let $G$ be a finite abelian group with $N$ elements, written with $+$ and $0$.

(a) Let $g_1, \dots, g_N$ be elements of $G$, not necessarily different. Show that some of them that stand next to each other have the sum $0$: there are $i < j$ with $g_{i + 1} + \cdots + g_j = 0$, where $0 \le i$ and $j \le N$.

(b) Let $R$ be a Dedekind domain with $N$ classes of ideals. Show that every irreducible element is a string of at most $N$ prime ideals.

(c) An element has a factorisation into $k$ irreducible factors, none of which is a prime element. Show that any other factorisation has at most $\tfrac N2k$ factors.

(d) Someone gives you ten whole numbers. Must there be some of them whose sum is divisible by $10$?
+++ hint
In (a) look at the $N + 1$ sums $0$, $g_1$, $g_1 + g_2$ and so on.
+++ hint
In (c) count the beads. How many has an irreducible factor at least?
+++
(a) Let $s_0 = 0$ and $s_i = g_1 + \cdots + g_i$. These are $N + 1$ sums in a group with $N$ elements, so two are equal, $s_i = s_j$ with $i < j$. Then $g_{i + 1} + \cdots + g_j = s_j - s_i = 0$.

(b) Suppose that the string has more than $N$ beads. Take $N$ of them. By (a) some of these have a white product, and they are a nonempty part. It is a proper part, because the string has more than $N$ beads. So the element is not irreducible.

(c) No bead of the element is white: a white bead belongs to a prime element, and this would be one of the $k$ factors, up to a unit, because it cannot be a proper part of an irreducible factor. The $k$ factors have together at most $Nk$ beads. In the other factorisation each factor has at least two beads, since a single one is not white. So there are at most $\tfrac{Nk}2$ factors.

(d) Yes. Take for $G$ the remainders modulo $10$. By (a) there are even some that stand next to each other.
:::

::problem x.ring.circle.one-way

::problem x.ring.factors.three-classes
