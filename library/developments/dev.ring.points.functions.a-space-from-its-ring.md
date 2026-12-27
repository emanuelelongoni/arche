---
id: dev.ring.points.functions.a-space-from-its-ring
title: Can a space be found again in its ring of functions?
status: draft
commission: the reading "when-are-ideals-points" of the inquiry "ideal-points" in docs/proposals/levels/designs/ideal-points.yaml (issue 1293)
mathematics: dev.ring.points.functions.a-space-from-its-ring/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

Somebody hands you a ring. You may add and multiply its elements, and you can see whether two of them are equal. That is all. Then you are told where it comes from: its elements are the continuous functions with real values on the interval of all $t$ with $0 \le t \le 1$, and they are added and multiplied value by value. But nobody tells you which element is which function.

Call the interval $I$ and the ring $C(I)$. You take three elements and see that the third is the sum of the others, but you see no graphs. Can you find the points of $I$?

:::write guess line
Guess. What in the ring could play the part of a point?
:::

A first step is encouraging. Some elements of the ring have an inverse and others do not, and this can be seen in the ring.

:::pause
Which functions in $C(I)$ have an inverse?
+++
Those without a zero. If $fg = 1$, then $f(t)g(t) = 1$ at each $t$, so $f(t)$ is never $0$. If $f$ has no zero, then $\tfrac1f$ is continuous too, and it is the inverse.
:::

*So the ring knows which functions have a zero.* It does not yet say where.

## What a point leaves behind

Take a point $x$ of $I$. It is a place at which every function has a value, and $f \mapsto f(x)$ is a [ring homomorphism][^one] from $C(I)$ onto $\mathbb{R}$. Let $M_x$ be the set of all $f$ with $f(x) = 0$. As the kernel of a surjective homomorphism to a field it is [a maximal ideal][^maximal].

:::aloud
$C(I)$ | the continuous functions on I, or C of I
$M_x$ | M x, the functions that are zero at x
:::

[^one]: It respects sums and products and sends $1$ to $1$. All homomorphisms on this page do.

[^maximal]: An ideal $M$ of a commutative ring $R$ is *maximal* if $M \ne R$ and no ideal lies strictly between $M$ and $R$. These are [exactly the kernels of the surjective homomorphisms](/read/dev.ring.points.first.what-is-a-value) from $R$ to fields.

Different points give different ideals: the function $t - x$ lies in $M_x$, and not in $M_y$ if $y \ne x$. So we have found something in the ring for each point of $I$, and it can be described without mentioning $I$. The question is whether there are more. *Is every maximal ideal of $C(I)$ one of the $M_x$?*

:::recall guess
Compare with your guess. A point is replaced by the set of all functions that are zero there. Did you think of zeros, of values, or of something else?
:::

## Three points

We try it first where nothing can hide. Let $X$ have only three points, $1$, $2$ and $3$, and take all functions from $X$ to a field $K$. Such a function is a triple $(a, b, c)$ of its values. What are the ideals of this ring?

Let $J$ be an ideal that contains some function with $f(2) = 5$, where $5 \ne 0$ in $K$. Multiply $f$ by the function $(0, \tfrac15, 0)$. The product is $(0, 1, 0)$, and it lies in $J$, whatever the other values of $f$ were.

:::pause
Let the functions in $J$ have no common zero: for each of the three points there is one that is not $0$ there. What is $J$?
+++
In the same way $J$ contains $(1, 0, 0)$, $(0, 1, 0)$ and $(0, 0, 1)$. Then it contains their sum, which is $1$. So $J$ is the whole ring.
:::

If the functions in $J$ do have common zeros, one gets in this way the function $e$ that is $0$ at these and $1$ at all other points. Every $g$ that is $0$ at the common zeros satisfies $g = g \cdot e$, so it lies in $J$. So an ideal is known if one knows the set of its common zeros.

:::atom ring.points.finite-functions | Ideals of functions on a finite set
Let $K$ be a field and $X$ a finite set, and let $K^X$ be the ring of all functions from $X$ to $K$. For a subset $Y$ of $X$ let $J_Y$ consist of the functions that are $0$ at every point of $Y$.

Then $Y \mapsto J_Y$ is a bijection from the subsets of $X$ to the ideals of $K^X$. It [reverses inclusions][^cube]. The maximal ideals are those of the single points, and these are also [the prime ideals][^prime].
:::

[^prime]: An ideal other than the whole ring is *prime* if it contains a product $ab$ only if it contains $a$ or $b$. Let $x$ and $y$ be two common zeros of an ideal. The function that is $1$ only at $x$, times the one that is $1$ only at $y$, is $0$. Neither factor lies in the ideal, so it is not prime.

[^cube]: ![cube]
  The eight ideals for three points. Each is named by its set of common zeros, and a line goes up from an ideal to a larger one. At the top, without zeros, is the whole ring, and at the bottom the ideal $\lbrace 0 \rbrace$.

*For a finite set the answer is yes: the points are the maximal ideals.* In this case the ring even had a function for each point, [which is $1$ there and $0$ elsewhere][^idempotent].

[^idempotent]: Such a function $e$ satisfies $e^2 = e$. In a commutative ring each element with this property [splits the ring into a product](/read/dev.ring.splitting.idempotent.one-element).

::drills finite-sets

## An interval

On $I$ this does not work. A continuous function that is $1$ at one point cannot be $0$ at all others, for its values nearby are close to $1$. What was an obstacle can be turned into help: *if $f(x) \ne 0$, then $f$ has no zero in a whole piece of $I$ around $x$.* So one function takes care of many points.

Here are [three functions][^tents]. Outside the pieces that are named, they are $0$.

$$\begin{aligned} f_1(t) &= 1 - 2t & &\text{for } t \le \tfrac12 , \\ f_2(t) &= 1 - |4t - 2| & &\text{for } \tfrac14 \le t \le \tfrac34 , \\ f_3(t) &= 2t - 1 & &\text{for } t \ge \tfrac12 . \end{aligned}$$

[^tents]: ![tents]
  The graphs of $f_1$, $f_2$ and $f_3$.

Any two of them have a common zero: $f_1$ and $f_2$ at $1$, $f_2$ and $f_3$ at $0$, $f_1$ and $f_3$ at $\tfrac12$. All three together have none.

:::pause
Let an ideal $J$ of $C(I)$ contain $f_1$, $f_2$ and $f_3$. Show that it is the whole ring. Use that the values are real numbers.
+++
The function $h = f_1^2 + f_2^2 + f_3^2$ lies in $J$. A sum of squares of real numbers is $0$ only if each of them is. So $h$ has no zero, and it has an inverse in $C(I)$. Then $1 = \tfrac1h \cdot h$ lies in $J$.
:::

Written out, this is the equation $1 = \tfrac{f_1}{h} f_1 + \tfrac{f_2}{h} f_2 + \tfrac{f_3}{h} f_3$. *"No common zero" has become [an equation in the ring][^squares].*

::live ring-points/tents

[^squares]: ![squares]
  The function $h$, the sum of the three squares. At each point one of the three functions keeps it away from $0$.

Now let $J$ be any ideal whose functions have no common zero. For each point $x$ there is a function $f_x$ in $J$ with $f_x(x) \ne 0$. But these may be infinitely many functions, and an infinite sum has no meaning in a ring. We need finitely many, and here [the interval helps][^compact].

[^compact]: The interval is [*compact*](/read/dev.top.separation.compact.enough-opens): if open sets cover it, then finitely many of them do. An open set of numbers contains with each point all numbers near it. That intervals with both ends are compact is the [theorem of Heine and Borel](/atom/ana.line.heine-borel), which we quote.

By continuity $f_x$ is not $0$ at any point of $I$ in some open set $U_x$ around $x$. These open sets cover $I$. So finitely many of them do, say those that belong to the points $x_1, \dots, x_n$. At each point of $I$ one of the functions $f_{x_1}, \dots, f_{x_n}$ is not $0$. Therefore the sum of their squares has no zero, and $J$ is the whole ring.

And this answers the question. Let $M$ be a maximal ideal of $C(I)$. It is not the whole ring, so its functions have a common zero $x$. This means that $M$ is contained in $M_x$. As $M$ is maximal and $M_x$ is not the whole ring, $M = M_x$.

:::atom ring.points.continuous | The points of an interval
Let $a \le b$ be real numbers, and let $C$ be the ring of the continuous functions on the interval of all $t$ with $a \le t \le b$, with real values.

(a) If functions in $C$ have no common zero, then there are finitely many among them, $f_1, \dots, f_n$, and $g_1, \dots, g_n$ in $C$ with $g_1f_1 + \dots + g_nf_n = 1$.

(b) The points $x$ of the interval correspond to the maximal ideals of $C$, one to one. To $x$ belongs the ideal of all $f$ with $f(x) = 0$.
:::

At each point there was a fact about one function. In the end there was one equation for the whole interval. To pass from the one to the other is what compactness is good for. Nothing in the proof was special to $0$ and $1$, nor did we use that the functions form an ideal before we had the equation.

::drills common-zeros

## Is finiteness needed?

Both proofs used it, once for the set and once for the covering. Take all functions from the infinite set $0, 1, 2, 3, \dots$ to a field $K$, that is, [all sequences][^end].

[^end]: ![end]
  Three sequences of the kind that is meant below. A hollow dot is a value $0$. Each sequence is $0$ from some place on, but the place depends on the sequence.

:::pause
Let $J$ consist of all sequences that are $0$ from some place on. Is it an ideal? Is it the whole ring? Which common zeros does it have?
+++
It is an ideal. If $f$ is $0$ from the place $m$ on and $g$ from $n$ on, then $f + g$ is $0$ from the larger of the two places on, and $hf$ is $0$ from $m$ on for every $h$.

It is not the whole ring, for the constant sequence $1$ is not in it. And there is no common zero. The sequence that is $1$ at $n$ and $0$ elsewhere lies in $J$, for each $n$.
:::

Every ideal other than the whole ring is contained in [a maximal one][^zorn]. So there is a maximal ideal $M$ that contains $J$. It is not the ideal of a point $n$, because it contains a function that is not $0$ at $n$. *So this ring has [maximal ideals that belong to no point](/atom/ring.points.false-only-points) of the set.*

[^zorn]: This is [a theorem](/atom/ring.maximal.above) that we quote. Its proof uses Zorn's lemma. It says that there is such an $M$, and it does not describe one. The sets of zeros of the elements of $M$ form what is called an *ultrafilter*.

What is such an $M$ like? There are many of them, and all lie far out: changing a sequence at finitely many places never decides whether it belongs to $M$. The interval without its end $0$ behaves in a similar way. In the ring of the continuous functions for $0 < t \le 1$, those that are $0$ on a piece next to the missing end form an ideal that is not the whole ring and has no common zero. So here too a maximal ideal belongs to no point. *The ring notices that an end is missing.*

::drills no-compactness

## Not only the points

We have found the set $I$ in the ring. Can we also find the values? Let $f$ be in $C(I)$ and $M$ a maximal ideal. We look for the real number $c$ for which $f - c$ lies in $M$. Can this be done with the ring alone? [It can][^constants].

[^constants]: The rational constants are easy, since they are made from $1$. The quotient by $M$ is a copy of $\mathbb{R}$, and in $\mathbb{R}$ a number is not negative if and only if it is a square. So one can compare the class of $f$ with each rational number, and this determines the value. The constants are the elements that have the same value at every $M$.

Maps between intervals can be found too. Let $I$ and $L$ be two intervals with both their ends, and let $u : I \to L$ be continuous. A function $g$ on $L$ gives the function $g(u(t))$ on $I$. So $u$ gives a ring homomorphism from $C(L)$ to $C(I)$, in the other direction.

*Every ring homomorphism from $C(L)$ to $C(I)$ comes from exactly one continuous map $u : I \to L$ in this way.*

The idea is short. Let $\varphi$ be the homomorphism, and take a point $x$ of $I$. Reading the values of $\varphi(g)$ at $x$ is a homomorphism from $C(L)$ to $\mathbb{R}$. It turns out that it leaves the constants in place. So it is surjective, its kernel is a maximal ideal, and this belongs to a point of $L$. This point is $u(x)$. The details are in the problem "Homomorphisms are maps".

::live ring-points/pull-back

*Points go one way, and functions go the other.* A question about spaces and continuous maps can be translated into a question about rings and homomorphisms, and nothing is lost if the spaces are intervals with both ends. One speaks of a *duality*. Mathematics has many of them, and one can start from the other side: given a commutative ring, look for a space at whose points its elements have values. This is what we do when we call a [prime ideal a point](/read/dev.ring.points.first.what-is-a-value). For $C(I)$ this gives [more than the points of $I$][^primes].

[^primes]: Every maximal ideal is prime, but in $C(I)$ not every prime ideal is maximal. We quote this. The other prime ideals are contained in some $M_x$, and they are hard to describe.

:::write whole-proof proof | A maximal ideal has a common zero
Let $I$ be the interval of all $t$ with $0 \le t \le 1$, and let $M$ be a maximal ideal of the ring $C(I)$ of continuous real functions on $I$. Prove that there is exactly one point $x$ in $I$ such that $M$ consists of all $f$ in $C(I)$ with $f(x) = 0$. You may use that $I$ is compact.
+++ hint
Suppose that for each $x$ there is a function in $M$ that is not $0$ at $x$. How does one come to finitely many functions?
+++ hint
How does one make one function without a zero out of finitely many without a common zero?
+++
*There is a common zero.* Suppose not. Then for each $x$ in $I$ there is $f_x$ in $M$ with $f_x(x) \ne 0$. By continuity there is an open set $U_x$ of numbers that contains $x$, such that $f_x$ is not $0$ at any point of $I$ in $U_x$. The sets $U_x$ cover $I$. Since $I$ is compact, finitely many of them do. Let $f_1, \dots, f_n$ be the functions that belong to them. At each point of $I$ one of these is not $0$, so $h = f_1^2 + \dots + f_n^2$ is positive everywhere. Then $\tfrac1h$ is continuous. As $h$ lies in $M$, so does $1 = \tfrac1h \cdot h$, and $M$ is the whole ring. But a maximal ideal is not the whole ring.

*It gives the ideal.* Let $x$ be a common zero, and let $M_x$ be the ideal of all $f$ with $f(x) = 0$. Then $M$ is contained in $M_x$, and $M_x$ is not the whole ring, since $1$ is not in it. As $M$ is maximal, $M = M_x$.

*There is only one.* If $M_x = M_y$, then the function $t - x$ is $0$ at $y$, so $y = x$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A point leaves a maximal ideal in the ring of functions: the functions that are zero there.
- For a finite set and for an interval with both ends there are no other maximal ideals.
- If finitely many continuous real functions have no common zero, the sum of their squares has an inverse.
- Compactness is the step from one function for each point to finitely many functions for all points.
- Where finiteness is missing, there can be maximal ideals that belong to no point.
- A continuous map between spaces gives a homomorphism between the rings in the other direction.
:::

## Problems

:::write polynomials-on-an-interval proof | Which points do the polynomials see?
Let $\mathbb{R}[X]$ be the ring of polynomials with real coefficients. We regard them as functions on the interval $I$ of all $t$ with $0 \le t \le 1$.

(a) Find a polynomial without a zero in $I$ that has no inverse in $\mathbb{R}[X]$. Find two maximal ideals of $\mathbb{R}[X]$ that belong to no point of $I$, one with the quotient $\mathbb{R}$ and one with the quotient $\mathbb{C}$.

(b) Which step of the proof for continuous functions fails for polynomials?

(c) Let $A$ be the ring of all fractions $\tfrac fg$ of polynomials, where $g$ has no zero in $I$. Show that each maximal ideal of $A$ consists of the fractions that are $0$ at one point of $I$.
+++ hint
In (a), look at zeros that lie elsewhere.
+++ hint
In (c), a common zero can be found as before. Which denominators are allowed now?
+++
(a) $X - 2$ has its zero outside $I$, and $X^2 + 1$ has no real zero. Neither has an inverse, since only the constants other than $0$ have one. The polynomials with $f(2) = 0$ are the kernel of a surjective homomorphism to $\mathbb{R}$, so they form a maximal ideal. Those with $f(i) = 0$ are the kernel of a surjective homomorphism to $\mathbb{C}$. Neither ideal belongs to a point $x$ of $I$: for $X - 2$ and $X^2 + 1$ are not $0$ at any point of $I$.

(b) Finitely many polynomials without a common zero in $I$ can be found as before, and the sum $h$ of their squares is a polynomial that is positive on $I$. But $\tfrac1h$ need not be a polynomial.

(c) In $A$ this step is possible. Let $M$ be a maximal ideal of $A$. If the fractions in $M$ had no common zero in $I$, we would find $h$ in $M$ as before, positive on $I$. Write $h = \tfrac pq$. Then $p$ has no zero in $I$, so $\tfrac qp$ lies in $A$, and $1 = \tfrac qp h$ lies in $M$. This is impossible. So there is a common zero $x$, and $M$ is contained in the ideal of all fractions that are $0$ at $x$. This ideal is not all of $A$, and so the two are equal.
:::

:::write homomorphisms proof | Homomorphisms are maps
Let $I$ and $L$ be intervals with both their ends, and let $\varphi : C(L) \to C(I)$ be a ring homomorphism.

(a) Show that the only ring homomorphism from $\mathbb{R}$ to $\mathbb{R}$ is the identity.

(b) Let $x$ be a point of $I$, and let $\psi(g)$ be the value of $\varphi(g)$ at $x$. Show that there is a point $y$ of $L$ with $\psi(g) = g(y)$ for all $g$ in $C(L)$.

(c) Show that there is only one such point, and call it $u(x)$. Show that $u$ is continuous and that $\varphi(g)$ is the function $g(u(t))$, for all $g$. Is $u$ the only map with this property?

(d) Conclude: if the rings $C(I)$ and $C(L)$ are isomorphic, there is a continuous bijection from $I$ to $L$ whose inverse is continuous.
+++ hint
In (a), a homomorphism sends squares to squares. What does this say about the order?
+++ hint
In (c), apply $\varphi$ to the simplest function on $L$, the one with $g(s) = s$.
+++
(a) A homomorphism $\theta$ leaves $0$ and $1$ in place, hence each integer and each rational number. If $a \le b$, then $b - a = c^2$, and $\theta(b) - \theta(a) = \theta(c)^2 \ge 0$. So $\theta$ respects the order. If $\theta(a) \ne a$, there is a rational number $r$ strictly between $a$ and $\theta(a)$. But $a < r$ gives $\theta(a) \le r$, and $a > r$ gives $\theta(a) \ge r$. This is a contradiction.

(b) The map $\psi$ is a ring homomorphism from $C(L)$ to $\mathbb{R}$. On the constants it is a homomorphism from $\mathbb{R}$ to $\mathbb{R}$, so by (a) it sends the constant $c$ to $c$. In particular it is surjective, and its kernel is a maximal ideal. So there is a point $y$ such that the kernel consists of all $g$ with $g(y) = 0$. For any $g$ the function $g - g(y)$ is $0$ at $y$. So $\psi(g) - g(y) = 0$.

(c) For $g(s) = s$ the equation in (b) says $y = \psi(g)$, so there is only one such point. By (b), $\varphi(g)$ has the value $g(u(x))$ at each $x$. For the function $g(s) = s$ this says that $\varphi(g)$ is $u$. So no other map has this property. And as $\varphi(g)$ lies in $C(I)$, the map $u$ is continuous.

(d) Let $\varphi$ be an isomorphism. It comes from $u : I \to L$, and its inverse from a continuous map $v : L \to I$. Then $g(v(u(t))) = g(t)$ for all $g$ in $C(I)$, and with $g(t) = t$ this gives $v(u(t)) = t$. In the same way $u(v(s)) = s$.
:::
