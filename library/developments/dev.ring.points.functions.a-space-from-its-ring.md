---
id: dev.ring.points.functions.a-space-from-its-ring
title: Can a space be found again in its ring of functions?
status: draft
commission: the reading "when-are-ideals-points" of the inquiry "ideal-points" in docs/proposals/levels/designs/ideal-points.yaml (issue 1293)
mathematics: dev.ring.points.functions.a-space-from-its-ring/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Somebody hands you a ring. You may add and multiply its elements, and you can see whether two of them are equal. You may also ask whether there is an element, or a set of elements, with some property that is said in these terms. That is all. Then you are told where it comes from: its elements are the continuous functions with real values on the interval of all $t$ with $0 \le t \le 1$, and they are added and multiplied value by value. But nobody tells you which element is which function.

Call the interval $I$ and the ring $C(I)$. You take three elements and see that the third is the sum of the others, but you see no graphs. Can you [find the points of $I$][^find]?

[^find]: This asks what the ring determines, not for a computation that ends. And the ring cannot tell the two ends of $I$ apart, for replacing each $f(t)$ by $f(1 - t)$ respects sums and products.

:::write guess line
Guess. What in the ring could play the part of a point?
:::

A first step is encouraging. Some elements $f$ of the ring have an inverse and others do not. This can be seen in the ring, for it only asks whether there is $g$ with $fg = 1$.

:::pause
Which functions in $C(I)$ have an inverse?
+++
Those without a zero. If $fg = 1$, then $f(t)g(t) = 1$ at each $t$, so $f(t)$ is never $0$. If $f$ has no zero, then $\tfrac1f$ is continuous too, and it is the inverse.
:::

*So the ring knows which functions have a zero.* It does not yet say where.

## What a point leaves behind

Take a point $x$ of $I$. It is a place at which every function has a value, and $f \mapsto f(x)$ is a [ring homomorphism][^one] from $C(I)$ to $\mathbb{R}$. It is surjective, because the constant function $c$ has the value $c$. Let $M_x$ be the set of all $f$ with $f(x) = 0$. As the kernel of a surjective homomorphism to a field it is [a maximal ideal][^maximal].

[^one]: It respects sums and products and sends $1$ to $1$. All homomorphisms on this page do. All rings here are commutative and have a $1$, and in a field $1 \ne 0$.

[^maximal]: An *ideal* contains $0$, and with $f$ and $g$ also $f + g$ and all products $rf$ with $r$ in the ring. If it contains an element with an inverse, it contains $1$ and is the whole ring. An ideal $M$ of a ring $R$ is *maximal* if $M \ne R$ and no ideal lies strictly between $M$ and $R$. These are [exactly the kernels of the surjective homomorphisms](/read/dev.ring.points.first.what-is-a-value) from $R$ to fields.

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
Let $x$ be one of the points, and let $f$ in $J$ have $f(x) \ne 0$. Multiply $f$ by the function that is $\tfrac{1}{f(x)}$ at $x$ and $0$ elsewhere. The product is $1$ at $x$ and $0$ elsewhere. So $J$ contains $(1, 0, 0)$, $(0, 1, 0)$ and $(0, 0, 1)$. Then it contains their sum, which is $1$. So $J$ is the whole ring.
:::

Now let the functions in $J$ have common zeros. For each other point $x$ one gets in this way the function that is $1$ at $x$ and $0$ elsewhere. The sum $e$ of these functions lies in $J$. It is $0$ at the common zeros and $1$ at all other points. Every $g$ that is $0$ at the common zeros satisfies $g = g \cdot e$, so it lies in $J$. So an ideal is known if one knows the set of its common zeros.

Every set $Y$ of points occurs. The functions that are $0$ on $Y$ form an ideal, and for each point $x$ outside $Y$ one of them is $1$ at $x$. A larger set gives a smaller ideal. The empty set gives the whole ring, so the maximal ideals belong to the sets with one point.

:::atom ring.points.finite-functions | Ideals of functions on a finite set
Let $K$ be a field and $X$ a finite set, and let $K^X$ be the ring of all functions from $X$ to $K$. For a subset $Y$ of $X$ let $J_Y$ consist of the functions that are $0$ at every point of $Y$.

Then $Y \mapsto J_Y$ is a bijection from the subsets of $X$ to the ideals of $K^X$. It [reverses inclusions][^cube]. The maximal ideals are those of the single points, and these are also [the prime ideals][^prime].
:::

[^prime]: An ideal other than the whole ring is *prime* if it contains a product $ab$ only if it contains $a$ or $b$. The ideal of a point $x$ is prime, for in a field $a(x)b(x) = 0$ only if $a(x) = 0$ or $b(x) = 0$. Now let an ideal have two different common zeros $x$ and $y$. Take the function that is $1$ at $x$ and $0$ elsewhere, and the one that is $1$ at $y$ and $0$ elsewhere. Their product is $0$, and neither lies in the ideal. So it is not prime.

[^cube]: ![cube]
  The eight ideals for three points. Each is named by its set of common zeros, and a line goes up from an ideal to a larger one. At the top is the whole ring, whose functions have no common zero, and at the bottom the ideal $\lbrace 0 \rbrace$.

*For a finite set the answer is yes: the points are the maximal ideals.* In this case the ring even had a function for each point, [which is $1$ there and $0$ elsewhere][^idempotent].

[^idempotent]: Such a function $e$ satisfies $e^2 = e$. In a commutative ring each element with this property [splits the ring into a product](/read/dev.ring.splitting.idempotent.one-element). If $e$ is $0$ or $1$, one of the two factors is the ring with $1 = 0$.

::drills finite-sets

## An interval

On $I$ this does not work. A continuous function that is $1$ at one point of $I$ cannot be $0$ at all others. Every point of $I$ has other points of $I$ as near as one likes, and there the values are close to $1$. What was an obstacle can be turned into help: *if $f(x) \ne 0$, then $f$ has no zero in a whole piece of $I$ around $x$.* So one function takes care of many points.

Here are [three functions][^tents]. Outside the pieces that are named, they are $0$. Each is the larger of $0$ and the expression given for it, so it is continuous.

$$\begin{aligned} f_1(t) &= 1 - 2t & &\text{for } t \le \tfrac12 , \\ f_2(t) &= 1 - |4t - 2| & &\text{for } \tfrac14 \le t \le \tfrac34 , \\ f_3(t) &= 2t - 1 & &\text{for } t \ge \tfrac12 . \end{aligned}$$

[^tents]: ![tents]
  The graphs of $f_1$, $f_2$ and $f_3$. Where a function is $0$, its graph runs along the axis: $f_1$ from $\tfrac12$ to $1$, $f_3$ from $0$ to $\tfrac12$, and $f_2$ on the two outer quarters.

Any two of them have a common zero: $f_1$ and $f_2$ at $1$, $f_2$ and $f_3$ at $0$, $f_1$ and $f_3$ at $\tfrac12$. All three together have none, since $f_1(t) > 0$ for $t < \tfrac12$, $f_3(t) > 0$ for $t > \tfrac12$, and $f_2(\tfrac12) = 1$.

:::pause
Let an ideal $J$ of $C(I)$ contain $f_1$, $f_2$ and $f_3$. Show that it is the whole ring. Use that the values are real numbers.
+++
The function $h = f_1^2 + f_2^2 + f_3^2$ lies in $J$. A sum of squares of real numbers is $0$ only if each of them is. So $h$ has no zero, and it has an inverse in $C(I)$. Then $1 = \tfrac1h \cdot h$ lies in $J$.
:::

Written out, this is the equation $1 = \tfrac{f_1}{h} f_1 + \tfrac{f_2}{h} f_2 + \tfrac{f_3}{h} f_3$. *"No common zero" has become [an equation in the ring][^squares].*

::live ring-points/tents

[^squares]: ![squares]
  The function $h$, the sum of the three squares. At each point at least one of the three functions is not $0$, but which one depends on the point.

Now let $J$ be any ideal whose functions have no common zero. For each point $x$ there is a function $f_x$ in $J$ with $f_x(x) \ne 0$. But these may be infinitely many functions, and the rules for an ideal only speak of sums of finitely many. Even where an infinite sum has a meaning, it need not lie in the ideal. We need finitely many, and here [the interval helps][^compact].

[^compact]: The interval is [*compact*](/read/dev.top.separation.compact.enough-opens): if open sets cover it, then finitely many of them do. An open set of numbers contains with each point all numbers near it. That intervals with both ends are compact is the [theorem of Heine and Borel](/atom/ana.line.heine-borel), which we quote.

By continuity there is $\delta > 0$ such that $f_x(t) \ne 0$ for all $t$ in $I$ with $|t - x| < \delta$. Let $U_x$ be the open set of all numbers $t$ with $|t - x| < \delta$. These open sets cover $I$. So finitely many of them do, say those that belong to the points $x_1, \dots, x_n$. At each point of $I$ at least one of the functions $f_{x_1}, \dots, f_{x_n}$ is not $0$. It need not be the same one everywhere. Therefore the sum of their squares has no zero, and $J$ is the whole ring.

And this answers the question. Let $M$ be a maximal ideal of $C(I)$. It is not the whole ring, so its functions have a common zero $x$. This means that $M$ is contained in $M_x$. As $M$ is maximal and $M_x$ is not the whole ring, $M = M_x$.

:::atom ring.points.continuous | The points of an interval
Let $a \le b$ be real numbers, and let $C$ be the ring of the continuous functions on the interval of all $t$ with $a \le t \le b$, with real values.

(a) If functions in $C$ have no common zero, then there are finitely many among them, $f_1, \dots, f_n$, and $g_1, \dots, g_n$ in $C$ with $g_1f_1 + \dots + g_nf_n = 1$.

(b) The points $x$ of the interval correspond to the maximal ideals of $C$, one to one. To $x$ belongs the ideal of all $f$ with $f(x) = 0$.
:::

At each point there was a fact about one function. In the end there was one equation for the whole interval. To pass from the one to the other is what compactness is good for. Nothing in the proof was special to $0$ and $1$. And for the equation we need no ideal. In any family of continuous real functions without a common zero, compactness gives finitely many that have none, and with the sum $h$ of their squares the equation is $1 = \tfrac{f_1}{h} f_1 + \dots + \tfrac{f_n}{h} f_n$. Then every ideal that contains the family contains $1$.

::drills common-zeros

## Is finiteness needed?

Both proofs used it. The set of three points was finite, and for the interval finitely many of the open sets were enough. Take all functions from the infinite set $0, 1, 2, 3, \dots$ to a field $K$, that is, [all sequences][^end].

[^end]: ![end]
  Three sequences of real numbers of the kind that is meant below. The solid dots are values $1$ and $2$, and a hollow dot is a value $0$. All values further to the right are $0$. Each sequence is $0$ from some place on, but the place depends on the sequence.

:::pause
Let $J$ consist of all sequences that are $0$ from some place on. Is it an ideal? Is it the whole ring? Which common zeros does it have?
+++
It is an ideal. The sequence $0$ belongs to it. If $f$ is $0$ from the place $m$ on and $g$ from $n$ on, then $f + g$ is $0$ from the larger of the two places on, and $hf$ is $0$ from $m$ on for every $h$.

It is not the whole ring, for the constant sequence $1$ is not in it. And there is no common zero. The sequence that is $1$ at $n$ and $0$ elsewhere lies in $J$, for each $n$.
:::

Every ideal other than the whole ring is contained in [a maximal one][^zorn]. So there is a maximal ideal $M$ that contains $J$. It is not the ideal of a point $n$, because it contains a function that is not $0$ at $n$. *So this ring has [maximal ideals that belong to no point](/atom/ring.points.false-only-points) of the set.*

[^zorn]: This is [a theorem](/atom/ring.maximal.above) that we quote. Its proof uses Zorn's lemma. It says that there is such an $M$, and it does not single one out.

What is such an $M$ like? Let $f$ and $g$ differ at only finitely many places. Then $f - g$ lies in $J$, and so in $M$. Therefore $f$ lies in $M$ if and only if $g$ does. So changing a sequence at finitely many places never decides whether it belongs to $M$.

The interval without its end $0$ behaves in a similar way. In the ring of the continuous real functions for $0 < t \le 1$, take all $f$ for which there is a number $c > 0$ such that $f(t) = 0$ for all $t < c$. The number $c$ may depend on $f$. For a sum the smaller of two such numbers will do, and for a product $rf$ the one for $f$. So these functions form an ideal, and $1$ is not in it. It has no common zero, for the larger of $0$ and $t - \tfrac x2$ gives a function in it that is not $0$ at $x$. So here too there is a maximal ideal that belongs to no point. *With its end $0$, the interval had no such ideal.*

::drills no-compactness

## Not only the points

We have found the set $I$ in the ring. Can we also find the values? Let $f$ be in $C(I)$ and $M$ a maximal ideal. We look for the real number $c$ for which $f - c$ lies in $M$. Can this be done with the ring alone? [It can][^constants].

[^constants]: The rational constants can be found, for if $n > 0$, then $\tfrac mn$ is the only element $z$ for which $nz$ is $m \cdot 1$. Now $M = M_x$ for some $x$. The value at $x$ makes the quotient by $M$ a copy of $\mathbb{R}$ in which every rational constant is itself. In $\mathbb{R}$ a number is not negative if and only if it is a square. So the rational numbers $r \le f(x)$ are those for which the class of $f - r$ is a square in the quotient, and they determine $f(x)$. The constant functions are the elements that have the same value at every $M$.

Maps between intervals can be found too. Let $I$ and $L$ be two intervals with both their ends, and let $u : I \to L$ be continuous. Each $g$ in $C(L)$ gives the function $g(u(t))$ in $C(I)$. So $u$ gives a ring homomorphism from $C(L)$ to $C(I)$, in the other direction.

*Every ring homomorphism from $C(L)$ to $C(I)$ comes from exactly one continuous map $u : I \to L$ in this way.*

The idea is short. Let $\varphi$ be the homomorphism, and take a point $x$ of $I$. Reading the values of $\varphi(g)$ at $x$ is a homomorphism from $C(L)$ to $\mathbb{R}$. It turns out that it leaves the constants in place. So it is surjective, its kernel is a maximal ideal, and this belongs to a point of $L$. This point is $u(x)$. The details are in the problem "Homomorphisms are maps".

::live ring-points/pull-back

*Points go one way, and functions go the other.* If one map follows another, then the homomorphisms follow each other in the opposite order. So a question about intervals with both ends and the continuous maps between them can be translated into one about their rings of continuous real functions and the homomorphisms between these. Nothing is lost, for the maps correspond one to one. And if two of these rings are isomorphic, there is a continuous bijection between the intervals whose inverse is continuous. One speaks of a *duality*. Mathematics has many of them, and one can start from the other side: given a commutative ring, look for a space at whose points its elements have values. This is what we do when we call a [prime ideal a point](/read/dev.ring.points.first.what-is-a-value). For the interval of all $t$ with $0 \le t \le 1$ this gives [more than its points][^primes].

[^primes]: Every maximal ideal is prime, but here [not every prime ideal is maximal](/atom/ring.points.continuous-primes). Take a maximal ideal $M$ of the ring of all real sequences that contains the sequences that are $0$ from some place on. Let $P$ consist of the continuous functions $f$ for which the sequence $f(1), f(\tfrac12), f(\tfrac13), \dots$ lies in $M$. This is the kernel of a homomorphism to the quotient by $M$, which is a field. So $P$ is prime. The function $t$ is not in $P$, because its sequence has an inverse. So $P \ne M_0$. For $x > 0$ the larger of $0$ and $t - \tfrac x2$ gives a function in $P$ that is not $0$ at $x$. So $P \ne M_x$, and $P$ is not maximal.

:::write whole-proof proof | A maximal ideal has a common zero
Let $I$ be the interval of all $t$ with $0 \le t \le 1$, and let $M$ be a maximal ideal of the ring $C(I)$ of continuous real functions on $I$. Prove that there is exactly one point $x$ in $I$ such that $M$ consists of all $f$ in $C(I)$ with $f(x) = 0$. You may use that $I$ is compact.
+++ hint
Suppose that for each $x$ there is a function in $M$ that is not $0$ at $x$. How does one come to finitely many functions?
+++ hint
How does one make one function without a zero out of finitely many without a common zero?
+++
*There is a common zero.* Suppose not. Then for each $x$ in $I$ there is $f_x$ in $M$ with $f_x(x) \ne 0$. By continuity there is $\delta > 0$ such that $f_x(t) \ne 0$ for all $t$ in $I$ with $|t - x| < \delta$. Let $U_x$ be the open set of all numbers $t$ with $|t - x| < \delta$. The sets $U_x$ cover $I$. Since $I$ is compact, finitely many of them do. Let $f_1, \dots, f_n$ be the functions that belong to them. At each point of $I$ at least one of these is not $0$, so $h = f_1^2 + \dots + f_n^2$ is positive everywhere. Then $\tfrac1h$ is continuous. As $h$ lies in $M$, so does $1 = \tfrac1h \cdot h$, and $M$ is the whole ring. But a maximal ideal is not the whole ring.

*It gives the ideal.* Let $x$ be a common zero, and let $M_x$ be the ideal of all $f$ with $f(x) = 0$. Then $M$ is contained in $M_x$, and $M_x$ is not the whole ring, since $1$ is not in it. As $M$ is maximal, $M = M_x$.

*There is only one.* If $M_x = M_y$, then the function $t - x$ is $0$ at $y$, so $y = x$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A point leaves a maximal ideal in the ring: the functions that are zero there. This holds for all functions from a set to a field, and for the continuous real functions on an interval.
- If the set is finite, or the interval has both its ends, these rings have no other maximal ideals.
- If finitely many continuous real functions have no common zero, the sum of their squares has an inverse.
- Compactness is the step from one function for each point to finitely many functions for all points.
- Where finiteness is missing, there can be maximal ideals that belong to no point.
- A continuous map between spaces gives a homomorphism between the rings in the other direction.
:::

## Problems

:::write polynomials-on-an-interval proof | Which points do the polynomials see?
Let $\mathbb{R}[X]$ be the ring of polynomials with real coefficients. They give functions on the interval $I$ of all $t$ with $0 \le t \le 1$, and different polynomials give different functions, since only the polynomial $0$ has infinitely many zeros. But a polynomial also has values at numbers outside $I$.

(a) Find a polynomial without a zero in $I$ that has no inverse in $\mathbb{R}[X]$. Find two maximal ideals of $\mathbb{R}[X]$ that belong to no point of $I$, one with the quotient $\mathbb{R}$ and one with the quotient $\mathbb{C}$.

(b) Which step of the proof for continuous functions fails for polynomials?

(c) Let $A$ be the ring of all fractions $\tfrac fg$ of polynomials, where $g$ has no zero in $I$. As usual, $\tfrac fg = \tfrac pq$ if $fq = pg$. Such a fraction has the value $\tfrac{f(x)}{g(x)}$ at each $x$ in $I$. Show that for each maximal ideal of $A$ there is exactly one point $x$ of $I$ such that the ideal consists of all fractions that are $0$ at $x$.
+++ hint
In (a), look at zeros that lie elsewhere.
+++ hint
In (c), a common zero can be found as before. Which denominators are allowed now?
+++
(a) $X - 2$ has its zero outside $I$, and $X^2 + 1$ has no real zero. Neither has an inverse: if $pq = 1$, the degrees of $p$ and $q$ add up to $0$, so both are constants. The polynomials with $f(2) = 0$ are the kernel of the homomorphism $f \mapsto f(2)$ to $\mathbb{R}$. It is surjective because of the constants. So they form a maximal ideal, and the quotient is isomorphic to $\mathbb{R}$. Those with $f(i) = 0$ are the kernel of $f \mapsto f(i)$, a homomorphism to $\mathbb{C}$. It is surjective, for $a + bX$ goes to $a + bi$. So they form a maximal ideal too, and the quotient is isomorphic to $\mathbb{C}$. Neither ideal belongs to a point $x$ of $I$: for $X - 2$ and $X^2 + 1$ are not $0$ at any point of $I$.

(b) If the polynomials in an ideal have no common zero in $I$, finitely many of them without one can be found as before, and the sum $h$ of their squares is a polynomial that is positive on $I$. But $\tfrac1h$ need not be a polynomial. In the ideal of all $f$ with $f(2) = 0$ one can take $X - 2$ alone. Then $h = (X - 2)^2$, and this has no inverse in $\mathbb{R}[X]$.

(c) In $A$ this step is possible. Let $M$ be a maximal ideal of $A$. If the fractions in $M$ had no common zero in $I$, we would find $h$ in $M$ as before, positive on $I$. Write $h = \tfrac pq$. Then $p$ has no zero in $I$, so $\tfrac qp$ lies in $A$, and $1 = \tfrac qp h$ lies in $M$. This is impossible. So there is a common zero $x$, and $M$ is contained in the ideal of all fractions that are $0$ at $x$. This ideal is not all of $A$, since $1$ is not in it, and so the two are equal. If $y$ is another point of $I$, then the fraction $\tfrac{X - x}{1}$ is $0$ at $x$ and not at $y$. So there is only one such point.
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
(a) A homomorphism $\theta$ leaves $0$ and $1$ in place, hence each integer. For integers $m$ and $n \ne 0$ we have $n\,\theta(\tfrac mn) = \theta(m) = m$, so it leaves each rational number in place. If $a \le b$, then $b - a = c^2$, and $\theta(b) - \theta(a) = \theta(c)^2 \ge 0$. So $\theta$ respects the order. If $\theta(a) \ne a$, there is a rational number $r$ strictly between $a$ and $\theta(a)$. But $a < r$ gives $\theta(a) \le r$, and $a > r$ gives $\theta(a) \ge r$. This is a contradiction.

(b) The map $\psi$ is a ring homomorphism from $C(L)$ to $\mathbb{R}$. On the constants it is a homomorphism from $\mathbb{R}$ to $\mathbb{R}$, so by (a) it sends the constant $c$ to $c$. In particular it is surjective, and its kernel is a maximal ideal. So there is a point $y$ such that the kernel consists of all $g$ with $g(y) = 0$. For any $g$ the function $g - g(y)$ is $0$ at $y$. So $\psi(g) - g(y) = 0$.

(c) For $g(s) = s$ the equation in (b) says $y = \psi(g)$, so there is only one such point. By (b), $\varphi(g)$ has the value $g(u(x))$ at each $x$. For the function $g(s) = s$ this says that $\varphi(g)$ has the value $u(x)$ at each $x$. So no other map has this property. And as $\varphi(g)$ is a continuous real function, $u$ is continuous as a map to $L$.

(d) Let $\varphi$ be an isomorphism. It comes from $u : I \to L$, and its inverse from a continuous map $v : L \to I$. Then $g(v(u(t))) = g(t)$ for all $g$ in $C(I)$, and with $g(t) = t$ this gives $v(u(t)) = t$. In the same way $u(v(s)) = s$.
:::
