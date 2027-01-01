---
id: dev.ring.factoring.one-edge.a-tilted-line
title: What if a prime divides almost all coefficients?
status: draft
commission: the reading "slopes" of the inquiry "polynomials" in docs/proposals/levels/designs/polynomials.yaml (issue 1597)
mathematics: dev.ring.factoring.one-edge.a-tilted-line/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

One of these polynomials is a product of two polynomials of smaller positive degree with rational coefficients, and the other three are not:

$$X^3 + 4, \quad X^4 + 4, \quad X^5 + 4, \quad X^7 + 4 .$$

It is the second:

$$X^4 + 4 = (X^2 - 2X + 2)(X^2 + 2X + 2) .$$

The prime number $2$ knows this. But modulo $2$ all four are only powers of $X$. So [the remainders of the coefficients][^mod] cannot tell the difference.

[^mod]: [What do the remainders of a polynomial say about its factors?](/read/dev.ring.factoring.degree-patterns.two-witnesses)

:::write guess line
What else does the prime $2$ see in the coefficients of $X^3 + 4$ and $X^4 + 4$? One line.
:::

## When the prime divides the last coefficient once

We begin with an easier case, $X^3 + 2$. Suppose that it is a product $gh$ of polynomials of positive degree. [We may take integer coefficients][^gauss], and leading coefficients $1$.

[^gauss]: This is Gauss's lemma. The product of the leading coefficients is then $1$, so both are $1$ or both are $-1$, and one can change both signs. [Can fractions help to factor an integer polynomial?](/read/dev.ring.content.descend.hidden-six)

:::pause
Calculate modulo $2$. There $gh = X^3$. What does this say about $g$ and $h$ modulo $2$? What does it say about their constant terms, and about the constant term of $gh$?
+++
Modulo $2$ polynomials factor in only one way, and $X$ is irreducible. So $g$ and $h$ become powers of $X$, and because their leading coefficients are $1$, their degrees remain positive. So modulo $2$ both constant terms are $0$. Both are even, and the constant term of $gh$ is divisible by $4$. But it is $2$.
:::

So $X^3 + 2$ is not such a product. The same argument works whenever a prime number divides all coefficients except the leading one, and divides the constant term only once. This is [Eisenstein's criterion][^eis].

[^eis]: Gotthold Eisenstein published it in 1850. Theodor Schönemann had proved a more general statement in 1846.

For $X^3 + 4$ it says nothing, because $4$ divides the constant term. We have to look more closely at *how often* the prime divides.

## A picture of the coefficients

Let $p$ be a prime number. The *height* of a rational number $a \ne 0$ is the exponent of $p$ in $a$. For $p = 2$ the number $12$ has the height $2$, and $\tfrac38$ has the height $-3$. The number $0$ has no height, or one that is infinitely large.

Two rules are all that we need:

- The height of a product is the sum of the heights.
- The height of a sum is at least the smallest height of its terms. If the smallest height occurs only once among them, the sum has exactly this height.

:::pause
Why is the second rule true? And why does one need "only once"?
+++
Take out the greatest power $p^m$ that is common to all terms, where $m$ is the smallest height. What remains are fractions whose denominators are not divisible by $p$, so their sum has no negative height. If only one of these terms is not divisible by $p$, neither is their sum. If there are two of them, their sum may be divisible by $p$. For example $1$ and $1$ have the height $0$ for $p = 2$, but $1 + 1$ has the height $1$.
:::

Now draw a polynomial $a_nX^n + \cdots + a_0$. Over each place $i$ with $a_i \ne 0$ [put a point at the height of $a_i$][^heights]. Coefficients $0$ get no point.

[^heights]: ![heights]
  The heights for $p = 2$. In the middle the line from the first to the last point meets a point with two whole coordinates. On the right is one of the two factors of $X^4 + 4$.

Draw also the line from the first point to the last one. A point with two whole coordinates we call a *whole point*.

:::pause
Compare the lines for $X^3 + 4$ and $X^4 + 4$. Which whole points do they meet between their ends? Then draw both factors of $X^4 + 4$. How do their lines fit into the line of the product?
+++
The line from $(0, 2)$ to $(3, 0)$ has the heights $\tfrac43$ and $\tfrac23$ over $1$ and $2$. It meets no whole point in between. The line from $(0, 2)$ to $(4, 0)$ meets the whole point $(2, 1)$.

Each factor $X^2 \pm 2X + 2$ has the points $(0, 1)$, $(1, 1)$ and $(2, 0)$. Its line goes from $(0, 1)$ to $(2, 0)$, with the same slope as the long one. The two lines, one after the other, make the line of the product, and they meet at the whole point.
:::

This suggests an explanation. Take a polynomial of positive degree whose constant term is not $0$. Suppose that no point lies below the line, as in these pictures. If the polynomial is a product, each factor uses up a part of the line, and the parts begin and end at whole points. So if there is no whole point in between, there should be no factorisation into two polynomials of positive degree. It remains to prove it. If a point lies below the line, this fails: $X^2 + 3X + 2 = (X + 1)(X + 2)$ has the points $(0, 1)$, $(1, 0)$ and $(2, 0)$ for $p = 2$.

## Push a line up from below

Fix a slope. Take a line that falls by $s$ at each step to the right, begin far below the picture of $g$, and push it up until it touches a point. How high is it then over the place $0$? The line through the point $(i, m)$ has over $0$ the height $m + si$. So the answer is this: *$w(g)$ is the smallest of the numbers $(\text{height of } b_i) + si$, taken over all coefficients $b_i \ne 0$ of $g$.*

:::pause
Let $s = 0$. What does $w(g) = 0$ say about a polynomial with integer coefficients? Which known theorem says that $w(g) = 0$ and $w(h) = 0$ imply $w(gh) = 0$?
+++
For $s = 0$ the number $w(g)$ is the smallest height of a coefficient. It is $0$ exactly if $p$ does not divide all coefficients. The theorem is Gauss's lemma: if $p$ divides neither all coefficients of $g$ nor all coefficients of $h$, it does not divide all coefficients of $gh$.
:::

So we need Gauss's lemma for a tilted line.

:::atom ring.factoring.weights | Gauss's lemma on a slope
Let $p$ be a prime number and $s$ a real number. For all polynomials $g, h \ne 0$ with rational coefficients
$$w(gh) = w(g) + w(h) .$$
:::

Let $b_i$ be the coefficients of $g$ and $c_j$ those of $h$. [Write all products $b_ic_j$ into a table][^table]. The coefficient of $X^k$ in $gh$ is the sum over the diagonal $i + j = k$. We give the product in the cell $(i, j)$ the number

$$(\text{height of } b_ic_j) + s(i + j) .$$

If the product is $0$, the cell stays empty. Otherwise its number is the sum of a number for $b_i$, which is at least $w(g)$, and a number for $c_j$, which is at least $w(h)$. So it is at least $w(g) + w(h)$. This holds in every cell, so $w(gh) \ge w(g) + w(h)$.

[^table]: ![table]
  The table of the products. The cell with the full dot is the first one in both directions where the minimum is reached. Every other cell on its diagonal lies in the shaded part.

:::pause
Now show that there is equality. Take the *first* $i_0$ where $b_i$ reaches the minimum $w(g)$, and the *first* $j_0$ where $c_j$ reaches $w(h)$. What is true of the other cells on the diagonal through $(i_0, j_0)$?
+++
On the diagonal $i + j = i_0 + j_0$ every other cell has $i < i_0$ or $j < j_0$. So there one of the two numbers is greater than its minimum, and the sum is greater than $w(g) + w(h)$. On one diagonal the term $s(i + j)$ is always the same. So the product $b_{i_0}c_{j_0}$ has a smaller height than all others on its diagonal. By the second rule the sum over the diagonal has exactly this height. So $w(gh) \le w(g) + w(h)$.
:::

::drills drawing

## One straight edge

Let $f = a_nX^n + \cdots + a_0$ have rational coefficients, with $n \ge 1$ and $a_0, a_n \ne 0$. Draw it for a prime number $p$, and suppose two things:

1. No point lies below the line from the first point to the last.
2. This line meets no whole point between its ends.

Let the line fall by $m$ altogether, so $m = (\text{height of } a_0) - (\text{height of } a_n)$. It may also rise, then $m$ is negative. Then it falls by $s = \tfrac mn$ at each step. Over the place $k$ it has a whole height exactly if $\tfrac{mk}n$ is a whole number. So the second condition says that *$m$ and $n$ have no common divisor greater than $1$*.

Now let $f = gh$, where $g$ has degree $k$ and the first and last coefficients $b_0$ and $b_k$. Use the lines that fall by $s$ at each step. By the first condition the line that is pushed up touches the picture of $f$ at both ends.

:::pause
Show that then the pushed line touches the picture of $g$ at both ends, too. *Hint:* $w(g)$ is at most the height of $b_0$, and the same holds for $h$. Add the two inequalities.
+++
Let $c_0$ be the constant term of $h$. Then $w(g) \le \text{height of } b_0$ and $w(h) \le \text{height of } c_0$. The left sides have the sum $w(f)$. The right sides have the sum "height of $b_0c_0 = a_0$", and this is $w(f)$, too, because the line touches $f$ at the place $0$. So both inequalities are equalities.

At the other end one does the same with the numbers $(\text{height of } b_k) + sk$ and $(\text{height of } c_l) + sl$, where $l$ is the degree of $h$. Their sum is $(\text{height of } a_n) + sn = w(f)$.
:::

So $w(g)$ is the height of $b_0$, and it is also the height of $b_k$ plus $sk$. Subtract:

$$sk = \tfrac{mk}n = (\text{height of } b_0) - (\text{height of } b_k) .$$

This is a whole number. So $n$ divides $mk$, and because $m$ and $n$ have no common divisor, $n$ divides $k$. But $0 \le k \le n$. So $k = 0$ or $k = n$, and one factor is a constant.

:::atom ring.factoring.one-edge | One straight edge without a whole point
Let $f = a_nX^n + \cdots + a_0$ have rational coefficients, $n \ge 1$ and $a_0, a_n \ne 0$. If for some prime number no point of the picture lies below the line from the first point to the last, and this line meets no whole point between its ends, then $f$ is irreducible over the rational numbers.

In particular $X^n + 4$ is irreducible for all odd $n$.
:::

Eisenstein's criterion is the case where the line falls by $1$ altogether.

::proofs remainders-or-line

:::pause
Use it to find for every $n \ge 1$ an irreducible polynomial of degree $n$ over the rational numbers.
+++
$X^n - 2$ is one. For $p = 2$ the line goes from $(0, 1)$ to $(n, 0)$, and $1$ and $n$ have no common divisor greater than $1$. There are no other points.
:::

So over the rational numbers one cannot stop as with [the complex numbers, where only degree $1$ is left][^c], or the real numbers, where only the degrees $1$ and $2$ are left.

[^c]: [Which roots belong together?](/read/dev.ring.factoring.quartic.which-pairs)

:::recall guess
Compare with your guess.
:::

## A whole point only leaves room

If the line does meet a whole point, must there be a factor? Compare $X^6 - 4$ and $X^6 + 4$. For $p = 2$ [they have the same picture][^same], a line from $(0, 2)$ to $(6, 0)$.

[^same]: For another prime number both lines are flat, from $(0, 0)$ to $(6, 0)$, and meet many whole points.

:::pause
Which degrees can a factor have, judging by this line? Which of the two polynomials really has a factor? *Hint:* every real polynomial of degree $3$ has a real zero.
+++
The line falls by $\tfrac13$ at each step. So $\tfrac k3$ must be a whole number, and the degree $k$ is $0$, $3$ or $6$. The proof above shows this without the second condition.

$X^6 - 4 = (X^3 - 2)(X^3 + 2)$ has factors of degree $3$. A factor of $X^6 + 4$ of degree $3$ would have a real zero, and this would be a zero of $X^6 + 4$. But $x^6 + 4 \ge 4$ for real $x$. So $X^6 + 4$ is irreducible.
:::

So a whole point does not prove that there is a factor. It only leaves room for one.

::drills edge

::live ring-factoring/own-edge

## When the picture says nothing

Take $1 + X + X^2 + X^3 + X^4$. All coefficients are $1$, so for every prime number all points have the height $0$. The picture is flat, and it says nothing.

But one can move the polynomial. If $f(X) = g(X)h(X)$, then $f(X + 1) = g(X + 1)h(X + 1)$, with factors of the same degrees. And one can go back. So $f(X)$ and $f(X + 1)$ are both irreducible or both not.

:::pause
Let $f = 1 + X + X^2 + X^3 + X^4$. Calculate $f(X + 1)$. *Hint:* $f(X) \cdot (X - 1) = X^5 - 1$.
+++
Put $X + 1$ in the place of $X$. Then $f(X + 1) \cdot X = (X + 1)^5 - 1 = X^5 + 5X^4 + 10X^3 + 10X^2 + 5X$. So
$$\begin{aligned} f(X + 1) = {}& X^4 + 5X^3 + 10X^2 \\ & + 10X + 5 . \end{aligned}$$
For $p = 5$ the line goes from $(0, 1)$ to $(4, 0)$, and the other points have the height $1$, so none lies below it. So $f$ is irreducible.
:::

This works for every prime number $p$, because [$p$ divides all the numbers $\tbinom pk$ with $0 < k < p$][^binom].

[^binom]: [When is the power of a sum the sum of the powers?](/read/dev.ring.cancel.power-additive.a-lost-mark) The constant term of $f(X + 1)$ is $\tbinom p1 = p$, with the height $1$.

:::atom ring.reduction.prime-sum | A sum of powers
If $p$ is a prime number, $1 + X + \cdots + X^{p - 1}$ is irreducible in $\mathbb{Z}[X]$, the ring of polynomials with integer coefficients.
:::

If the number of terms is a product $ab$ with $a, b > 1$, it is false: the sum is $(1 + X + \cdots + X^{a - 1})(1 + X^a + \cdots + X^{(b - 1)a})$. For four terms this is $(1 + X)(1 + X^2)$. The zeros of $1 + X + \cdots + X^{p - 1}$ are the $p$-th roots of $1$ except $1$ itself. Together with $1$ they divide the unit circle into $p$ equal parts. As the sum is irreducible, no polynomial of smaller positive degree with rational coefficients is $0$ at any of the $p$-th roots of $1$ other than $1$.

::live ring-factoring/own-shift

:::write whole-proof proof | The first criterion, from memory
Let $p$ be a prime number and $f = a_nX^n + \cdots + a_0$ a polynomial with integer coefficients and $n \ge 1$. Let $p$ divide $a_0, \dots, a_{n - 1}$ but not $a_n$, and let $p^2$ not divide $a_0$. Prove that $f$ is not a product of two polynomials of positive degree with integer coefficients. You may use that polynomials over the field $\mathbb{F}_p$ of remainders modulo $p$ factor in only one way.
+++ hint
What becomes of the equation $f = gh$ modulo $p$?
+++
Let $f = gh$, where $g$ and $h$ have the positive degrees $k$ and $l$. Modulo $p$ this becomes $gh = a_nX^n$ with $a_n \ne 0$. As $p$ does not divide $a_n$, it does not divide the leading coefficients of $g$ and $h$. So modulo $p$ they still have the degrees $k$ and $l$.

Since $X$ is irreducible over $\mathbb{F}_p$ and factorisation is unique, modulo $p$ both are constants times powers of $X$, so $g = bX^k$ and $h = cX^l$. As $k, l > 0$, both constant terms are $0$ modulo $p$. So $p$ divides $g(0)$ and $h(0)$, and $p^2$ divides $g(0)h(0) = a_0$. This contradicts the assumption.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Take a polynomial of positive degree whose constant term is not $0$. Over its place, draw the exponent of $p$ in each coefficient other than $0$. If no point lies below the line from the first to the last, it is made of the lines of the factors.
- If moreover this line meets no whole point between its ends, the polynomial is irreducible over the rational numbers.
- A whole point on the line leaves room for a factor. It does not prove that there is one.
- If the picture says nothing, replace $X$ by $X + 1$ or by $X$ plus another integer, and draw again.
:::

## Problems

:::write two-letters proof | Curves that cannot be split
Let $K$ be a field, and let $m, n \ge 1$. We ask when $X^n - Y^m$ is irreducible among the polynomials in $X$ and $Y$ with coefficients in $K$.

(a) Let $d > 1$ divide both $m$ and $n$. Find a factor.

(b) Let $m$ and $n$ have no common divisor greater than $1$. Take $X^n - Y^m$ as a polynomial in $X$ whose coefficients are quotients of polynomials in $Y$. Use the letter $Y$ in the place of the prime number $p$. What is the height of a quotient? Draw the picture, and show that $X^n - Y^m$ is irreducible.

(c) Let $K = \mathbb{R}$. What does (a) say about the points of the plane with $x^4 = y^2$? Compare with those where $x^3 = y^2$.
+++ hint
In (b) check that the two rules for heights hold. A factor with polynomials in $Y$ as coefficients that has degree $0$ in $X$ needs one more look.
+++
(a) Put $a = X^{n/d}$ and $b = Y^{m/d}$. Then $X^n - Y^m = a^d - b^d$ is divisible by $a - b$. The quotient $a^{d - 1} + a^{d - 2}b + \cdots + b^{d - 1}$ is not constant, since $d > 1$.

(b) The height of a polynomial in $Y$ other than $0$ is the exponent of the greatest power of $Y$ that divides it, and the height of a quotient is the difference. The two rules hold for the same reasons as before, because the polynomials in $Y$ factor in only one way and $Y$ is irreducible. The proof on this page used only these rules. The picture of $X^n - Y^m$ has the two points $(0, m)$ and $(n, 0)$. Its line meets no whole point between them, because $m$ and $n$ have no common divisor. So in every factorisation one factor has degree $0$ in $X$. If the factors have polynomials in $Y$ as coefficients, this factor is a polynomial in $Y$ alone and divides the leading coefficient $1$. So it is a constant.

(c) $x^4 - y^2 = (x^2 - y)(x^2 + y)$. So the set consists of two parabolas, one open to the top and one to the bottom. The polynomial $X^3 - Y^2$ is irreducible by (b). The points with $x^3 = y^2$ form a single curve with a sharp point at $(0, 0)$.
:::

::problem x.ring.factoring.exponential
