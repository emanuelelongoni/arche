---
id: dev.ring.poly.grid.put-in-numbers
title: How does one check a factorisation in many variables without multiplying out?
status: draft
commission: the reading "which-values-determine-polynomial" of the inquiry "polynomials" in docs/proposals/levels/designs/polynomials.yaml (issue 1597)
mathematics: dev.ring.poly.grid.put-in-numbers/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

Somebody claims that $F = GH$. All three are polynomials in the letters $X$, $Y$ and $Z$ with rational coefficients. They are given by long formulas full of brackets, and multiplying them out would give many thousands of terms. We only know that $F$ and $GH$ have [total degree][^deg] at most $100$.

[^deg]: The total degree of $X^aY^bZ^c$ is $a + b + c$, and a polynomial has the greatest total degree of its terms.

Choose three whole numbers from $1$ to $10000$ at random, all equally likely and independently of each other. Put them into the three formulas and calculate once. If the claim is false, this one calculation shows it with a probability of at least $99$ percent.

:::write guess line
What could go wrong? When would the test not notice that the claim is false? One line.
:::

## Where can a difference hide?

Let $f = F - GH$. If the claim is false, $f$ is not the polynomial $0$. The test fails to notice it exactly if $f$ has the value $0$ at the chosen numbers. So the question is: *how many zeros can a polynomial other than $0$ have?*

With one letter we know the answer: [at most as many as its degree][^one]. With two letters there can be infinitely many.

[^one]: This holds over every field. [Do its values determine a polynomial?](/read/dev.ring.free.values.do-values-decide)

:::pause
Find a polynomial in $X$ and $Y$ other than $0$ with infinitely many zeros. Where do they lie? Can it be $0$ at *all* points $(x, y)$ with $x$ and $y$ from $1$ to $10000$?
+++
$XY$ is $0$ at all points of the two axes. $X - Y$ is $0$ at all points of a line.

It can: take the product of all $X - i$ for $i = 1, \dots, 10000$. But its degree is $10000$.
:::

So the zeros can be many, but they lie on something thin. In a square grid of points a line contains only a small part. [If the degree is small compared with the side of the grid, the zeros are rare][^grid].

[^grid]: ![grid]
  A grid with $6 \cdot 6$ points. Both coordinates go from $0$ to $5$. The dark points are the zeros of $(X - Y)(X + Y - 5)$. There are $12$, and the bound for degree $2$ is $2 \cdot 6 = 12$.

:::atom comb.algebraic.few-zeros | Few zeros on a grid
Let $K$ be a field, $S$ a finite nonempty set of elements of $K$, and $f \ne 0$ a polynomial in $n \ge 1$ letters with coefficients in $K$ and of total degree $d$. Then at most $d \cdot \lvert S \rvert^{n - 1}$ of the $\lvert S \rvert^n$ points with all coordinates in $S$ are zeros of $f$.
:::

:::aloud
$\lvert S \rvert$ | the number of elements of S
:::

So a random point of the grid is a zero with a probability of at most $\tfrac d{\lvert S \rvert}$. In the opening this is $\tfrac{100}{10000}$.

::live ring-grid/own-rare

:::pause
You repeat the test with new random numbers, independent of the first. How large is the probability that a false claim passes both tests? What have you proved if the claim passes ten tests? What if it fails one?
+++
At most $\tfrac1{100} \cdot \tfrac1{100} = \tfrac1{10000}$.

If it passes ten tests, nothing is proved. But if the claim were false, this would have happened with a probability of at most $10^{-20}$. If it fails one test, the claim is false. This is certain.
:::

:::recall guess
Compare with your guess.
:::

## One letter at a time

Why is the bound true? Take two letters, and arrange $f$ by the powers of $Y$:

$$f = g_0(X) + g_1(X)Y + \cdots + g_k(X)Y^k ,$$

where $g_k$ is not $0$.

Let $s = \lvert S \rvert$. The points of the grid lie on $s$ vertical lines, one for each $x$ in $S$. On such a line $f$ becomes a polynomial in the one letter $Y$.

:::pause
On how many vertical lines can $g_k(x)$ be $0$? How many zeros can $f$ have on such a line, and how many on each of the others? Add up. *Hint:* the degree of $g_k$ is at most $d - k$.
+++
The term $g_kY^k$ has total degree at most $d$, so $g_k$ has degree at most $d - k$. So $g_k(x) = 0$ for at most $d - k$ elements $x$ of $S$. On these lines there are at most $s$ zeros each, because there are only $s$ points.

On every other line $f$ becomes a polynomial in $Y$ of degree $k$, and it has at most $k$ zeros. There are at most $s$ such lines. Together there are at most $(d - k)s + ks = ds$ zeros.
:::

With more letters one goes on in the same way. Let $f$ have $n$ letters, and take it as a polynomial in the last one. The leading coefficient $g_k$ is a polynomial in $n - 1$ letters. By induction it has at most $(d - k)s^{n - 2}$ zeros in the smaller grid. Over each of them there are at most $s$ zeros of $f$, and over each of the other points of the smaller grid at most $k$. Together there are at most $(d - k)s^{n - 1} + ks^{n - 1} = ds^{n - 1}$.

::drills count

## When all values are zero

What does one need to know for certain that $f = 0$? If $f$ has the value $0$ on a grid with $s > d$, the box says $f = 0$, because otherwise there would be at most $ds^{n - 1} < s^n$ zeros. If the grid is infinite, one does not even need to know the degree.

:::atom ring.poly.grid | Zero on an infinite grid
Let $R$ be an integral domain and $S$ an infinite set of elements of $R$. If a polynomial in $n$ letters with coefficients in $R$ has the value $0$ at all points with all coordinates in $S$, it is the polynomial $0$.
:::

The word *grid* is important. Infinitely many zeros are not enough.

:::pause no
For $n \ge 2$ letters, is a polynomial with rational coefficients and infinitely many rational zeros always the polynomial $0$?
+++
No. $XY$ has infinitely many zeros and is not $0$. With one letter it would be true.
:::

And over a finite field even *all* points are not enough. Over the field $\mathbb{F}_p$ of the remainders modulo $p$ the polynomial $X^p - X$ is $0$ at every point, but it is not the polynomial $0$. This is no contradiction to the first box: the degree $p$ is not smaller than the number of elements.

:::atom ring.poly.identity | Equal values, equal polynomials
Let $R$ be an infinite integral domain. Two polynomials in $n$ letters with coefficients in $R$ are equal if they have the same value at every point of $R^n$.
:::

## From numbers to all rings

Now comes a use inside mathematics. For square matrices of real numbers one knows that $\det(AB) = \det A \cdot \det B$, perhaps from [a proof with volumes][^vol]. Is this also true for matrices whose entries are remainders modulo $12$, or polynomials? There are no volumes there, and one cannot divide.

[^vol]: [What does a linear map do to every volume?](/read/dev.lin.det.maps.same-factor)

:::pause
Let the entries of $A$ and $B$ be $2n^2$ different letters. Why are both sides of $\det(AB) = \det A \cdot \det B$ polynomials in these letters with integer coefficients? Why are they the same polynomial? What follows for entries in any commutative ring?
+++
A determinant is a sum of products of entries with signs, and the entries of $AB$ are sums of products of letters. So both sides are polynomials with integer coefficients.

If one puts integers in the place of the letters, both sides have the same value, because the formula is true for matrices of real numbers. The integers are an infinite integral domain. So the two polynomials are equal: they have the same coefficients.

Two equal polynomials with integer coefficients have the same value if one puts in elements of any commutative ring. So the formula is true there.
:::

*Whoever proves such an identity for the integers has proved it for all commutative rings.* It is enough that both sides are polynomials in the entries with integer coefficients.

## Can one do without chance?

The test with random numbers is fast, and it is almost certain. A method that is always certain is to put in all points of a grid with $s = d + 1$. For $d = 100$ and three letters these are more than a million points, and with every additional letter there are $101$ times as many. Is there a method without chance whose time is bounded by a polynomial in the length of the input, for all formulas with rational coefficients and brackets, where the number of letters and the degree may grow? [This is an open problem of computer science][^pit].

[^pit]: It is called *polynomial identity testing*. A. Shpilka and A. Yehudayoff describe it in *Arithmetic circuits: a survey of recent results and open questions* (2010). In December 2026 we found no solution of the general case.

::drills identities

:::write whole-proof proof | Zero on an infinite grid, from memory
Let $R$ be an integral domain, let $S$ be an infinite set of elements of $R$, and let $f$ be a polynomial in $X$ and $Y$ with coefficients in $R$. Let $f(x, y) = 0$ for all $x$ and $y$ in $S$. Prove that $f$ is the polynomial $0$. You may use that a polynomial in one letter over an integral domain, not $0$ and of degree $k$, has at most $k$ zeros.
+++ hint
Arrange $f$ by the powers of $Y$, and hold $x$ fixed.
+++
Write $f = g_0(X) + g_1(X)Y + \cdots + g_k(X)Y^k$. Fix an $x$ in $S$. Then $g_0(x) + g_1(x)Y + \cdots + g_k(x)Y^k$ is a polynomial in $Y$ with coefficients in $R$. It is $0$ at all $y$ in $S$, so at infinitely many places. So it is the polynomial $0$, and $g_i(x) = 0$ for all $i$.

This holds for every $x$ in $S$. So each $g_i$ is a polynomial in $X$ with infinitely many zeros. Hence $g_i = 0$ for all $i$, and $f = 0$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Over a field a polynomial $f \ne 0$ of total degree $d$ is $0$ at a random point of a finite grid with side $s$ with a probability of at most $\tfrac ds$.
- One random calculation can disprove an identity with certainty. It cannot prove it, but it can make an error very improbable.
- Over an integral domain a polynomial that is $0$ on a whole infinite grid is $0$. With two or more letters infinitely many zeros are not enough.
- An identity between polynomials with integer coefficients that holds for all integers holds in every commutative ring.
:::

## Problems

:::write who-can-do-what proof | Finding out whether everybody can get a task
There are $n$ people and $n$ tasks. A table says who can do which task. One wants to give every person one task that this person can do, so that every task is done.

Take an $n \times n$ matrix. If person $i$ can do task $j$, write the letter $x_{ij}$ in row $i$ and column $j$, and otherwise $0$. All letters are different. Let $D$ be its determinant.

(a) Write $D$ as a sum over permutations. Which permutations give a term other than $0$?

(b) Show that such a distribution of the tasks exists if and only if $D$ is not the polynomial $0$.

(c) Let $n = 50$. Use this to describe a fast test with random whole numbers from $1$ to $5000$. When does it err, and how often at most?

(d) The determinant with the letters replaced by $1$ can be $0$ although a distribution exists. Find an example with $n = 2$.
+++ hint
In (b) ask whether two terms of the sum can cancel each other.
+++
(a) $D$ is the sum over all permutations $\pi$ of the terms $\pm a_{1\pi(1)} \cdots a_{n\pi(n)}$, where $a_{ij}$ is the entry. A term is not $0$ exactly if person $i$ can do task $\pi(i)$ for every $i$. So these permutations are the distributions that we look for.

(b) If there is no distribution, all terms are $0$ and $D = 0$. If there are some, each gives a product of $n$ letters with the sign $\pm1$. Different permutations give different products, because the product tells which letter was taken in each row. So nothing cancels, and $D \ne 0$.

(c) Put a random number from $1$ to $5000$ for each letter, all equally likely and independently of each other, and calculate the determinant by elimination. If it is not $0$, then $D \ne 0$, and there is a distribution. This is certain. If it is $0$, say "there is none". This is wrong only if $D \ne 0$ and the random point is a zero. $D$ has total degree $50$, so this happens with a probability of at most $\tfrac{50}{5000} = \tfrac1{100}$.

(d) If both people can do both tasks, the matrix with ones has the determinant $1 - 1 = 0$. But there are two distributions. With letters it is $x_{11}x_{22} - x_{12}x_{21}$, not the polynomial $0$.
:::
