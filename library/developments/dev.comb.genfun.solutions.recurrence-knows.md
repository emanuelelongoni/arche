---
id: dev.comb.genfun.solutions.recurrence-knows
title: What does a recurrence know about its solutions?
status: draft
commission: the reading "what-recurrence-knows" of the inquiry "series-memory" in docs/proposals/levels
checks: dev.comb.genfun.solutions.recurrence-knows/checks/
mathematics: dev.comb.genfun.solutions.recurrence-knows/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

Begin with $0$ and $1$, and let each further number be the sum of the two before it:

$$0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, \dots$$

These are the *Fibonacci numbers* $F_0, F_1, F_2, \dots$ Now take the number $\varphi = \frac{1 + \sqrt5}2 = 1.618\ldots$, compute $\varphi^{10}$, and divide by $\sqrt5$. The result is $55.0036\ldots$, and $F_{10} = 55$. An accident? For $\varphi^9$ one gets $33.994\ldots$, and for $\varphi^8$ it is $21.009\ldots$ [Rounding always gives the right number][^error].

[^error]: ![error]
  How far $\varphi^n / \sqrt5$ lies above or below the whole number $F_n$, for $n = 0, 1, \dots, 10$. The two thin lines are at $\frac12$ and $-\frac12$.

Whole numbers, made by nothing but adding. What do they have to do with the powers of an irrational number?

:::write guess line
The rule "each number is the sum of the two before it" has other solutions, for example $2, 1, 3, 4, 7, \dots$ How many are there? And is there among them, apart from $0, 0, 0, \dots$, one whose hundredth term can be seen at once? Guess in one line.
:::

## How much is free?

Let us not look at the Fibonacci numbers alone, but at *all* sequences of real numbers that obey the rule. One may choose $a_0$ and $a_1$ as one likes. Then $a_2 = a_1 + a_0$ is determined, then $a_3$, and so on. So a solution is as good as a pair of numbers, its first two terms. All solutions together are a plane.

And one can calculate with them as with the points of a plane that has an origin. If one adds two solutions term by term, the sum obeys the rule again. If one multiplies all terms by the same number, so does the result.

:::atom comb.genfun.recurrence | Linear recurrences
Let $r \ge 1$, and let $c_1, \dots, c_r$ be numbers. A sequence $a_0, a_1, a_2, \dots$ satisfies the *linear recurrence* of order $r$ with these coefficients if

$$a_n = c_1a_{n-1} + c_2a_{n-2} + \dots + c_ra_{n-r}$$

for all $n \ge r$. The terms $a_0, \dots, a_{r-1}$ are its *initial values*, and

$$T^r - c_1T^{r-1} - \dots - c_{r-1}T - c_r$$

is its *characteristic polynomial*.

If a number $d_n$ is added on the right side for each $n \ge r$, the recurrence *has a right side*. Without one it is called *homogeneous*.
:::

"Numbers" can be real or complex numbers here, or the elements of any field. A recurrence of order $r$ has $r$ free terms, and everything after them is determined.

::drills how-free

## Good coordinates

The pair $(a_0, a_1)$ says which solution is meant, but it says badly what the solution does. What is $a_{100}$? For this one would like solutions that one can see through. Is there one of the form $1, \lambda, \lambda^2, \lambda^3, \dots$?

The rule demands $\lambda^n = \lambda^{n-1} + \lambda^{n-2}$ for all $n \ge 2$. All these equations follow from the first one, if one multiplies it by $\lambda^{n-2}$:

$$\lambda^2 = \lambda + 1 .$$

It has two solutions, $\varphi = \frac{1 + \sqrt5}2$ and $\psi = \frac{1 - \sqrt5}2 = -0.618\ldots$ *Here the irrational number enters.* Nobody has put it in. $\varphi$ and $\psi$ are the ratios of the only geometric sequences that obey the rule.

:::aloud
$\varphi$ | phi
$\psi$ | psi
$\lambda$ | lambda
:::

These two solutions begin with $(1, \varphi)$ and $(1, \psi)$. In the plane of the initial values these are [two different directions][^plane]. So every pair can be composed of them in exactly one way:

$$(a_0, a_1) = u\,(1, \varphi) + v\,(1, \psi) .$$

[^plane]: ![plane]
  Each point is a solution, given by its first two terms. The two lines hold the geometric ones and their multiples. The dark point $(0, 1)$ is the Fibonacci sequence, and the light points are its two parts.

Then $u\varphi^n + v\psi^n$ is a solution with the same first two terms as $a$. But a solution is determined by its first two terms. So the two agree *everywhere*. For the Fibonacci numbers $u + v = 0$ and $u\varphi + v\psi = 1$. Since $\varphi - \psi = \sqrt5$, this gives $u = \frac1{\sqrt5}$ and $v = -\frac1{\sqrt5}$:

$$F_n = \frac{\varphi^n - \psi^n}{\sqrt5} .$$

This solves the riddle. The number $\psi$ lies between $-1$ and $0$, so its powers are at most $1$ in size and become small. And $\sqrt5 > 2$. So the distance of $\frac{\psi^n}{\sqrt5}$ from $0$ is always less than $\frac12$. The whole number $F_n$ is the one nearest to $\frac{\varphi^n}{\sqrt5}$.

::live comb-genfun/plane

:::recall guess
This was your guess. Which solutions let one see the hundredth term at once?
:::

:::atom comb.genfun.solutions | All solutions of a linear recurrence
Consider a linear recurrence of order $r \ge 1$ over a field.

**(Initial values.)** For all $b_0, \dots, b_{r-1}$ there is exactly one solution that begins with them.

**(Differences.)** Let $p$ be one solution with a right side $d$. Then the solutions with the right side $d$ are exactly the sequences $p + h$, where $h$ solves the homogeneous recurrence.

**(Different roots.)** Suppose that the characteristic polynomial has $r$ different roots $\lambda_1, \dots, \lambda_r$ in the field. Then every solution of the homogeneous recurrence can be written in exactly one way as

$$a_n = u_1\lambda_1^n + \dots + u_r\lambda_r^n ,$$

and every such sequence is a solution. (Here $\lambda^0 = 1$, also for $\lambda = 0$.)
:::

The first sentence we have seen. For the second, subtract the equations of two solutions with the same right side: the $d_n$ cancel. Add the equations of $p$ and $h$, and the right side is $d$ again. The proof of the third goes as for $r = 2$. If $\lambda$ is a root, then the sequence of its powers is a solution. It remains to see that the first $r$ terms of these $r$ solutions can be combined to *any* initial values, in exactly one way. These are $r$ linear equations for $r$ unknowns $u_i$. For as many linear equations as unknowns, [one half is enough](/atom/lin.dimension.injective-iff-surjective): if no two choices of the $u_i$ give the same initial values, then all initial values occur. (Maps between finite sets of the same size have this property too.) And if two choices did, their difference would give the initial values $0, \dots, 0$. So let us see that these come from $u_1 = \dots = u_r = 0$ alone.

Let $\sum_i u_i\lambda_i^n = 0$ for $n = 0, \dots, r - 1$. Multiply these equations by numbers $q_0, \dots, q_{r-1}$ and add them. This gives $\sum_i u_i\,q(\lambda_i) = 0$ for the polynomial $q = q_0 + q_1T + \dots + q_{r-1}T^{r-1}$, and we may choose it. Take the product of the $T - \lambda_i$ for all $i$ but one, say $j$. It has the degree $r - 1$, and [it is $0$ at every root except $\lambda_j$][^filter]. So $u_j\,q(\lambda_j) = 0$, and $u_j = 0$.

[^filter]: A filter that lets only one of the roots pass. The roots have to be different, or it would stop $\lambda_j$ too.

:::note
*If you know linear algebra.* Forget the first term: $(a_0, a_1, a_2, \dots) \mapsto (a_1, a_2, a_3, \dots)$. This is a linear map from the space of solutions to itself. A geometric sequence is only multiplied by its ratio. So it is an eigenvector, and the roots are the eigenvalues.
:::

::drills solve

## A push at every step

A tower of $n$ discs of different sizes is to be moved from one peg to another, disc by disc, with one spare peg, and no disc may ever lie on a smaller one. When the largest disc moves, the other $n - 1$ must all stand on the third peg. So they have to be moved there first, and afterwards back on top. The smallest number of moves obeys

$$a_n = 2a_{n-1} + 1 \ \text{ for } n \ge 1 , \qquad a_0 = 0 .$$

One finds $0, 1, 3, 7, 15, \dots$ and guesses the rest. But let us use what we know. The $1$ disturbs. Is there a solution for which it does not, one that stands still? It would satisfy $p = 2p + 1$, so $p = -1$. This is no number of moves, and it does not matter. *It is a solution, and every other solution differs from it by a homogeneous one.* A homogeneous solution is multiplied by $2$ at every step. So $a_n = -1 + u \cdot 2^n$, and $a_0 = 0$ gives $u = 1$.

What we have done is to [choose another zero][^origin]. Measured from $-1$, the push is gone.

[^origin]: ![origin]
  Five solutions of $a_n = 2a_{n-1} + 1$. One of them stands still. Seen from it, all the others only double.

The solutions with a right side that is not $0$ have no natural zero: the sequence $0, 0, 0, \dots$ is not one of them, and the sum of two of them is no solution. But the *difference* of any two solves the homogeneous recurrence. It is the same with temperatures, where the zero of the scale was chosen by people, and with the [points of a plane without an origin](/read/dev.grp.actions.torsor.points-without-origin). And it is the same with [every system of linear equations](/read/dev.lin.spaces.solutions.one-and-all) that has a solution: one of them, whichever it is, together with the homogeneous ones, gives all the others.

:::pause
What happens with $a_n = a_{n-1} + 1$? Look for a solution that stands still.
+++
There is none, for $p = p + 1$ is impossible. But the solutions are easy to see: $a_n = a_0 + n$. One of them is $p_n = n$, and the others differ from it by constants, which are the homogeneous solutions. So the theorem holds here as well. Only the *constant* solution fails. This happens because $1$ is a root of the characteristic polynomial: what stands still cannot take up a push.
:::

::drills push

::live comb-genfun/push

## When two roots become one

Take $a_n = 2a_{n-1} - a_{n-2}$. The rule says $a_n - a_{n-1} = a_{n-1} - a_{n-2}$: all steps are equal. So the solutions are $a_n = u + v\,n$. But the characteristic polynomial is $T^2 - 2T + 1 = (T - 1)^2$. It has only one root, and that gives only the constant sequences. Where does the $n$ come from?

Let us change the rule a little, so that its roots are $1$ and $1 + h$ with a small $h \ne 0$. Of this new rule $1$ and $(1 + h)^n$ are solutions, and so is their difference divided by $h$:

$$\frac{(1 + h)^n - 1}h = n + \binom n2h + \dots$$

Now let $h$ go to $0$. The roots come together again, and [what remains is $n$][^derivative]. While the two geometric sequences become one, their difference, seen through a stronger and stronger glass, does not vanish.

::live comb-genfun/meet

[^derivative]: This is the derivative of $x^n$ at $x = 1$. In the same way $n\lambda^{n-1}$ joins $\lambda^n$ if $\lambda$ is a double root.

This is a hint and not yet a proof. The proof comes from the series $A = a_0 + a_1X + a_2X^2 + \cdots$ We have seen that [a denominator is a rule](/read/dev.comb.genfun.operations.series-multiply). Here is what this means for every recurrence.

:::atom comb.partitions.recurrence | A recurrence is a denominator
Let $c_1, \dots, c_r$ be real or complex numbers, and let $Q = 1 - c_1X - \dots - c_rX^r$.

**(Fractions.)** A sequence satisfies $a_n = c_1a_{n-1} + \dots + c_ra_{n-r}$ for all $n \ge r$ if and only if its series is $\frac PQ$ with a polynomial $P$ of degree less than $r$, or $P = 0$.

**(Repeated roots.)** Let $c_r \ne 0$ and let

$$Q = (1 - \lambda_1X)^{m_1} \cdots (1 - \lambda_kX)^{m_k}$$

with different complex numbers $\lambda_i \ne 0$ and all $m_i \ge 1$. Then for every solution there are polynomials $g_i$ with complex coefficients, of degree less than $m_i$, or $0$, with

$$a_n = g_1(n)\lambda_1^n + \dots + g_k(n)\lambda_k^n .$$
:::

The polynomial $Q$ is the characteristic polynomial read backwards. So the $\lambda_i$ are its roots, and $m_i$ says how often each of them occurs.

The first part is only a matter of reading. The coefficient of $X^n$ in $QA$ is $a_n - c_1a_{n-1} - \dots - c_ra_{n-r}$ for $n \ge r$. The recurrence says that all these are $0$, that is, $QA$ is a polynomial of degree less than $r$, or $0$.

For the second part see first what a square in the denominator does. The series $\frac1{(1 - X)^2}$ counts the *pairs* of rows of dots. A row of $n$ dots can be cut into such a pair at $n + 1$ places, the two ends included. So

$$\frac1{(1 - X)^2} = 1 + 2X + 3X^2 + 4X^3 + \cdots$$

*There is the $n$.* With the exponent $m$ one makes $m - 1$ cuts, and several may fall on the same place. Dots and cuts together have $n + m - 1$ places, and one chooses those of the cuts. So the coefficient of $X^n$ is $\binom{n + m - 1}{m - 1}$. This is a polynomial in $n$ of degree $m - 1$. If $X$ is replaced by $\lambda X$, the factor $\lambda^n$ appears.

So each fraction $\frac1{(1 - \lambda_iX)^j}$ with $1 \le j \le m_i$ is of the form that the theorem claims. There are $m_1 + \dots + m_k = r$ of them, and each can be written as $\frac PQ$ with $P$ of degree less than $r$, or $0$. A polynomial $P$ of this kind has $r$ free coefficients, so the space of all such $\frac PQ$ has the dimension $r$. And $r$ elements of such a space give all others by combination, provided none of them is superfluous. So we only have to show that [no one of our fractions is a combination of the others][^independent].

[^independent]: Suppose that a combination of them is $0$, and that some fraction with $\lambda_i$ occurs. Take the largest $j$ that occurs with it. Multiply by $(1 - \lambda_iX)^j$ and by the denominators that belong to the other roots. Now both sides are polynomials, and we may put $X = \frac1{\lambda_i}$. Everything vanishes except the term that had $(1 - \lambda_iX)^j$ below. What remains of it is its coefficient, times a number that is not $0$. So this coefficient is $0$, although the fraction was one of those that occur. This cannot be.

::drills repeated

:::write whole-proof proof | Two different roots, from memory
Let $c$ and $d$ be real numbers, and suppose that $T^2 - cT - d$ has two different real roots $\lambda$ and $\mu$. (If one of them is $0$, read $0^0$ as $1$.) Show that for every sequence with $a_n = c\,a_{n-1} + d\,a_{n-2}$ for all $n \ge 2$ there is exactly one pair of numbers $u, v$ with $a_n = u\lambda^n + v\mu^n$ for all $n \ge 0$.
+++ hint
Why is $u\lambda^n + v\mu^n$ a solution, whatever $u$ and $v$ are?
+++ hint
For how many $n$ do you have to check the equation $a_n = u\lambda^n + v\mu^n$?
+++
Since $\lambda^2 = c\lambda + d$, multiplication by $\lambda^{n-2}$ gives $\lambda^n = c\lambda^{n-1} + d\lambda^{n-2}$ for $n \ge 2$. So the powers of $\lambda$ are a solution, and in the same way those of $\mu$. Multiples and sums of solutions are solutions. So $b_n = u\lambda^n + v\mu^n$ is a solution for all $u$ and $v$.

Now let $a$ be a solution. The equations $u + v = a_0$ and $u\lambda + v\mu = a_1$ have exactly one solution: put $v = a_0 - u$ into the second, and it becomes $u(\lambda - \mu) = a_1 - \mu a_0$. Here $\lambda - \mu \ne 0$. So no other pair is possible.

With these $u, v$ the solutions $a$ and $b$ have the same first two terms. Each later term is computed from the two before it by the same rule. So by induction $a_n = b_n$ for all $n$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To understand one solution, look at all of them. Ask how many choices are free.
- If a rule allows sums and multiples, look for simple solutions and combine the others from them.
- To show that two solutions are equal, compare their first terms, as many as are free.
- If something disturbs in a linear rule, find one solution, no matter which, and measure from there.
- If two things that you need fall together, look at their difference before they do, divided by their distance.
- A power in the denominator puts a polynomial in $n$ before the geometric sequence.
:::

## Problems

:::write remainders proof | A zero comes back
Take the remainders of the Fibonacci numbers on division by $10$, that is, their last digits. Must the digit $0$ come up again after the beginning? Show: for every whole number $m \ge 1$ there is an $n \ge 1$ such that $m$ divides $F_n$.
+++ hint
Take the remainders of $F_n$ and of $F_{n+1}$ as a pair. How many possible pairs are there?
+++ hint
If you know the pair at the place $n + 1$, do you know the pair at the place $n$?
+++
Let $r_n$ be the remainder of $F_n$ on division by $m$. There are at most $m^2$ pairs $(r_n, r_{n+1})$. So among the places $0, 1, \dots, m^2$ there are two, $k < l$, with the same pair.

The pair at one place determines the one before it, because $F_{n-1} = F_{n+1} - F_n$, and so $r_{n-1}$ is the remainder of $r_{n+1} - r_n$. So one can go back from both places at the same time: the pairs at $k - 1$ and $l - 1$ are equal, and so on, until the pairs at $0$ and $l - k$ are equal. Hence $r_{l-k} = r_0 = 0$, and $n = l - k \ge 1$.

For $m = 10$ the first such $n$ is $15$: $F_{15} = 610$.

In other words, the step from a pair to the next is an injective map from a finite set to itself. So it is a permutation, and a permutation of a finite set comes back to where it began.
:::

:::write six proof | Back after six steps
Begin with any two numbers and use the rule $a_n = a_{n-1} - a_{n-2}$. Try two examples. What do you see? Explain it by the roots.
+++ hint
What is $(T + 1)(T^2 - T + 1)$?
+++
The sequence repeats after six steps: $a, b, b - a, -a, -b, a - b, a, b, \dots$

The characteristic polynomial is $T^2 - T + 1$, and $(T + 1)(T^2 - T + 1) = T^3 + 1$. So each root satisfies $\lambda^3 = -1$ and $\lambda^6 = 1$. The two roots are the complex numbers $\frac{1 \pm \sqrt{-3}}2$, which are different. So each solution is $u\lambda^n + v\mu^n$ with complex $u$ and $v$, and since $\lambda^{n+6} = \lambda^n$ and $\mu^{n+6} = \mu^n$, it repeats after six steps. After three steps it changes its sign.

On the unit circle the two roots are a sixth of a full turn away from $1$, on either side. So the rule hides a rotation.
:::

:::write root-two proof | Whole numbers near the root of two
Write $(1 + \sqrt2)^n = x_n + y_n\sqrt2$ with whole numbers $x_n$ and $y_n$. Find a recurrence that both sequences satisfy. Show that $x_n^2 - 2y_n^2 = (-1)^n$, and conclude that for $n \ge 1$ the square of $\frac{x_n}{y_n}$ differs from $2$ by only $\frac1{y_n^2}$.
+++ hint
Which quadratic equation has the solution $1 + \sqrt2$? What is the other solution?
+++ hint
What is $(1 - \sqrt2)^n$, in terms of $x_n$ and $y_n$?
+++
$1 + \sqrt2$ and $1 - \sqrt2$ are the roots of $T^2 - 2T - 1$. So the powers of both satisfy $a_n = 2a_{n-1} + a_{n-2}$. If one multiplies out $(1 - \sqrt2)^n$, one gets the same terms as for $(1 + \sqrt2)^n$, except that the odd powers of $\sqrt2$ have the opposite sign. So $(1 - \sqrt2)^n = x_n - y_n\sqrt2$, and

$$\begin{aligned} x_n &= \tfrac12\bigl((1 + \sqrt2)^n + (1 - \sqrt2)^n\bigr) , \\ y_n &= \tfrac1{2\sqrt2}\bigl((1 + \sqrt2)^n - (1 - \sqrt2)^n\bigr) . \end{aligned}$$

These are combinations of the two geometric solutions, so both sequences satisfy the recurrence: $1, 1, 3, 7, 17, \dots$ and $0, 1, 2, 5, 12, \dots$

Multiply $x_n + y_n\sqrt2$ by $x_n - y_n\sqrt2$: $x_n^2 - 2y_n^2 = \bigl((1 + \sqrt2)(1 - \sqrt2)\bigr)^n = (-1)^n$. For $n \ge 1$ divide by $y_n^2$: the square of $\frac{x_n}{y_n}$ differs from $2$ by $\frac1{y_n^2}$. And the $y_n$ grow quickly. Already $\frac{17}{12}$ has the square $2 + \frac1{144}$.
:::
