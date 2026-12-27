---
id: dev.ring.cancel.paths.a-sum-that-stops
title: When does $1+a+a^2+\cdots$ have a meaning?
status: draft
commission: the reading "sum-without-end" of the inquiry "first-rings" in docs/proposals/levels/designs/first-rings.yaml (issue 1597)
mathematics: dev.ring.cancel.paths.a-sum-that-stops/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

Here are [four points and five arrows][^net]. One may only go along the arrows. A *path* is a row of points, each joined to the next by an arrow. How many paths lead from $1$ to $4$? There are three: straight through $2$, straight through $3$, or through both.

[^net]: ![net]

Now write the arrows into a table. In row $i$ and column $j$ stands $1$ if there is an arrow from $i$ to $j$, and $0$ if not. This is a [matrix][^matrix] $A$. Subtract it from $1$, the matrix with ones on the diagonal and zeros elsewhere. This gives

[^matrix]: The $n \times n$ matrices with integer entries form a ring. The entry of $AB$ in row $i$ and column $j$ is $a_1b_1 + \cdots + a_nb_n$, where the $a$'s are row $i$ of $A$ and the $b$'s are column $j$ of $B$. [More about it](/read/dev.mod.first.action.what-a-ring-does).

$$1 - A = \begin{pmatrix} 1 & -1 & -1 & 0 \\ 0 & 1 & -1 & -1 \\ 0 & 0 & 1 & -1 \\ 0 & 0 & 0 & 1 \end{pmatrix} ,$$

and the inverse of this matrix is

$$(1 - A)^{-1} = \begin{pmatrix} 1 & 1 & 2 & 3 \\ 0 & 1 & 1 & 2 \\ 0 & 0 & 1 & 1 \\ 0 & 0 & 0 & 1 \end{pmatrix} .$$

In the corner stands $3$. From $1$ to $3$ there are two paths, and in row $1$ and column $3$ stands $2$. How can a matrix that has only to undo another one know how to count?

:::write guess line
Before you read on, guess: what do the entries $1$ on the diagonal of the inverse count?
:::

## Undoing one minus $a$

Let $a$ be an element of any ring. We look for an $S$ with $(1 - a)S = 1$. Let us simply begin with $S = 1$ and correct the mistake.

With $S = 1$ we get $1 - a$. There is an $a$ too few. So take $S = 1 + a$, and get $1 - a^2$. Now an $a^2$ is missing. With $S = 1 + a + a^2$ we get $1 - a^3$. Each correction moves the mistake [one power further][^tele]:

$$(1 - a)(1 + a + \cdots + a^{n - 1}) = 1 - a^n .$$

[^tele]: ![tele]
  Above the sum, below what $-a$ makes of it. Only the two ends are left.

In general this can go on for ever. But if some power of $a$ is $0$, the mistake is gone. An element with this property is called *nilpotent*.

On the clock with $32$ hours, for instance, where one keeps only remainders on division by $32$, we have $2^5 = 0$. So the inverse of $1 - 2$ is $1 + 2 + 4 + 8 + 16 = 31$. Indeed $1 - 2$ is $-1$, and $31$ is $-1$ too, and $(-1)(-1) = 1$.

Must one also check $S(1 - a) = 1$? In a ring that is not commutative this is a question of its own. But $S$ is made of powers of $a$, and powers of $a$ commute with $a$. So the calculation is the same.

:::atom ring.divisors.geometric-inverse | A sum that stops
Let $a$ be an element of a ring, commutative or not, and let $a^n = 0$ for some $n \ge 1$. Then $1 - a$ is a unit, and its inverse on both sides is $1 + a + a^2 + \cdots + a^{n - 1}$.
:::

:::pause
Find a polynomial $f$ with $f - f' = x^3$, where $f'$ is the derivative. *Hint:* let $D$ be the map that takes the derivative, and $1$ the map that changes nothing. The equation says $(1 - D)f = x^3$.
+++
The map $D$ takes the polynomials of degree at most $3$ to polynomials of this kind, and it is additive. In the ring of additive maps of these polynomials, where a product means one map after the other, $D^4 = 0$, since each derivative lowers the degree. So

$$\begin{aligned} f &= (1 + D + D^2 + D^3)x^3 \\ &= x^3 + 3x^2 + 6x + 6 . \end{aligned}$$

Check it: $f' = 3x^2 + 6x + 6$. No integral was needed.
:::

::drills inverses

## What the powers of a table count

Back to the arrows. What is $A^2$? Write $A_{ij}$ for the entry of $A$ in row $i$ and column $j$. The entry of $A^2$ in row $i$ and column $j$ is the sum of the products $A_{iv}A_{vj}$ over all points $v$. Such a product is $1$ if there is an arrow from $i$ to $v$ and one from $v$ to $j$, and otherwise it is $0$. So the sum counts the points through which one can go from $i$ to $j$ in two steps.

:::aloud
$A_{ij}$ | A i j
$(1 - A)^{-1}$ | the inverse of one minus A
:::

:::pause
What does $A^k$ count? How does one get from $k$ to $k + 1$?
+++
Its entry in row $i$ and column $j$ counts the paths with $k$ steps from $i$ to $j$. For $k = 1$ these are the arrows. A path with $k + 1$ steps from $i$ to $j$ has a last point $v$ before $j$. It consists of a path with $k$ steps from $i$ to $v$ and an arrow from $v$ to $j$. If we add up over all $v$, each path is counted exactly once, and the sum is the entry of $A^kA$.
:::

Here [the powers are soon at an end][^powers]. There is one path with three steps, and none with four. Now add up. The matrix $1 + A + A^2 + A^3$ counts *all* paths, those included that take no step at all. And by the calculation above this is the inverse of $1 - A$.

[^powers]: ![powers]
  $A$, $A^2$ and $A^3$. A dot stands for $0$. In the corner stand $0$, $2$ and $1$, which add up to three.

:::recall guess
This was your guess about the diagonal.
:::

The diagonal counts the paths from a point to itself. There is exactly one: to stay where one is.

Why did the powers end? A path with four steps visits five points, counted with repetition. There are only four. So one of them is visited twice, and the piece between the two visits leads from a point back to itself. In our network there is no such round trip. The same reason works for any number $n$ of points, since a path with $n$ steps visits $n + 1$.

:::atom ring.cancel.paths | An inverse that counts paths
Let finitely many points be given, and from each point to each other at most one arrow, such that no path with at least one step returns to its start. Let $A$ have the entry $1$ in row $i$ and column $j$ if there is an arrow from $i$ to $j$, and $0$ otherwise. If there are $n$ points, then $A^n = 0$. The matrix $1 - A$ has an inverse with integer entries, and its entry in row $i$ and column $j$ is the number of all paths from $i$ to $j$.
:::

::drills paths

::live ring-cancel/own-net show=count

## When the powers do not end

If no power of $a$ is $0$, the sum does not stop. Has $1 - a$ then no inverse?

:::pause no
Take $a = 2$ on the clock with five hours. The sum $1 + a + a^2 + \cdots$ does not come to an end, as you can check. Is it true that $1 - a$ has no inverse?
+++
The powers are $1, 2, 4, 3, 1, 2, \dots$, and none is $0$. But $1 - 2 = -1$ is its own inverse. So it is not true.
:::

The sum is a way to *find* an inverse. If it fails, it has shown nothing. It is the same with arrows. With a single point and an arrow from it to itself, $1 - A$ is $0$ and has no inverse. But take three points and all nine arrows between them, those from a point to itself included. Again there are infinitely many paths from each point to each point, and yet $1 - A$ has an inverse with fractions as entries, namely $1 - \tfrac12A$, because $A^2 = 3A$ and so

$$(1 - A)(1 - \tfrac12A) = 1 - \tfrac32A + \tfrac32A = 1 .$$

Some entries are $-\tfrac12$, and they do not count anything.

::live ring-cancel/own-net show=endless

::drills endless

## More room

Among the polynomials with real coefficients, look at $1 - x$. No power of $x$ is $0$. And here there really is no inverse. When polynomials are multiplied, their degrees add, and so $(1 - x)f$ has at least the degree $1$ if $f \ne 0$.

But one sees what the inverse ought to be: $1 + x + x^2 + x^3 + \cdots$. What is wrong with it is only that a polynomial has to stop. So let us not ask that. We allow rows of coefficients that go on for ever, and multiply them as one multiplies polynomials.

:::atom ring.seq.series | Power series
Let $R$ be a commutative ring. A *power series* over $R$ is a sequence $a_0, a_1, a_2, \dots$ of elements of $R$, written $a_0 + a_1x + a_2x^2 + \cdots$. Sums are taken place by place, and the product with $b_0 + b_1x + b_2x^2 + \cdots$ has at the place $x^n$ the coefficient

$$a_0b_n + a_1b_{n - 1} + \cdots + a_nb_0 .$$
:::

:::aloud
$a_0 + a_1x + a_2x^2 + \cdots$ | a zero plus a one x plus a two x squared, and so on
:::

Each coefficient of a product is a finite sum. Nobody puts a number in place of $x$, and nobody asks whether anything converges. The power series form [a commutative ring](/atom/ring.seq.series.ring), and in it

$$(1 - x)(1 + x + x^2 + \cdots) = 1 ,$$

because at each place $x^n$ with $n \ge 1$ a $1$ and a $-1$ meet, and at the first place only $1$ is left.

Does the sum $1 + g + g^2 + \cdots$ make sense for other power series $g$ too? One would have to add infinitely many series. This is possible if at each place only finitely many of them have anything to say. And this is so when $g$ has [no constant term][^places]. For then $g$ begins at $x$ or later, $g^2$ at $x^2$ or later, and $g^k$ at $x^k$ or later. At the place $x^n$ only $1, g, \dots, g^n$ take part.

[^places]: ![places]
  Row $k$ stands for $g^k$ and column $n$ for the place $x^n$. Filled places may hold something, empty ones hold $0$. Each column has only finitely many filled places.

So the sum exists. Call it $S$. Up to the place $x^n$ it agrees with $1 + g + \cdots + g^n$. And the old calculation gives $(1 - g)(1 + \cdots + g^n) = 1 - g^{n + 1}$, which up to the place $x^n$ is $1$. This holds for every $n$, and so $(1 - g)S = 1$.

:::pause
Which power series over a commutative ring $R$ have an inverse? *Hint:* look at the constant term of a product.
+++
Let $a_0$ be the constant term of $f$. If $f$ has an inverse with the constant term $b_0$, then $a_0b_0 = 1$. So $a_0$ must be a unit of $R$.

This is also enough. If $a_0$ is a unit, then $a_0^{-1}f$ has the constant term $1$. So it is $1 - g$ with a $g$ that has no constant term, and it has an inverse $h$. Then $a_0^{-1}h$ is the inverse of $f$.
:::

:::atom ring.seq.series.unit | Which power series have an inverse?
Let $R$ be a commutative ring. A power series over $R$ has an inverse if and only if its constant term is a unit of $R$.
:::

In practice one finds the coefficients of the inverse one after another. Let $(1 - x - x^2)(c_0 + c_1x + c_2x^2 + \cdots) = 1$. At the place $1$ this says $c_0 = 1$, at the place $x$ it says $c_1 - c_0 = 0$, and from then on

$$c_{n + 2} - c_{n + 1} - c_n = 0 .$$

So the coefficients are $1, 1, 2, 3, 5, 8, \dots$, and from the third on each is the sum of the two before it. This works the other way round too. If a sequence follows a rule $c_{n + 2} = pc_{n + 1} + qc_n$ with fixed $p$ and $q$, then its power series times $1 - px - qx^2$ has no terms from $x^2$ on. [An infinite sequence is packed into one fraction.][^genfun]

[^genfun]: If $f$ has an inverse, one writes $\tfrac gf$ for $g$ times this inverse. What such series count is told in [What happens to objects when their series are multiplied?](/read/dev.comb.genfun.operations.series-multiply)

::drills series

## Three ways to have a sum

We gave a meaning to $1 + a + a^2 + \cdots$ when it stops, and when it stops at each place. There is a third way, which needs a notion of size: the sum has a meaning if the powers of $a$ become small quickly enough. For real numbers this is the geometric series, with $\lvert a \rvert < 1$. [For linear maps it works too][^bounded], if the space is complete and the size of $a$ is less than $1$.

[^bounded]: What the size of a linear map is, and what one can do with sums of powers of a map, one learns in [What can one do in a space whose points are maps?](/read/dev.ana.operators.exponential.carousel)

What is small depends on how one measures. The powers $1, 2, 4, 8, \dots$ do not become small. But on the clocks with $2$, $4$, $8$, $16$, $\dots$ hours they are $0$ from some point on, and on every one of these clocks the sum is $-1$. The sum of the first $n$ terms is $2^n - 1$. It differs from $-1$ by $2^n$, which can be halved $n$ times. If one calls a number small when it can be halved many times, then $1 + 2 + 4 + 8 + \cdots = -1$ [is a true equation][^left].

[^left]: The numbers in which this is so: [What happens if the digits go on to the left?](/read/dev.nt.digits.expansion.digits-to-the-left)

Each time it is the same formula, $(1 - a)S = 1$. What changes is the reason for which the mistake $a^n$ goes away.

:::write whole-proof proof | The sum that stops, with nothing in front of you
Let $a$ be an element of a ring that need not be commutative, and let $a^n = 0$ with $n \ge 1$. Prove that $1 - a$ has an inverse on both sides. Then find the inverse of $1 + a$, and of $1 - bab^{-1}$ for a unit $b$.
+++ hint
For the second question, write $1 + a$ as $1 - (-a)$. For the third, what is the $n$-th power of $bab^{-1}$?
+++
Let $S = 1 + a + \cdots + a^{n - 1}$. Then $aS = a + a^2 + \cdots + a^n = Sa$. So $(1 - a)S = S - aS = 1 - a^n = 1$, and in the same way $S(1 - a) = S - Sa = 1$.

As $(-a)^n = 0$ too, the inverse of $1 + a$ is $1 - a + a^2 - \cdots$, with the last term $(-a)^{n - 1}$.

In $(bab^{-1})(bab^{-1})$ the factors $b^{-1}b$ in the middle cancel. So the $k$-th power is $ba^kb^{-1}$, and the $n$-th is $0$. The inverse is the sum of the $ba^kb^{-1}$ for $k < n$, which is $bSb^{-1}$. One can also see this directly, since $1 - bab^{-1} = b(1 - a)b^{-1}$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To find an inverse, begin with a bad one and correct the mistake, and then the mistake of the correction.
- The powers of a table of arrows count paths by their length.
- That a method fails does not show that there is nothing to find.
- An infinite sum of power series has a meaning if at each place only finitely many of them have anything to say.
- A rule $c_{n + 2} = pc_{n + 1} + qc_n$ with fixed $p$ and $q$ is a division by $1 - px - qx^2$.
:::

## Problems

::problem x.ring.cancel.stairs

:::write unit-plus-nilpotent proof | A unit and a nilpotent
Let $u$ be a unit of a ring and $a$ a nilpotent element, and suppose that $ua = au$. Show that $u + a$ is a unit. Then find two real $2 \times 2$ matrices, one a unit and one nilpotent, whose sum is not a unit.
+++ hint
Take out $u$ as a factor.
+++ hint
For the example, let $u$ be the matrix that exchanges the two coordinates. It has two ones. Choose $a$ so that one of them disappears.
+++
Write $u + a = u(1 + u^{-1}a)$. From $ua = au$ we get $au^{-1} = u^{-1}a$ by multiplying with $u^{-1}$ on both sides. So $(u^{-1}a)^n = u^{-n}a^n$, and this is $0$ if $a^n = 0$. Hence $1 + u^{-1}a$ is a unit, and $u + a$ is a product of two units.

For the example let

$$u = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}, \quad a = \begin{pmatrix} 0 & -1 \\ 0 & 0 \end{pmatrix} .$$

Here $u^2 = 1$ and $a^2 = 0$. The sum has a column of zeros, so it kills a vector that is not $0$, and it is not a unit.
:::

:::write calculus proof | An equation without an integral
Show that for every polynomial $g$ with real coefficients there is exactly one polynomial $f$ with $f - f' = g$. Then show that among all differentiable functions there are infinitely many such $f$. What is different?
+++ hint
For a given $g$, which powers of $D$ do anything to it?
+++
If $g$ has the degree $n$, then $D^{n + 1}g = 0$. Let $f = g + Dg + \cdots + D^ng$. Then $f - Df = g - D^{n + 1}g = g$. For $g = 0$ take $f = 0$.

If $f$ and $h$ are two polynomials with this property, then $d = f - h$ satisfies $d = d'$. If $d \ne 0$, then $d'$ has a smaller degree than $d$ or is $0$, so this is impossible. Hence $f = h$.

Among all differentiable functions one may add to $f$ every multiple of $e^x$, since $e^x$ is its own derivative. So $f \mapsto f - f'$ sends functions other than $0$ to $0$. And no power of $D$ helps, since each leaves $e^x$ as it is. On the polynomials too no single power of $D$ is $0$, but each polynomial is sent to $0$ by some power, and this was enough.
:::
