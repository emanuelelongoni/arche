---
id: dev.nt.remainders.no-permutation.seven-against-three
title: Which polynomials cannot shuffle the remainders?
status: draft
commission: the reading "what-sum-over-all" of the inquiry "remainders" in docs/proposals/levels/designs/remainders.yaml
mathematics: dev.nt.remainders.no-permutation.seven-against-three/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

Write down any polynomial of degree three with integer coefficients, whose leading coefficient, the one of $x^3$, is not divisible by $7$. Put in $0, 1, \dots, 6$. Then at least two of the seven values are equal modulo $7$. It always happens, whatever you choose.

::live nt-remainders/shuffle show=values

Modulo $5$ this fails. The polynomial $x^3$ takes the values $0, 1, 3, 2, 4$ there, each class once. It *shuffles* the remainders. What has $7$ against polynomials of degree three?

:::write guess line
What might distinguish $7$ from $5$ here?
:::

There are $6 \cdot 7^3 = 2058$ such polynomials modulo $7$. One could try them all, but this would explain nothing. We look for something that a shuffle cannot change. If the seven values are $0, 1, \dots, 6$ in some order, then their sum is $21 \equiv 0$. So let us add the values of $x^3$:

$$0 + 1 + 1 + 6 + 1 + 6 + 6 = 21 \equiv 0 \pmod 7 .$$

The sum is $0$ although values are repeated. It decides nothing. But [there are other sums][^test]. The *squares* of $0, 1, \dots, 6$ add up to $91 = 7 \cdot 13 \equiv 0$ as well. And the squares of the values of $x^3$?

$$\begin{aligned}0 + 1 + 1 + 36 + 1 + 36 + 36 &\equiv 0 + 1 + 1 + 1 + 1 + 1 + 1 \\ &= 6 \pmod 7 .\end{aligned}$$

So these values are not a shuffle of $0, \dots, 6$, and we know it without looking for two equal ones. We now have to find out why the squares do this for *every* polynomial of degree three.

[^test]: *A test for being a shuffle.* Any sum over all values will do, as long as one knows what it is for a true shuffle. One then has to find a sum that notices the failure.

## The sum of all powers

First without a polynomial. What is $1^k + 2^k + \cdots + 6^k$ modulo $7$?

| $k$ | $1$ | $2$ | $3$ | $4$ | $5$ | $6$ |
|---|---|---|---|---|---|---|
| sum modulo $7$ | $0$ | $0$ | $0$ | $0$ | $0$ | $6$ |

For odd $k$ this is easy. The terms of $x$ and $-x$ cancel. But for $k = 2$ they are equal, and nothing cancels. Still the sum is $0$. There must be a better symmetry than $x \mapsto -x$.

:::pause
Multiply all six classes by $3$. What happens to the set $\{1, 2, 3, 4, 5, 6\}$, and what happens to the sum $S = 1^2 + 2^2 + \cdots + 6^2$?
+++
The classes become $3, 6, 2, 5, 1, 4$. They [change their places][^turn], and the set is the same. So the sum of the squares is still $S$. But each term has got the factor $3^2$. Therefore $S = 9S$, so $8S = 0$. Modulo $7$ this says $S = 0$.
:::

[^turn]: ![turn]
  The six classes in the order $1, 3, 2, 6, 4, 5$ of the powers of $3$. To multiply by $3$ turns the circle by one step. A sum over all points does not notice it.

This is the whole trick. *If a rearrangement of the terms multiplies a sum in a field by a number other than $1$, the sum is $0$.* It works for the exponent $k$ if there is a class $c \ne 0$ with $c^k \ne 1$. For then $S = c^kS$, and $(c^k - 1)S = 0$, and one can divide by $c^k - 1$.

When is there no such $c$? A class that generates all others, such as $3$ modulo $7$, has $c^k = 1$ only if $6$ divides $k$. Then every term is $1$, and the sum is $6 \equiv -1$. With $p$ in the place of $7$ nothing changes, and [not even with a field][^field] with $q$ elements.

[^field]: *Finite fields.* Let $F$ be a field with $q$ elements. If one adds $1$ to every element, one only rearranges $F$. So the sum of all elements does not change, and $q \cdot 1 = 0$. If one multiplies every element other than $0$ by $c \ne 0$, one only rearranges them. So their product does not change, and $c^{q-1} = 1$. If $q - 1$ does not divide $k$, let $s$ be the remainder of $k$ on division by $q - 1$. Then $c^k = c^s$ for $c \ne 0$, and not all of these can be $1$, since [a polynomial of degree $s$ has at most $s$ roots](/read/dev.ring.free.values.do-values-decide). Whoever has only met the fields $\mathbb{Z}/p$ may read $p$ for $q$ everywhere.

:::atom nt.modular.power-sum | The sum of all $k$-th powers
Let $F$ be a field with $q$ elements, and let $k \ge 0$. Put $0^0 = 1$. Then the sum of $x^k$ over all $x$ in $F$ is $-1$ if $k \ge 1$ and $q - 1$ divides $k$. Otherwise it is $0$.
:::

The case $k = 0$ stands apart: here $1$ is added $q$ times, and this is $0$ by the note. The statement says that *all powers with an exponent smaller than $q - 1$ have the sum $0$*.

::drills sums

## The sum of all values

Now let $f = a_0 + a_1x + a_2x^2 + \cdots$ be a polynomial over $F$. To add all its values, add the values of each term. By the last theorem $x^k$ gives $-1$ if $k$ is one of $q - 1$, $2(q - 1)$ and so on, and $0$ for every other $k$. So exactly the terms with these exponents contribute, each the negative of its coefficient.

:::atom nt.remainders.value-sum | The sum of all values of a polynomial
Let $F$ be a field with $q$ elements, and let $f = a_0 + a_1X + a_2X^2 + \cdots$ be a polynomial over $F$.

(a) The sum of $f(x)$ over all $x$ in $F$ is $-(a_{q-1} + a_{2(q-1)} + a_{3(q-1)} + \cdots)$. In particular it is $0$ if the degree of $f$ is smaller than $q - 1$.

(b) If $f$ has a value other than $0$ at one place only, the degree of $f$ is at least $q - 1$.
:::

:::pause
How does (b) follow from (a)? And is there a polynomial of degree $q - 1$ that is $1$ at the place $c$ and $0$ everywhere else?
+++
The sum of all values is the single value that is not $0$. By (a) this is impossible if the degree is smaller than $q - 1$. The polynomial $1 - (X - c)^{q-1}$ is of the kind that we want, since $(x - c)^{q-1} = 1$ for every $x \ne c$. [Every function on a finite field is given by a polynomial](/read/dev.ring.free.values.do-values-decide), and now we see that some of them need a high degree.
:::

::drills places

## Back to the shuffles

Let $f$ have degree three modulo $7$, with the leading coefficient $a \ne 0$, the one of $x^3$. Take the squares of the values. They are the values of the polynomial $f^2$, which has the degree $6 = 7 - 1$ and the leading coefficient $a^2$. So their sum is $-a^2$. This is not $0$. But if $f$ took every value once, it would be the sum of all squares, and that is $0$. So $f$ takes some value at least twice. [That is all.][^surprise]

[^surprise]: *Nothing was compared.* We know that two values are equal, but not which ones, and not at which places.

:::pause
Where did we use that $7$ and $3$ fit together? What happens modulo $5$?
+++
A power of $f$ had to have exactly the degree $q - 1$, and so $3$ had to divide $q - 1$. If $f$ has degree three modulo $5$, its powers $f, f^2, f^3, \dots$ have the degrees $3, 6, 9, \dots$ there, and never $4$. So the argument does not begin, and $x^3$ shows that it cannot. (If $5$ divides the leading coefficient, the degree modulo $5$ is smaller. For example $5x^3 + x^2$ is $x^2$ modulo $5$, and this repeats values.)
:::

:::atom nt.remainders.no-permutation | Polynomials that must repeat a value
Let $F$ be a field with $q$ elements, and let $f$ be a polynomial over $F$ of degree $d \ge 2$. If $d$ divides $q - 1$, then there are $x \ne y$ in $F$ with $f(x) = f(y)$.
:::

In general let $a$ be the leading coefficient of $f$. One takes the power $f^m$ with $m = \frac{q-1}d$. Its values add up to $-a^m \ne 0$. And because $d \ge 2$, the exponent $m$ is at least $1$ and smaller than $q - 1$, so for a shuffle the sum would be $0$. For $d = 1$ this last step fails, and it must: $x + 1$ is a shuffle.

If $d$ does not divide $q - 1$, the theorem is silent, and one has to look. Modulo $7$ the polynomial $x^4 + 3x$ [takes every value once][^four], and $x^4$ does not.

[^four]: ![four]
  $x \mapsto x^4 + 3x$ modulo $7$. The values are $0, 4, 1, 6, 2, 3, 5$, and every point of the lower row is reached.

The next tool compares the sums of the powers with those of a shuffle. [If all of them agree][^back], it is one.

[^back]: *The other direction, modulo a prime $p$.* Let the sums of $f(x)^k$ be those of a shuffle for $1 \le k \le p - 1$. For a class $b$ add $1 - (f(x) - b)^{p-1}$ over all $x$. Each $x$ with $f(x) = b$ gives $1$, every other one $0$. So the sum is the number of times that $b$ is taken, modulo $p$. Multiplied out, it depends only on the sums of the powers of $f(x)$, so it is the same as for a shuffle, namely $1$. A number from $0$ to $p$ that is $1$ modulo $p$ is $1$.

::live nt-remainders/shuffle show=sums

:::recall guess
The number $3$ divides $6$ and does not divide $4$.
:::

::drills shuffles

:::write whole-proof proof | A sum decides, with nothing in front of you
Let $p$ be a prime and let $d \ge 2$ divide $p - 1$. Prove that no polynomial of degree $d$ modulo $p$ takes every class exactly once. You may use that $x^{p-1} = 1$ for each class $x \ne 0$, and that for $0 < k < p - 1$ there is a class $c \ne 0$ with $c^k \ne 1$.
+++ hint
First find the sum of all $x^k$ for $0 \le k \le p - 1$.
+++ hint
Which power of $f$ has the degree $p - 1$?
+++
Let $S_k$ be the sum of $x^k$ over all classes $x$, with $0^0 = 1$. Then $S_0 = p \cdot 1 = 0$. Let $0 < k < p - 1$ and $c^k \ne 1$, $c \ne 0$. As $x$ runs through all classes, so does $cx$. So $S_k = c^kS_k$, and $S_k = 0$. And $S_{p-1} = p - 1 = -1$.

Let $f$ have the degree $d$ and the leading coefficient $a \ne 0$. Put $m = \frac{p-1}d$. Then $f^m$ has the degree $p - 1$ and the leading coefficient $a^m$. If one adds its values over all classes, only the term of degree $p - 1$ counts, and the sum is $-a^m \ne 0$.

If $f$ took every class exactly once, this sum would be $S_m$. As $d \ge 2$, we have $0 < m < p - 1$, so $S_m = 0$. This is a contradiction.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If a rearrangement of the terms multiplies a sum in a field by a number $u \ne 1$, the sum is $0$, since $u - 1$ has an inverse. Look for the rearrangement that does so.
- Over a field with $q$ elements all $x^k$ with $0 \le k < q - 1$ have the sum $0$. So a polynomial of small degree has values with the sum $0$, whichever polynomial it is.
- To show that a list is not a shuffle, compute one quantity in two ways: from the shuffle, and from the formula.
- If a first quantity decides nothing, take powers.
:::

## Problems

::problem x.nt.remainders.curve-points

:::write two-orders proof | Two orders of the same numbers
Let $p$ be an odd prime. Write the classes $1, \dots, p - 1$ in a row in some order, and below them the same classes in another order. Multiply each number by the one below it. Show that two of the $p - 1$ products are equal modulo $p$.
+++ hint
Which quantity does a shuffle of $1, \dots, p - 1$ not change, and what do the products do to it?
+++ hint
$1 \cdot 2 \cdots (p - 1) \equiv -1 \pmod p$. This is Wilson's theorem.
+++
None of the products is $0$. If they were all different, they would be the classes $1, \dots, p - 1$ in some order, and their product would be $(p - 1)! \equiv -1$. But the product of all products is $(p-1)! \cdot (p-1)! \equiv (-1)^2 = 1$. As $p$ is odd, $1 \not\equiv -1$. So two of them are equal.
:::

:::write points-of-a-conic proof | The points of a conic, up to a multiple of $p$
Let $p$ be an odd prime, $a, b, c$ integers, and let $p$ not divide $a$. Let $N$ be the number of pairs $(x, y)$ of classes with $y^2 = ax^2 + bx + c$ modulo $p$. Show that $N \equiv 1 \pmod p$ if $a$ is not a square modulo $p$, and $N \equiv -1 \pmod p$ if it is.
+++ hint
For a given $x$ the number of $y$ is $1 + (ax^2 + bx + c)^{(p-1)/2}$ modulo $p$. Why?
+++
Let $u$ be a class. If $u = 0$, there is one $y$ with $y^2 = u$. If $u \ne 0$ is a square, there are two, and $u^{(p-1)/2} = 1$. If $u$ is not a square, there is none, and $u^{(p-1)/2} = -1$. So the number is $1 + u^{(p-1)/2}$ modulo $p$ in every case.

Add this over all $x$ with $u = ax^2 + bx + c$. The ones add up to $p \equiv 0$. The polynomial $(ax^2 + bx + c)^{(p-1)/2}$ has the degree $p - 1$ and the leading coefficient $a^{(p-1)/2}$. So its values add up to $-a^{(p-1)/2}$. Therefore $N \equiv -a^{(p-1)/2} \pmod p$, and this is $-1$ if $a$ is a square and $1$ if not.
:::
