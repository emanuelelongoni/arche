---
id: dev.mod.grid.solve.a-hidden-half
title: What prevents a system from having a solution in whole numbers?
status: draft
commission: the reading "when-whole-numbers-solve-system" of the inquiry "pid-modules" in docs/proposals/levels/designs/pid-modules.yaml
mathematics: dev.mod.grid.solve.a-hidden-half/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

Look for whole numbers $x, y, z$ with

$$\begin{aligned} x + 2y + 3z &= 1 , \\ 3x + 2y + z &= 1 . \end{aligned}$$

In fractions there are many solutions, for example $0, \frac12, 0$. So the two equations do not contradict each other. Perhaps something goes wrong with divisibility? Try a few numbers as moduli. Modulo $2$ there is the solution $1, 0, 0$. Modulo $5$ there is $0, 3, 0$, for $2 \cdot 3 = 6$ is $1$ modulo $5$. In the same way $2$ has an inverse modulo every odd prime number, and it solves the system in the place of $\frac12$. So there is a solution modulo every prime number.

:::write guess line
Is there a solution in whole numbers?
:::

## A combination asks for a half

Add the two equations:

$$4x + 4y + 4z = 2 .$$

So $x + y + z$ would have to be $\frac12$. There is no solution.

[What did we do?][^did] We took a quarter of the first equation and a quarter of the second. On the left all coefficients became whole again. On the right they did not. *A combination of the equations, with fractions as coefficients, asks whole numbers to make a number that is not whole.*

[^did]: ![did]
  The coefficients of the two equations, and a quarter of their sum.

Write the system as $Ax = b$, with $m$ equations, and let $u$ be a row of $m$ fractions. Let us call $u$ a *certificate* if all entries of $uA$ are whole and $ub$ is not. If there is a certificate, there is no solution $x$ in whole numbers, for otherwise $ub = (uA)x$ would be whole. Whoever finds one can convince everybody else in one line.

:::pause
Find certificates for the equation $6x + 10y = 7$, and for the system $x + y = 1$, $x + y = 2$.
+++
For the first take $u = \frac12$. It gives $3x + 5y = \frac72$. In the second the difference of the equations says $0 = 1$, so there is no solution in fractions either. Half of this difference, $u = (-\frac12, \frac12)$, says $0 = \frac12$, and this is a certificate.
:::

The second example shows that the [contradiction $0 = 1$](/read/dev.lin.systems.obstruction.no-solution), which is the only obstacle over a field, is among our certificates too, if one takes a fraction of it.

Now the question. A hundred equations have no solution in whole numbers. Must there be a certificate? Or can a system fail for a reason that no combination shows?

## One unknown in each equation

If each equation has at most one unknown, and no two have the same, nothing is hidden. The equation $a_iy_i = c_i$ with $a_i \ne 0$ has a whole solution exactly if $a_i$ divides $c_i$, and otherwise $\frac1{a_i}$ is a certificate. The equation $0 = c_i$ is true or false.

And every system can be brought to this form. [There are integer matrices $P$ and $Q$][^smith], both with integer inverses, such that $D = PAQ$ is diagonal. Put $x = Qy$ and multiply the system by $P$:

$$Ax = b \quad\text{becomes}\quad Dy = c \ \text{ with } c = Pb .$$

As $Q$ and $Q^{-1}$ have whole entries, $x$ is whole exactly if $y$ is.

[^smith]: And one can choose them such that each entry of the diagonal divides the next. [How far does elimination get if it may not divide?](/read/dev.mod.grid.diagonal.six-ten-fifteen)

:::pause
Suppose that $a_i \ne 0$ does not divide $c_i$. Where is the certificate for the *old* system? Let $p_i$ be the $i$-th row of $P$, and look at $p_iA$.
+++
From $PA = DQ^{-1}$ we see that $p_iA$ is $a_i$ times the $i$-th row of $Q^{-1}$. So $u = \frac1{a_i}p_i$ has $uA$ whole, and $ub = \frac1{a_i}p_ib = \frac{c_i}{a_i}$ is not whole.
:::

So the certificate was there all the time. *It is a row of the matrix that did the elimination, divided by the number that could not be divided out.*

If a row of $D$ is $0$ and $c_i \ne 0$, then $p_iA = 0$ and $p_ib = c_i$. This is a contradiction already in fractions, and $\frac1{2c_i}p_i$ turns it into $0 = \frac12$. In all other cases every equation can be solved.

Nothing in this was special to the integers, except that some number, here $2$, is neither $0$ nor a unit. So let $R$ be a [principal ideal domain][^pid] that is not a field, and let $K$ be its field of fractions.

[^pid]: An integral domain in which every ideal has one generator, for example the integers or the polynomials in one variable over a field. In place of $\frac12$ one takes $\frac1q$ with some $q$ in $R$ that is neither $0$ nor a unit.

:::atom mod.grid.certificate | The only obstacle
Let $R$ be a principal ideal domain that is not a field, and $K$ its field of fractions. Let $A$ be an $m \times n$ matrix over $R$ and $b$ in $R^m$. The system $Ax = b$ has a solution $x$ in $R^n$ if and only if $ub$ lies in $R$ for every row $u$ in $K^m$ for which all entries of $uA$ lie in $R$.
:::

:::pause
Why must fields be excluded?
+++
Over a field nothing fails to lie in $R = K$. The condition says nothing there, although a system may have no solution. For a field one needs the old theorem: $ub = 0$ whenever $uA = 0$.
:::

Take the matrix of the beginning, and let the right side be $(p, q)$. Which points $(p, q)$ are reached by $Ax$ with whole $x$? The certificate $(\frac14, \frac14)$ says that $4$ must divide $p + q$. [And this is enough][^lines].

[^lines]: ![lines]
  The points $(p, q)$ that are reached lie on every fourth of the slanting lines. The ringed point is $(1, 1)$. Because $a_1 = 1$ and $a_2 = 4$, one equation can always be solved and the other asks for divisibility by $4$. So one point in four is reached, and one point in four has $4 \mid p + q$.

::live mod-grid/reach

::drills certificates

## All moduli together

Whoever has a whole solution has one modulo every $N$. In the beginning the primes did not see that there is none. Do all numbers $N$ together see it?

:::pause
Let $u$ be a certificate, and let $N \ge 1$ be a common denominator of its entries, so that $Nu$ is whole. Show that $Ax \equiv b$ has no solution modulo $N$.
+++
Suppose that $Ax = b + Nw$ with whole $x$ and $w$. Multiply by $u$. Then $(uA)x = ub + (Nu)w$. The left side and $(Nu)w$ are whole, so $ub$ is whole, and $u$ is no certificate.
:::

So a certificate is at the same time a modulus. We only have to put the two steps together. If there is no whole solution, there is a certificate, and its denominator is a modulus for which there is no solution either.

:::atom mod.pid.solve-integers | Solve modulo every number
Let $A$ be an $m \times n$ matrix of integers and $b$ in $\mathbb{Z}^m$. The system $Ax = b$ has a solution in integers if and only if it has one modulo $N$ for every $N \ge 1$.
:::

[Two other proofs are known][^others]. For us the certificate has done the work.

[^others]: One solves the diagonal system modulo a suitable $N$. The other looks at $\mathbb{Z}^m$ modulo the reached points and finds a homomorphism to $\mathbb{Q}/\mathbb{Z}$ that does not vanish at $b$. Fractions that stand for its values at the unit vectors are the entries of a certificate. [The two compared](/atom/mod.pid.solve-integers.comparison)

But one has to ask all numbers, and not only the primes. The equation $4x = 2$ has a solution modulo $2$, where it says $0 = 0$, and modulo every odd prime. Modulo $4$ it says $0 = 2$. In the system at the beginning the same equation was hidden.

:::atom mod.pid.false-primes | Are the prime numbers enough?
Suppose that an integer system $Ax = b$ has a solution modulo every prime number. Then it has a solution in integers.
:::

This is false, as we have seen twice.

## One modulus is enough

Nobody can test all $N$. Which one should one try? Let the system have a solution in fractions, and let $A \ne 0$. Then all rows of $D$ that are $0$ give true equations $0 = 0$. The others are $a_iy_i = c_i$ with $i \le r$, and each $a_i$ divides the next.

:::pause
Suppose that $Ax \equiv b$ has a solution modulo the *last* entry $a_r$. Why has $Ax = b$ a whole solution?
+++
Then $Dy \equiv c$ has a solution modulo $a_r$. So $a_r$ divides $a_iy_i - c_i$, and since $a_i$ divides $a_r$, it divides $a_iy_i - c_i$ too, and so $c_i$. This holds for each $i \le r$. So each equation can be solved.
:::

:::atom mod.grid.certificate | The last entry decides
Let $A \ne 0$ be a matrix and $b$ a column over a principal ideal domain $R$, and suppose that $Ax = b$ has a solution with entries in the field of fractions. Let $a_1, \dots, a_r$ be the entries other than $0$ of a diagonal form of $A$ in which each entry divides the next. If some $x$ over $R$ makes all entries of $Ax - b$ divisible by $a_r$, then $Ax = b$ has a solution over $R$.
:::

For the system at the beginning $a_r = 4$. So one look at it modulo $4$ would have been enough, whatever the right side. Here is your own right side again, now with the moduli that see the obstacle.

::live mod-grid/reach show=moduli

::drills moduli

:::recall guess
A solution in fractions and one modulo every prime are not enough, even together. Among the moduli the $4$ was missing.
:::

:::note
*Equations of higher degree.* For these one often asks for solutions in fractions, and tests the real numbers and, for every prime number $p$, the $p$-adic numbers. For one equation of degree two in which all terms have the degree two this decides whether there is a solution other than $0$. [For some equations of higher degree it does not.](/read/dev.nt.places.quartic.one-sign-too-many)
:::

:::write whole-proof proof | From no solution to a modulus
Let $A$ be an integer matrix with $m$ rows, and let $b$ be a column of $m$ integers. You may use that $D = PAQ$ is diagonal for some integer matrices $P$ and $Q$ with integer inverses. Suppose that $Ax = b$ has no solution in integers. Prove without looking back:

(a) There is a row $u$ of fractions such that $uA$ is whole and $ub$ is not.

(b) There is an $N \ge 1$ such that $Ax \equiv b$ has no solution modulo $N$.
+++ hint
(a) Which equation of $Dy = Pb$ cannot be solved? Take the row of $P$ that belongs to it. (b) What is the denominator of $u$ good for?
+++
(a) Put $c = Pb$. If $Dy = c$ had an integer solution $y$, then $x = Qy$ would solve $Ax = b$. So one of the equations of $Dy = c$ has no solution. Let it be the $i$-th, and let $p_i$ be the $i$-th row of $P$. We have $PA = DQ^{-1}$. If the $i$-th row of $D$ has an entry $a_i \ne 0$ on the diagonal, then $a_i$ does not divide $c_i$. Take $u = \frac1{a_i}p_i$. Then $uA$ is the $i$-th row of $Q^{-1}$, which is whole, and $ub = \frac{c_i}{a_i}$ is not. If the $i$-th row of $D$ is $0$, then $p_iA = 0$ and $c_i \ne 0$. Take $u = \frac1{2c_i}p_i$. Then $uA = 0$ and $ub = \frac12$.

(b) Let $N \ge 1$ be a common denominator of the entries of $u$. If $Ax = b + Nw$ with whole $x$ and $w$, then $ub = (uA)x - (Nu)w$ would be whole. So there is no solution modulo $N$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To show that a system has no whole solution, look for fractions of the equations that make the left side whole and the right side not.
- Such a certificate always exists, if there is no whole solution. One finds it in a row of the elimination, divided by a suitable number.
- The denominator of a certificate is a modulus that sees the obstacle.
- A solution modulo every prime is not enough. If there is a solution in fractions and the matrix is not $0$, the last entry other than $0$ of the diagonal form is a modulus that decides.
:::

## Problems

:::write in-a-circle proof | Neighbours in a circle
Let $n \ge 3$ people sit in a circle. Each thinks of a whole number. Then for each two neighbours the sum of their numbers is told to you: $s_1$ for the first and the second person, $s_2$ for the second and the third, and so on, and $s_n$ for the last and the first.

(a) For $n = 3$ which triples $s_1, s_2, s_3$ of whole numbers are possible? Give a certificate for the others.

(b) Do the same for all $n \ge 3$. When can you find out the numbers?
+++ hint
In (b) treat odd and even $n$ separately. Add the sums with alternating signs.
+++
(a) The sum of all three is twice the sum of the numbers. So $s_1 + s_2 + s_3$ must be even, and otherwise $u = (\frac12, \frac12, \frac12)$ is a certificate, for $uA = (1, 1, 1)$. If it is even, then $x_1 = \frac12(s_1 - s_2 + s_3)$ is whole, and so are $x_2 = s_1 - x_1$ and $x_3 = s_3 - x_1$. Their sum is $s_2$.

(b) From $x_1$ all others follow: $x_2 = s_1 - x_1$, $x_3 = s_2 - s_1 + x_1$, and so on. The last condition is $x_n + x_1 = s_n$.

For odd $n$ it says $2x_1 = s_1 - s_2 + s_3 - \dots + s_n$. The right side is even exactly if the sum of all $s_i$ is. So the sum must be even, and then there is exactly one solution. The certificate is $(\frac12, \dots, \frac12)$.

For even $n$ we get $x_n = s_{n-1} - s_{n-2} + \dots + s_1 - x_1$, and $x_1$ drops out. The condition is $s_1 - s_2 + s_3 - \dots - s_n = 0$. If it holds, $x_1$ can be any whole number, and you never find out the numbers. If it does not hold, there is no solution in fractions either. A certificate is $\frac1{2e}(1, -1, 1, \dots, -1)$, where $e$ is the alternating sum.
:::

:::write count-modulo proof | Count the solutions modulo $N$
Let $A$ be an $m \times n$ matrix of integers, and let $a_1, \dots, a_r$ be the entries other than $0$ of its diagonal form, each a divisor of the next.

(a) Let $N \ge 1$. How many $x$ in $(\mathbb{Z}/N)^n$ satisfy $Ax = 0$?

(b) How many are there for $A = \begin{pmatrix} 1 & 2 & 3 \\ 3 & 2 & 1 \end{pmatrix}$ and $N = 1, 2, \dots, 8$?
+++ hint
(a) $P$ and $Q$ stay invertible modulo $N$. How many solutions has $ay = 0$ in $\mathbb{Z}/N$?
+++
(a) Modulo $N$ the matrices $P$ and $Q$ still have inverses. So $x = Qy$ gives a bijection between the solutions $y$ of $Dy = 0$ and the solutions $x$ of $Ax = 0$. The equation $a_iy_i = 0$ in $\mathbb{Z}/N$ says that $\frac N{\gcd(N, a_i)}$ divides $y_i$, so it has $\gcd(N, a_i)$ solutions. The other $n - r$ unknowns are free. This gives
$$N^{n-r} \cdot \gcd(N, a_1) \cdots \gcd(N, a_r) .$$

(b) Here $a_1 = 1$, $a_2 = 4$ and $n - r = 1$. So there are $N \cdot \gcd(N, 4)$ solutions: $1, 4, 3, 16, 5, 12, 7, 32$.
:::

:::write no-smaller-modulus proof | Is a smaller modulus enough?
Let $A \ne 0$ be an integer matrix. Let $a_r$ be the last entry other than $0$ of its diagonal form in which each entry divides the next, and suppose that $a_r > 1$. Let $d$ be a divisor of $a_r$ with $1 \le d < a_r$. Find a column $b$ of integers such that $Ax = b$ has a solution in fractions and one modulo $d$, but none in integers.
+++
Let $e$ be the column with $1$ in place $r$ and $0$ elsewhere, and take $b = P^{-1}(d\,e)$. The system $Ax = b$ becomes $Dy = d\,e$. The $r$-th equation is $a_ry_r = d$, and all others can be solved by $0$. So $y_r = \frac d{a_r}$ gives a solution in fractions, but $a_r$ does not divide $d$. Modulo $d$ the column $d\,e$ is $0$, and $y = 0$ is a solution. So no proper divisor of $a_r$ can do its work for all right sides.
:::
