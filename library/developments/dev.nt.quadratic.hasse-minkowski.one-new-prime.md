---
id: dev.nt.quadratic.hasse-minkowski.one-new-prime
title: What changes with four unknowns?
status: draft
commission: the reading "what-changes-with-four" of the inquiry "hasse" in docs/proposals/levels, asked for in issue 1582
checks: dev.nt.quadratic.hasse-minkowski.one-new-prime/checks/
mathematics: dev.nt.quadratic.hasse-minkowski.one-new-prime/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes:
  - {atom: nt.quadratic.product, capability: apply}
  - {atom: nt.quadratic.ternary, capability: apply}
---

We once looked for an equation that fails at the prime $3$ and nowhere else, and we [looked in vain](/read/dev.nt.quadratic.product.never-alone). Here it is:
$$x^2 + y^2 = 3z^2 + 21w^2 .$$
It has only the solution zero in $\mathbb{Q}_3$. In the real numbers and in $\mathbb{Q}_p$ for every prime $p \ne 3$ it has [others][^others]. How can this be? The equations of that time had three unknowns. This one has four.

[^others]: For $p \ge 5$ one takes $w = 0$. The equation $x^2 + y^2 = 3z^2$ fails only at $2$ and at $3$. In $\mathbb{Q}_2$ one takes $z = 2$, $w = 1$ and $y = 0$. Then $x^2 = 33$, and $33$ is a square there, because it leaves the remainder $1$ modulo $8$.

:::pause
Why does it fail at $3$? *Hint:* suppose that there is a solution in $3$-adic integers that are not all divisible by $3$.
+++
Modulo $3$ we get $x^2 + y^2 = 0$. As $-1$ is not a square modulo $3$, both $x$ and $y$ are divisible by $3$. So $9$ divides $3z^2 + 21w^2$, and $3$ divides $z^2 + 7w^2$. Modulo $3$ this is $z^2 + w^2$. So $z$ and $w$ are divisible by $3$ too. This we have excluded.
:::

So the law of even numbers is lost. It said that such an equation with *three* unknowns fails at an even number of places. With this law we have proved a part of [Legendre's theorem](/read/dev.nt.quadratic.ternary.down-and-up): if there is a solution at every place, there is one in fractions. (By a solution we always mean one other than zero.) Is this lost as well?

Take for example
$$x^2 + y^2 = 3z^2 + 7w^2 .$$
It has a solution at every place. Perhaps you see one in integers too. Act for a while as if you had not seen it, since we want to find a way that always works.

:::write guess line
We know everything about three unknowns. How could one use this for four?
:::

## Cut it in two

The equation has two halves, and each has two unknowns. Suppose that somebody tells us a number $t \ne 0$ that both halves can take:
$$x^2 + y^2 = t , \qquad 3z^2 + 7w^2 = t .$$
Then we are done. And whether one half can take the value $t$ is a question with *three* unknowns.

:::atom nt.quadratic.representing | When a half takes a value
Let $K$ be a field with $1 + 1 \ne 0$, and let $a, b, t \ne 0$ be in $K$. There are $x$ and $y$ in $K$ with $ax^2 + by^2 = t$ if and only if the equation $ax^2 + by^2 = ts^2$ has a solution $(x, y, s)$ other than zero in $K$.
:::

:::pause
One direction is clear. For the other one, divide by $s$. But what if $s = 0$?
+++
If there are $x$ and $y$ with the value $t$, take $s = 1$. Conversely let $(x, y, s)$ be a solution other than zero. If $s \ne 0$, then $\frac xs$ and $\frac ys$ have the value $t$.

If $s = 0$, then $ax^2 = -by^2$, and neither $x$ nor $y$ is $0$. So $b = -ac^2$ with $c = \frac xy \ne 0$. For all $u$ and $v$ in $K$ we get
$$au^2 + bv^2 = a\,(u - cv)(u + cv) .$$
Now the two brackets can be prescribed. Choose $u$ and $v$ such that $u - cv = 1$ and $u + cv = \frac ta$. This is possible, because $2c \ne 0$. So the half takes the value $t$. In this case it takes *every* value.
:::

So we look for a single fraction $t \ne 0$, such that the two equations
$$x^2 + y^2 = ts^2 , \qquad 3z^2 + 7w^2 = ts^2$$
both have solutions at every place. Then by Legendre's theorem both have solutions in fractions. So both halves take the value $t$, and the whole equation is solved.

At every single place there is such a number. If both halves have a common value other than $0$, take this one. If they only meet in the value $0$, one of them is $0$ without all its unknowns being $0$. Then it takes every value, and also one that the other half has.

But at each place it is another number. We need [one number for all places](/read/dev.nt.places.approximation.who-pays).

## What each place demands

If $t$ is suitable at a place, then $t$ times a square is suitable too. So at each place only the class of $t$ modulo squares matters. In the real numbers $t$ has to be positive. For an odd prime $p$ other than $3$ and $7$ nothing is demanded, as long as $p$ does not divide $t$: all coefficients are units, and then an equation with three unknowns [does not fail](/read/dev.nt.quadratic.formulas.every-second-number). Three primes are left.

:::pause
What is demanded at $3$, and what at $7$? *Hint:* neither modulo $3$ nor modulo $7$ is $-1$ a square. So $x^2 + y^2$ is not divisible by the prime if one of $x$ and $y$ is a unit and the other one is an integer there. Hence a value other than $0$ always contains the prime an even number of times.
+++
At $3$: we may multiply $t$ by a square, and suppose that $3$ does not divide $t$. If $t = 3z^2 + 7w^2$, then $z$ and $w$ are $3$-adic integers, because the two terms contain $3$ an odd and an even number of times and [cannot cancel each other](/atom/nt.padic.ultrametric). Modulo $3$ the value is $7w^2$, that is, $w^2$. So $t$ is $1$ times a square. And $1$ is suitable, since $1 = 1^2 + 0^2$, and $7$ is a square in $\mathbb{Q}_3$.

At $7$ in the same way $t$ leaves the remainder $3z^2$ modulo $7$. So $t$ is $3$ times a square. And $3$ is suitable, because $x^2 + y^2 = 3s^2$ has only units as coefficients.
:::

At $2$ one looks at [remainders modulo $4$ and $8$][^attwo]. The number $t$ has to be $2u$ times a square, where $u$ is a unit with the remainder $1$ modulo $4$. All these are suitable.

[^attwo]: Multiply by a power of $2$ until $x$ and $y$ are $2$-adic integers and not both are even. If one is odd, $x^2 + y^2$ leaves the remainder $1$ modulo $4$. If both are, it leaves the remainder $2$ modulo $8$. For $3z^2 + 7w^2$ the remainders are $3$ modulo $4$, and again $2$ modulo $8$. So only the second case is common. Up to squares it consists of $2 = 1 + 1$ and $10 = 1 + 9$. And $10 = 3 + 7$, while $34 = 27 + 7$ is $2$ times a square.

Now collect all demands for the number $t$. It is to be positive. It is to be $2u$ at $2$, with $u$ as above, $1$ at $3$, and $3$ at $7$, each time up to a square of that field.

The first idea is to use no other prime. Up to squares the only positive numbers made of $2$, $3$ and $7$ are $1$, $2$, $3$, $6$, $7$, $14$, $21$ and $42$.

:::pause
Is one of them suitable?
+++
No. At $2$ the prime $2$ has to occur an odd number of times. At $3$ the prime $3$ has to occur an even number of times, and at $7$ so does the prime $7$. So only $2$ remains. But $2$ is not a square modulo $3$.
:::

## One new prime

So we need a new prime $\ell$. Put $t = 2\ell$. The demands become demands on the remainders of $\ell$:

- At $2$: $\ell$ leaves the remainder $1$ modulo $4$.
- At $3$: $2\ell$ is a square modulo $3$. So $\ell$ leaves the remainder $2$.
- At $7$: $2\ell$ is $3$ times a square modulo $7$. As $2 = 3^2 - 7$ is a square there and $3$ is not, $\ell$ is not a square. So $\ell$ leaves the remainder $3$, $5$ or $6$.

By the [Chinese remainder theorem](/read/dev.nt.division.linear-congruence.what-remainders-keep) such remainders modulo $4$, $3$ and $7$ can be put together. They become classes of remainders modulo $84$. The first prime that fits is $\ell = 5$.

But with the new prime there is a new place at which something may go wrong. At $\ell$ the number $t$ is no longer a unit. We have fulfilled the demands at $\infty$, $2$, $3$ and $7$, and at the other places there were none. [What about $\ell$?][^places]

[^places]: ![places]
  The two equations with $t = 10$. A full dot stands where we know that the equation does not fail.

:::pause
Why does neither of the two equations fail at $\ell$? You need not calculate.
+++
Each of the two equations has *three* unknowns. So it fails at an even number of places. We know that it does not fail at any place other than $\ell$. If it failed at $\ell$, the number would be $1$.
:::

The law of even numbers is false for the whole equation. But it holds for its halves, and there it gives us the last place for nothing. So $t = 10$ is suitable at every place. By Legendre's theorem both halves take the value $10$ in fractions, and now one may look:
$$3^2 + 1^2 = 10 = 3 \cdot 1^2 + 7 \cdot 1^2 .$$

::drills meeting-point

::live nt-quadratic/meet

## The theorem

Was it luck that there was a prime with the right remainders? No. A theorem of Dirichlet says that [each class of remainders that are prime to the modulus contains a prime](/atom/nt.analytic.dirichlet), and even infinitely many. [Its proof](/atom/nt.analytic.dirichlet.proof) looks at all primes at once, with infinite series. With this theorem our way works for all equations with four unknowns.

:::atom nt.quadratic.hasse-minkowski | The theorem of Hasse and Minkowski
Let $n \ge 2$, and let $a_1, \dots, a_n$ be fractions other than $0$. The equation
$$a_1x_1^2 + \dots + a_nx_n^2 = 0$$
has a solution other than zero in fractions if and only if it has one in the real numbers and in $\mathbb{Q}_p$ for every prime $p$.
:::

Every [equation of degree two whose terms all have the degree two][^mixed] can be brought into this form.

[^mixed]: Mixed terms can be removed by completing squares. For example $x^2 + xy = \left(x + \frac y2\right)^2 - \left(\frac y2\right)^2$. If then one of the coefficients is $0$, there is a solution at once.

For $n = 2$ the theorem says that a fraction is a square if it is one at every place. This is clear, since a square at $p$ contains $p$ an even number of times. For $n = 3$ it is Legendre's theorem.

:::write whole-proof proof | Four unknowns
Prove the theorem for $n = 4$. That is, let $a$, $b$, $c$, $d$ be integers other than $0$, and suppose that $ax^2 + by^2 = cz^2 + dw^2$ has a solution other than zero at every place. Show that it has one in fractions. You may use Dirichlet's theorem, Legendre's theorem and the law of even numbers. And you may use that at each place there is a number other than $0$ that both halves take.
+++ hint
Let $S$ consist of $\infty$, $2$ and all primes that divide one of the coefficients. For each $v$ in $S$ let $t_v$ be a common value of the two halves. Look for $t = \ell m$, where $m$ has the right sign and contains each prime of $S$ as often as $t_p$ does.
+++ hint
A $p$-adic unit that leaves the remainder $1$ modulo $p$, or modulo $8$ if $p = 2$, is a square in $\mathbb{Q}_p$.
+++
Let $S$ and $t_v$ be as in the hint. Let $m = \pm\prod p^{k_p}$, where $p$ runs through the primes in $S$, and $k_p$ says how often $p$ is contained in $t_p$. Choose the sign of $t_\infty$. For each prime $p$ in $S$ the number $\frac{t_p}m$ is a unit in $\mathbb{Q}_p$. By the Chinese remainder theorem there is an integer that leaves the same remainder as $\frac{t_p}m$ modulo $p$ for the odd $p$ in $S$, and modulo $8$ for $p = 2$. It is prime to the product of these moduli. So by Dirichlet's theorem there is a positive prime $\ell$ with these remainders that does not lie in $S$.

Let $t = \ell m$. For every prime $p$ in $S$ the quotient $\frac t{t_p}$ leaves the remainder $1$ modulo $p$, or modulo $8$. So it is a square in $\mathbb{Q}_p$. In the real numbers $t$ and $t_\infty$ have the same sign. So at each place in $S$ both halves take the value $t$, and the two equations
$$ax^2 + by^2 = ts^2, \qquad cz^2 + dw^2 = ts^2$$
do not fail there. At a prime outside $S$ and other than $\ell$ they do not fail either, because this prime is odd and all coefficients are units. So each of them can fail only at $\ell$. The number of places at which it fails is even. So it fails nowhere. By Legendre's theorem both have a solution other than zero in fractions, and so both halves take the value $t$ in fractions. If $ax^2 + by^2 = t = cz^2 + dw^2$, then not all unknowns are $0$, since $t \ne 0$.
:::

:::note
*Where reciprocity hides.* The law of even numbers is quadratic reciprocity in another form. So this proof needs both: Dirichlet, to find the new prime, and reciprocity, to be allowed to forget it.
:::

## Five and more

With five unknowns one goes on in the same way, but now without a new prime. Let $ax^2 + by^2 = g$, where $g$ is a sum of at least three such terms. At each place in $S$ there are $x$ and $y$ for which $ax^2 + by^2$ is a suitable value. One takes fractions that are [near to these numbers at all places in $S$](/atom/nt.places.approximation). Then the value $t$ changes only by a factor near $1$, and such a factor is a square. So $t$ is suitable at $S$. And outside of $S$ nothing can happen: $g = 0$ has at least three terms with units as coefficients, so it has a solution there, and $g$ takes every value. So $ts^2 = g$ is an equation with one unknown less, and it has a solution at every place.

And how often does an equation with many unknowns fail? Over $\mathbb{Q}_p$ there is little room.

:::atom nt.quadratic.local | More unknowns, fewer failures
Let $p$ be a prime, and let all coefficients be numbers in $\mathbb{Q}_p$ other than $0$.

If the product $abcd$ is not a square in $\mathbb{Q}_p$, then $ax^2 + by^2 + cz^2 + dw^2 = 0$ has a solution other than zero in $\mathbb{Q}_p$.

An equation $a_1x_1^2 + \dots + a_nx_n^2 = 0$ with $n \ge 5$ always has one.
:::

[The proof](/atom/nt.quadratic.local.proof) counts the numbers that a form reaches, up to squares. Together with the theorem this gives something that one can hardly believe at first: *for five or more unknowns the primes never forbid anything.* If not all coefficients have the same sign, there is a solution in integers. For example there are integers, not all $0$, with $3x^2 + 5y^2 + 7z^2 + 1001u^2 = 2027w^2$, and we know this without having seen them.

:::pause
The equation $x^2 + y^2 = 3z^2 + 21w^2$ fails at $3$. Check that this agrees with the box. Why can the equation not fail at $2$ or at $7$?
+++
Bring all to one side. The product of the coefficients is $1 \cdot 1 \cdot (-3) \cdot (-21) = 63 = 3^2 \cdot 7$. In $\mathbb{Q}_3$ this is a square, because $7$ leaves the remainder $1$ modulo $3$. At $2$ it is not a square, since $7$ does not leave the remainder $1$ modulo $8$. At $7$ it is not a square, since it contains the $7$ once.
:::

::drills how-many

:::recall guess
Did you want to cut the equation, or to remove one unknown? Where does your idea need a new prime?
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- With four unknowns an equation can fail at a single place. With five or more it can fail only in the real numbers.
- For equations $a_1x_1^2 + \dots + a_nx_n^2 = 0$ with fractions $a_i \ne 0$ and $n \ge 2$, solutions other than zero at every place still guarantee one in fractions.
- To solve $g = h$, look for a value that both sides take. This cuts one hard question into two easier ones.
- A new prime can fulfil demands on remainders. For three unknowns it does no harm at its own place, if all other places are in order.
:::

## Problems

::problem x.nt.quadratic.four-variables

:::write three-squares proof | Three squares
Let $n$ be a positive integer. Show that $n$ is a sum of three squares of fractions if and only if $n$ is *not* of the form $4^k(8m + 7)$ with integers $k, m \ge 0$.
+++ hint
At which places can $x^2 + y^2 + z^2 = nw^2$ fail? Use the box on four unknowns.
+++ hint
For $n = 8m + 7$, look at the equation modulo $8$.
+++
If $x^2 + y^2 + z^2 = nw^2$ has a solution other than zero in fractions, then $w \ne 0$, and one can divide by $w^2$. So $n$ is a sum of three squares of fractions if and only if this equation has a solution other than zero in fractions. By the theorem this is so if and only if it fails at no place.

In the real numbers it does not fail, as $n > 0$. Let $p$ be an odd prime. The equation $x^2 + y^2 + z^2 = 0$ has only units as coefficients, so it does not fail at $p$, and one takes $w = 0$. So only the prime $2$ remains.

The product of the coefficients is $-n$. If $-n$ is not a square in $\mathbb{Q}_2$, the equation does not fail at $2$. And $-n$ is a square there exactly if $n = 4^ku$ with an odd $u$ such that $-u$ leaves the remainder $1$ modulo $8$, that is, $n = 4^k(8m + 7)$.

In this case the equation does fail. Since $4^k$ is a square, we may take $n = 8m + 7$. Suppose that there is a solution in $2$-adic integers that are not all even. Modulo $8$ it says that $x^2 + y^2 + z^2 + w^2$ is divisible by $8$. The square of an odd number leaves the remainder $1$ modulo $8$, and that of an even one $0$ or $4$. As the sum is divisible by $4$, the number of the odd ones is $4$. But then the sum leaves the remainder $4$ modulo $8$, a contradiction.
:::

If a positive integer is a sum of three squares of fractions, it is even a sum of three squares of *integers*. This needs one more idea, [a line through a sphere](/read/dev.nt.squares.three.a-line-through-a-sphere).
