---
id: dev.nt.quadratic.ternary.down-and-up
title: Is a solution at every place enough for three unknowns?
status: draft
commission: the reading "local-solutions-fit-together" of the inquiry "hasse" in docs/proposals/levels, asked for in issue 1582
checks: dev.nt.quadratic.ternary.down-and-up/checks/
mathematics: dev.nt.quadratic.ternary.down-and-up/mathematics.yaml
raised: 2026-12-27
assumes:
  - {atom: nt.quadratic.formulas, capability: apply}
  - {atom: nt.quadratic.product, capability: apply}
---

Here are two equations that look like twins:
$$z^2 = 46x^2 + 59y^2 , \qquad z^2 = 46x^2 + 61y^2 .$$
We look for integers, not all $0$. With $x$ and $y$ from $0$ to $4$ you will find nothing for either of them. For the first one you only have to go one step further: $46 \cdot 1 + 59 \cdot 25 = 1521 = 39^2$. For the second one you may go on as long as you like. There is no solution other than zero.

For the second we know how to prove this. The equation fails at the primes $2$ and $23$. For example $61$ leaves the remainder $15$ modulo $23$, and this is not a square there. The first equation has solutions other than zero [at every place][^place].

[^place]: That is, in the real numbers and in $\mathbb{Q}_p$ for every prime $p$. A solution other than zero in fractions is a solution at every place. So if the equation [fails at one place](/read/dev.nt.quadratic.formulas.every-second-number), then only zero is left in fractions, and also in integers.

:::write guess line
Was it luck that the first one has a solution in integers? Or *must* there be one, if no place forbids it? How would you make one integer solution from infinitely many local ones?
:::

## Gluing does not help

There is an obvious plan. For each prime we have a solution in $\mathbb{Q}_p$. Take its last digits. By the [Chinese remainder theorem](/read/dev.nt.division.linear-congruence.what-remainders-keep) we can find integers $x$, $y$ and $z$ that have these digits for several primes at once. Then $z^2 - 46x^2 - 59y^2$ is divisible by a large number $m$.

:::pause
Take larger and larger $m$. Why does this not give a solution?
+++
A number that is divisible by $m$ need not be $0$. It would have to be, if its absolute value were smaller than $m$. But the remainder theorem gives numbers $x$, $y$ and $z$ of about the size of $m$, and then the value can be about as large as $m^2$. If one takes a larger $m$, one gets other integers, and nothing makes them settle.
:::

The local solutions have [nothing to do with each other](/read/dev.nt.places.approximation.who-pays). At finitely many places one fraction can be close to them, but close is not equal. We need another idea. It takes very little from the local solutions, and the rest is arithmetic with small numbers.

## One step down

Take any fractions $a$ and $b$, but not $0$. We may suppose that they are integers [without square factors][^squarefree]. That is, no square of a prime divides them. Let $|a| \le |b|$, otherwise exchange them.

[^squarefree]: Multiply $a$ by the square of its denominator. Then take out squares and put them into $x$. Do the same with $b$ and $y$. This changes the solutions, but not whether there is one other than zero.

:::pause
Suppose that the equation does not fail at the prime $p$, and that $p$ divides $b$. Why is $a$ a square modulo $p$? *Hint:* take a solution in $p$-adic integers that are not all divisible by $p$.
+++
Modulo $p$ we have $z^2 = ax^2$. If $p$ does not divide $x$, then $a$ is the square of $\frac zx$ modulo $p$. If $p$ divides $x$, then it divides $z$. So $p^2$ divides $by^2$. As $p^2$ does not divide $b$, also $y$ is divisible by $p$. This we have excluded.
:::

So $a$ is a square modulo every prime factor of $b$. These primes are all different. So by the Chinese remainder theorem $a$ is a square modulo $b$. If we add a multiple of $b$ to the square root, we get an integer $t$ with
$$t^2 - a = b\,b' , \qquad |t| \le \tfrac{|b|}2 .$$
For the first twin this is $20^2 - 46 = 354 = 59 \cdot 6$. Now everything depends on one look: *the left side is a number of the form $z^2 - ax^2$.* If $a$ is not a square, the numbers of this form other than $0$ [form a group](/read/dev.nt.quadratic.formulas.every-second-number). We know this at a place, and the calculation is the same over the fractions. Then $b' \ne 0$, and $b$ lies in this group exactly if $b'$ does. If $a$ is a square at some place, both equations have solutions there anyway. So $59$ may be replaced by $6$.

:::aloud
$b'$ | b prime
$b''$ | b double prime
$|b|$ | the absolute value of b
:::

:::pause
Let $|b| \ge 2$. Show that $|b'| < |b|$.
+++
We have $|t^2 - a| \le \frac{b^2}4 + |b|$, because $|a| \le |b|$. Divide by $|b|$. So $|b'| \le \frac{|b|}4 + 1$. This is less than $|b|$ if $|b| > \frac43$.
:::

::drills first-step

::live nt-quadratic/stairs show=down

## Down to the ground

If $a$ or $b$ is a square, there is a solution at once. So we go on only as long as neither is one. Let $z^2 = ax^2 + by^2$ have a solution other than zero at every place. The new equation, with $b'$ in the place of $b$, has one at every place too. We take the square factors out of $b'$, and start again. The number $|a| + |b|$ becomes smaller in each step, as long as the larger one is at least $2$. So [after finitely many steps][^stairs] we cannot go on. There are two ways to end.

[^stairs]: ![stairs]
  The way down for the first twin. The first two steps replace the larger number. The last one replaces the smaller one, since this leads to a square at once.

Either one of the numbers is a square, that is, $1$. Then a solution can be seen, for example $1^2 = 1 \cdot 1^2 + b \cdot 0^2$. Or both have the absolute value $1$, and neither is $1$.

:::pause
Why does the second case not occur?
+++
Then $a = b = -1$. But $z^2 = -x^2 - y^2$ fails in the real numbers, and we have supposed that the equation does not fail at any place.
:::

So the last equation has a solution in fractions other than zero. And from there one can go up again, since each step also works the other way. This proves the first half of a theorem. The other direction is clear.

:::atom nt.quadratic.ternary | Legendre's theorem
Let $a$ and $b$ be fractions other than $0$. The equation $z^2 = ax^2 + by^2$ has a solution other than zero in fractions if and only if it has one at every place. It is enough to know this for all places except one.
:::

The last sentence comes from [the law of even numbers](/read/dev.nt.quadratic.product.never-alone). If all places but one are in order, the last one is too.

:::pause
Which places did the proof look at? Which prime gave no condition, even if it divided a coefficient?
+++
It used the odd primes that divide a coefficient of one of the equations on the way down, and the real numbers at the very end. If $2$ divides $b$, it asks whether $a$ is a square modulo $2$, and every integer is. So it has never used a solution at $2$. That is no accident. We need not look at one of the places, and the proof has chosen this one.
:::

::drills decide

## Up again

How does one get a solution for $b$ from one for $b'$? In a group one can calculate. Let $a$ not be a square, and let $Z^2 = aX^2 + b'Y^2$ be a solution other than zero. Then $Y \ne 0$. We have $b'Y^2 = Z^2 - aX^2$. Multiply by $t^2 - a = bb'$, and use that the product of two numbers of the form $z^2 - ax^2$ has this form again:
$$b\,(b'Y)^2 = (tZ + aX)^2 - a\,(Z + tX)^2 .$$
So a new solution is $z = tZ + aX$, $x = Z + tX$ and $y = b'Y$. It is not zero, because $b'$ and $Y$ are not. If $b' = s^2b''$ and you know a solution for $b''$, first divide its $Y$ by $s$.

Try it at the bottom of the stairs. The equation $z^2 = 6x^2 + y^2$ has the solution $X = 0$, $Y = Z = 1$. The step $3^2 - 6 = 3 \cdot 1$ has $t = 3$. We get $z = 3$, $x = 1$ and $y = 1$. And indeed $3^2 = 6 + 3$.

::drills climb

::live nt-quadratic/stairs show=up

You will climb the other two steps yourself, in the problem below. If you take all numbers positive, the solution at the top is not the one from the beginning. There are infinitely many, even if one does not count multiples.

:::note
*The theorem of Minkowski and Hasse* says the same for equations of degree two in any number of unknowns, if all terms have the degree two. For equations of higher degree it can be false: a solution at every place is then [not enough](/atom/nt.places.quartic).
:::

## The same theorem about groups

We had [another way to read the equation](/read/dev.nt.quadratic.formulas.every-second-number). Let $a$ not be the square of a fraction. Take the field $L$ of all $c = z + x\sqrt a$ with fractions $z$ and $x$, and an element $j$ with $jc = \bar c j$ and $j^2 = b$. The elements $c$ and $cj$ with $c \ne 0$ form a group. Its elements $cj$ are those of one coset, and the question was whether one of them has the square $1$. This is so if and only if $z^2 = ax^2 + by^2$ has a solution other than zero.

One can build [such a group for each place](/atom/nt.places.symbol-extension), with $\mathbb{Q}_v$ in the place of the fractions. (Where $a$ is a square, take pairs $(z, x)$ in place of $z + x\sqrt a$, and only those with $z^2 - ax^2 \ne 0$.) So our theorem says: *if in each of these groups there is an element of the other coset with the square $1$, then there is one in the group over the fractions.* At every single place the choice can be made in its own way. That there is also one choice for all places is not clear at all, and here it is true.

:::recall guess
What was it that made the local solutions useful? Did you want to glue them?
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- For $z^2 = ax^2 + by^2$ with fractions $a, b \ne 0$, solutions other than zero at every place guarantee one in fractions.
- One does not glue the local solutions. In each step one takes from them only that $a$ is a square modulo $b$, and at the end that $a$ and $b$ are not both negative.
- To solve an equation, replace it by a smaller one that has a solution exactly if the first one has. Then go back.
- To decide it, make $a$ and $b$ integers without square factors. Then look at the real numbers and at the odd primes that divide $a$ or $b$. The prime $2$ then takes care of itself.
:::

:::write whole-proof proof | One step
Let $a$ and $b$ be integers other than $0$, let $a$ not be a square, and let $t$ and $b'$ be integers with $t^2 - a = bb'$. Show that $z^2 = ax^2 + by^2$ has a solution other than zero in fractions if and only if $z^2 = ax^2 + b'y^2$ has one.
+++ hint
What does a solution other than zero say about $b$ and the numbers $z^2 - ax^2$?
+++ hint
You may use that the numbers $z^2 - ax^2$ other than $0$, with fractions $z$ and $x$, form a group.
+++
Let $N$ be the set of all numbers $z^2 - ax^2$ with fractions $z$ and $x$, not both $0$. As $a$ is not a square of an integer, it is not the square of a fraction, and $0$ does not lie in $N$. We know that $N$ is a group.

The equation $z^2 = ax^2 + by^2$ has a solution other than zero if and only if $b$ lies in $N$. For if there is one, then $y \ne 0$, because $z^2 = ax^2$ holds only for $z = x = 0$. Divide by $y^2$ to get $b = \left(\frac zy\right)^2 - a\left(\frac xy\right)^2$. Conversely, from $b = z^2 - ax^2$ we get the solution $(x, 1, z)$. The same holds for $b'$.

Since $a$ is not a square, $t^2 - a \ne 0$, and so $b' \ne 0$. The number $bb' = t^2 - a \cdot 1^2$ lies in $N$. So if $b$ lies in $N$, then $b' = \frac{bb'}b$ does too, and if $b'$ lies in $N$, then $b$ does.
:::

## Problems

The first problem leads you up the stairs. In its last part, find out what goes wrong for the second twin.

::problem x.nt.places.climb

:::write many proof | From one solution to infinitely many
Let $a$ and $b$ be integers other than $0$, and let $a$ not be a square. Suppose that $z^2 = ax^2 + by^2$ has a solution in fractions with $y = 1$. Show that it has infinitely many with $y = 1$.
+++ hint
Look for numbers $c = s + r\sqrt a$ with $s^2 - ar^2 = 1$. What happens if you multiply $z + x\sqrt a$ by $c$?
+++ hint
For any fractions $m$ and $n$, not both $0$, divide $m + n\sqrt a$ by $m - n\sqrt a$.
+++
Let $z^2 - ax^2 = b$. For fractions $s$ and $r$ with $s^2 - ar^2 = 1$ we have
$$\begin{aligned} &(zs + axr)^2 - a\,(zr + xs)^2 \\ &\ = (z^2 - ax^2)(s^2 - ar^2) = b . \end{aligned}$$
So $z' = zs + axr$ and $x' = zr + xs$ give a solution with $y = 1$. Different pairs $(s, r)$ give different solutions, because $z' + x'\sqrt a = (z + x\sqrt a)(s + r\sqrt a)$, and one can divide by $z + x\sqrt a \ne 0$.

It remains to find infinitely many pairs. For a fraction $n$ let
$$s = \frac{1 + an^2}{1 - an^2}, \qquad r = \frac{2n}{1 - an^2} .$$
The denominator is not $0$, since $a$ is not the square of a fraction. And $s^2 - ar^2 = 1$, because $(1 + an^2)^2 - 4an^2 = (1 - an^2)^2$. We have $\frac r{1 + s} = n$. So different $n$ give different pairs.
:::
