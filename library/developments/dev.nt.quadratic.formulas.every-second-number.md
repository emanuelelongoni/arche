---
id: dev.nt.quadratic.formulas.every-second-number
title: When does $z^2=ax^2+by^2$ have only the solution zero?
status: draft
commission: the reading "when-such-equation-fail-at-prime" of the inquiry "hasse" in docs/proposals/levels, asked for in issue 1582
checks: dev.nt.quadratic.formulas.every-second-number/checks/
mathematics: dev.nt.quadratic.formulas.every-second-number/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes:
  - {atom: nt.padic.squares, capability: apply}
  - {atom: nt.padic.hensel, capability: apply}
---

Has the equation $z^2 = 2x^2 + 3y^2$ a solution in integers, other than $x = y = z = 0$? Before we search, we test it. If there is one, we may divide the three numbers by their common factors. Then for each prime $p$ it gives a solution modulo $p$ in which not all three numbers are $0$.

Modulo $5$ there is such a solution: $x = y = 1$ and $z = 0$. Modulo $7$ take $x = 1$, $y = 0$ and $z = 3$. Modulo $11$ take $x = 0$, $y = 1$ and $z = 5$, and modulo $13$ take $0$, $1$ and $4$. You may try more primes. There is always one.

And still the equation has no solution in integers other than zero.

:::write guess line
Which prime could forbid it, and how, if there is a solution modulo every prime?
:::

## Three times three

Look at the prime $3$. Modulo $3$ there is the solution $x = z = 0$ and $y = 1$. It is a strange one. The number $y$ is free only because it is multiplied by $3$. So we go on to $9$.

:::pause
Let $z^2 = 2x^2 + 3y^2$ modulo $9$. Show that $3$ divides all three numbers.
+++
Modulo $3$ we have $z^2 = 2x^2$. If $3$ did not divide $x$, then $2$ would be a square modulo $3$, which it is not. So $3$ divides $x$, and then $z$. Now $9$ divides $z^2$ and $2x^2$, and so also $3y^2$. So $3$ divides $y$.
:::

So there is no solution [other than zero in $\mathbb{Q}_3$][^primitive], and none in fractions. We say that the equation *fails at* $3$. The solution modulo $3$ is one of the [approximate solutions that come to nothing](/read/dev.nt.padic.hensel.what-will-last). Its slopes in the three directions, $2z$, $-4x$ and $-6y$, are all divisible by $3$.

[^primitive]: One may multiply a solution other than zero in $\mathbb{Q}_p$ by a power of $p$, so that all three numbers are $p$-adic integers and not all are divisible by $p$.

Could it also fail at $101$? There we would not like to try all remainders.

:::pause
Let $p$ be an odd prime that divides neither of the integers $a$ and $b$. How many remainders modulo $p$ have the form $z^2$? How many have the form $a + by^2$? Why does this give a solution modulo $p$ with $x = 1$?
+++
There are $\frac{p-1}2$ squares other than $0$, since $z$ and $-z$ have the same square, and no other number has it. With $0$ this makes $\frac{p+1}2$. The numbers $a + by^2$ are also $\frac{p+1}2$, since multiplication by $b$ and addition of $a$ keep different remainders different. Together these are $p + 1$, more than there are remainders. So one remainder occurs in both lists, and $z^2 = a + by^2$ modulo $p$.
:::

In this solution $x = 1$, so the slope $-2ax$ in the direction of $x$ is a unit. By Hensel's lemma there is a true solution in $\mathbb{Q}_p$. The same holds if $a$ and $b$ are units in the $p$-adic integers. *At an odd prime where $a$ and $b$ are units the equation never fails.* For given fractions $a$ and $b$ other than $0$, only finitely many primes remain, and the real numbers.

::drills at-three

## A sign for each pair

Now we fix a [place][^places] $v$. We want to know for *all* pairs $a, b$ at once whether the equation fails. Let us give a name to the answer.

[^places]: A [place](/read/dev.nt.places.approximation.who-pays) is a prime $p$, with the field $\mathbb{Q}_p$, or the sign $\infty$, with the field $\mathbb{Q}_\infty = \mathbb{R}$.

:::atom nt.quadratic.symbol | The symbol
Let $v$ be a place, and let $a$ and $b$ be numbers in $\mathbb{Q}_v$ other than $0$. Then $(a, b)_v = 1$ if $z^2 = ax^2 + by^2$ has a solution other than zero in $\mathbb{Q}_v$, and $(a, b)_v = -1$ if it fails. This is the *Hilbert symbol*.
:::

Some things can be seen at once. The order of $a$ and $b$ does not matter. If one multiplies $a$ or $b$ by a square other than $0$, nothing changes, because the square can be put into $x$ or $y$. If $a$ or $b$ is a square, the symbol is $1$. We have $(a, -a)_v = 1$, for one can take $x = y = 1$ and $z = 0$. And at $\infty$ the symbol is $-1$ exactly if $a$ and $b$ are both negative.

So $a$ and $b$ matter [only up to squares][^classes]. Then there are few cases. For an odd prime there are four classes, namely $1$, $e$, $p$ and $ep$, where $e$ is a unit that is not a square. For $p = 2$ there are eight, the products of some of the numbers $-1$, $2$ and $5$. In principle one could make a table for each prime. [Here are two of them][^tables].

[^classes]: We say that two numbers other than $0$ are in the same class if their quotient is a square. Which $p$-adic numbers are squares can be read [from the exponent of $p$ and the last digits](/atom/nt.padic.squares).

[^tables]: ![tables]
  The symbols at $3$, above, and at $2$, below. Each row belongs to an $a$, and each column to a $b$. A cell is strongly shaded if the equation fails for this pair.

:::pause
Look at the rows of the two tables. What do you notice about the number of strongly shaded cells?
+++
The first row has none. There $a = 1$ is a square. In every other row *exactly one half* of the cells are strongly shaded: two of four, and four of eight.
:::

In both tables, if $a$ is not a square, the equation fails for one half of the classes of $b$. Whoever sees one half everywhere will ask for a [subgroup of index two](/read/dev.grp.cosets.index-two.one-other-coset).

## The numbers that can be reached

Let $a$ not be a square. Then in a solution other than zero $y$ is not $0$. Otherwise we had $z^2 = ax^2$ with $x \ne 0$, and $a$ would be the square of $\frac zx$. So we can divide by $y^2$. The equation has a solution other than zero if and only if $b$ can be written as $z^2 - ax^2$. Let $N_a$ be the set of all numbers $z^2 - ax^2$ with $z$ and $x$ in $\mathbb{Q}_v$, not both $0$. For the same reason $0$ does not lie in $N_a$.

:::pause
Multiply $z^2 - ax^2$ by $t^2 - as^2$. Can you write the product in the same form? *Hint:* calculate with a number $\sqrt a$ that is not in $\mathbb{Q}_v$, and write $z^2 - ax^2 = (z + x\sqrt a)(z - x\sqrt a)$.
+++
We have $(z + x\sqrt a)(t + s\sqrt a) = (zt + axs) + (zs + xt)\sqrt a$. The same holds with $-\sqrt a$ in the place of $\sqrt a$. Multiply both equations:
$$\begin{aligned} &(z^2 - ax^2)(t^2 - as^2) \\ &\ = (zt + axs)^2 - a\,(zs + xt)^2 . \end{aligned}$$
:::

The product is not $0$, so it lies in $N_a$ too. The set $N_a$ also contains all squares other than $0$, and with each $n$ it contains $\frac1n = n \cdot \left(\frac1n\right)^2$. So $N_a$ is a *subgroup* of the group of all numbers other than $0$.

:::atom nt.quadratic.formulas | Every second number
Let $v$ be a place, and let $a \ne 0$ in $\mathbb{Q}_v$ not be a square. Then the subgroup $N_a$ has index two in the group of all numbers other than $0$. So for all $b$ and $b'$ other than $0$
$$(a, bb')_v = (a, b)_v\,(a, b')_v ,$$
and this also holds if $a$ is a square.
:::

The formula is the rule of signs. If a subgroup has index two, the product of two elements outside it lies inside. So if the equation fails for $b$ and for $b'$, it does *not* fail for $bb'$.

At $\infty$ the statement is clear. There $a$ is negative, and $N_a$ consists of the positive numbers. Now let $p$ be an odd prime. We have four classes, and $N_a$ consists of whole classes. These form a subgroup of a group with four elements, so there are $1$, $2$ or $4$ of them. We have to show two things: $N_a$ contains a second class besides that of $1$, and not all of them.

:::pause
Let the exponent of $p$ in $a$ be odd. It may be negative. Find an element of $N_a$ that is not a square.
+++
Take $z = 0$ and $x = 1$. This gives $-a$. Here the exponent of $p$ is odd, so it is not a square.
:::

Now let the exponent be even. Only the class of $a$ matters, and $a$ is not a square. So we may take $a = e$. By our count for the pair $e$ and $e$ there are $z$, $x$ and $y$ with $z^2 = ex^2 + ey^2$ and $y \ne 0$. So $e$ lies in $N_e$. This is the second class.

:::pause
Why does $N_e$ not contain $p$? *Hint:* let $p^k$ be the highest power of $p$ that divides both $z$ and $x$.
+++
Divide $z$ and $x$ by $p^k$. Then $z^2 - ex^2$ is divided by $p^{2k}$, and at least one of the two numbers is a unit. If $p$ divided $z^2 - ex^2$ now, then $z$ and $x$ would both be units, and $e$ would be a square modulo $p$. Then $e$ would be a square, which it is not. So $p$ does not divide it. *Every number in $N_e$ has an even exponent of $p$.*
:::

So $N_e$ consists of the classes of $1$ and $e$, and the symbols of $e$ with $p$ and with $ep$ are $-1$. By symmetry $e$ is not in $N_a$ if $a$ has an odd exponent. This proves the theorem for odd primes.

For $p = 2$ one does the same with eight classes. Take $a = -1$. Then $N_a$ consists of the sums of two squares. It contains $2 = 1 + 1$ and $5 = 4 + 1$, and so the classes of $1$, $2$, $5$ and $10$. It does not contain $-1$. Otherwise $x^2 + y^2 + z^2 = 0$ would have a solution in $2$-adic integers that are not all even, but squares leave the remainder $0$ or $1$ modulo $4$. For the other six rows we refer to [the full proof](/atom/nt.quadratic.formulas.proof-subgroups-of-index-two). It names two more classes in each $N_a$. That a class is missing follows there from two symbols, $(-1, -1)_2 = -1$ and $(2, 5)_2 = -1$.

::drills halves

::live nt-quadratic/reached

## Only a few values

The symbol respects products in $a$ and in $b$, and there are only a few classes. So a few values determine all others.

:::atom nt.quadratic.formulas | What one has to know by heart
Let $p$ be an odd prime, and let $u$ and $w$ be units of the $p$-adic integers. Then $(u, w)_p = 1$. The symbol $(p, u)_p$ is $1$ if $u$ is a square modulo $p$, and $-1$ if not. And $(p, p)_p = (p, -1)_p$.

For $p = 2$ take the numbers $-1$, $2$ and $5$. Then $(-1, -1)_2 = -1$ and $(2, 5)_2 = -1$. The four other symbols of these three numbers are $1$.
:::

We know the reasons for odd primes: the count, the group $N_e$, and $(p, -p)_p = 1$.

:::pause
Why is $(2, 5)_2 = -1$? Suppose that $z^2 = 2x^2 + 5y^2$ in $2$-adic integers that are not all even, and look modulo $8$.
+++
The numbers $z$ and $y$ are both odd or both even. If they are even, then $4$ divides $2x^2$, and $x$ is even too. So they are odd. Then $z^2 - 5y^2$ is $1 - 5 = -4$ modulo $8$. So $2x^2$ is $4$ modulo $8$, and $x^2$ is $2$ modulo $4$. But no square leaves the remainder $2$ modulo $4$.
:::

:::note
*Units at $2$.* A unit that leaves the remainder $1$, $7$, $5$ or $3$ modulo $8$ is a square times $1$, $-1$, $5$ or $-5$, in this order. For example $3$ is $-5$ times a square.
:::

:::pause
Where does $z^2 = 2x^2 + 3y^2$ fail? Compute the symbol at each place.
+++
At $\infty$ it is $1$, since $2$ is positive. At a prime other than $2$ and $3$ both numbers are units, and it is $1$. At $3$ it is $-1$, because $2$ is not a square modulo $3$. At $2$ we replace $3$ by $-5$:
$$(2, 3)_2 = (2, -1)_2\,(2, 5)_2 = -1 .$$
So the equation fails at $2$ and at $3$, and nowhere else.
:::

::drills values

The equation $z^2 = 2x^2 + 3y^2$ fails at two places. Is this a coincidence? Take a few other pairs $a, b$, and count the places at which they fail. You need not explain anything yet.

## The same question about a group

Once we asked whether one can [choose square roots so that products stay products](/read/dev.grp.sections.cocycle.square-roots). It was impossible. Since $(-1)(-1) = 1$, the chosen root of $-1$ would need the square $1$, and no root of $-1$ has it. The present question is of the same kind, and this is more than a likeness: in both cases one group is sent onto another, and for each element of the second one wants to choose an element that is sent to it, so that products stay products.

Let $a$ not be a square in $\mathbb{Q}_v$, and $b \ne 0$. Let $L$ be the field of all $c = z + x\sqrt a$, and put $\bar c = z - x\sqrt a$ and $N(c) = c\bar c = z^2 - ax^2$. Now let us invent a new element $j$, with the rules
$$j\,c = \bar c\,j , \qquad j^2 = b .$$
The elements $c$ and $cj$ with $c \ne 0$ [form a group](/atom/nt.places.symbol-extension). The $c$ are a subgroup of index two. Does the other coset contain an element whose square is $1$?

:::pause
Compute $(cj)^2$. When can it be $1$?
+++
We have $(cj)(cj) = c\,(jc)\,j = c\,\bar c\,j^2 = N(c)\,b$. This is $1$ exactly if $b = \frac1{N(c)} = N\!\left(\frac1c\right)$. So such a $c$ exists if and only if $b$ lies in $N_a$.
:::

Now send each $c$ to $1$ and each $cj$ to $-1$. Products go to products. To choose an element for $1$ and one for $-1$ so that products stay products, one must take $1$ for $1$, and for $-1$ an element $cj$ with the square $1$. Any such $cj$ will do.

So the equation $z^2 = ax^2 + by^2$ has a solution other than zero if and only if there is such a choice. If it fails, *no* choice helps. With $a = b = -1$ and the real numbers $L$ is the field of the complex numbers, and $(cj)^2 = -|c|^2$ is always negative.

:::recall guess
Which prime did you suspect? The equation fails at two places. Did you find both?
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If all slopes at a solution modulo $p$ are divisible by $p$, it need not come from a true solution. Then look modulo a higher power.
- At an odd prime where $a$ and $b$ are units, counting squares gives a solution. So only the place $\infty$, the prime $2$ and the primes that occur in $a$ or $b$ can fail.
- If one half appears everywhere, look for a subgroup of index two. Here, for an $a$ that is not a square, it is the set of all $z^2 - ax^2$ other than $0$.
- The symbol respects products and does not see squares. So at each place a few values determine all others.
:::

:::write whole-proof proof | Every unit is reached
Let $p$ be an odd prime, and let $a$, $b$ and $c$ be integers that $p$ does not divide. Show that $ax^2 + by^2 = c$ has a solution in $p$-adic integers.
+++ hint
First find a solution modulo $p$ by counting two sets of remainders.
+++ hint
Can $x$ and $y$ both be divisible by $p$ in this solution? Which of them will you keep fixed?
+++
There are $\frac{p+1}2$ squares modulo $p$, together with $0$. So the remainders of the form $ax^2$ are $\frac{p+1}2$ in number, and so are those of the form $c - by^2$. Since $\frac{p+1}2 + \frac{p+1}2 > p$, there is a common one. So there are integers $x_0$ and $y_0$ with $ax_0^2 + by_0^2 \equiv c$ modulo $p$.

As $p$ does not divide $c$, it does not divide both $x_0$ and $y_0$. The equation has the same form in $x$ and $y$, so we may assume that $p$ does not divide $x_0$. Keep $y_0$ fixed and let $f(x) = ax^2 + by_0^2 - c$. Then $|f(x_0)|_p < 1$, and the slope $2ax_0$ has the size $1$, because $p$ is odd and divides neither $a$ nor $x_0$. By Hensel's lemma there is a $p$-adic integer $x$ with $f(x) = 0$. So $(x, y_0)$ is a solution.
:::

## Problems

:::write two-squares proof | Sums of two squares
Let $p$ be an odd prime. Which numbers $b \ne 0$ in $\mathbb{Q}_p$ are sums of two squares in $\mathbb{Q}_p$? What does this say about a positive integer that is the sum of the squares of two fractions?
+++ hint
For which $a$ is $N_a$ the set of the sums of two squares other than $0$?
+++ hint
Distinguish whether $-1$ is a square in $\mathbb{Q}_p$ or not.
+++
Modulo an odd prime $p$ the number $-1$ [is a square if and only if $p \equiv 1$ modulo $4$](/atom/nt.reciprocity.minus-one). By the rule for squares the same holds in $\mathbb{Q}_p$.

Let $p \equiv 1$ modulo $4$, and $-1 = i^2$. Then every $b$ is a sum of two squares:
$$b = \left(\tfrac{b+1}2\right)^2 + \left(\tfrac{i(b-1)}2\right)^2 .$$
If $p \equiv 3$ modulo $4$, then $-1$ is a unit that is not a square. The sums of two squares other than $0$ are the elements of $N_{-1}$. We saw that they are exactly the numbers in which the exponent of $p$ is even.

So let a positive integer be the sum of the squares of two fractions. Then every prime that leaves the remainder $3$ modulo $4$ divides it an even number of times. For example $33$ is not such a sum, although it leaves the remainder $1$ modulo $4$.
:::

::problem x.nt.quadratic.conics
