---
id: dev.nt.division.linear-equation.reached-from-two
title: Which numbers can be reached from two?
status: draft
commission: the reading "reached-from-two" of the inquiry "division" in docs/proposals/levels (lane numbers of docs/commissions/first-readings)
checks: dev.nt.division.linear-equation.reached-from-two/checks/
mathematics: dev.nt.division.linear-equation.reached-from-two/mathematics.yaml
raised: 2026-12-27
assumes: []
---

You have as many coins of value $3$ and of value $5$ as you like, and nobody gives change. You cannot pay $1$ or $2$.

:::pause
Which other whole amounts can you not pay?
+++
Only $4$ and $7$. You can pay $8 = 3 + 5$, $9 = 3 + 3 + 3$ and $10 = 5 + 5$, and from there on it is enough to add threes.
:::

So there is [a last amount that cannot be paid][^first], and it is $7$.

[^first]: ![first]
  The amounts from $0$ to $15$. The hollow ones cannot be paid.

Now let the coins have the values $97$ and $101$. Is there a last one again? And how many amounts cannot be paid at all?

:::write guess line
Guess both numbers, as roughly as you like: the largest amount that cannot be paid with coins of $97$ and $101$, and how many such amounts there are.
:::

A list would be long. So let us first make the question easier, and [allow change][^easier]. With coins of $3$ and $5$ one can then pay $1$, because $3 + 3 - 5 = 1$, and so one can pay everything.

[^easier]: *Take a condition away.* If a question is too hard, drop one of the things it asks for. Answer what is left, and then put the condition back.

## Smaller numbers, the same question

We say that a number is *reached* from $a$ and $b$ if it is $ax + by$ with integers $x$ and $y$, which may be negative. One starts at $0$ and takes steps of length $a$ and of length $b$, forwards or backwards.

What can be reached from $1071$ and $462$? The numbers are too large to see anything. But $462$ fits twice into $1071$, and $1071 - 2 \cdot 462 = 147$. So $147$ is reached.

Then we may put $147$ in the place of $1071$. Whatever is reached from $462$ and $147$ is reached from the old pair: instead of a step of $147$, take one step of $1071$ forwards and two of $462$ backwards. And nothing is lost, because $1071 = 2 \cdot 462 + 147$ gives the large number back. The pair $1071, 462$ and the pair $462, 147$ reach the same numbers.

Nothing here depended on these two numbers. If neither is negative, and the smaller one is not $0$, we can take it away from the larger one as often as it fits.

:::atom ring.euclid.integer-division | Division with remainder
Let $a$ and $b$ be integers with $b > 0$. There is exactly one pair of integers $q$ and $r$ with

$$a = qb + r , \qquad 0 \le r < b .$$
:::

This is because the multiples of $b$ cut the line into pieces of length $b$. The number $a$ lies in exactly one piece, if we count the left end $qb$ to the piece and the right end not. So we go on:

$$\begin{aligned} 1071 &= 2 \cdot 462 + 147 \\ 462 &= 3 \cdot 147 + 21 \\ 147 &= 7 \cdot 21 + 0 \end{aligned}$$

The last pair is $21, 0$. From it one reaches the multiples of $21$ and nothing else. So this is also what one reaches from $1071$ and $462$. [The divisions can be seen][^squares].

[^squares]: ![squares]
  A rectangle of $1071$ by $462$. Cut off the largest square, again and again: two, then three, then seven small ones with the side $21$.

## What else stays the same

An integer $t$ *divides* $a$ if $a = tk$ for some integer $k$. Look at the numbers that divide both members of a pair, the *common divisors*. If $t$ divides $462$ and $147$, it divides $2 \cdot 462 + 147 = 1071$. And if it divides $1071$ and $462$, it divides $1071 - 2 \cdot 462 = 147$. So the common divisors are the same for both pairs.

They stay the same to the end. Every number divides $0$, because $0 = t \cdot 0$. So the common divisors of $21$ and $0$ are the divisors of $21$, and these are the common divisors of $1071$ and $462$. Two sets have come through all the divisions unchanged, and [they meet in one positive number][^waist].

[^waist]: ![waist]
  An upward line means "divides". The number $21$ and the hollow points below it are the positive common divisors. The points above it are some of the numbers that are reached, and $21$ is one of these too.

:::atom nt.division.euclid | Euclid's algorithm
Let $a \ge 0$ and $b \ge 1$ be integers. Divide $a$ by $b$, then $b$ by the remainder, then each remainder by the next, until a remainder is $0$. Let $d$ be the last number by which one has divided. Then

- the numbers $ax + by$ with integers $x$ and $y$ are exactly the multiples of $d$;
- the common divisors of $a$ and $b$ are exactly the divisors of $d$.

So $d$ is the greatest common divisor of $a$ and $b$, written $\gcd(a, b)$, and there are integers $x$ and $y$ with $ax + by = \gcd(a, b)$.
:::

:::aloud
$\gcd(a, b)$ | the greatest common divisor of a and b, or: g c d of a and b
:::

The divisions must come to an end, because the remainders are whole numbers that become smaller each time and never fall below $0$. Changing the sign of $a$ or of $b$, or exchanging the two, changes neither of the two sets. So for all integers $a$ and $b$, not both $0$, there is such a number $d$. For $a = b = 0$ every integer is a common divisor, and there is no greatest. But the two statements hold with $d = 0$, and so one puts $\gcd(0, 0) = 0$.

Nobody had to factorise anything. We found what $1071$ and $462$ have in common without knowing a single prime factor of either.

::live nt-division/own-pair

:::pause yes
Somebody hands you a positive number $t$ and does not say how it was found. You check that $t$ divides $a$ and $b$, and that $t = ax + by$ for certain integers $x$ and $y$. Is this enough to know that $t$ is the greatest common divisor?
+++
Every common divisor of $a$ and $b$ divides $ax + by$, which is $t$. So none is larger than $t$, and $t$ is one itself.
:::

:::note
*Where two bounds meet.* Every common divisor is at most as large as every positive number that is reached. So a number of both kinds is the greatest of the one and the least of the other.
:::

An answer that took many steps can be checked in two. For $21$ the first check is $1071 = 51 \cdot 21$ and $462 = 22 \cdot 21$. For the second we need the steps that reach $21$.

## Keeping the books

Write beside each remainder how it is reached from $1071$ and $462$. The first two lines cost nothing. Each later line is the line two places above it, minus the quotient times the line just above it, for the numbers in all three columns.

$$\begin{array}{r|rr|l} & 1071 & 462 & \\ \hline 1071 & 1 & 0 & \\ 462 & 0 & 1 & \\ 147 & 1 & -2 & \text{first} - 2 \cdot \text{second} \\ 21 & -3 & 7 & \text{second} - 3 \cdot \text{third} \\ 0 & 22 & -51 & \text{third} - 7 \cdot \text{fourth} \end{array}$$

The fourth line says $21 = -3 \cdot 1071 + 7 \cdot 462$, and that is the second check. The last line says $0 = 22 \cdot 1071 - 51 \cdot 462$. It looks useless, but do not throw it away. It is a *way back to $0$*: one walks, and ends where one began.

::drills euclid

## One way, and all the others

When does the equation $ax + by = c$ have a solution in integers? Exactly when $c$ is a multiple of $\gcd(a, b)$. From $1071$ and $462$ one cannot reach $100$, but one can reach $42$. Double the fourth line: $x = -6$, $y = 14$.

Is this the only way to reach $42$? No, for we can add the last line, which changes nothing: $x = 16$, $y = -37$. In general, let $(x_0, y_0)$ and $(x, y)$ both solve $ax + by = c$. Subtract:

$$a(x - x_0) + b(y - y_0) = 0 .$$

*Two ways to the same number differ by a way back to $0$*, that is, by a pair $(u, v)$ with $au + bv = 0$. So whoever knows one solution, and all the ways back to $0$, knows all solutions.

For $3$ and $5$ one way back is $(5, -3)$, and its multiples are others. Are there any more? Let $3u + 5v = 0$. Then $5$ divides $3u$. We would like to conclude that $5$ divides $u$.

:::pause no
Suppose that a number divides a product. Must it divide one of the two factors?
+++
No. $4$ divides $2 \cdot 6$, but it divides neither $2$ nor $6$. One half of it is found in the first factor and the other half in the second.
:::

But if a number has nothing in common with the first factor, all of it should have to come from the second. Two integers are called *coprime* if their greatest common divisor is $1$. This only tells us what is *not* there, and it is hard to do anything with that. But we have just learned to turn it into an equation, and [an equation can be multiplied][^multiply].

[^multiply]: *From "nothing" to "something".* Whenever two numbers are said to be coprime, write down $cx + ay = 1$ and see what it can do.

:::atom nt.division.coprime-divisor | Euclid's lemma
Let $c$, $a$ and $b$ be integers, with $c$ and $a$ coprime. If $c$ divides $ab$, then $c$ divides $b$.
:::

*Proof.* There are integers $x$ and $y$ with $cx + ay = 1$. Multiply by $b$:

$$b = c(xb) + (ab)y .$$

Both terms on the right are multiples of $c$, so $b$ is one too.

So from $3u + 5v = 0$ it follows that $u = 5k$ for some integer $k$, and then $v = -3k$. The ways back are the multiples of $(5, -3)$. With $6$ and $10$ in place of $3$ and $5$ they are the same, for one can divide $6u + 10v = 0$ by $2$. This is all that happens in general.

Let $a$ and $b$ be any integers other than $0$, and $d = \gcd(a, b)$. Write $a = da'$ and $b = db'$. Some $x$ and $y$ give $ax + by = d$, so $a'x + b'y = 1$, and a common divisor of $a'$ and $b'$ divides $1$. They are coprime. A pair $(u, v)$ is a way back to $0$ when $a'u = -b'v$. Then $b'$ divides $a'u$, and by Euclid's lemma it divides $u$. If $u = kb'$, then $v = -ka'$. And each of these pairs is a way back.

:::atom nt.division.linear-equation | All solutions
Let $a$ and $b$ be integers other than $0$, let $d = \gcd(a, b)$, and let $c$ be an integer. The equation $ax + by = c$ has a solution in integers if and only if $d$ divides $c$. If $(x_0, y_0)$ is one solution, then all solutions are

$$\Bigl( x_0 + k\,\frac{b}{d}, \ \ y_0 - k\,\frac{a}{d} \Bigr)$$

with an integer $k$, and each comes from exactly one $k$.
:::

In the plane [they lie on a line, equally spaced][^lines].

[^lines]: ![lines]
  The points $(x, y)$ with integer coordinates. The light ones on the line through $0$ solve $3x + 5y = 0$, the dark ones $3x + 5y = 8$. The arrow is the shift by $(5, -3)$. In the shaded part no coordinate is negative.

### None of them is the first

Let $c$ be a multiple of $\gcd(a, b)$, so that there are solutions. Those for $c = 0$ can be added, and one of them is special, $(0, 0)$. If $c$ is not $0$, both are lost. The sum of two solutions reaches $2c$, which is another number. And whoever starts from the solution $(1, 1)$ of $3x + 5y = 8$ and whoever starts from $(6, -2)$ have equally good reasons.

But the solutions for $0$ act on the others as *shifts*, which can be done one after the other and undone. A shift takes solutions to solutions, and from any solution to any other there is exactly one shift. It is the same with the days of the calendar. Nobody can add the 3rd of May to the 9th of June. But from any day to any other it is a certain number of days, and any day will do to count from. A set like this, if it is not empty, is called a *torsor* for its shifts.

:::pause no
Between the solutions $(1, 1)$ and $(6, -2)$ of $3x + 5y = 8$ lies the midpoint. Is it a solution in integers too?
+++
The midpoint is $(\tfrac72, -\tfrac12)$. It lies on the line, but not on the grid. In the plane, [means of points are points again](/read/dev.grp.actions.torsor.points-without-origin). On the grid only whole weights are safe. If $A$, $B$ and $C$ are solutions, then $A + B - C$ is always one, because it reaches $c + c - c$.
:::

::drills solutions

::live nt-division/own-pair show=books

## Without change

Now back to the coins, and to the condition that we dropped: $x$ and $y$ must not be negative. Write the numbers $3x + 5y$ into [a table][^table], but only for $x$ from $0$ to $4$. The integer $y$ may be anything.

[^table]: ![table]
  $x$ runs to the right and $y$ upward. The table goes on above and below. The line lies between $y = 0$ and $y = -1$.

*Every integer stands in this table exactly once.* For each integer is reached from $3$ and $5$, and in all the ways to reach it, $x$ takes exactly the values that differ from one of them by a multiple of $5$. So there is exactly one way with $x$ from $0$ to $4$.

What stands above the line can be paid. Can anything else be paid? Suppose that somebody pays $n$ with five or more threes. Let them exchange five threes for three fives, as often as possible. In the end at most four threes are left, and we have found the place of $n$ in the table. The number of fives has only grown, so this place is above the line.

:::pause
So exactly the numbers below the line cannot be paid. Give the part of the table that you see in the picture a half turn about its centre. Each number comes to the place of another. What is the sum of the two?
+++
It is always $7$. The half turn takes the place $(x, y)$ to $(4 - x, -1 - y)$, and

$$3(4 - x) + 5(-1 - y) = 7 - (3x + 5y) .$$
:::

The half turn exchanges the two sides of the line. So of the two numbers $n$ and $7 - n$ *exactly one can be paid*. The amount $0$ can be paid, with no coin at all, so $7$ cannot. Negative amounts cannot be paid, so everything above $7$ can. And the eight amounts from $0$ to $7$ form four pairs, with one of each pair on either side.

With coins of coprime values $a$ and $b$, the numbers $x$ run from $0$ to $b - 1$, and the sum of two partners is $a(b - 1) - b = ab - a - b$. If this is not negative, the integers from $0$ to $ab - a - b$ are $(a - 1)(b - 1)$ in number, and they form pairs. No number is its own partner, since exactly one of two partners can be paid.

:::atom nt.division.coins | Two kinds of coins
Let $a, b \ge 1$ be coprime integers. For every integer $n$, exactly one of $n$ and $ab - a - b - n$ can be paid with coins of $a$ and $b$. So the largest integer that cannot be paid is $ab - a - b$. And of the integers $n \ge 0$, exactly

$$\frac{(a - 1)(b - 1)}{2}$$

cannot be paid.
:::

For $97$ and $101$ the sum of two partners is $9797 - 198 = 9599$. So this is the largest amount that cannot be paid. The $9600$ amounts from $0$ to $9599$ form $4800$ pairs, and $4800$ amounts cannot be paid. We have counted them without a list.

::live nt-division/coins

:::recall guess
This was your guess. If it was far too small, you are in good company.
:::

:::pause no
It is easy to calculate that $5000 = 97 \cdot 63 - 101 \cdot 11$. Can $5000$ be paid with coins of $97$ and $101$?
+++
No. The number $63$ lies between $0$ and $100$, so this is the place of $5000$ in the table, and it is below the line. Therefore its partner $9599 - 5000 = 4599$ can be paid. The half turn even says how: with $100 - 63 = 37$ coins of $97$ and $11 - 1 = 10$ coins of $101$.
:::

::drills coins

:::write whole-proof proof | One of the two, with nothing in front of you
Let $a, b \ge 1$ be coprime integers. Prove that for every integer $n$ exactly one of $n$ and $ab - a - b - n$ can be written as $ax + by$ with integers $x, y \ge 0$. You may use the theorem on all solutions of $ax + by = n$.
+++ hint
Among all ways to write $n = ax + by$ with integers, single out one.
+++ hint
Take the one with $0 \le x < b$. What does the sign of its $y$ say about $n$? And how does the partner look?
+++
Since $a$ and $b$ are coprime, $n = ax + by$ has solutions in integers, and in all of them together $x$ takes the values $x_0 + kb$, each once. So exactly one solution has $0 \le x < b$. Call it the standard one.

*The number $n$ can be paid exactly when $y \ge 0$ in its standard solution.* If $y \ge 0$, it can be paid. Conversely let $n = ax' + by'$ with $x', y' \ge 0$. Write $x' = x + kb$ with $0 \le x < b$. Then $k \ge 0$, and the standard solution is $(x, y' + ka)$, in which $y' + ka \ge 0$.

*The partner.* If $(x, y)$ is the standard solution for $n$, then

$$ab - a - b - n = a(b - 1 - x) + b(-1 - y),$$

and $0 \le b - 1 - x < b$. So $(b - 1 - x, -1 - y)$ is the standard solution for the partner. The partner can be paid exactly when $-1 - y \ge 0$, that is, when $y < 0$, and this is when $n$ cannot be paid.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If the numbers are too large, make them smaller, and watch what does not change.
- A positive number that divides both, and is reached from both, proves by itself that it is the greatest common divisor.
- "Coprime" says that something is missing. Turn it into an equation, and it begins to work.
- To find all solutions, find one, and then all the ways back to $0$.
- If exactly half of something is left, look for a symmetry that exchanges the halves.
:::

## Problems

::problem x.nt.division.hundred

:::write twelve-notes proof | Twelve notes
On a piano the names of the notes repeat after $12$ keys, black ones included. Imagine a keyboard without end, on which each key has one name. Start at some note and go up by $7$ keys, again and again. Show that you meet all twelve names before the first one returns. If you go up by $4$ keys each time, you meet only three. Now let there be $n$ names in place of $12$, and steps of $k$ keys, with $n, k \ge 1$. How many names do you meet, and after how many steps does the first one return?
+++ hint
After $x$ steps you are back at the first name exactly when $kx = ny$ for some integer $y$.
+++ hint
These are the ways back to $0$ from $k$ and $n$. You know them all.
+++
Let $d = \gcd(n, k)$. After $x$ steps the first name is back exactly when $kx - ny = 0$ for some integer $y$. In the ways back to $0$, $x$ is a multiple of $\frac nd$, and every multiple occurs. So the first name returns after $\frac nd$ steps, and not before.

If two of the first $\frac nd$ notes, after $x$ and after $x' > x$ steps, had the same name, then $x' - x$ steps would lead back to the first name. But $0 < x' - x < \frac nd$. So these $\frac nd$ names are different. After that they repeat, and we meet exactly $\frac nd$ names.

For $n = 12$ and $k = 7$ this is $12$, and for $k = 4$ it is $3$. All names are met exactly when $n$ and $k$ are coprime.
:::

:::write one-floor-up proof | Euclid one floor up
Let $m, n \ge 1$. Show that the greatest common divisor of $2^m - 1$ and $2^n - 1$ is $2^{\gcd(m, n)} - 1$. For example, $2^{6} - 1 = 63$ and $2^{4} - 1 = 15$ have the greatest common divisor $3 = 2^2 - 1$.
+++ hint
Let $m = qn + r$. What is left of $2^m - 1$ if you take away a suitable multiple of $2^n - 1$?
+++ hint
$2^n - 1$ divides $2^{qn} - 1$, because $z - 1$ divides $z^q - 1$: for $q \ge 1$ the quotient is $1 + z + \dots + z^{q - 1}$.
+++
Let $m = qn + r$ with $0 \le r < n$. Then

$$2^m - 1 = 2^r\,(2^{qn} - 1) + (2^r - 1) .$$

With $z = 2^n$, the number $z - 1$ divides $z^q - 1 = 2^{qn} - 1$. So $2^m - 1$ is a multiple of $2^n - 1$ plus $2^r - 1$, and the pairs $2^m - 1,\ 2^n - 1$ and $2^n - 1,\ 2^r - 1$ have the same common divisors.

This is the step from $m, n$ to $n, r$, carried out in the exponents. Repeat it, as Euclid's algorithm does with $m$ and $n$. The exponents end at $g, 0$ with $g = \gcd(m, n)$, and the numbers at $2^g - 1$ and $2^0 - 1 = 0$. The greatest common divisor of these is $2^g - 1$.
:::
