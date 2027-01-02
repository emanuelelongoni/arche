---
id: dev.nt.division.linear-equation.reached-from-two
title: Which numbers can be reached from two?
status: draft
commission: the reading "reached-from-two" of the inquiry "division" in docs/proposals/levels (lane numbers of docs/commissions/first-readings)
checks: dev.nt.division.linear-equation.reached-from-two/checks/
mathematics: dev.nt.division.linear-equation.reached-from-two/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

You have as many coins of value $3$ and of value $5$ as you like, and nobody gives change. You cannot pay $1$ or $2$.

:::pause
Which other whole amounts can you not pay?
+++
Only $4$ and $7$. You can pay $8 = 3 + 5$, $9 = 3 + 3 + 3$ and $10 = 5 + 5$, and from there on it is enough to add threes. So there is a last amount that cannot be paid, and it is $7$.
:::

So $1$, $2$, $4$ and $7$ are missing, and $7$ is the last of them.

Now let the coins have the values $97$ and $101$. Is there a last one again? And how many amounts cannot be paid at all?

:::write guess line
Guess both numbers, as roughly as you like: the largest amount that cannot be paid with coins of $97$ and $101$, and how many such amounts there are.
:::

A list would be long. So look at smaller coins first.

::live nt-division/coins

:::pause
Take several pairs of coins, and turn the row round where this is possible. What do you notice? And for which coins is there no last amount?
+++
Below each amount that cannot be paid stands one that can, and below each amount that can be paid stands one that cannot. So exactly half of the row is missing. There is no last amount if the two values have a common divisor greater than $1$, because then only its multiples can be paid. And with a coin of $1$ there is none, because nothing is missing.
:::

Coins of $4$ and $6$ pay only even amounts, so there is no last one. But if the two values have no common divisor greater than $1$, and neither of them is $1$, the same thing happens each time: *an amount that cannot be paid is one that can be paid, seen in a mirror.* So exactly half of the row is missing.

Why? Nothing in the missing numbers $1, 2, 4, 7$ looks like a mirror image. And a few small coins prove nothing about $97$ and $101$.

To say that $7$ cannot be paid is to speak of all ways to pay at once. We can survey them better if we first [allow change][^easier]. With coins of $3$ and $5$ one can then pay $1$: give two threes, and get a five back. And whoever can pay $1$ can pay everything. Can one pay $1$ with coins of $97$ and $101$ too, if change is given? And what can one pay with two kinds of coins, if not everything?

[^easier]: *Take a condition away.* If a question is too hard, drop one of the things it asks for. Answer what is left, and then put the condition back.

## Smaller numbers, the same question

We say that a number is *reached* from $a$ and $b$ if it is $ax + by$ with integers $x$ and $y$, which may be negative. One starts at $0$ and takes steps of $a$ and steps of $b$, forwards or backwards.

What can be reached from $1071$ and $462$? The numbers are too large to see anything. But $462$ fits twice into $1071$, and $1071 - 2 \cdot 462 = 147$. So $147$ is reached.

Then we may put $147$ in the place of $1071$. Whatever is reached from $462$ and $147$ is reached from the old pair: instead of a step of $147$, take one step of $1071$ forwards and two of $462$ backwards. And nothing is lost, because $1071 = 2 \cdot 462 + 147$ gives the large number back. The pair $1071, 462$ and the pair $462, 147$ reach the same numbers.

Nothing here depended on these two numbers. If neither is negative, and the smaller one is not $0$, we can take it away from the larger one as often as it fits.

:::atom ring.euclid.integer-division | Division with remainder
Let $a$ and $b$ be integers with $b > 0$. There is exactly one pair of integers $q$ and $r$ with

$$a = qb + r , \qquad 0 \le r < b .$$
:::

This is because the multiples of $b$ cut the line into pieces of length $b$. The number $a$ lies in exactly one piece, if we count the left end $qb$ to the piece and the right end not.

:::pause
Go on with the pair $462, 147$ until one of the two numbers is $0$. What is reached from the last pair?
+++
$462 = 3 \cdot 147 + 21$ and $147 = 7 \cdot 21 + 0$. The last pair is $21, 0$. Steps of length $0$ lead nowhere, so one reaches the multiples of $21$.
:::

$$\begin{aligned} 1071 &= 2 \cdot 462 + 147 \\ 462 &= 3 \cdot 147 + 21 \\ 147 &= 7 \cdot 21 + 0 \end{aligned}$$

From the last pair $21, 0$ one reaches the multiples of $21$ and nothing else. So this is also what one reaches from $1071$ and $462$. [The divisions can be seen][^squares].

[^squares]: ![squares]
  A rectangle of $1071$ by $462$. Cut off the largest square, again and again: two, then three, then seven small ones with the side $21$.

## The last square

The number $21$ came out of a calculation. Can one also see it in $1071$ and $462$ themselves? It is the side of the last square. Pull a rectangle of your own, and look at how the last square fits along the two sides.

::live nt-division/own-pair

An integer $t$ *divides* $a$ if $a = tk$ for some integer $k$. In all your rectangles the side of the last square divides both sides. For $1071$ and $462$ there is a short reason: *both of them are reached*. One step of $1071$ and none of $462$ leads to $1071$. So $1071$ is a multiple of $21$, like everything that is reached, and so is $462$.

A number that divides two others is called a *common divisor* of them. If it is positive, and the two are the sides of a rectangle, then squares with this side pave the rectangle in straight rows.

:::pause no
Can one pave the rectangle of $1071$ by $462$ in straight rows with equal squares whose side is a whole number greater than $21$?
+++
Let $t$ be the side. Then $t$ divides $1071$ and $462$. So it divides each step, and also $21$, which is a sum of such steps. But no number greater than $21$ divides $21$.
:::

*A common divisor of two numbers divides everything that is reached from them.* If $t$ divides $a$ and $b$, it divides $ax + by$. Now $21$ itself is reached. So every common divisor of $1071$ and $462$ divides $21$, and none is greater. What is reached lies above $21$, and what divides both lies below, and [among the positive numbers they meet in this one][^waist].

[^waist]: ![waist]
  An upward line means "divides". The number $21$ and the hollow points below it are the positive common divisors. The points above it are some of the numbers that are reached, and $21$ is one of these too.

:::atom nt.division.euclid | Euclid's algorithm
Let $a \ge 0$ and $b \ge 1$ be integers. Divide $a$ by $b$, then $b$ by the remainder, then each remainder by the next, until a remainder is $0$. Let $d$ be the last number by which one has divided. Then

- the numbers $ax + by$ with integers $x$ and $y$ are exactly the multiples of $d$;
- the common divisors of $a$ and $b$ are exactly the divisors of $d$.

So $d$ is the greatest common divisor of $a$ and $b$, written $\gcd(a, b)$, and there are integers $x$ and $y$ with $ax + by = \gcd(a, b)$.
:::

The divisions must come to an end, because the remainders are whole numbers that become smaller each time and never fall below $0$. The last pair is $d, 0$, and the rest is the argument for $21$: both numbers are reached, so $d$ divides them, and $d$ is reached, so every common divisor divides $d$.

If $a$ and $b$ are not both $0$, this says: *the greatest number that divides both is the least positive number that one can reach.* That $\gcd(a, b)$ can be written as $ax + by$ is called *Bézout's identity*.

Changing the sign of $a$ or of $b$, or exchanging the two, changes neither what is reached nor the common divisors. So for all integers $a$ and $b$, not both $0$, there is such a number $d$. For $a = b = 0$ every integer is a common divisor, and there is no greatest. But the two statements hold with $d = 0$, and so one puts $\gcd(0, 0) = 0$.

Nobody had to factorise anything. We found what $1071$ and $462$ have in common without knowing a single prime factor of either.

Can one check the result without doing the divisions again?

:::pause yes
Somebody hands you a positive number $t$ and does not say how it was found. You check that $t$ divides $a$ and $b$, and that $t = ax + by$ for certain integers $x$ and $y$. Is this enough to know that $t$ is the greatest common divisor?
+++
Every common divisor of $a$ and $b$ divides $ax + by$, which is $t$. So none is greater than $t$, and $t$ is one itself.
:::

A positive number that divides both and is reached from both is their greatest common divisor, however it was found. So an answer that took many steps can be checked in two. For $21$ the first check is $1071 = 51 \cdot 21$ and $462 = 22 \cdot 21$. For the second we need the steps that reach $21$.

## Keeping the books

:::pause
We had $147 = 1071 - 2 \cdot 462$ and $21 = 462 - 3 \cdot 147$. How many steps of $1071$ and how many of $462$ lead to $21$?
+++
Put the first equation into the second: $21 = 462 - 3 \cdot (1071 - 2 \cdot 462) = -3 \cdot 1071 + 7 \cdot 462$.
:::

If there are many divisions, it is easier to go forwards and keep books. Write beside each remainder how it is reached from $1071$ and $462$. The first two lines cost nothing. Each later line is the line two places above it, minus the quotient times the line just above it, for the numbers in all three columns.

$$\begin{array}{r|rr|l} & 1071 & 462 & \\ \hline 1071 & 1 & 0 & \\ 462 & 0 & 1 & \\ 147 & 1 & -2 & \text{first} - 2 \cdot \text{second} \\ 21 & -3 & 7 & \text{second} - 3 \cdot \text{third} \\ 0 & 22 & -51 & \text{third} - 7 \cdot \text{fourth} \end{array}$$

The fourth line says $21 = -3 \cdot 1071 + 7 \cdot 462$, and that is the second check. The last line says $0 = 22 \cdot 1071 - 51 \cdot 462$. It looks useless, but do not throw it away. It is a *way back to $0$*: one walks, and ends where one began. The divisions together with these books are called the *extended Euclidean algorithm*. The quotients $2, 3, 7$ were only a means here. [What they know about the two numbers](/read/dev.nt.digits.euclid.what-euclid-writes-down) is another question.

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

Both terms on the right are multiples of $c$, so $b$ is one too. The same line also helps to prove that [a number cannot be factored into primes in two ways](/read/dev.nt.division.exponents.one-factorisation), apart from the order of the factors.

So from $3u + 5v = 0$ it follows that $u = 5k$ for some integer $k$, and then $v = -3k$. The ways back are the multiples of $(5, -3)$. With $6$ and $10$ in place of $3$ and $5$ they are the same, for one can divide $6u + 10v = 0$ by $2$. This is all that happens in general.

Let $a$ and $b$ be any integers other than $0$, and $d = \gcd(a, b)$. Write $a = da'$ and $b = db'$. Some $x$ and $y$ give $ax + by = d$, so $a'x + b'y = 1$, and a common divisor of $a'$ and $b'$ divides $1$. They are coprime. A pair $(u, v)$ is a way back to $0$ when $a'u = -b'v$. Then $b'$ divides $a'u$, and by Euclid's lemma it divides $u$. If $u = kb'$, then $v = -ka'$. And each of these pairs is a way back.

:::atom nt.division.linear-equation | All solutions
Let $a$ and $b$ be integers other than $0$, let $d = \gcd(a, b)$, and let $c$ be an integer. The equation $ax + by = c$ has a solution in integers if and only if $d$ divides $c$. If $(x_0, y_0)$ is one solution, then all solutions are

$$\Bigl( x_0 + k\,\frac{b}{d}, \ \ y_0 - k\,\frac{a}{d} \Bigr)$$

with an integer $k$, and each comes from exactly one $k$.
:::

The shortest way back, if one moves at all, is $\bigl(\frac bd, -\frac ad\bigr)$ or its opposite, and in the books of $1071$ and $462$ it was the last line: $22 = \frac{462}{21}$ and $51 = \frac{1071}{21}$. In the plane [the solutions lie on a line, equally spaced][^lines]. Equations between polynomials with integer coefficients, for which one wants only solutions in integers, are called *Diophantine*. Ours, $ax + by = c$, is the linear one with two unknowns.

[^lines]: ![lines]
  The points $(x, y)$ with integer coordinates. The light ones on the line through $0$ solve $3x + 5y = 0$, the dark ones $3x + 5y = 8$. The arrow is the shift by $(5, -3)$. In the shaded part no coordinate is negative.

### None of them is the first

Let $c$ be a multiple of $\gcd(a, b)$, so that there are solutions. Those for $c = 0$ can be added, and one of them is special, $(0, 0)$. If $c$ is not $0$, both are lost. The sum of two solutions reaches $2c$, which is another number. And whoever starts from the solution $(1, 1)$ of $3x + 5y = 8$ and whoever starts from $(6, -2)$ have equally good reasons.

But the solutions for $0$ act on the others as *shifts*, which can be done one after the other and undone. A shift takes solutions to solutions, and from any solution to any other there is exactly one shift. It is the same with the days of the calendar. Nobody can add the 3rd of May to the 9th of June. But from any day to any other it is a certain number of days, and any day will do to count from. A set like this, if it is not empty, is called a *torsor* for its shifts.

:::pause no
Between the solutions $(1, 1)$ and $(6, -2)$ of $3x + 5y = 8$ lies the midpoint. Is it a solution in integers too?
+++
The midpoint is $(\tfrac72, -\tfrac12)$. It lies on the line, but not on the grid. In the plane, [means of points are points again](/read/dev.grp.actions.torsor.points-without-origin). On the grid one can be sure of a solution only if the weights, whose sum is $1$, are also whole numbers. If $A$, $B$ and $C$ are solutions, then $A + B - C$ is always one, because it reaches $c + c - c$.
:::

::drills solutions

## Without change

Now back to the coins, and to the condition that we dropped: $x$ and $y$ must not be negative. We know all the ways in integers. Is there one among them without a negative number?

Take two numbers again, so that neither divides the other. Look for a positive number that is reached, but only with change. How can you be sure that you have seen every way that could help?

::live nt-division/own-pair show=books

If a number is reached, there are infinitely many ways to it, and unless it is $0$, none of them was special. But now that nothing may be negative, a single one decides. Take coins of $3$ and $5$. Somebody pays $23$ with six threes and one five. They can exchange five of the threes for three fives, and pay with one three and four fives. Such an exchange does not change the amount: $x$ falls by $5$, and $y$ rises by $3$. Begin with any way in which $x$ is not negative. There is one, since the opposite exchange makes $x$ larger. Then exchange as long as $x$ does not become negative. In the end $x$ is one of $0, 1, 2, 3, 4$. All ways differ by such exchanges, so wherever one begins, one ends at the same way. It is the one with the fewest threes, and so with the most fives. *If even here the number of fives is negative, nobody can pay the amount.* And if it is not negative, we have just paid.

So we need only look at $x$ from $0$ to $4$. Write the numbers $3x + 5y$ into [a table][^table]. The integer $y$ may be anything.

[^table]: ![table]
  $x$ runs to the right and $y$ upward. The table goes on above and below. The line lies between $y = 0$ and $y = -1$.

*Every integer stands in this table exactly once.* For each integer is reached from $3$ and $5$, and in all the ways to reach it, $x$ takes exactly the values that differ from one of them by a multiple of $5$. So there is exactly one way with $x$ from $0$ to $4$.

What stands above the line can be paid, and what stands below it cannot.

:::pause
Give the part of the table that you see in the picture a half turn about its centre. Each number comes to the place of another. What is the sum of the two?
+++
It is always $7$. The half turn takes the place $(x, y)$ to $(4 - x, -1 - y)$, and

$$3(4 - x) + 5(-1 - y) = 7 - (3x + 5y) .$$
:::

The half turn takes each $n$ to $7 - n$. For one place to the right adds $3$, and then the partner moves one place to the left and loses $3$. It is the same with $5$ for up and down. So the sum is the same for all pairs, and $0$ and $7$ are one of them. And the half turn puts the line on itself and exchanges its two sides. So of the two numbers $n$ and $7 - n$ *exactly one can be paid*. This is the mirror. In the row the amounts of both kinds are mixed. In the table a single line separates them, and one can see that they change places.

:::figure mirror
The amounts from $0$ to $7$ in the table. Each line between two circles goes through the centre and joins two amounts with the sum $7$. One of the two lies above the horizontal line between $y = 0$ and $y = -1$, and one below.
:::

Two friends can try it. They share a bill of $7$, each has coins of $3$ and $5$ only, and nobody gives change, not even the friend. *However they divide the bill into two whole amounts, one of them can pay and the other cannot.*

Now we can also read off the last one. The amount $0$ can be paid, with no coin at all, so $7$ cannot. Negative amounts cannot be paid, so everything above $7$ can. And the eight amounts from $0$ to $7$ form four pairs, with one of each pair on either side.

With coins of any coprime values $a$ and $b$, one exchanges $b$ coins of $a$ for $a$ coins of $b$. So the numbers $x$ run from $0$ to $b - 1$, and the sum of two partners is $a(b - 1) - b = ab - a - b$. If this is not negative, the integers from $0$ to $ab - a - b$ are $(a - 1)(b - 1)$ in number, and they form pairs. No number is its own partner, since exactly one of two partners can be paid.

:::atom nt.division.coins | Two kinds of coins
Let $a, b \ge 1$ be coprime integers. For every integer $n$, exactly one of $n$ and $ab - a - b - n$ can be paid with coins of $a$ and $b$. So the largest integer that cannot be paid is $ab - a - b$. And of the integers $n \ge 0$, exactly

$$\frac{(a - 1)(b - 1)}{2}$$

cannot be paid.
:::

The numbers $97$ and $101$ are coprime: the divisions $101 = 1 \cdot 97 + 4$ and $97 = 24 \cdot 4 + 1$ lead to $1$. The sum of two partners is $9797 - 198 = 9599$. So this is the largest amount that cannot be paid. The $9600$ amounts from $0$ to $9599$ form $4800$ pairs, and $4800$ amounts cannot be paid. We have counted them without a list.

:::recall guess
How did you come to your guess? The last amount is nearly the product of the two values, $9797$, and far from their sum. The count is about half of that.
:::

:::pause no
It is easy to calculate that $5000 = 97 \cdot 63 - 101 \cdot 11$. Can $5000$ be paid with coins of $97$ and $101$?
+++
No. The number $63$ lies between $0$ and $100$, so this is the way with the fewest coins of $97$, and still the other number is negative. Therefore its partner $9599 - 5000 = 4599$ can be paid. The half turn even says how: with $100 - 63 = 37$ coins of $97$ and $11 - 1 = 10$ coins of $101$.
:::

::drills coins

### A third kind of coin

Add a coin of $7$ to those of $3$ and $5$. Now only $1$, $2$ and $4$ are missing, for one can pay $5$, $6$ and $7$, and then add threes. In the row from $0$ to $4$ two amounts can be paid and three cannot, so the mirror is gone. If two friends divide a bill of $4$ into $2$ and $2$, neither of them can pay. With coins of $4$, $6$ and $7$ the mirror is there again: $1, 2, 3, 5, 9$ are missing, and their partners $8, 7, 6, 4, 0$ can be paid. Nothing else is missing, for one can pay $10$, $11$, $12$ and $13$, and then add fours. So with three kinds it may be there or not.

:::pause
With $3$, $5$ and $7$ more than half of the row is missing. Are there coins, of any number of kinds, with which there is a last amount that cannot be paid, but fewer than half of the amounts from $0$ to this one are missing? Find some, or a reason why there are none.
+++
There are none. Let $m$ be the last amount that cannot be paid. If $n$ can be paid, then $m - n$ cannot, for otherwise both together would pay $m$. So each amount in the row that can be paid has a partner that cannot, and different amounts have different partners.
:::

So one half of the theorem holds for all coins: *when two friends share a bill that cannot be paid, [they can never both pay][^bills].* Together they would have paid the bill. So if there is a last amount that cannot be paid, at least half of the row up to it is missing. For two kinds of coins with coprime values the other half of the theorem is always true as well: if the bill is the last amount that cannot be paid, it never happens that neither can pay.

[^bills]: ![bills]
  Each line is one way to divide the bill, on the left a bill of $7$ and on the right a bill of $4$. A full point is a part that can be paid. No line has two full points, and only on the right is there a line with none.

What did our proof of this need? For two kinds of coins all ways back to $0$ are multiples of one, and so there was a single exchange that we could carry on to the end. For $3$, $5$ and $7$ one may exchange five threes for three fives, or seven threes for three sevens, and these two are not multiples of one exchange. So this proof does not carry over. Whether the mirror is there has to be found out in another way, and for three kinds [no formula like $ab - a - b$][^frobenius] gives the last amount in all cases.

[^frobenius]: *Names, and how far one gets.* The last amount that cannot be paid is called the *Frobenius number* of the coins. J. J. Sylvester put the count for two kinds as a question to the readers of the *Educational Times* in 1884. For three kinds no finite list of polynomials like $ab - a - b$ can give the last amount in all cases. F. Curtis proved this in 1990 (*Mathematica Scandinavica* 67).

:::write whole-proof proof | One of the two, with nothing in front of you
Let $a, b \ge 1$ be coprime integers. Prove that for every integer $n$ exactly one of $n$ and $ab - a - b - n$ can be written as $ax + by$ with integers $x, y \ge 0$. You may use the theorem on all solutions of $ax + by = n$.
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
- The greatest number that divides both is the least positive number that one can reach from both, if they are not both $0$. So one can prove an answer in two lines, whoever found it.
- "Coprime" says that something is missing. Turn it into an equation, and it begins to work.
- To find all solutions, find one, and then all the ways back to $0$.
- To show that something cannot be done, look for the one attempt that would succeed if any did.
- If exactly half of something is left, look for a symmetry that exchanges the halves.
:::

## Problems

:::write change-for-one proof | One, with the fewest coins
Coins have the values $97$ and $101$, and change is given in the same coins. Somebody has to pay $1$. What is the least number of coins that change hands, if the coins given and the coins returned are counted together?
+++
First one way. The books begin with $101 = 1 \cdot 97 + 4$ and $97 = 24 \cdot 4 + 1$. So

$$1 = 97 - 24 \cdot (101 - 97) = 25 \cdot 97 - 24 \cdot 101 .$$

Here $25$ coins of $97$ are given and $24$ coins of $101$ are returned, $49$ coins in all.

Now all the others. The numbers $97$ and $101$ are coprime, so the solutions of $97x + 101y = 1$ are $(25 + 101k, \ -24 - 97k)$. For $k \ge 1$ the first number is at least $126$. For $k \le -1$ it is at most $-76$. So for each other solution more than $49$ coins of $97$ alone change hands.

Whoever gives coins of one value and gets coins of the same value back only adds to the count. So the least number is $49$.
:::

:::write twelve-notes proof | Twelve notes
On a piano the names of the notes repeat after $12$ keys, black ones included. Imagine a keyboard without end, on which each key has one name. Start at some note and go up by $7$ keys, again and again. Show that you meet all twelve names before the first one returns. If you go up by $4$ keys each time, you meet only three. Now let there be $n$ names in place of $12$, and steps of $k$ keys, with $n, k \ge 1$. How many names do you meet, and after how many steps does the first one return?
+++
After $x$ steps the first name is back exactly when $kx = ny$ for some integer $y$. Then $(x, -y)$ is a way back to $0$ from $k$ and $n$, and we know all of these.

Let $d = \gcd(n, k)$. In the ways back to $0$, $x$ is a multiple of $\frac nd$, and every multiple occurs. So the first name returns after $\frac nd$ steps, and not before.

If two of the first $\frac nd$ notes, after $x$ and after $x' > x$ steps, had the same name, then $x' - x$ steps would lead back to the first name. But $0 < x' - x < \frac nd$. So these $\frac nd$ names are different. After that they repeat, and we meet exactly $\frac nd$ names.

For $n = 12$ and $k = 7$ this is $12$, and for $k = 4$ it is $3$. All names are met exactly when $n$ and $k$ are coprime.
:::

::problem x.nt.division.hundred

:::write three-kinds proof | Six, ten and fifteen
Coins have the values $6$, $10$ and $15$, and no change is given. Any two of these values have a common divisor greater than $1$. Is there a last amount that cannot be paid? If there is, find it.
+++
The theorem on two kinds of coins cannot be used for any two of the three, because no two are coprime. For two of them alone there is no last amount. But it can be used for the halves of $6$ and $10$.

With $6$ and $10$ one pays the even numbers $2m$ for which $m$ can be paid with $3$ and $5$. These are all even numbers from $0$ on except $2$, $4$, $8$ and $14$.

Two coins of $15$ are worth five coins of $6$. So at most one coin of $15$ is needed. An even amount is then paid without it, and an odd amount with exactly one.

- *Even amounts.* Only $2$, $4$, $8$ and $14$ cannot be paid.
- *Odd amounts.* The amount $n$ can be paid exactly when $n - 15$ can be paid with $6$ and $10$. This fails when $n$ is below $15$, and when $n - 15$ is $2$, $4$, $8$ or $14$, so for $17$, $19$, $23$ and $29$.

So there is a last one, and it is $29$.
:::

:::write hundred-missing proof | Exactly a hundred
Somebody has coins of several kinds, and nobody gives change. Exactly $100$ whole amounts greater than $0$ cannot be paid with them. Which numbers can the largest of these amounts be?
+++
Let $m$ be the largest amount that cannot be paid.

*What is impossible.* There are $100$ different whole amounts from $1$ to $m$ that cannot be paid, so $m \ge 100$. And if $n$ can be paid, $m - n$ cannot. So of the $m + 1$ amounts from $0$ to $m$ at least half cannot be paid. This gives $m + 1 \le 200$, and $m \le 199$.

*What is possible.* Two kinds of coins give only one of these numbers. They leave $\frac{(a - 1)(b - 1)}{2} = 100$ amounts, and then the last one is $ab - a - b = (a - 1)(b - 1) - 1$, which is always $199$, as with coins of $2$ and $201$. So allow many kinds, and choose first which amounts shall be missing. Let $m$ be any number from $100$ to $199$. Besides $m$, the numbers from $1$ to $99$ shall be missing. Take as coins all values from $100$ to $2m + 1$ except $m$.

- No amount from $1$ to $99$ can be paid, because each coin is worth at least $100$.
- The amount $m$ cannot be paid. There is no coin of this value, and two coins are worth at least $200$.
- The other amounts from $100$ to $2m + 1$ are paid with one coin. Every larger amount becomes one of $m + 1, \dots, 2m + 1$ if one takes away coins of $m + 1$, and so it can be paid too.

So exactly $100$ amounts are missing, and $m$ is the last of them. All numbers from $100$ to $199$ occur, and no others.
:::

:::write one-floor-up proof | Two very long numbers
The number $2^{1000} - 1$ has $302$ digits, and $2^{360} - 1$ has $109$. Find their greatest common divisor, and prove that your answer is right.
+++
*How one may come to it.* A few common prime factors are found soon, such as $3$, but nobody tells us when we have them all. And a division with remainder takes long in decimal digits, and the digits of the remainder do not show how it comes from the two exponents. So try small exponents: $2^6 - 1 = 63$ and $2^4 - 1 = 15$ have the greatest common divisor $3 = 2^2 - 1$, and $2^6 - 1 = 63$ and $2^3 - 1 = 7$ have $7 = 2^3 - 1$. It looks as if the same thing happened one floor higher, in the exponents. Then a division of the exponents must also be a division of the numbers.

*The step.* Let $m, n \ge 1$ and $m = qn + r$ with $0 \le r < n$. Then

$$2^m - 1 = 2^r\,(2^{qn} - 1) + (2^r - 1) .$$

With $z = 2^n$, the number $z - 1$ divides $z^q - 1 = 2^{qn} - 1$. For $q \ge 1$ the quotient is $1 + z + \dots + z^{q - 1}$, and for $q = 0$ it is $0$. So $2^m - 1$ is a multiple of $2^n - 1$ plus $2^r - 1$. Therefore the pair $2^m - 1,\ 2^n - 1$ and the pair $2^n - 1,\ 2^r - 1$ reach the same numbers, and have the same greatest common divisor.

*The end.* This is the step from $m, n$ to $n, r$, carried out in the exponents. Repeat it until the exponents are $g, 0$ with $g = \gcd(m, n)$. Then the numbers are $2^g - 1$ and $2^0 - 1 = 0$, and their greatest common divisor is $2^g - 1$.

For $1000 = 2 \cdot 360 + 280$, $360 = 280 + 80$, $280 = 3 \cdot 80 + 40$ and $80 = 2 \cdot 40$ we get $g = 40$. The answer is $2^{40} - 1 = 1099511627775$.
:::
