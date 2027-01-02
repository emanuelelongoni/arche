title: What a clock can know
question: What do remainders know about an equation?
design: remainders
needs: remainders and primes, Fermat's congruence, a polynomial in one unknown over a field, other than $0$, has at most as many zeros as its degree; binomial coefficients
colour: #1b6e75
form: chapters

# Eleven more than a cube
@ What does it mean that nothing turns up?

Here are two equations that look alike:

$$y^2 = x^3 + 17, \qquad y^2 = x^3 + 11 .$$

We look for whole numbers. So we want a cube that becomes a square when one adds $17$, or when one adds $11$. Negative cubes are allowed. For the first equation this is easy: $-8 + 17 = 9$ is a square, and so is $8 + 17 = 25$.

*And for the second?* The cube $27$ gives $38$, and $64$ gives $75$. No luck yet.

:::piece hunt
:::

*Try some $x$, and then let the machine go on.* It writes down the hits, and also each $x$ for which the sum misses a square by $3$ or less.

With $17$ there are hits at $-2$, $-1$, $2$, $4$ and $8$, then at $43$ and $52$, and after that nothing for a long time. At $5234$ there is one more. With $11$ there are near misses. For $x = 13$ you get $2208$, and $47^2$ is $2209$. For $x = 40$ you get $64\,011$, and $253^2$ is $64\,009$. But up to $100\,000$ there is no hit. Does this mean anything?

:::try chance
Among numbers near $v$ about one in $2\sqrt v$ is a square. If the numbers $x^3 + 11$ behaved as if chosen by chance, how many hits would you still expect above $x = 100\,000$?
+++ A hint
Near $x^3$ about one number in $2x^{3/2}$ is a square. Add these chances, or take an integral.
+++ Ours
We add $\frac1{2x^{3/2}}$ for all $x$ above $N = 100\,000$. The integral of $\frac12 x^{-3/2}$ from $N$ to infinity is $\frac1{\sqrt N}$, and here that is about $0.003$.

So one would bet three hundred to one that nothing more will come. But the numbers $x^3 + 11$ are not chosen by chance, and a good bet is not a proof.
:::

The machine goes through the $x$ one by one. Wherever it stops, infinitely many $x$ are left. We need something that speaks about all $x$ at once. Here is a first try. If two numbers are equal, they leave the same remainder, whatever we divide by. Divide by $8$.

:::try eight
Suppose $y^2 = x^3 + 11$. Show that $x$ is odd, and then even that $x$ leaves the remainder $1$ on division by $4$.
+++ A hint
Which remainders do squares leave on division by $8$?
+++ Another hint
If $x$ is odd, then $y$ is even. So $y^2$ is divisible by $4$.
+++ Ours
Squares leave $0$, $1$ or $4$ on division by $8$. If $x$ were even, $x^3$ would be divisible by $8$, and $y^2$ would leave the same remainder as $11$. That is $3$. So $x$ is odd.

Then $x^3 + 11$ is even, so $y$ is even, and $4$ divides $y^2$. So $x^3$ leaves the same remainder as $-11$ on division by $4$, which is $1$, for $-11 = 4 \cdot (-3) + 1$. An odd number $x$ has $x^2 \equiv 1 \pmod 4$, so $x^3 \equiv x$, and $x$ leaves the remainder $1$.
:::

Three quarters of all $x$ are settled in a few lines, up to infinity in both directions. Remainders do know something about this equation. Do they know everything?

We shall often count around a circle, as on the face of a clock: after $m - 1$ comes $0$ again. So we speak of the *clock* $m$. That two numbers agree on this clock means that they leave the same remainder on division by $m$, or that $m$ divides their difference. We write $a \equiv b \pmod m$.

:::answer 0
**What do remainders know about an equation?** Guess. Could they show that $y^2 = x^3 + 11$ has no solution? Could they show of some other equation that it has one?
:::

# A no is for ever
@ Which clock should one ask?

Take the number $2028$. Is it a sum of two squares? A sum of two cubes, if negative ones are allowed? A sum of three fifth powers? Some of these questions have endlessly many cases. Each has a clock that answers at once.

:::piece clocks
:::

*Choose a power and how many of them may be added. Then look for a clock on which $2028$ is out of reach.* The filled places are the sums that occur.

If the place of $2028$ stays empty on a single clock, the matter is closed. No computer needs to look. But if it is filled on every clock you try, the question is still open.

:::try powers
Find a clock that forbids two squares, one that forbids two cubes, one that forbids three fifth powers, and one that forbids eleven fourth powers. In each case give the few numbers one has to check.
+++ A hint
Look for clocks on which the power in question takes very few values.
+++ Another hint
For squares and cubes try powers of $3$, for fourth powers a power of $2$, for fifth powers a prime.
+++ Ours
On the clock $9$ squares are $0, 1, 4, 7$. Sums of two of them are $0, 1, 2, 4, 5, 7, 8$. But $2028 = 9 \cdot 225 + 3$.

On the same clock cubes are $0, 1, -1$. Sums of two of them lie between $-2$ and $2$, and $3$ is not among them.

On the clock $11$ fifth powers are $0, 1, -1$, and three of them add up to something between $-3$ and $3$. But $2028 = 11 \cdot 184 + 4$.

On the clock $16$ fourth powers are $0$ and $1$. Eleven of them add up to at most $11$. But $2028 = 16 \cdot 126 + 12$.
:::

Why is $11$ the right clock for fifth powers? On the clock $7$ fifth powers go everywhere, and on the clock $13$ too. The reason is Fermat's congruence: if a prime $p$ does not divide $x$, then $x^{p-1} \equiv 1 \pmod p$. If $5$ does not divide $p - 1$, there is an $e > 0$ for which $p - 1$ divides $5e - 1$. Then $(x^5)^e = x$ on the clock $p$ for every $x$, so different places have different fifth powers, and every place is one. It is another matter if $p - 1$ is a multiple of the exponent.

:::law Few values
Let $p$ be a prime, and let $p - 1 = nd$. Then $n$-th powers take at most $d + 1$ values on the clock $p$: the value $0$, and at most $d$ others.
:::

For if $c = x^n$ is not $0$, then $c^d = x^{p-1} = 1$ on this clock. And $c^d = 1$ has at most $d$ solutions there, because a polynomial of degree $d$ in one unknown has at most $d$ zeros on the clock of a prime.

So for $n$-th powers one asks the primes that are one more than a small multiple of $n$: $11$ for fifth powers, with $d = 2$, and $7$ and $13$ for sixth powers. Powers of the primes that divide $n$ are worth asking too, such as $9$ for cubes and $16$ for fourth powers. [Exactly $d$ values besides $0$ occur, and one can say which.](A:nt.remainders.power-classes)

:::read R:dev.nt.remainders.power-classes.eleven-hours | Which modulus shows that an equation has no solution?
There you hunt for the clock of another equation, and you see which numbers are certainly not a sum of three cubes.
:::

## Not every clock is worth a question

One need not try the clock $10$ if one has tried $2$ and $5$. If there is a solution on the clock $2$ and one on the clock $5$, there is one on the clock $10$, for [remainders on clocks without a common factor can be prescribed at will](A:grp.products.crt-congruences). Take an $x$ that agrees with the first solution on the clock $2$ and with the second on the clock $5$, and do the same for $y$.

:::law One prime at a time
A polynomial equation with whole coefficients has a solution on every clock if it has one on each clock $p^e$, where $p$ is a prime and $e \ge 1$.
:::

[The numbers of solutions are even multiplied.](A:nt.remainders.one-prime-power) For a clock $m > 1$ take for each prime that divides $m$ the largest power of it that divides $m$. The number of solutions on the clock $m$ is the product of the numbers on these clocks. (They must have no common factor: $x^2 = 0$ has one solution on the clock $2$, two on the clock $8$, and four on the clock $16$.)

But the powers count. Two squares can give $2028$ on the clock $3$, by $0 + 0$, and on the clock $9$ they cannot.

## A clock on the back of a book

A no is certain, and this makes a clock a good guard. For some decades books carried a number with ten digits. The first nine say which book it is. The tenth is chosen so that a certain sum is divisible by $11$: ten times the first digit, nine times the second, and so on to once the last. If the last would have to be $10$, one writes X.

:::piece book
:::

*Spoil the number: change one digit, or let two neighbours change places.* Can you do it so that the clock does not notice?

:::try book
Show that the clock $11$ notices every single wrong digit, and every exchange of two different digits, neighbours or not. Then show that with the same sum on the clock $10$ some mistakes would pass.
+++ A hint
By how much does the sum change?
+++ Ours
If the digit with the factor $w$ changes by $t$, the sum changes by $wt$. Here $w$ is one of $1, \dots, 10$, and $t$ is not $0$ and lies between $-10$ and $10$. The prime $11$ divides neither $w$ nor $t$, so it does not divide $wt$.

If the digits $a$ and $b$ with the factors $v$ and $w$ change places, the sum changes by $(v - w)(b - a)$. Neither factor is $0$, and both are smaller than $11$ in size. So again $11$ does not divide the change.

On the clock $10$ a digit with the factor $2$ may be changed by $5$, and the sum moves by $10$. Nobody notices.
:::

In January 2007 books went over to thirteen digits and the clock $10$, with the factors $1$ and $3$ in turn. There a single wrong digit is still noticed, because $1$ and $3$ have no factor in common with $10$. But if $1$ and $6$ stand side by side and change places, nothing is noticed: the sum moves by $2 \cdot 5$.

In this guard you can see what a clock does. It compares two things without seeing them, and it sees only a remainder. *If the remainders differ, the things differ.* If they agree, this alone does not show that the things are equal. An equation is such a comparison too, with infinitely many cases at once.

# Ask them all
@ What if no clock says no?

Back to $y^2 = x^3 + 11$. Which clock forbids it? On the clock $7$ there is the solution $x = 0$, $y = 2$. On the clock $9$ there is $x = 2$, $y = 1$, on the clock $13$ there is $x = 1$, $y = 5$. On each clock up to $13$ one of the numbers $0$, $1$, $2$ will do for $x$.

You may go on. Perhaps one has to go further. Or perhaps $11$ is a bad choice, and with another number in its place a clock would object?

:::law No clock ever objects
Let $k$ be any whole number. Then $y^2 = x^3 + k$ has a solution on every clock.
:::

So for this whole family no single clock can show that there is no solution. This speaks of infinitely many equations and infinitely many clocks, and one can prove it. By the law of one prime at a time we need only look at the clocks $p^e$. We begin with the two smallest primes, because they behave differently.

:::try two
Show that $y^2 = x^3 + k$ has a solution on the clock $2^e$, for every $k$.
+++ A hint
On this clock different odd numbers have different cubes. Why? And what follows?
+++ Another hint
Try $y = 1$ if $k$ is even, and $y = 2$ if $k$ is odd.
+++ Ours
Let $x$ and $z$ be odd, and let $2^e$ divide $x^3 - z^3 = (x - z)(x^2 + xz + z^2)$. The second factor is a sum of three odd numbers, so it is odd. So $2^e$ divides $x - z$. Different odd places of the clock have different cubes. There are finitely many of them, and their cubes are odd again. So every odd number is a cube on the clock $2^e$.

If $k$ is even, $1 - k$ is odd, so it is a cube $x^3$, and $1^2 = x^3 + k$. If $k$ is odd, $4 - k$ is odd, so it is a cube, and $2^2 = x^3 + k$.
:::

## One digit more

For an odd prime $p$ we need not look at all the powers $p^e$. From a suitable solution on the clock $p$ one can climb.

:::piece climb
:::

*Choose a prime. Then take one more digit, and again.* At each step there are $p$ candidates.

Each time exactly one candidate fits. Suppose $y^2 \equiv a \pmod{p^e}$, where the odd prime $p$ does not divide $y$. We want to improve $y$ to $y + p^e t$. Its square is $y^2 + 2p^e t y$ plus a multiple of $p^{e+1}$. Write $a - y^2 = p^e s$. Then we need

$$2yt \equiv s \pmod p .$$

As $p$ does not divide $2y$, there is exactly one such $t$ on the clock $p$.

:::law One digit more
Let $p$ be an odd prime that does not divide $a$. If $a$ is a square on the clock $p$, it is one on every clock $p^e$.
:::

[This is the simplest case of a lemma of Kurt Hensel](A:nt.padic.hensel). It is Newton's method for finding zeros, on clocks: each step corrects the error that is left.

:::try three
Show that $y^2 = x^3 + k$ has a solution on the clock $3^e$, and on the clock $p^e$ for every prime $p$ that leaves $2$ on division by $3$.
+++ A hint
On the clock $3$ we have $x^3 \equiv x$. Find an $x$ for which $x^3 + k$ is $1$.
+++ Another hint
For $p = 3n + 2$ show that different places of the clock $p$ have different cubes. Raise $x^3$ to the power $2n + 1$.
+++ Ours
On the clock $3$ take $x = 1 - k$. Then $x^3 + k \equiv x + k = 1$. This is a square on the clock $3$ and not divisible by $3$. So $x^3 + k$ is a square on every clock $3^e$.

Let $p = 3n + 2$ be odd; the prime $2$ is settled. Then $(x^3)^{2n+1} = x^{6n+3} = x^{2(p-1)} \cdot x$, and by Fermat this is $x$ again, also for $x = 0$. So one can get $x$ back from its cube. Different places have different cubes, and each place of the clock $p$ is a cube. Choose $x$ with $x^3 \equiv 1 - k$. Then $x^3 + k \equiv 1$, and we climb as before.
:::

There remain the primes that leave $1$ on division by $3$: $7, 13, 19, 31$ and so on. On their clocks only a third of the places other than $0$ are cubes, and half are squares. If $p$ divides $k$, then $x = 1$ and $y = 1$ will do on the clock $p$. But if not? For each single prime one can look. We have to know it for all of them. Could it be that for some huge prime no square is $11$ more than a cube?

One does not see how to write down a solution. But perhaps it is enough to *count* them.

:::read R:dev.nt.remainders.every-clock.half-and-third | If an equation has a solution modulo every number, has it one in integers?
Even in one unknown the answer is no. There you see why a half and a third can hide behind all clocks, and for which equations one clock does decide.
:::

:::answer 1
A no is for ever. And if all clocks say yes? **What do remainders know about an equation?** Compare with what you wrote at the beginning.
:::

# Add over the whole clock
@ Can one count without looking?

On the clock $p$ there are $p^2$ pairs $(x, y)$. Some of them satisfy $y^2 = x^3 + k$. How many?

:::piece count
:::

*Choose a prime and a $k$, and guess before you count.* Which numbers come up again and again? Write down for each prime the remainder of the number on division by $p$.

For $p = 5, 11, 17$ the number is always $p$. That is no surprise: each place is the cube of exactly one $x$, so for each $y$ there is exactly one $x$. For $7$, $13$ and $19$ the numbers jump about. For $k = 11$ they are $2$, $18$ and $11$. (On the clock $7$ this is $k = 4$.) But one remainder never comes, unless $k$ is $0$: the remainder $0$.

A sum over the whole clock can be simpler than each of its parts. Add up all $j$-th powers:

$$S_j = 0^j + 1^j + 2^j + \cdots + (p-1)^j .$$

If $c$ is not $0$ on the clock $p$, then $cx$ runs through the whole clock when $x$ does. So $S_j \equiv c^j S_j$. The sum does not change if it is multiplied by $c^j$. So if there is a $c$ other than $0$ with $c^j \ne 1$, the sum must be $0$.

:::law The sum of all powers
Let $p$ be a prime and $j \ge 1$. On the clock $p$ the sum $S_j$ is $-1$ if $p - 1$ divides $j$, and $0$ otherwise.
:::

:::try sums
Prove the rest: that such a $c \ne 0$ exists if $p - 1$ does not divide $j$, and that the sum is $-1$ if it does.
+++ A hint
By Fermat you may replace the exponent in $c^j$ by its remainder on division by $p - 1$, if $c$ is not $0$. The term $0^j = 0$ stays by itself.
+++ Ours
Let $r$ be the remainder of $j$ on division by $p - 1$. Then $c^j = c^r$ for every $c$ that is not $0$. If $0 < r < p - 1$, the equation $c^r = 1$ has at most $r$ solutions on the clock $p$, fewer than there are places other than $0$. So there is a $c \ne 0$ with $c^r \ne 1$.

If $p - 1$ divides $j$, then each term except $0^j = 0$ is $1$. There are $p - 1$ of them, and $p - 1 \equiv -1$.
:::

With this one can count. First we need a formula that knows how many $y$ have the square $a$. For an odd prime write $h = \frac{p-1}2$. Then [$a^h$ is $1$ on the clock $p$ if $a$ is a square other than $0$, and $-1$ if $a$ is no square](A:nt.reciprocity.euler-criterion). And in the first case there are two $y$, in the second none, and for $a = 0$ there is one. So in all three cases

$$\text{the number of } y \text{ with } y^2 \equiv a \text{ is } 1 + a^h \text{ on the clock } p .$$

A polynomial counts for us. Now let $a = x^3 + k$, and add over all $x$. The sum of the ones is $p \equiv 0$. So the number $N$ of solutions satisfies

$$N \equiv \sum_x (x^3 + k)^h = \sum_i \binom hi k^{h-i} S_{3i} \pmod p .$$

(For $i = 0$ the sum $S_0$ has $p$ terms equal to $1$, so it is $0$ too.) Almost all the $S_{3i}$ are $0$. The exponent $3i$ is at most $3h = \frac32(p - 1)$, so the only multiple of $p - 1$ among them, apart from $0$, is $p - 1$ itself. It occurs if $p$ leaves $1$ on division by $3$, and then $i = \frac{p-1}3$.

:::law The remainder of the count
Let $p$ be a prime that leaves $1$ on division by $3$, and let $N$ be the number of solutions of $y^2 = x^3 + k$ on the clock $p$. Then

$$N \equiv -\binom{(p-1)/2}{(p-1)/3}\, k^{(p-1)/6} \pmod p .$$
:::

For $p = 7$ this is $N \equiv -\binom32 k = -3k$. For $k = 11$ that is $-33$, which leaves $2$. Compare it with what you counted.

And now look at the right side. In the binomial coefficient only numbers up to $\frac{p-1}2$ are multiplied, and $p$ divides none of them. If $p$ does not divide $k$ either, then the right side is not $0$ on the clock $p$. *So $N$ is not divisible by $p$. So $N$ is not $0$.* There is a solution, and we have not seen it.

The remainder $0$ would not have been enough, for $0$ itself is a multiple of $p$. (Here it comes only if $p$ divides $k$, and then one can see the solutions of $y^2 = x^3$: they are the pairs $(t^2, t^3)$, one for each $t$, so $N = p$. For $x = 0$ gives $y = 0$ and comes only from $t = 0$. And if $x \ne 0$, only $t = \frac yx$ is possible, and it does, since $t^2 = \frac{x^3}{x^2} = x$ and $t^3 = tx = y$.) A remainder other than $0$ promises something. The remainder $0$ by itself promises nothing.

:::try gap
Finish the proof that no clock ever objects. Let $p$ leave $1$ on division by $3$. Find a solution on the clock $p$ from which one can climb to all clocks $p^e$. What if $p$ divides $k$? What if $y \equiv 0$?
+++ A hint
If $p$ divides $k$, begin with $x = 1$ and $y = 1$. If not, any solution will do: if $p$ does not divide $y$, keep $x$, and if it does, keep $y$ and improve $x$.
+++ Ours
If $p$ divides $k$, start with $x = 1$ and $y = 1$. If not, take the solution that must be there.

If $p$ does not divide $y$, then $x^3 + k$ is a square on the clock $p$ and not divisible by $p$. By the law of one digit more it is a square on every clock $p^e$.

If $p$ divides $y$, then $x^3 \equiv -k$ on the clock $p$, and $p$ does not divide $k$ here. So $p$ does not divide $x$. Keep $y$, and suppose $x^3 + k - y^2 = p^e s$. Replace $x$ by $x + p^e t$. The cube changes by $3x^2 p^e t$ and a multiple of $p^{e+1}$. So we need $3x^2 t \equiv -s \pmod p$, and that can be solved, because $p$ divides neither $3$ nor $x$.
:::

The gap is closed. Whatever $k$ is, there is no clock that forbids a square $k$ more than a cube.

:::try six
Let $p$ leave $1$ on division by $3$, and let $p$ not divide $k$. Show that the solutions with $x \ne 0$ and $y \ne 0$ come in groups of six. What does $N$ leave on division by $6$, depending on $k$? Check it with the numbers $2, 18, 11$ for $k = 11$ and $p = 7, 13, 19$.
+++ A hint
On the clock $p$ there are three numbers $w$ with $w^3 = 1$.
+++ Ours
There is a $c$ with $c^{(p-1)/3} \ne 1$ and $c \neq 0$, because the equation $c^{(p-1)/3} = 1$ has at most $\frac{p-1}3$ solutions. So $w = c^{(p-1)/3}$ is a third root of $1$ other than $1$, and $1, w, w^2$ are three different ones. With $(x, y)$ also $(w^i x, \pm y)$ are solutions. If $x$ and $y$ are not $0$, these are six different ones.

Solutions with $x = 0$: there are $2$ if $k$ is a square on the clock, else $0$. Solutions with $y = 0$: there are $3$ if $-k$ is a cube, else $0$. Both at once do not happen, since $k \ne 0$. So $N$ leaves $0$, $2$, $3$ or $5$.

For $p = 7$ we have $11 \equiv 4 = 2^2$, and $-4 = 3$ is no cube: remainder $2$. For $p = 13$: $11$ is no square, and $-11 \equiv 2$ is no cube: $18$ leaves $0$. For $p = 19$: $11 \equiv 7^2$, and $-11 \equiv 8$ is a cube: $11$ leaves $5$.
:::

:::read R:dev.nt.remainders.no-permutation.seven-against-three | Which polynomials cannot shuffle the remainders?
The same sums, put to another use: why no polynomial that has degree three on the clock $7$ can take seven different values there.
:::

:::read R:dev.nt.remainders.negative-powers.second-factor | Why does $p^2$ divide the numerator of $1 + \frac12 + \cdots + \frac1{p-1}$ for primes $p \ge 5$?
Sums with negative powers, on the clock $p^2$.
:::

# The clock that the solution brings
@ Can clocks still say no?

No clock forbids $y^2 = x^3 + 11$. So remainders cannot show that there is no solution. That seems to follow. But it does not. We have shown only that no clock *chosen beforehand* forbids it. What if each pair $x, y$ had its own clock?

A sum of two cubes comes apart: $x^3 + M^3 = (x + M)(x^2 - Mx + M^2)$. So let us try to turn the right side into one, and to keep something simple on the left.

:::try sixteen
Add the same square to both sides of $y^2 = x^3 + 11$, so that the right side becomes a sum of two cubes. Find such a square.
+++ A hint
You need a cube that is $11$ larger than a square.
+++ Ours
$27 - 11 = 16$ is a square. So add $16 = 4^2$. Of the other small cubes, $1 - 11$ and $8 - 11$ are negative, and $64 - 11 = 53$ is no square. Farther out there is another one: $15^3 - 11 = 3364 = 58^2$. It would do as well, but the numbers are larger.
:::

So we get

$$y^2 + 16 = x^3 + 27 = (x + 3)(x^2 - 3x + 9) .$$

A sum of two squares has to come apart in a certain way. Which numbers can divide a square plus $16$? Or, to begin with something simpler, a square plus $1$?

:::piece divisors
:::

*Collect the primes that divide the numbers $1 + 1$, $4 + 1$, $9 + 1$ and so on.* Which primes never come?

After a hundred numbers $5$, $13$, $17$, $29$ and $37$ have been there, and none of $3$, $7$, $11$, $19$, $23$. No prime that leaves $3$ on division by $4$ has turned up. Is that so for ever? Here every prime $p$ is a clock on which $-1$ is a square or not. So we ask on which clocks it is.

:::law Where minus one is a square
Let $p$ be an odd prime that divides $y^2 + a^2$ but not $a$. Then $p$ leaves $1$ on division by $4$.
:::

For then $p$ does not divide $y$ either. On the clock $p$ we have $y^2 = -a^2$. Raise both sides to the power $h = \frac{p-1}2$. By Fermat $y^{p-1}$ and $a^{p-1}$ are $1$. What remains is $1 = (-1)^h$. So $h$ is even. [And on every such clock $-1$ really is a square.](A:nt.reciprocity.minus-one)

:::try eleven
Show that $y^2 = x^3 + 11$ has no solution in whole numbers. You know already that $x$ leaves $1$ on division by $4$.
+++ A hint
What does $x^2 - 3x + 9$ leave on division by $4$?
+++ Another hint
If all prime factors of an odd positive number leave $1$ on division by $4$, what does the number itself leave?
+++ Ours
Suppose there is one. On division by $8$ we saw that $x \equiv 1 \pmod 4$. So $x^2 - 3x + 9 \equiv 1 - 3 + 9 = 7$, which leaves $3$ on division by $4$. This number is odd. It is also positive, because it is $\left(x - \frac32\right)^2 + \frac{27}4$.

A product of primes that all leave $1$ on division by $4$ leaves $1$ again. So $x^2 - 3x + 9$ has a prime factor $q$ that leaves $3$. It divides $(x + 3)(x^2 - 3x + 9) = y^2 + 4^2$, and as it is odd, it does not divide $4$. By the law it leaves $1$. This cannot be.
:::

So the search is over. *There is no cube that becomes a square when one adds $11$,* neither among the numbers up to $100\,000$ nor beyond.

And it was remainders that showed it, together with one thing that no clock sees: $x^2 - 3x + 9$ is positive. We needed that. The number $-5$ also leaves $3$ on division by $4$, and its only prime factor is $5$.

How does this fit with the clocks that all said yes? Take any pair $x, y$ with $x \equiv 1 \pmod 4$. The number $x^2 - 3x + 9$ has a prime factor $q$ that leaves $3$, and on the clock $q$ the two sides $y^2 + 16$ and $x^3 + 27$ are different: the second is $0$, and the first is not. So $q$ refutes this pair. For another pair it may be another $q$. For $x = 5$ it is $19$, for $x = 9$ it is $7$, for $x = 13$ it is $139$. A clock that refutes all pairs at once does not exist.

That there is some clock for each pair is no wonder. If two numbers differ, every clock larger than their difference notices it. But for that one has to know already that they differ. Here we can say *beforehand* where to look. If $x$ does not leave $1$ on division by $4$, the clock $4$ refutes the pair. If it does, one of the prime factors of $x^2 - 3x + 9$ refutes it, whatever $y$ is.

## A whole family

What was special about $11$? It is a cube minus a square, $27 - 16$, and a few remainders are right.

:::law A cube minus a square
Let $M$ be a number that leaves $3$ on division by $4$. Let $N$ be an even number, other than $0$, without a prime factor that leaves $3$ on division by $4$. Then $y^2 = x^3 + M^3 - N^2$ has no solution in whole numbers.
:::

:::try family
Prove it. Then find five numbers $k$ other than $11$ for which it says that no square is $k$ more than a cube. $M$ may be negative.
+++ A hint
Go through the proof for $11$ again, with $k = M^3 - N^2$. What does $k$ leave on division by $4$?
+++ Ours
$M^3$ leaves $3$ on division by $4$, and $N^2$ leaves $0$. So $k$ leaves $3$. If $x$ were even, $y^2$ would leave $3$ on division by $4$, and no square does. So $x$ is odd, $y$ is even, and $x^3 \equiv -k \equiv 1 \pmod 4$. So $x \equiv 1$.

Now $y^2 + N^2 = x^3 + M^3 = (x + M)(x^2 - Mx + M^2)$. The last factor leaves $1 - 3 + 1$, that is, $3$ on division by $4$. It is positive, because it is $\left(x - \frac M2\right)^2 + \frac34M^2$ and $M \ne 0$. So it has a prime factor $q$ that leaves $3$. This $q$ divides $y^2 + N^2$ and, by assumption, not $N$. That contradicts the law on minus one.

With $M = 3$: $N = 2$ gives $23$, and $N = 10$ gives $-73$. With $M = -1$: $N = 2$ gives $-5$, $N = 4$ gives $-17$, and $N = 8$ gives $-65$. With $M = 7$ and $N = 2$ one gets $339$.
:::

So $x^3 - 5$ is never a square, [as one can also show with ideals](A:nt.ideals.mordell). For other $k$ other tricks are needed. For $17$ there can be none, since there are solutions. And between these there are numbers $k$ for which one leaves the whole numbers altogether and calculates with numbers such as $y + \sqrt{-2}$.

:::try why
For $k = 17$ there are solutions, for instance $x = 2$ and $y = 5$. Now $17 = 1^3 + 4^2$ is a cube *plus* a square. Where does the proof break for a number $k = M^3 + N^2$?
+++ A hint
Which side do the two squares stand on?
+++ Ours
Now $y^2 - N^2 = x^3 + M^3$. The left side is $(y - N)(y + N)$, and every prime divides some number of this form. So a prime factor on the right that leaves $3$ on division by $4$ is no contradiction. Take $M = 1$, $N = 4$, $x = 2$, $y = 5$: on both sides stands $9 = 3 \cdot 3$, and $3$ is such a prime.

Nor can $17$ be hidden among the numbers of the law. They all leave $3$ on division by $4$, and $17$ leaves $1$.
:::

:::answer 2
All clocks said yes, and yet remainders, together with one sign, have shown that there is no solution. **What do remainders know about an equation?** What would you say now? What is the difference between "for each pair there is a clock" and "there is a clock for all pairs"?
:::

# A clock and a size
@ What must one add to a remainder?

A remainder does not say how large a number is. On the clock $7$ the numbers $2$, $9$ and $-5$ are the same. But if you also know that the number lies between $0$ and $6$, the clock has told you all.

On 31 October 1903 Frank Nelson Cole stepped to the board at a meeting in New York. The number $2^{67} - 1$ had been known to be no prime since Édouard Lucas had shown it in 1876, but nobody knew a factor. Cole calculated $2^{67} - 1$, then on the other side of the board the product $193\,707\,721 \cdot 761\,838\,257\,287$, and sat down. It is told that he did not say a word. Was he right? You can check it without a single number of more than four digits.

:::piece cole
:::

*Ask one clock after the other.* After how many of them do you believe it? After how many do you *know* it?

:::law When agreement is enough
Let $u$ and $v$ be whole numbers that agree on some clocks, no two of which have a common factor. If $u$ and $v$ differ by less than the product of these clocks, then $u = v$.
:::

For the product divides $u - v$, and the only multiple of it that is small enough is $0$. Both numbers of Cole have $21$ digits. The product of the primes from $2$ to $59$ has $22$ digits. So if the two agree on these seventeen clocks, they are equal.

:::try books
Two libraries each have a file with a million letters, and they want to know over the telephone whether the two are the same. Read each file as one huge number, with $8$ binary digits for each letter. One library chooses at random a prime below $10^{12}$, each with the same chance. It reads out this prime and the remainder of its number. Suppose the files differ. Find a bound, the same for all such files, for the chance that the clock does not notice. There are more than $37\,000\,000\,000$ primes below $10^{12}$.
+++ A hint
How many different primes can divide the difference of the two numbers?
+++ Ours
The difference is less than $2^{8\,000\,000}$. If $r$ different primes divide it, it is at least $2^r$. So fewer than $8\,000\,000$ primes divide it. The clock fails exactly if it is one of these. How many there are below $10^{12}$ depends on the files. But in every case the chance is less than $\frac{8\,000\,000}{37\,000\,000\,000}$, which is less than one in $4600$.

Two numbers of at most twelve digits replace a million letters. If that is not safe enough, choose three primes in this way, each without regard to the others. Then the chance is less than one in $97$ thousand million. But a clock agreed on once and for all would not do. Whoever knows it can change a file so that it does not notice.
:::

Again it matters whether the clock is chosen before or after.

## The exact count

On the clock $31$ let us count the solutions of $y^2 = x^3 + 11$. We know the remainder of their number:

$$N \equiv -\binom{15}{10} \cdot 11^5 = -3003 \cdot 161\,051 \equiv 24 \pmod{31} .$$

So $N$ is $24$, or $55$, or $86$, and so on. Now a size is enough. [Helmut Hasse showed](A:nt.elliptic.hasse) that the number of solutions on the clock $p$ differs from $p$ by at most $2\sqrt p$, if $p$ divides neither $6$ nor $k$. Here $2\sqrt{31}$ is less than $12$. So $N$ lies between $20$ and $42$, and $N = 24$. We have counted without seeing a single solution.

The size alone knows something as well. Since $N \ge p - 2\sqrt p$, and this is larger than $0$ for $p \ge 5$, there is always a solution on the clock $p$ if $p$ does not divide $k$. Before, we needed the remainder of $N$ for this, and a whole calculation. But Hasse's theorem is much harder to prove than that calculation.

:::try hassesize
From which prime on does the remainder of $N$ together with Hasse's bound always give $N$ itself? Find $N$ for $p = 37$ and $k = 1$.
+++ A hint
How long is the interval in which $N$ lies?
+++ Another hint
$\binom{18}{12} = 18\,564$.
+++ Ours
Two numbers in the interval differ by at most $4\sqrt p$. If this is less than $p$, only one of them has the right remainder. That holds for $p > 16$, so from $17$ on. For $13$ it is not enough: for $k = 4$ the remainder is $7$, and both $7$ and $20$ differ from $13$ by less than $2\sqrt{13}$.

For $p = 37$ and $k = 1$ we have $N \equiv -\binom{18}{12} = -18\,564$. As $18\,564 = 37 \cdot 501 + 27$, this leaves $10$. The interval goes from $37 - 12$ to $37 + 12$, since $2\sqrt{37} < 12.2$. In it only $47$ leaves $10$. So $N = 47$.
:::

## What no clock sees

And if there is no bound for the size? [On every clock $-1$ is a sum of four squares](A:nt.remainders.eg-no-sign), because $m - 1$ is one, and $m - 1$ and $-1$ are the same on the clock $m$. But no sum of squares is negative. Remainders know nothing of *larger* and *smaller*, and so nothing of the sign.

So one asks two witnesses: all clocks, and the size. If an equation has solutions on every clock, and also in ordinary real numbers, must it have one in whole numbers? You know the answer already. $y^2 = x^3 + 11$ passes both tests: every $x$ from $-2$ on has a real $y$. It has no solution.

If one asks only for fractions, the two witnesses are sometimes enough. Take an equation $ax^2 + by^2 + cz^2 = 0$ with whole numbers $a$, $b$, $c$, none of them $0$, and look for a solution other than $(0,0,0)$. Here clocks and size together decide, if one asks for real numbers that are not all $0$, and on each clock $p^e$ for a solution in which $p$ does not divide all three numbers. [That is a theorem of Adrien-Marie Legendre.](A:nt.quadratic.ternary) For cubes it breaks. The equation $3x^3 + 4y^3 + 5z^3 = 0$ [passes all these tests](A:nt.places.selmer), and it has no solution other than $(0,0,0)$, as Ernst Selmer showed in 1951.

Both links speak of $p$-adic numbers where we speak of all clocks $p^e$. That comes to the same. On each clock $p^e$ there are only finitely many solutions of our kind, and each gives one on every smaller clock $p^d$. So one can choose a solution on the clock $p$ that comes from solutions on arbitrarily large clocks, then one on the clock $p^2$ that continues it and has the same property, and so on. Such a sequence is a $p$-adic solution other than $(0,0,0)$. Conversely, take a $p$-adic solution other than $(0,0,0)$. Multiply it by a power of $p$, so that all three numbers are $p$-adic integers and $p$ does not divide all of them. It is still a solution, since all terms of the equation have the same degree. A $p$-adic integer has a remainder on each clock $p^e$, and these remainders are the solutions on the clocks.

:::try strong
Why must one ask for a solution in which $p$ does not divide all three numbers? Show that $ax^3 + by^3 + cz^3 = 0$ has a solution other than $(0,0,0)$ on the clock $8$, whatever $a$, $b$, $c$ are. Then show that the stronger demand is a fair one.
+++ A hint
Try $x = y = z = 2$.
+++ Ours
On the clock $8$ the triple $(2, 2, 2)$ is a solution, because all cubes in it are divisible by $8$. So such a solution says nothing about $a$, $b$ and $c$.

The stronger demand is fair, because an equation that has a solution in whole numbers or fractions other than $(0,0,0)$ always meets it. Multiply the three numbers by a common denominator, and divide them by their greatest common divisor. The equation stays true, since all its terms have degree three. Now no prime divides all three, and we have a solution of the stronger kind on every clock.
:::

# Seventeen points
@ Can remainders promise something?

We have used clocks to say no, and with a size to know a number exactly. Once a clock has said yes: the number $N$ of solutions was not divisible by $p$, so it was not $0$. We never saw a solution, and yet one was there. That was on the clock $p$. Can the remainder of a count also promise something about points that you can draw?

Take points of the plane whose two coordinates are whole numbers. The *centre* of some points is what one gets by taking the average of each coordinate. Five points always contain two whose centre again has whole coordinates. For each coordinate is even or odd, that makes four kinds, so two of the five points are of the same kind.

And three points with such a centre? How many must there be, so that one cannot avoid them?

:::piece plane
:::

*Press places on the board, a place more than once if you like.* How far do you get without three points whose centre is a crossing?

:::try eightpoints
Give eight points of which no three have a centre with whole coordinates. More generally, give $4(n - 1)$ points of which no $n$ have one.
+++ A hint
Use only four different places.
+++ Ours
Take each corner of a square with side $1$ exactly $n - 1$ times. Suppose $n$ of these points have a whole centre. Then the sum of the first coordinates is divisible by $n$. It is a sum of $n$ numbers that are $0$ or $1$, so all are $0$ or all are $1$. The same holds for the second coordinates. So all $n$ points are at the same corner. But there are only $n - 1$ there.
:::

Arnfried Kemnitz asked in 1983 whether one more point is always enough. For $n = 3$ that would be nine points, for $n = 5$ seventeen, for $n = 7$ twenty-five. He could show it for $n = 2, 3, 5, 7$ and for products of these numbers. In the autumn of 2003 two people proved it for all $n$, each without knowing of the other: Christian Reiher, then a student, and Carlos di Fiore, who was still at school. Reiher's proof needs nothing but counting on the clock $p$, and you have all the tools.

:::law A whole centre
Let $n \ge 1$. Among $4n - 3$ points of the plane with whole coordinates there are always $n$ whose centre has whole coordinates. Points may coincide.
:::

:::try products
Show: if the law holds for $a$ and for $b$, it holds for $ab$. So it is enough to prove it for primes, since for $n = 1$ the one point will do.
+++ A hint
From $4ab - 3$ points take away $a$ with a whole centre, and again, as long as $4a - 3$ are left. How many groups do you get?
+++ Ours
As long as at least $4a - 3$ points are left, one can take away $a$ of them with a whole centre. After $4b - 4$ groups there are $4ab - 3 - a(4b - 4) = 4a - 3$ points left. So one more group can be found, and there are at least $4b - 3$ of them.

Their centres are $4b - 3$ points with whole coordinates. Among them there are $b$ with a whole centre. The $ab$ points in these $b$ groups have the same centre, because the groups are of equal size.
:::

For $n = 2$ we have the law already. So let $p$ be an odd prime from now on, and count on the clock $p$. That $p$ points have a whole centre means that their sum is $(0, 0)$ on this clock. For a list $X$ of points and a number $j$ we write $[j]$ for the number of ways to choose $j$ of the points in $X$ with the sum $(0, 0)$. This is an ordinary whole number. That $[j] = 0$ means that there is no such choice, and that $[j] \equiv 0$ means only that $p$ divides the number of them. We want to show that $[p]$ is not $0$ if $X$ has $4p - 3$ points.

## A polynomial for each choice

A choice from the list can be written as a solution of equations. Give each point $(a_i, b_i)$ an unknown $x_i$, and consider on the clock $p$

$$\sum x_i^{p-1} = 0, \qquad \sum a_i x_i^{p-1} = 0, \qquad \sum b_i x_i^{p-1} = 0 .$$

By Fermat $x_i^{p-1}$ is $1$ or $0$. So the $i$ with $x_i \ne 0$ are a choice of points with the sum $(0, 0)$, and their number is a multiple of $p$. Conversely, each such choice of $j$ points comes from $(p-1)^j$ solutions, and on the clock $p$ that is $(-1)^j$.

How many solutions are there? We count without looking, as before.

:::law Too many unknowns
(Ewald Warning) On the clock $p$ let some polynomials in $n$ unknowns be given, the sum of whose degrees is less than $n$. (The degree of a term is the sum of its exponents, and the polynomial $0$ gets the degree $0$.) Then the number of their common zeros is divisible by $p$.
:::

:::try warning
Prove it with the sum of all powers.
+++ A hint
$1 - f^{p-1}$ is $1$ where $f = 0$, and $0$ elsewhere. Multiply these expressions for all the polynomials.
+++ Another hint
The degree of the product is less than $n(p - 1)$. What does this mean for the exponents in a term $x_1^{e_1} \cdots x_n^{e_n}$?
+++ Ours
The product $P$ of all $1 - f^{p-1}$ is $1$ at a common zero and $0$ elsewhere. So on the clock $p$ the number of zeros is the sum of $P$ over all points. The degree of $P$ is less than $n(p - 1)$. So in each term $x_1^{e_1} \cdots x_n^{e_n}$ of $P$ some exponent is less than $p - 1$. The sum of the term over all points is $S_{e_1} \cdots S_{e_n}$, and the factor that belongs to this exponent is $0$. For exponent $0$ too, since $S_0 = p$.
:::

Our three polynomials have at most the degree $p - 1$ each, together at most $3p - 3$. So as soon as the list has at least $3p - 2$ points, the number of solutions is divisible by $p$. Sorted by the size of the choice, it is on the clock $p$ the same as $1 - [p] + [2p] - [3p] + \cdots$, for $p$ is odd. The $1$ belongs to the empty choice.

:::try firstcounts
Let a list $J$ have $3p - 2$ or $3p - 1$ points. Show on the clock $p$, first,

$$1 - [p] + [2p] \equiv 0 ,$$

and so: if no $p$ points of $J$ have the sum $(0,0)$, then $[2p] \equiv -1$. Then show that among any $3p$ points *whose sum is $(0,0)$* there are $p$ with the sum $(0, 0)$.
+++ A hint
For the second part take away one point, and suppose there are no such $p$ points.
+++ Ours
Choices of $3p$ points do not exist in $J$. So the count above ends with $[2p]$. If $[p] = 0$, then $[2p] \equiv -1$.

Now let $3p$ points have the sum $(0,0)$, and suppose that no $p$ of them do. Take away one point. $3p - 1$ are left, and in this list $[2p] \equiv -1$. So $[2p]$ is not $0$, and there are $2p$ points with the sum $(0,0)$. The other $p$ of the $3p$ points then also have the sum $(0, 0)$. This cannot be.
:::

A small change lets us see other sizes too. Add one more unknown $z$, and replace the first equation by $\sum x_i^{p-1} + z^{p-1} = 0$. The solutions with $z = 0$ are the old ones. In those with $z \ne 0$ the number of points leaves $p - 1$ on division by $p$.

:::try morecounts
Let $J$ be a list with only $3p - 3$ points. Show that on the clock $p$

$$1 - [p-1] - [p] + [2p-1] + [2p] \equiv 0 .$$
+++ A hint
With $z$ there is one unknown more. A choice of $j$ points together with some $z \ne 0$ belongs to $(p-1)^{j+1}$ solutions.
+++ Ours
With $z$ there are $3p - 2$ unknowns, and the sum of the degrees is still at most $3p - 3$. So the number of solutions is divisible by $p$.

On the clock $p$ the solutions with $z = 0$ give $1 - [p] + [2p]$, for $3p$ points do not exist in $J$. A choice of $j$ points with $z \ne 0$ comes from $(p-1)^{j+1}$ solutions, that is $(-1)^{j+1}$. For $j = p - 1$ this is $-1$, and for $j = 2p - 1$ it is $1$. A choice of $3p - 1$ points does not exist.
:::

:::try longlist
Now let $X$ have $4p - 3$ points. Show that on the clock $p$

$$1 - [p] + [2p] - [3p] \equiv 0 \qquad\text{and}\qquad [p-1] - [2p-1] + [3p-1] \equiv 0 .$$
+++ A hint
Count once without $z$ and once with it, and compare.
+++ Ours
Without $z$ only choices of $0, p, 2p, \dots$ points count, and $4p$ points do not exist in $X$. So we get the first congruence.

With $z$ the number of solutions is divisible by $p$ too. Choices of $4p - 1$ points do not exist either. So on the clock $p$ the number is the number without $z$, and added to it $-[p-1] + [2p-1] - [3p-1]$. So this is divisible by $p$.
:::

## Two ways to count the same

Three steps are left. Let $X$ have $4p - 3$ points, and suppose from now on that $[p] = 0$: no $p$ points have a whole centre. We look for a contradiction.

*First step.* Then $[3p] = 0$ too. For $3p$ points with the sum $(0,0)$ would contain $p$ such points. So the first congruence gives $[2p] \equiv -1$.

*Second step.* For each list $J$ of $3p - 3$ points from $X$ we have $1 - [p-1] - [p] + [2p-1] + [2p] \equiv 0$, counted in $J$. Add this up over all these $J$. A choice of $j$ points lies in as many $J$ as there are ways to leave out $p$ of the other $4p - 3 - j$ points.

The number of these is easy to know on the clock $p$. If $n = ap + b$ with $0 \le b < p$, then $\binom np \equiv a$. For $p$ divides $\binom pi$ if $0 < i < p$, so on this clock $(1 + t)^p = 1 + t^p$ and $(1 + t)^n = (1 + t^p)^a (1 + t)^b$. As $b < p$, the coefficient of $t^p$ is $a$.

:::try binomials
Conclude that in $X$

$$3 - 2[p-1] - 2[p] + [2p-1] + [2p] \equiv 0 \pmod p .$$
+++ A hint
The $1$ is counted once for each $J$.
+++ Ours
The $1$ is counted $\binom{4p-3}p$ times. As $4p - 3 = 3p + (p - 3)$, this is $3$ on the clock $p$. For $j = p - 1$ we get $\binom{3p-2}p \equiv 2$, for $j = p$ we get $\binom{3p-3}p \equiv 2$, for $j = 2p - 1$ we get $\binom{2p-2}p \equiv 1$, and for $j = 2p$ we get $\binom{2p-3}p \equiv 1$. Here $p$ is at least $3$, so $p - 3$ and $p - 2$ lie between $0$ and $p$.
:::

:::piece tally
:::

*Put nine points on the clock $3$.* Each of the nine places may be used several times. For the six sizes in our congruences, $2, 3, 5, 6, 8, 9$, you see how many choices have the sum $(0, 0)$. Try to bring $[3]$ down to $0$.

*Third step.* Cut $X$ into three parts $A$, $B$, $C$ with $p - 1$, $p - 2$ and $2p$ points, such that $A$ and $C$ both have the sum $(0,0)$. In how many ways is that possible? Count it twice.

:::try cut
Suppose $[p] = 0$. Show that the number of ways is, on the clock $p$, both $-[p-1]$ and $-[3p-1]$.
+++ A hint
First choose $A$. How many points are left, and in how many ways can one choose $C$ among them?
+++ Another hint
Then choose first $A$ and $C$ together, that is, a set of $3p - 1$ points with the sum $(0,0)$.
+++ Ours
Choose $A$ in one of $[p-1]$ ways. There are $3p - 2$ points left, and no $p$ of them have the sum $(0,0)$. So among them the number of possible $C$ is $-1$ on the clock $p$. What then remains is $B$. Together: $-[p-1]$.

Or choose a set $D$ of $3p - 1$ points with the sum $(0,0)$, in one of $[3p-1]$ ways, and let the rest be $B$. In $D$ the number of possible $C$ is again $-1$ on the clock $p$. What remains of $D$ is $A$. It has $p - 1$ points, and its sum is $(0,0)$ by itself. Together: $-[3p-1]$.
:::

So $[p-1] \equiv [3p-1]$. Put everything together. From $[p-1] - [2p-1] + [3p-1] \equiv 0$ we get $[2p-1] \equiv 2[p-1]$. In the congruence of the second step $-2[p-1]$ and $[2p-1]$ cancel. With $[p] = 0$ and $[2p] \equiv -1$ there remains

$$3 - 1 \equiv 0 \pmod p .$$

So $p$ divides $2$. But $p$ is odd. So $[p]$ was not $0$, and Kemnitz was right.

Nobody has been told which points to take. The proof knows only that the number of good choices cannot be $0$, because otherwise $2$ would be divisible by an odd prime. It does not even say that this number leaves a remainder other than $0$. For nine equal points and $p = 3$ it is $84$, a multiple of $3$. Here several remainders had to contradict each other.

:::read R:dev.nt.remainders.selections.a-whole-average | How many integers must there be so that a hundred of them have a whole average?
The same question for numbers in place of points. There one can also find the good choice, and quickly.
:::

:::read R:dev.nt.remainders.warning.never-fifty | How many solutions must an equation have modulo $p$?
More about what Warning's theorem gives, and what happens if there are only as many unknowns as the degree.
:::

# Your turn
@ What does a clock tell you if nobody says which one to take?

:::try minussix
**Six less than a cube.** Show that $y^2 = x^3 - 6$ has no solution in whole numbers. You may use that [$2$ is a square on the clock of an odd prime $p$ exactly if $p$ leaves $1$ or $7$ on division by $8$](A:nt.reciprocity.two).
+++ A hint
$x$ is odd. What does it leave on division by $8$?
+++ Another hint
$y^2 - 2 = x^3 - 8$.
+++ Ours
If $x$ were even, $y^2$ would leave $2$ on division by $8$, and no square does. So $x$ is odd, $y$ is odd, and $y^2 \equiv 1 \pmod 8$. So $x^3 \equiv 7$. For odd $x$ we have $x^2 \equiv 1$, so $x^3 \equiv x$, and $x \equiv 7 \pmod 8$.

Now $y^2 - 2 = x^3 - 8 = (x - 2)(x^2 + 2x + 4)$. The last factor is $(x+1)^2 + 3$, so it is positive, and it leaves $0 + 3 = 3$ on division by $8$. A product of primes that leave $1$ or $7$ leaves $1$ or $7$. So $x^2 + 2x + 4$ has a prime factor $q$ that leaves $3$ or $5$; it is odd, since the number is odd. On the clock $q$ we have $y^2 = 2$. But there $2$ is no square.
:::

:::try fourths
**A cube and a fourth power.** Find a clock on which $y^3 = x^4 + 6$ has no solution. Then explain why on this clock $y^2 = x^3 + k$ has one for every $k$, though squares and cubes take few values there as well.
+++ A hint
Which primes give few values to third powers and to fourth powers at once?
+++ Another hint
$12$ is a multiple of $3$ and of $4$.
+++ Ours
On the clock $13$ cubes are $0, 1, 5, 8, 12$, and fourth powers are $0, 1, 3, 9$. So $x^4 + 6$ is $6$, $7$, $9$ or $2$, and none of these is a cube.

For $y^2 = x^3 + k$ and $k \not\equiv 0$ the number of solutions leaves the same as $-\binom64 k^2 = -15k^2$ on division by $13$, and this is not $0$. For $k \equiv 0$ there is the solution $x = y = 0$. Few values forbid something only if they also lie badly.
:::

:::try space
**Points in space.** Find eighteen points with three whole coordinates of which no three have a whole centre. (The eight corners of a cube, each used twice, give only sixteen.)
+++ A hint
Nine places are enough if each is used twice. When do three points on the clock $3$ have the sum $(0,0,0)$?
+++ Another hint
Try the nine points $(x, y, x^2 + y^2)$ with $x, y$ from $0, 1, 2$. On which clocks is $-1$ a square?
+++ Ours
Let $P$, $Q$, $R$ have the sum $(0,0,0)$ on the clock $3$. As $-2 = 1$ there, $R = -P - Q = P + 2(Q - P)$, on this clock. So with $D = Q - P$ the three are $P$, $P + D$ and $P + 2D$. If $D = 0$, all three are at the same place.

Take the nine points $(x, y, x^2 + y^2)$, each twice. No place occurs three times. Suppose $P$, $P + D$, $P + 2D$ with $D = (a, b, c) \ne 0$ are among them. If $a = b = 0$, then $P$ and $P + D$ have the same first two coordinates, so they are equal, and $c = 0$. So $a$ and $b$ are not both $0$. The third coordinate of $P + tD$ is $z + tc$, and it is also $(x + ta)^2 + (y + tb)^2 = z + 2t(xa + yb) + t^2(a^2 + b^2)$. So for $t = 1$ and $t = 2$, after subtracting $z$,

$$c = 2s + n, \qquad 2c = 4s + 4n ,$$

with $s = xa + yb$ and $n = a^2 + b^2$. Twice the first minus the second gives $-2n = 0$. So $a^2 + b^2 = 0$ on the clock $3$. But $3$ leaves $3$ on division by $4$, so $-1$ is no square there, and $a = b = 0$. This cannot be.

So eighteen points are not enough to force a whole centre.
:::

:::try average
**All $k$ at once.** Let $N_k$ be the number of solutions of $y^2 = x^3 + k$ on the clock $p$. Show that the average of $N_k$ over all $k$ on the clock is $p$. Then show for $p \equiv 1 \pmod 3$ that $N_k$ takes at most seven different values, and exactly seven for $p = 7$.
+++ A hint
How many $k$ belong to a given pair $(x, y)$?
+++ Another hint
Compare $k$ with $kc^6$.
+++ Ours
Each of the $p^2$ pairs $(x, y)$ satisfies the equation for exactly one $k$, namely $y^2 - x^3$. So the sum of all $N_k$ is $p^2$, and the average is $p$.

If $c \ne 0$, the pairs $(c^2x, c^3y)$ satisfy the equation with $kc^6$ exactly if $(x, y)$ satisfies it with $k$. So $N_{kc^6} = N_k$. Sixth powers other than $0$: there are at least $\frac{p-1}6$ of them, since each is the sixth power of at most six $c$. So the $k$ other than $0$ fall into at most six classes. Together with $k = 0$ there are at most seven values.

For $p = 7$ the only sixth power other than $0$ is $1$. Counting with squares $0, 1, 2, 4$ and cubes $0, 1, 6$ gives for $k = 0, \dots, 6$ the numbers $7, 11, 8, 12, 2, 6, 3$. They are all different, and their sum is $49$.
:::

## Still open

**Near misses.** How near can a square come to a cube without hitting it? Noam Elkies found in 1998

$$5853886516781223^3 - 447884928428402042307918^2 = 1641843 .$$

A cube with $48$ digits, and a square less than two million away. Marshall Hall asked in 1970 whether the distance is always at least a fixed fraction of $\sqrt x$. In a weaker form, with any exponent a little smaller than $\frac12$ in place of the root, this is believed today. Nobody can prove it.

**Fractions.** Whether $y^2 = x^3 + k$ has a solution in *whole* numbers can be decided for each $k$, though not by clocks alone. If fractions are allowed, there are methods that work for very many $k$. Of none of them is it proved that it always comes to an end.

**Points in space.** For $n = 3$ one knows that nineteen are enough. In November 2026 Dongchun Han and Hanbin Zhang announced a proof that $9n - 8$ points are the right number for every odd $n$ that is large enough. In four dimensions the number is known only for special $n$.

:::answer 3
**What do remainders know about an equation?** Answer for the last time. Say when a clock can say no, when it can promise something, and what one has to add.
:::

:::ours
**Our answer.** If a polynomial equation with whole coefficients has no solution on one single clock, it has no solution in whole numbers. That it does not say no is in general no yes. (For some equations it is: if a linear equation in whole numbers has a coefficient other than $0$, [one well-chosen clock decides it](A:nt.remainders.one-modulus).) A clock forgets how large a number is and which sign it has, and there are equations that no clock forbids and that have no solution.

But one may ask more of remainders than "does this clock forbid the equation?". One may let the clock depend on the numbers. For $y^2 = x^3 + 11$ no clock forbids everything, and yet one can say beforehand where each pair finds a clock that forbids it. And one may ask not for the solutions but for their number. If it leaves a remainder other than $0$, it is not $0$. Or one supposes that nothing is there, and the remainders of several counts contradict each other. So remainders can promise that something is there, though they do not say where: a solution on the clock $p$, or $p$ points with a whole centre among $4p - 3$.

With a size a remainder becomes a full answer. Two numbers that agree on enough clocks and are not too far apart are equal. A count is known exactly if one knows its remainder on the clock $p$ and an interval shorter than $p$ in which it lies. And sometimes all that one needs of the size is the sign, as in the proof for $11$.

So remainders know when two things are different. Everything else we have to bring along: which two things we compare, on which clock, how far apart they can be, and which sign they have.
:::

:::found
- Which clocks are worth asking about $n$-th powers, and why the clocks $p^e$ are enough
- Why a book number notices one wrong digit
- For every $k$ the equation $y^2 = x^3 + k$ has a solution on every clock
- The remainder of the number of solutions on the clock $p$, by adding over the whole clock
- No square is $11$ more than a cube, and the same for infinitely many other numbers
- Warning's theorem on equations with many unknowns
- Among $4n - 3$ points of the plane with whole coordinates there are $n$ with a whole centre
- How to compare two long numbers over the telephone
:::
