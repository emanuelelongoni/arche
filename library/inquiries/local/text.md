title: Five equal pieces
question: What does a single point know about its surroundings?
design: local
needs: fractions and prime factors, the area of a triangle; for two chapters polynomials and power series; the reading dev.ring.points.fractions.in-a-denominator helps
colour: #0a6455
form: chapters

# Five equal pieces
@ Can a square cake be shared fairly?

There is a square cake, and five people would like a piece of the same size. The knife makes only straight cuts, and each piece has to be a triangle. *Can it be done?*

For two people one cuts along a diagonal. For four people one cuts along both. For six one cuts the cake into three equal strips, and each strip along a diagonal. Every even number works like that.

Here is a cut into five triangles. The corners of the pieces may lie anywhere, also in the middle of a side of another piece.

:::piece five
:::

*Move the three inner corners. Try to get the difference between the largest piece (orange) and the smallest (blue) below $0.03$.*

It is tempting. One gets close, and a little more patience should settle it. But in this pattern it cannot come out even.

:::try pattern
Show that the five triangles of this pattern never have the same area. The side of the cake is $1$.
+++ A hint
Three of the triangles touch the border. Two of them tell you where the corners below and on the right have to be.
+++ Ours
Each piece would have the area $\frac15$. The triangle on the left has the height $1$ and the base $e$, where $e$ is the distance of the lower corner from the left. So $\frac e2 = \frac15$ and $e = \frac25$. In the same way the triangle at the top on the right gives $1 - f = \frac25$, so $f = \frac35$.

Then the third triangle at the border has the legs $1 - e = \frac35$ and $f = \frac35$. Its area is $\frac9{50}$, and not $\frac{10}{50}$.
:::

Another pattern may be better. There are infinitely many ways to cut, and with a hundred and one people there are patterns nobody has drawn yet. For three people at least one can look at all of them.

:::try three
A square is cut into *three* triangles. Show that one of them is always half of the square.
+++ A hint
Add up all angles of the three triangles. How many corners can there be besides the four of the square?
+++ Another hint
Which triangle has the upper side of the square as its side?
+++ Ours
The angles of three triangles make $540^\circ$ together. At the four corners of the square there are $360^\circ$. So $180^\circ$ are left. Hence there is exactly one further corner $P$, and it lies on a side of the square or on a side of a triangle. For a point with pieces all around it would need $360^\circ$.

If $P$ lies on a side of the square, call this side the lower one. Otherwise $P$ lies inside the square. In both cases the upper side has no corner in between, so it is the whole side of a triangle. If the third corner of this triangle lies on the lower side, its height is $1$, and its area is $\frac12$.

Otherwise the third corner is $P$, and $P$ lies inside. The same can be said of each of the four sides. Either one of them belongs to a triangle with the area $\frac12$, or all four triangles at the sides have their third corner in $P$. But then there would be four triangles.
:::

So three people cannot share fairly. What about $5$, $7$ or $2027$?

In 1970 [Paul Monsky](https://doi.org/10.1080/00029890.1970.11992441) gave the answer: *for no odd number can it be done.* It is a statement about areas, a thing one can draw. But his proof asks about something that nobody would look for in a cake. It asks *how often the numbers can be divided by $2$*.

We want to understand how a single prime number can know such a thing. And we shall ask the prime numbers, one at a time, about other things too.

:::answer 0
**What does a single point know about its surroundings?** In this story the points are the prime numbers, and what lies around them is all of calculation. What would you expect a question about $2$ alone to tell about a sum, an area or a curve?
:::

# Ask only the two
@ Does a sum of fractions ever come out whole?

Add $1 + \frac12 + \frac13 + \frac14 + \dots$ and go on for as long as you like. The sum passes $2$, and $3$, and in the end every number. *Does it ever hit a whole number exactly?*

One could calculate. After twelve terms the sum is $\frac{86021}{27720}$, and it gets no nicer. But you need not know all of it. Look only at how often $2$ divides.

For a fraction $x \ne 0$ write $x = 2^k \cdot \frac ab$ with odd numbers $a$ and $b$. We call the whole number $k$ the **twos** of $x$. So $12$ has $2$ twos, $\frac38$ has $-3$ twos, and $\frac57$ has none, that is $0$. The number $0$ has infinitely many.

:::law The rules for twos
Let $x$ and $y$ be fractions. Then $xy$ has as many twos as $x$ and $y$ together. The sum $x + y$ has at least as many twos as the one of them that has fewer. And if $x$ and $y$ have *different* numbers of twos, then $x + y$ has exactly as many as the one that has fewer.
:::

:::try rules
Prove it. And show with an example that $x + y$ can have many more twos than $x$ and $y$ if they have the same number.
+++ A hint
Odd times odd is odd. Take out the smaller power of two.
+++ Ours
If $x = 2^k \frac ab$ and $y = 2^l \frac cd$ with odd $a, b, c, d$, then $xy = 2^{k + l} \frac{ac}{bd}$, and $ac$ and $bd$ are odd. Let $k \le l$. Then
$$x + y = 2^k \cdot \frac{ad + 2^{l - k}\,bc}{bd} .$$
The denominator is odd, the numerator is whole. So there are at least $k$ twos (or the sum is $0$). If $k < l$, then the numerator is odd plus even, hence odd, and there are exactly $k$. If $x$ or $y$ is $0$, there is nothing to show.

An example: $5$ and $59$ have no twos, and their sum $64$ has six.
:::

The last rule is the one to remember. *In a sum the term with the fewest twos decides, if it is alone.* Everything else may be what it likes.

:::piece signs
:::

*Tap a term to change its sign, and once more to leave it out. Can you make a whole number that is not $0$, without using $1$ itself?*

If all twelve terms are taken, the sum is never whole, whatever the signs. For $\frac18$ has $-3$ twos, and all others have more. So the sum has $-3$ twos, and a whole number has at least $0$.

:::law Never whole
Let $n \ge 2$. However one chooses the signs, $\pm 1 \pm \frac12 \pm \frac13 \pm \dots \pm \frac1n$ is not a whole number. And for $1 \le m < n$ the sum $\frac1m + \frac1{m + 1} + \dots + \frac1n$ is not whole either.
:::

:::try alone
Prove both. With plus signs the first is [an entry of the library](A:nt.padic.harmonic).
+++ A hint
Take the highest power of two that divides one of the denominators. Why does it divide only one of them?
+++ Ours
Consider whole numbers one after another, $m, m + 1, \dots, n$ with $m < n$. Let $2^k$ be the highest power of two that divides one of them. Suppose that it divides two of them. Then it also divides two that are neighbours among its multiples, $2^k c$ and $2^k(c + 1)$. One of the numbers $c$ and $c + 1$ is even, so $2^{k + 1}$ divides one of them. That contradicts the choice of $k$.

So exactly one of the fractions $\frac1m, \dots, \frac1n$ has $-k$ twos, and the others have more. With any signs, the sum has exactly $-k$ twos. And $k \ge 1$, because of two neighbouring numbers one is even. So the sum is not whole. For $m = 1$ this is the first claim.
:::

With some terms left out it can come out whole, as $\frac12 + \frac13 + \frac16 = 1$. But not every term may help.

:::try useless
A sum of some of the fractions $\pm 1, \pm \frac12, \dots, \pm \frac1{12}$ is whole. Show that none of the terms $\frac15, \frac17, \frac18, \frac19, \frac1{10}, \frac1{11}$ occurs in it. All others can occur.
+++ A hint
Ask another prime number each time. For $5$ there are two terms to think about.
+++ Ours
One may count threes, fives, sevens as well as twos. The rules stay the same, with the same proof.

Ask $2$: only $\frac18$ has $-3$ twos. If it occurred, the sum would have $-3$ twos. Ask $3$: only $\frac19$ has $-2$ threes. Ask $7$ and $11$: only $\frac17$ has a seven in its denominator, only $\frac1{11}$ an eleven.

Ask $5$: there are $\frac15$ and $\frac1{10}$. One of them alone would decide. Both together make $\pm \frac3{10}$ or $\pm \frac1{10}$, and this still has $-1$ fives. So neither occurs.

The others: $\frac12 + \frac13 + \frac16 = 1$, and $\frac14 + \frac1{12} = \frac13$, so $\frac14 + \frac1{12} + \frac12 + \frac16 = 1$.
:::

:::try nine
Can $1$ be written as a sum of four fractions $\frac1a + \frac1b + \frac1c + \frac1d$ with odd $a, b, c, d$? And with nine?
+++ A hint
Multiply by all denominators. Count odd numbers.
+++ Ours
Not with four. Multiplied by the odd number $abcd$, each fraction becomes an odd number. Four odd numbers have an even sum, but $abcd$ is odd. In the same way it fails for every even number of terms.

For nine terms this objection falls away, and indeed
$$1 = \tfrac13 + \tfrac15 + \tfrac17 + \tfrac19 + \tfrac1{11} + \tfrac1{15} + \tfrac1{35} + \tfrac1{45} + \tfrac1{231} .$$
The $2$ can forbid something. That it does not forbid does not yet mean that it is possible.
:::

So a prime number that knows only its own powers can stop a whole sum. But this was the easy direction. Do all prime numbers together know everything about a fraction?

# A fraction falls into parts
@ What do all primes together know?

Turn a dial by $\frac{7}{60}$ of a full turn. On this dial a full turn is as good as none, so only what is left after taking away whole numbers counts. Sixty is $4 \cdot 3 \cdot 5$. *Can one reach the same place with quarters, thirds and fifths of a turn?*

:::piece apart
:::

*Look for the fraction whose three parts are $\frac14$, $\frac13$ and $\frac15$. And for the one whose parts are $\frac12$, $0$ and $\frac45$.*

It always works, and there is only one way to do it.

:::law One part for each prime
Every fraction $x$ is the sum of a whole number and of fractions $\frac a{p^k}$ for different prime numbers $p$, with $k \ge 1$ and $0 < a < p^k$, where $p$ does not divide $a$. The prime numbers, the fractions and the whole number are determined by $x$.
:::

:::try split
Prove it. Begin with the denominator $bc$, where $b$ and $c$ have no common factor.
+++ A hint
There are whole numbers $u$ and $v$ with $ub + vc = 1$. Divide by $bc$.
+++ Another hint
For the uniqueness compare two such sums at one prime number $p$, and ask for the number of its factors $p$.
+++ Ours
*There is such a sum.* From $ub + vc = 1$ we get $\frac1{bc} = \frac uc + \frac vb$, so $\frac n{bc} = \frac{nu}c + \frac{nv}b$. Repeating this, one splits the denominator into powers of different primes. Of each fraction $\frac n{p^k}$ take away a whole number so that $0 \le n < p^k$, and cancel. What becomes $0$ is left out.

*There is only one.* Suppose that two such sums are equal. Let $s$ and $t$ be their parts for the prime number $p$, where a missing part counts as $0$. Then $s - t$ equals a sum of whole numbers and of fractions whose denominators are not divisible by $p$. So the denominator of $s - t$ in lowest terms is not divisible by $p$. But it is a power of $p$. Hence $s - t$ is whole. As $0 \le s, t < 1$, we have $s = t$. This holds for every $p$, and then the whole numbers agree too.
:::

So each prime number knows its own part, and knows nothing of the others. All together they know the fraction *up to a whole number*. That gives a way of calculating: to find the part of a large sum at $p$, ignore everything that has no $p$ in the denominator.

Let us try it on an old question. The average of the first $N$ square numbers is
$$\frac{1^2 + 2^2 + \dots + N^2}N .$$
For $N = 5$ it is $11$, for $N = 6$ it is $\frac{91}6$, for $N = 7$ it is $20$. When is it whole? And what if one takes fourth powers, or hundredth?

:::law Averages of powers
Let $k \ge 2$ be even and $N \ge 1$. If one adds to the average $\frac{1^k + 2^k + \dots + N^k}N$ the fraction $\frac1p$ for every prime number $p$ that divides $N$ and for which $p - 1$ divides $k$, then the result is a whole number.
:::

For $k = 2$ only $p = 2$ and $p = 3$ can matter, as $p - 1$ has to divide $2$. So $\frac{91}6 + \frac12 + \frac13 = 16$.

:::try averages
For which $N$ is the average of the first $N$ squares whole? For which $N$ that of the first $N$ fourth powers? For which even $k$ is $\frac{1^k + \dots + 7^k}7$ whole?
+++ Ours
The average differs from a whole number by the sum of some different fractions $\frac1p$. If there is at least one, this is not whole, as the law before tells: its part at $p$ is $\frac{1}p$ and not $0$. So the average is whole exactly if there is none.

Squares: if neither $2$ nor $3$ divides $N$. Fourth powers: $p - 1$ divides $4$ for $p = 2, 3, 5$, so if none of $2, 3, 5$ divides $N$. For $N = 7$: if $6$ does not divide $k$.
:::

:::try power-sum
Prove the law. Ask one prime number $p$ that divides $N$. Let $p^a$ be the highest power of $p$ that divides $N$.
+++ A hint
Write $S(N) = 1^k + \dots + N^k$. Show first that $S(N)$ and $\frac N{p^a} S(p^a)$ differ by a multiple of $p^a$.
+++ Another hint
Then show that $S(p^a)$ and $p^{a - 1} S(p)$ differ by a multiple of $p^a$. Write the numbers up to $p^a$ as $j + p^{a - 1}i$.
+++ A third hint
At last $S(p)$. Multiplying by $g$ only changes the order of the remainders $1, \dots, p - 1$.
+++ Ours
*First step.* The numbers up to $N$ consist of $\frac N{p^a}$ blocks with the length $p^a$. Modulo $p^a$ each block gives the same sum $S(p^a)$.

*Second step.* Let $a \ge 2$ and $q = p^{a - 1}$. Each number up to $p^a$ is $j + qi$ with $1 \le j \le q$ and $0 \le i < p$. Now $(j + qi)^k = j^k + kj^{k - 1}qi$ plus multiples of $q^2$, and $q^2$ is a multiple of $p^a$. Sum over $i$: we get $p j^k + k j^{k - 1} q \cdot \frac{p(p - 1)}2$. The second term is a multiple of $p^a = pq$. For odd $p$ this is so because $\frac{p - 1}2$ is whole, and for $p = 2$ because $k$ is even. So $S(p^a) - pS(p^{a - 1})$ is a multiple of $p^a$. Repeat this for $p^{a - 1}$ and so on, multiplying by $p$ each time. So $S(p^a) - p^{a - 1}S(p)$ is a multiple of $p^a$.

*Third step.* If $p - 1$ divides $k$, then $j^k$ leaves the remainder $1$ for $j = 1, \dots, p - 1$, by Fermat, and $S(p)$ leaves $p - 1$. Otherwise let $d$ be the greatest common divisor of $k$ and $p - 1$. The equation $x^d = 1$ has at most $d$ solutions modulo $p$, and $d < p - 1$. So there is a $g$, not divisible by $p$, for which $g^d$ and hence $g^k$ does not leave the remainder $1$. (If $g^k$ left $1$, then so would $g^d$, because $d = uk + v(p - 1)$.) The numbers $g, 2g, \dots, (p - 1)g$ leave the remainders $1, \dots, p - 1$ in some order. So $g^kS(p)$ and $S(p)$ leave the same remainder, and $(g^k - 1)S(p)$ leaves $0$. Hence $S(p)$ leaves $0$.

*Together.* $S(N)$ differs from $\frac N{p^a} p^{a - 1} S(p) = \frac Np S(p)$ by a multiple of $p^a$. Divide by $N$. So $\frac{S(N)}N$ differs from $\frac{S(p)}p$ by a fraction without $p$ in its denominator. And $\frac{S(p)}p$ is $-\frac1p$ or $0$, up to a whole number. So after the fractions $\frac1p$ have been added, no prime number is left in the denominator.
:::

The same fractions $\frac1p$ turn up in a famous place. The sums of powers can be written with the [Bernoulli numbers](A:ana.gamma.bernoulli) $B_2 = \frac16$, $B_4 = -\frac1{30}$, $B_6 = \frac1{42}$ and so on. Their denominators look wild. But add $\frac1p$ for all $p$ for which $p - 1$ divides $k$, and [$B_k$ becomes whole too](A:nt.padic-analysis.von-staudt). Karl von Staudt and Thomas Clausen found this in 1840.

:::try bernoulli
What is the denominator of $B_{10}$? And of $B_{100}$?
+++ Ours
For $k = 10$ the numbers $p - 1$ that divide $10$ are $1, 2, 10$, so $p = 2, 3, 11$. (For $5$ we would need $p = 6$.) The denominator is $2 \cdot 3 \cdot 11 = 66$. None of the three can cancel, as each has its own part.

For $k = 100$ the divisors are $1, 2, 4, 5, 10, 20, 25, 50, 100$. One more gives the prime numbers $2, 3, 5, 11, 101$, and the numbers $6, 21, 26, 51$, which are not prime. The denominator is $2 \cdot 3 \cdot 5 \cdot 11 \cdot 101 = 33330$.
:::

:::answer 1
**What does a single point know about its surroundings?** You have seen what one prime number knows of a fraction. What does it never find out, and what do all together still not know?
:::

# Three colours from one prime
@ What does the two see in a plane?

Back to the cake. Lay it into the plane, with its corners at $(0,0)$, $(1,0)$, $(1,1)$ and $(0,1)$. First we allow only corners whose coordinates are fractions. The $2$ sees of a fraction only its twos. *What does it see of a point?*

It is easier to speak of size. A fraction counts as **large for the two** if it has few twos. So $\frac14$ is larger than $\frac12$, this is larger than $1$, and $8$ is small. All odd numbers are as large as $1$. We write $|x|$ for this size, and may think of $|x| = 2^{-k}$ if $x$ has $k$ twos, with $|0| = 0$. Then the rules are
$$|xy| = |x| \cdot |y|, \qquad |x + y| \le \max(|x|, |y|),$$
and in the second one there is equality if $|x| \ne |y|$.

Now colour each point $(x, y)$.

- It is **red** if both coordinates are smaller than $1$.
- Otherwise it is **green** if $|x| \ge |y|$.
- Otherwise it is **blue**.

So a point that is not red shows which coordinate is the larger one, and this coordinate has at least the size $1$.

:::piece colours
:::

*Choose into how many parts the sides are divided, and tap three points. Look for three points with three different colours on one line. Look at the areas.*

You will not find three colours on one line. And there is more.

:::law Three colours
Let a red, a green and a blue point be given. They do not lie on a line. The area $F$ of their triangle has at least the size of $\frac12$. That is, in lowest terms $F$ has an even denominator.
:::

:::try red
First show: if one shifts the plane so that a red point moves to $(0, 0)$, no point changes its colour.
+++ A hint
Each coordinate changes by something that is smaller than $1$.
+++ Ours
Let $(r, s)$ be red, so $|r| < 1$ and $|s| < 1$. The point $(x, y)$ becomes $(x - r, y - s)$.

If $(x, y)$ is red, both new coordinates are smaller than $1$. If it is green, then $|x| \ge 1 > |r|$, so $|x - r| = |x|$, and $|y - s| \le \max(|y|, |s|) \le |x|$. So it stays green. If it is blue, then $|y| \ge 1 > |s|$ and $|y| > |x|$. So $|y - s| = |y|$, and $|x - r| \le \max(|x|, |r|) < |y|$. It stays blue.
:::

:::try triangle
Now prove the law.
+++ A hint
Twice the area of the triangle with the corners $(0,0)$, $(a, b)$ and $(c, d)$ is $ad - bc$, up to the sign. Which of the two products is larger?
+++ Ours
Shift the red point to $(0,0)$. Let $(a, b)$ be the green one and $(c, d)$ the blue one. Then $|a| \ge 1$ and $|a| \ge |b|$, and $|d| \ge 1$ and $|d| > |c|$. So $|ad| = |a| \cdot |d| > |b| \cdot |c| = |bc|$. Since the sizes are different, $|ad - bc| = |ad| \ge 1$.

In particular $ad - bc \ne 0$, so the points do not lie on a line. And $2F$ has at least the size $1$, so at most $0$ twos. Then $F$ has at most $-1$ twos.
:::

Somewhere in a cut cake there might be a piece with three different colours at its corners. If all $n$ pieces were equal, it would have the area $\frac1n$, and we would know that $n$ is even. So everything depends on finding such a piece.

:::try threes
Take $3$ in place of $2$, count threes and colour the points in the same way. What does the law say then, and why does it not help with the cake?
+++ Ours
All rules are the same, so again $|2F| \ge 1$ for a triangle with three colours. But now $2$ has the size $1$, so $|F| \ge 1$. For $F = \frac1n$ this says that $n$ has the size at most $1$. But that is true for every whole number.

The $2$ is special since a triangle is *half* of a parallelogram.
:::

# Count the doors
@ Must there be a piece with three colours?

Now cut the square into triangles, and give every corner of every piece its colour. *Is there always a piece with three colours?*

:::piece doors
:::

*Here are two inner corners, and the coordinates are sixths. A piece with three colours is yellow. Choose a corner and move it. Can you get rid of all yellow pieces? Can you get three?*

You can change where the piece lies, and how many there are. But one is always left. The reason is a way of counting. Imagine each piece as a room. All corners that occur divide the sides into short sections, with a corner at each end and none in between. Call a section with a red and a green end a **door**.

:::law An odd number
If a square with the corners $(0,0)$, $(1,0)$, $(1,1)$, $(0,1)$ is cut into triangles whose corners have fractions as coordinates, then the number of pieces with three colours is odd.
:::

:::try side
Let $AB$ be a side of a piece, or a side of the square. Show: it contains an odd number of doors if one end is red and the other green, and otherwise an even number.
+++ A hint
How many colours are there on a line with a door?
+++ Ours
On a line there are at most two colours. If there is a door on $AB$, or if its ends are red and green, then all corners on $AB$ are red or green. Walk from $A$ to $B$. At each door the colour changes, and only there. So the number of doors is odd if $A$ and $B$ have different colours, and even if they have the same.

If there is no door on $AB$, the number is $0$, which is even. And the ends are then not red and green, since on the way the colour would have had to change.
:::

:::try doors
Now prove the law. How many doors does a room have? And how many are there on the border of the square?
+++ A hint
Add up the doors of all rooms. Which doors are counted twice?
+++ Ours
*A room with three colours* has exactly one side with a red and a green end. So it has an odd number of doors. *A room without three colours* has no such side, or exactly two: with the corners red, red, green, or red, green, green. So it has an even number.

Add the doors of all rooms. The sum is odd exactly if the number of rooms with three colours is odd. A door inside the square belongs to two rooms, one on either side, and is counted twice. A door on the border is counted once. So we only have to count the doors on the border.

The corners of the square are red, green, green, blue, in the order of the law. The lower side goes from red to green, so it has an odd number of doors. The right side goes from green to green, the upper one from green to blue, the left one from blue to red. These have an even number each. Together that is odd.
:::

This counting is known from a [lemma of Emanuel Sperner](A:top.simplicial.sperner) on triangles that are divided again and again. Here it does not matter how the pieces meet.

Now everything fits together.

:::law Not for an odd number, with fractions
Let a square with the side $1$ and the corners above be cut into triangles whose corners have fractions as coordinates. Then there is a piece whose area has an even denominator in lowest terms. So the square cannot be cut in this way into an odd number of triangles with the same area.
:::

There is an odd number of pieces with three colours, so at least one, and its area has an even denominator. If all $n$ areas are $\frac1n$, then $n$ is even.

:::try prescribed
Somebody wants to cut a square with the side $1$ into pieces with the areas $\frac13, \frac13, \frac15, \frac2{15}$. Somebody else wants $\frac12, \frac13, \frac16$. What do you say, if the corners are to have fractions as coordinates?
+++ Ours
The first is impossible. The sum is $1$, as it should be, but no area has an even denominator.

The second works. Cut along the diagonal, and cut one half again, from a corner to the point that divides the diagonal in the ratio $2 : 1$.
:::

It is strange how little was used. The size of the pieces in the usual sense did not matter, and it also did not matter where they lie. One prime number looked at the corners, and then we counted odd and even.

But one thing is missing. Nobody forbids the knife to cut at $\frac{\sqrt2}2$ or at $\frac1\pi$.

:::answer 2
**What does a single point know about its surroundings?** The $2$ knew that five equal pieces are impossible. What did it look at, and what did it leave out? Would you have trusted it with more?
:::

# How even is the root of two?
@ Can one count twos in any number?

In the five pieces with which we began the difference is smallest if the lower corner is at $e = \frac{3 - \sqrt5}2$. *How often can this be divided by $2$?*

The question sounds absurd, but the rules decide it. Suppose that there is a size $|x|$ for all real numbers, with the same rules as before and with $|2| < 1$. For fractions it should be the old one. Then
$$|\sqrt2|^2 = |\sqrt2 \cdot \sqrt2| = |2| .$$
So $\sqrt2$ has half a two. There is no choice.

:::law Sizes of two roots
Let such a size be given, and let $r$ and $s$ be the roots of $x^2 + bx + c$, where $r$, $s$, $b$, $c$ are real and $|r| \ge |s|$. If $|b|^2 > |c|$, then $|r| = |b|$ and $|s| \cdot |b| = |c|$. Otherwise $|r| = |s|$, and $|r|^2 = |c|$.
:::

:::try roots
Prove it. Find the sizes of $\frac{1 + \sqrt5}2$, of $e = \frac{3 - \sqrt5}2$, and of the two roots of $x^2 - x - 4$.
+++ A hint
$r + s = -b$ and $rs = c$.
+++ Ours
We have $b = -(r + s)$ and $c = rs$. If $|r| > |s|$, then $|b| = |r + s| = |r|$, and $|b|^2 = |r| \cdot |r| > |r| \cdot |s| = |c|$. And $|s| \cdot |b| = |c|$. If $|r| = |s|$, then $|c| = |r|^2$ and $|b| \le |r|$, so $|b|^2 \le |c|$. The two cases exclude each other, so one can read off from $b$ and $c$ which of them holds.

The number $\frac{1 + \sqrt5}2$ is a root of $x^2 - x - 1$. Here $|b| = |c| = 1$. So both roots have the size $1$, as odd numbers have. And $e$ is a root of $x^2 - 3x + 1$, so it also has the size $1$.

For $x^2 - x - 4$ we have $|b|^2 = 1 > |c| = \frac14$. One root has the size $1$, and the other has the size $\frac14$, like the number $4$.
:::

The last example is odd. The roots are $\frac{1 + \sqrt{17}}2$ and $\frac{1 - \sqrt{17}}2$. One of them is as good as an odd number, and the other is divisible by $4$. Which one? The rules treat both alike. So there are *two* sizes, and one has to choose.

And what about $\pi$? It is not the root of any polynomial with fractions as coefficients, as Ferdinand von Lindemann proved in 1882. Here nothing at all is prescribed.

:::law A size for all numbers
(a) One can give each real number $x$ a size $|x|$ so that $|x| = 0$ only for $x = 0$, so that $|xy| = |x| \cdot |y|$ and $|x + y| \le \max(|x|, |y|)$ always hold, and so that $|2| < 1$.

(b) Let $t$ be a real number that is not a root of any polynomial with fractions as coefficients, other than $0$. For each whole number $k$ one can choose the size so that $t$ has the same size as $2^k$.
:::

These sizes need not be numbers. They are elements of a set in which one can multiply, divide and compare as with positive numbers, and below all of them lies $0$. We need nothing more.

:::try chevalley
Derive this from two entries of the library. [One of them](A:ring.valuations.chevalley) extends a map from a ring $A$ inside a field to a ring $V$ as large as possible. [The other](A:ring.valuations.valuation-ring) makes a size out of $V$.
+++ A hint
For (a) let $A$ be the fractions with an odd denominator, and send each to its remainder modulo $2$.
+++ Another hint
For (b) add the number $u = \frac t{2^k}$ to $A$. To where should it go?
+++ Ours
(a) Let $A$ be the ring of the fractions with odd denominators. The map to the remainders $\lbrace 0, 1 \rbrace$ modulo $2$ respects sum and product, and the field with two elements lies in an algebraically closed field. So there is a valuation ring $V$ inside the real numbers that contains $A$, such that each real number is a quotient of elements of $V$, and the map extends to $V$. Its kernel is the only maximal ideal of $V$. And $V$ is the ring of a valuation $v$ of the real numbers. We write $|x| = 1$ for $v(x) = 0$, and a smaller size for a larger value $v(x)$. Then the rules are those of a valuation. As $2$ goes to $0$, it lies in the maximal ideal, so it is not a unit of $V$, and $|2| < 1$.

(b) Let $u = \frac t{2^k}$. It is not a root of a polynomial with fractions as coefficients either. So each element of $A[u]$ can be written in one way only as a polynomial in $u$ with coefficients in $A$. Hence there is a map from $A[u]$ to the field with two elements that is the old one on $A$ and sends $u$ to $1$. Extend it as in (a). Then $u$ lies in $V$ and not in the kernel, so it is a unit of $V$. So $|u| = 1$ and $|t| = |2^k|$.
:::

On the fractions such a size compares as the old one does. An odd number $m$ has the size $1$: it is a sum of ones, so $|m| \le 1$, and $m - 1$ is a multiple of $2$ and hence smaller than $1$, so $|m| = |1 + (m - 1)| = 1$. And powers of $2$ become smaller with the exponent.

Now read again what we did with the colours and the doors. We used the two rules, and $|1| = 1$, and $|2| < 1$. Nowhere did we use that the coordinates are fractions.

:::law Monsky's theorem
A square cannot be cut into an odd number of triangles with the same area. This holds for all straight cuts, with any real numbers as coordinates.
:::

:::try monsky
Write down the end of the proof once more, for real coordinates. Where is $n$ odd used?
+++ Ours
Let the square have the corners $(0,0)$, $(1,0)$, $(1,1)$, $(0,1)$. Choose a size for the real numbers, and colour all points by the three rules. As before a triangle with three colours has an area $F$ with $|2F| \ge 1$, no line has three colours, and the number of pieces with three colours is odd. So there is one. If all areas are $\frac1n$, then $\left|\frac2n\right| \ge 1$. So $|n| \le |2| < 1$. But an odd number has the size $1$. Hence $n$ is even.

A square with another side is a scaled one. All areas are then multiplied by the same number.
:::

A size for all real numbers cannot be written down. One knows that it exists, as one knows that a colouring of a large map can be completed. But for a given cut one needs it only for finitely many numbers.

Since nothing is prescribed for $\pi$, it can be used for the opposite purpose: to forbid *every* number.

:::law A cake for nobody
Let $t > 0$ be a real number that is not a root of any polynomial with fractions as coefficients, other than $0$, for example $t = \pi$. Then a trapezoid whose parallel sides have the lengths $1$ and $t$ cannot be cut into triangles with the same area at all, whatever their number.
:::

:::try trapezoid
Prove it. One may assume that the corners are $(0,0)$, $(1,0)$, $(t,1)$ and $(0,1)$.
+++ A hint
Choose a size with $|1 + t| < 1$. Which colours do the corners get?
+++ Another hint
The size of $1 + t$ can be chosen as small as you like.
+++ Ours
A map of the plane that keeps lines and multiplies all areas by the same number brings the trapezoid into this position. Its area is $\frac{1 + t}2$.

Let $k \ge 1$. With $t$ also $1 + t$ is not a root of such a polynomial. So there is a size with $|1 + t| = |2^k|$. Then $|t| = |-1 + (1 + t)| = 1$. The corners $(0,0)$, $(1,0)$, $(t,1)$, $(0,1)$ have the colours red, green, green, blue, as for the square. So by the same counting there is a piece with three colours, and its area $F$ fulfils $|2F| \ge 1$.

If there are $n$ pieces with the same area, then $2F = \frac{1 + t}n$. So $|n| \le |1 + t| = |2^k|$. Hence $2^k$ divides $n$. But this holds for every $k \ge 1$, and no positive whole number is divisible by all powers of $2$.
:::

Many have gone on from here. Cubes and their relatives in higher dimensions were cut into simplices by [David Mead](https://doi.org/10.1090/s0002-9939-1979-0537093-6) in 1979. Sherman Stein asked in 2000 about all polygons whose sides come in pairs of parallel sides that cancel each other. Dmitry Krachun [announced a proof in November 2026](https://arxiv.org/abs/2611.20240): under Stein's condition they cannot be cut into an odd number of equal triangles either. It still looks at the twos.

# The primes of a curve
@ What do the first terms of a series tell?

Now another kind of point. Near $x = 0$ one can write many functions as an endless polynomial, a *power series*. For example
$$\sqrt{1 + x} = 1 + \tfrac12 x - \tfrac18 x^2 + \tfrac1{16} x^3 - \tfrac5{128} x^4 + \dots$$
The coefficients are all that the point $0$ knows of the function. *Can one see from them what kind of function it is?*

:::piece series
:::

*The rows are the prime numbers, and the columns are the exponents $1$ to $12$. A number says how often the prime stands in the denominator of the coefficient. Compare the first three functions with the last two.*

In the root there are only twos, however far one goes. In the third root there are only threes. But $e^x$ and the logarithm use one prime number after another.

:::try third
Show that the coefficient of $x^n$ in $\sqrt{1 + x}$ becomes whole after multiplication by $4^n$, and that in $\sqrt[3]{1 + x}$ after multiplication by $9^n$.
+++ A hint
Put $x = 4t$, and look for a series $w$ in $t$ with $\sqrt{1 + 4t} = 1 + 2w$.
+++ Ours
From $(1 + 2w)^2 = 1 + 4t$ we get $w + w^2 = t$, so $w = t - w^2$. Let $w = w_1t + w_2t^2 + \dots$ be a series without constant term. Then the coefficient of $t^n$ in $w^2$ contains only $w_1, \dots, w_{n - 1}$. So one can calculate one coefficient after the other, beginning with $w_1 = 1$, and all are whole. The coefficient of $x^n$ in $\sqrt{1 + x}$, times $4^n$, is $2w_n$ for $n \ge 1$.

In the same way let $\sqrt[3]{1 + 9t} = 1 + 3w$. Then $1 + 9w + 27w^2 + 27w^3 = 1 + 9t$, so $w = t - 3w^2 - 3w^3$. Again all coefficients are whole.
:::

The trick was to look for an equation in which the next coefficient is given by the earlier ones *without division*. Does it always work? We ask about all functions $y$ that fulfil some polynomial equation $P(x, y) = 0$, like $y^2 = 1 + x$ or $y^5 + xy = 1 + x^3$. Such a function is called **algebraic**.

:::law Finitely many primes
Let $f = a_0 + a_1x + a_2x^2 + \dots$ be a power series whose coefficients are fractions. Suppose that there is a polynomial $P(x, y) \ne 0$ with fractions as coefficients and $P(x, f) = 0$. Then there is a whole number $D \ge 1$ such that $D^na_n$ is whole for all $n \ge 1$. So in all denominators of $a_1, a_2, \dots$ together only finitely many different prime numbers occur.
:::

Gotthold Eisenstein stated this in 1852, in the last year of his short life.

:::try eisenstein
Prove it. Choose $P$ so that $y$ occurs in it with the least possible degree. Let $P'$ be the derivative of $P$ with respect to $y$, and let $cx^m$ be the first term of the series $P'(x, f)$.
+++ A hint
Why is $P'(x, f)$ not $0$? Write $f = u + x^mv$, where $u = a_0 + \dots + a_mx^m$.
+++ Another hint
Insert this into $P$, and divide by $x^{2m}$. An equation for $v$ remains in which $v$ stands alone with the factor $c$.
+++ A third hint
Put $x = c^2t$ and $v = cw$.
+++ Ours
In $P$ the letter $y$ occurs, since a polynomial in $x$ alone that is not $0$ does not become $0$. So $P'$ is not $0$, and it has a smaller degree in $y$. By the choice of $P$ we have $P'(x, f) \ne 0$. Let $cx^m$ be its first term, $c \ne 0$.

Let $u = a_0 + \dots + a_mx^m$ and $f = u + x^mv$. The series $v$ has no constant term. Now
$$0 = P(x, f) = P(x, u) + P'(x, u)\,x^mv + x^{2m}v^2H(x, v)$$
with a polynomial $H$. Since $f$ and $u$ differ only by $x^mv$, in which $x^{m + 1}$ is a factor, $P'(x, u)$ also begins with $cx^m$. So $P'(x, u) = x^m(c + xB(x))$ with a polynomial $B$. Then all terms except $P(x, u)$ are divisible by $x^{2m + 1}$, hence this one is too, and $P(x, u) = x^{2m + 1}A(x)$. Divide by $x^{2m}$:
$$xA(x) + (c + xB(x))\,v + v^2H(x, v) = 0 .$$
Multiply by a whole number so that $A$, $B$, $H$ and $c$ have only whole coefficients. Then put $x = c^2t$ and $v = cw$, and divide by $c^2$:
$$w = -tA(c^2t) - ctB(c^2t)\,w - w^2H(c^2t, cw) .$$
The series $w$ in $t$ has no constant term. So on the right the coefficient of $t^n$ contains only coefficients of $w$ before the $n$-th, multiplied by whole numbers, and sums of these. Hence all coefficients of $w$ are whole, one after the other.

For $n > m$ we have $a_n = v_{n - m}$, and $c^{2(n - m)}v_{n - m} = c\,w_{n - m}$ is whole. So $c^{2n}a_n$ is whole. For $1 \le n \le m$ there are only finitely many denominators. Let $D$ be $c^2$ times their product. Then $D^na_n$ is whole for all $n \ge 1$.
:::

So a look at the denominators suffices to recognise some functions.

:::try not-algebraic
Show that $e^x$, $\ln(1 + x)$ and $\arctan x$ fulfil no polynomial equation with fractions as coefficients.
+++ Ours
$e^x$ has the coefficients $\frac1{n!}$. For each prime number $p$ the denominator of the $p$-th one is divisible by $p$. $\ln(1 + x)$ has the coefficients $\pm\frac1n$, and for $n = p$ the prime number $p$ occurs. $\arctan x = x - \frac{x^3}3 + \frac{x^5}5 - \dots$ has $\pm \frac1p$ for each odd prime number $p$. Each time infinitely many prime numbers occur.
:::

:::try converse
Is the converse true? Somebody has a series in which all coefficients are $0$ or $1$. So no prime number occurs in a denominator. Must it be algebraic?
+++ A hint
Count the series and the equations.
+++ Ours
No. The polynomials $P(x, y)$ with fractions as coefficients can be put into a list, first, second, third and so on. Each equation $P(x, y) = 0$ with $P \ne 0$ has only finitely many solutions among the series. (For each there are at most as many as its degree in $y$, because a product of series is $0$ only if a factor is.) So the algebraic series can be put into a list too. But the series with the coefficients $0$ and $1$ cannot. For given such a list, take the series whose $n$-th coefficient is $0$ if the $n$-th series of the list has $1$ there, and $1$ otherwise. It is not in the list. So there are series with the coefficients $0$ and $1$ that are not algebraic.

Again the prime numbers can forbid, and only forbid.
:::

Before, each prime number saw a part, and we put the parts together. Here the point $0$ sees everything: two different functions never have the same series. And an algebraic function cannot hide at this point, since the prime numbers in its series come to an end.

# Your turn
@ Four problems and two open questions

:::try wolstenholme
**A square in the numerator.** $1 + \frac12 + \frac13 + \frac14 = \frac{25}{12}$, and $1 + \frac12 + \dots + \frac16 = \frac{49}{20}$. Show that for every prime number $p \ge 5$ the numerator of $1 + \frac12 + \dots + \frac1{p - 1}$ is divisible by $p^2$.
+++ A hint
Add the first and the last term, the second and the last but one.
+++ Another hint
Then one factor $p$ is in front. Modulo $p$ the number $p - j$ is the same as $-j$.
+++ Ours
Let $H$ be the sum. We have $\frac1j + \frac1{p - j} = \frac p{j(p - j)}$, so
$$2H = p \sum_{j = 1}^{p - 1} \frac1{j(p - j)} .$$
In the sum on the right no denominator is divisible by $p$. So one can calculate modulo $p$, where $\frac1j$ stands for the inverse of $j$. Each term becomes $-\left(\frac1j\right)^2$. The inverses of $1, \dots, p - 1$ are these same numbers in another order. So the sum is
$$-(1^2 + 2^2 + \dots + (p - 1)^2) = -\frac{(p - 1)p(2p - 1)}6$$
modulo $p$. Since $p \ge 5$, the factor $p$ is not cancelled by $6$, and the sum is $0$ modulo $p$. So $p^2$ divides the numerator of $2H$, and as $p$ is odd, that of $H$.
:::

:::try odd-harmonic
**Without the two.** For which $n$ is $1 + \frac13 + \frac15 + \dots + \frac1{2n - 1}$ whole? Here the $2$ has nothing to say, as all denominators are odd.
+++ A hint
Ask another prime number.
+++ Ours
Only for $n = 1$. Let $n \ge 2$, and let $3^k$ be the highest power of three with $3^k \le 2n - 1$. Then $k \ge 1$. Which odd numbers up to $2n - 1$ are divisible by $3^k$? They are $3^k$, and next $3 \cdot 3^k$, as $2 \cdot 3^k$ is even. But $3^{k + 1}$ is larger than $2n - 1$. So $3^k$ is the only one. So $\frac1{3^k}$ is the only term with $-k$ threes, all others have more, and the sum has $-k$ threes. It is not whole.
:::

:::try fraction-trapezoid
**Other trapezoids.** The parallel sides of a trapezoid have the lengths $1$ and $\frac ab$, with positive whole numbers $a$ and $b$ that have no common factor. Show that it can be cut into $a + b$ triangles with the same area. Show also: if $a$ and $b$ are odd, then for each cut into $n$ triangles with the same area $n$ has at least as many twos as $a + b$.
+++ A hint
A diagonal gives two triangles with the same height. For the second part follow the proof for $\pi$.
+++ Ours
A diagonal cuts the trapezoid into two triangles with the same height and the bases $1$ and $\frac ab$. Their areas are in the ratio $b : a$. Divide the first base into $b$ equal parts and the second into $a$, and join the points of division with the opposite corner. All $a + b$ pieces have a base $\frac1b$ and the same height.

Let $a$ and $b$ be odd, and $t = \frac ab$. Place the trapezoid as before, with the corners $(0,0)$, $(1,0)$, $(t, 1)$, $(0,1)$, and choose a size. Then $|t| = 1$, and the corners are red, green, green, blue. So there is a piece with three colours, and $\left|\frac{1 + t}n\right| \ge 1$. So $|n| \le |1 + t| = \left|\frac{a + b}b\right| = |a + b|$. That means that $n$ has at least as many twos as $a + b$.

For $a = b = 1$ this is a parallelogram, and $n$ is even. For the sides $1$ and $3$ the number $n$ is divisible by $4$. And for $1$ and $2$ three people can share.
:::

:::try best
**The best bad cut.** In the pattern with five pieces at the beginning let $a = \frac e2$ and $b = \frac{1 - f}2$ be the areas of the triangle on the left and of the one at the top on the right. Show that the largest piece exceeds the smallest by at least $\frac{5\sqrt5 - 11}8 \approx 0.0225$, and that this difference occurs.
+++ A hint
The third piece at the border has the area $c = \frac{(1 - 2a)(1 - 2b)}2$. The other two have the average $\frac14 - ab$.
+++ Another hint
Let $g = \sqrt{ab}$. Show that the smallest piece is at most $g$ and at most $\frac{(1 - 2g)^2}2$. The two are equal for $g = \frac{3 - \sqrt5}4$.
+++ Ours
From $a + b + c = a + b + \frac{1 - 2a - 2b + 4ab}2 = \frac12 + 2ab$ we see that the other two pieces have the sum $\frac12 - 2ab$. So the largest piece is at least $\frac14 - g^2$. It is also at least $g$, since one of $a$ and $b$ is.

The smallest is at most $g$, since one of $a$ and $b$ is. Since $a + b \ge 2g$, we have $c \le \frac{1 - 4g + 4g^2}2 = \frac{(1 - 2g)^2}2$, and the smallest is at most this too.

Let $\alpha = \frac{3 - \sqrt5}4 \approx 0.191$. It is the solution of $\alpha = \frac{(1 - 2\alpha)^2}2$ below $\frac12$. Let $\delta = \frac14 - \alpha^2 - \alpha$. This is $\frac{5\sqrt5 - 11}8$.

If $g \le \alpha$, the difference is at least $\frac14 - g^2 - g \ge \delta$. If $g > \alpha$, it is at least
$$\tfrac14 - g^2 - \tfrac{(1 - 2g)^2}2 = -\tfrac14 + 2g - 3g^2 .$$
This has the value $\delta$ for $g = \alpha$, and the same value for $g = \frac23 - \alpha \approx 0.476$, and in between it is larger. And if $g > \frac23 - \alpha$, the difference is at least $g - \frac{(1 - 2g)^2}2 > 0.4$.

For $a = b = c = \alpha$, and with the last corner in the middle, the difference is exactly $\delta$.
:::

In September 2026 Muxi Li [announced a proof](https://arxiv.org/abs/2609.22693) that no cut of the square into five triangles, in any pattern, is better than this one.

## Still open

**How nearly fair can it be?** For an odd number $n$ of pieces let $\Delta(n)$ be the least possible difference between the largest and the smallest. By the preprint just mentioned $\Delta(5) \approx 0.0225$ and $\Delta(7) \approx 0.0002$, and for nine pieces one knows a cut with about $0.00013$, but not whether it is the best. There are [cuts for which the difference falls faster than every power of $\frac1n$](https://arxiv.org/abs/1708.02891). What is proved in the other direction is a bound that is far smaller. The truth is not known.

**When does a prime divide the numerator?** The numerator of $1 + \frac12 + \dots + \frac1n$ is divisible by $3$ only for $n = 2, 7, 22$. Is it true for every prime number $p$ that $p$ divides the numerator for only finitely many $n$? Arulappah Eswarathasan and Eugene Levine conjectured it in 1991. It [has been checked](https://arxiv.org/abs/2503.15714) for all prime numbers up to $16843$ with at most one exception. Nobody has a proof.

:::answer 3
**What does a single point know about its surroundings?** Answer for the last time, with a sum, a cake and a curve as examples. What can one point forbid? What can it never promise?
:::

:::ours
**Our answer.** A prime number $p$ knows of a fraction how often it can be divided by $p$, and it knows one part of it, a fraction with a power of $p$ as denominator. It knows nothing of the other primes. All together know the fraction up to a whole number.

That is little, but it is exact. If in a sum one term has the fewest twos and is alone, then no other term can make good for it. So a single prime number can *forbid* that something is whole.

With two coordinates the $2$ sees three colours. A triangle with three colours has an area with an even denominator, and by counting doors one always finds such a triangle. So a square cannot be cut into an odd number of equal triangles. For this one has to count twos in all real numbers, also in $\sqrt2$ and $\pi$. That is possible, and sometimes in several ways. The freedom is useful too: because of it there is a trapezoid that cannot be shared among any number of people.

In a power series the point $0$ knows all coefficients. If the function fulfils a polynomial equation, only finitely many prime numbers stand in the denominators. So the point can tell that $e^x$ comes from no such equation.

But if one point has no objection, this promises nothing. Seven equal pieces are not forbidden by the $3$, and still there are none.
:::

:::found
- A sum of fractions that is never whole, because of a single term
- A part of each fraction for each of its prime numbers
- When the average of the first $N$ powers is whole
- Three colours for the plane, of which no line has more than two
- Why a square cannot be shared fairly among an odd number of people
- How many twos there are in $\sqrt2$, and that one may choose how many there are in $\pi$
- Why the series of $e^x$ comes from no polynomial equation
:::
