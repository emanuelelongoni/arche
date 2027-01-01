---
id: dev.nt.squares.next.fifteen-steps
title: How far is it to the next sum of two squares?
status: draft
commission: the reading "how-far-to-next" of the inquiry "sums-squares" in docs/proposals/levels/designs/sums-squares.yaml
mathematics: dev.nt.squares.next.fifteen-steps/mathematics.yaml
assumes: []
raised: 2027-01-01
mathematics-changed: yes
---

Put the point of a compass on a crossing of a large sheet of squared paper, and open the compass slowly. Again and again the pencil meets crossings. But between the radii $\sqrt{1493} \approx 38.64$ and $\sqrt{1508} \approx 38.83$ [it meets none][^ring].

The ring between these two circles covers as much as $47$ squares of the paper. [In a large disc the number of crossings is about the area](/read/dev.nt.squares.circle.three-hundred-and-sixteen). So one would expect about $47$ crossings in this ring, and it is empty.

[^ring]: ![ring]
  A part of the ring. The dark crossing, $32$ to the right of the centre and $22$ above it, lies on the outer circle. The area is $1508\pi - 1493\pi = 15\pi \approx 47.1$.

The crossing $a$ to the right and $b$ above the centre has the distance $\sqrt{a^2 + b^2}$ from it. So the circle with the radius $\sqrt s$ meets a crossing exactly if $s$ is a sum of two squares of integers, where $0$ is allowed. Here $1493 = 38^2 + 7^2$ and $1508 = 38^2 + 8^2$, and none of the $14$ numbers in between is such a sum. *An empty ring, made as wide as possible, is a step from one sum of two squares to the next.*

One finds this ring by looking through the numbers. Can one also make such a ring?

:::write guess line
Let the sheet go on for ever. Is there an empty ring that covers a million squares? If so, how could one find it without searching?
:::

## You against the paper

Here is a game. You draw a circle around a crossing, and its diameter $m$ is an odd number of squares. To the right of the centre it passes [exactly in the middle between two crossings][^middle]. Then you open the compass. As soon as the circle meets a crossing, you have lost. How long can you hold out?

[^middle]: ![middle]
  The diameter $9$. The circle can be opened until its diameter is $10$. There it meets the dark crossings.

When can the paper hit? A circle with the diameter $D$ passes through the crossing $(a, b)$ if $D^2 = 4(a^2 + b^2)$. This is a multiple of $4$. But $m$ is odd, and so $m^2$ leaves the remainder $1$ [when it is divided by $4$][^odd]. So your first circle meets no crossing, and when you open it, the circle can meet one only when $D^2$ has grown by one of the numbers

$$3,\ 7,\ 11,\ 15,\ 19,\ 23,\ 27,\ \dots$$

These are the *chances* of the paper. At the chance $t$ it hits if $\frac{m^2 + t}4$ is a sum of two squares. Otherwise the chance passes, and up to the next one the ring grows by the area $\pi$.

In the list of the integers the chances stand side by side: with $n = \frac{m^2 - 1}4$ they test $n + 1$, $n + 2$, $n + 3$ and so on. So the game asks how long one waits after $n$ for a sum of two squares. We begin at such an $n$ because $4n + 1 = m^2$ is a square whose factors we can choose.

[^odd]: With $m = 2h + 1$ one has $m^2 = 4(h^2 + h) + 1$. The area of a disc is $\frac\pi4 D^2$. So it grows by $\pi$ when $D^2$ grows by $4$.

Build your diameter from factors, and try to get past $27$.

::live nt-squares/game

:::pause
Begin with the diameter $3$. Each time you lose, multiply the diameter by the number at which you have lost. How far does this take you? Which chances pass?
+++
$3$ loses at $7$, $21$ at $11$, and $231$ at $19$. The next diameter, $4389 = 3 \cdot 7 \cdot 11 \cdot 19$, loses at $27$. Once a number is built in, the chance with this number passes. And $231$ also got past $15$, which nobody had built in.
:::

## Luck or design

The diameter $207 = 3^2 \cdot 23$ is much better than $231$: it lets fifteen chances pass and loses only at $63$. Does this come from its factors, or is it luck?

To find out, keep the factors and change the rest: multiply the diameter by $3$, $5$, $7$, $9$ and so on.

::live nt-squares/rows

:::pause
Which of the fifteen chances does $207$ owe to its factors? Look at $21$ too. Can you say from the factors which chances will pass in each row?
+++
For $207$ only $3, 15, 23, 27, 39$ and $51$ pass in each row. The other nine were luck. For $21$ these are $3, 7, 15, 35, 39, 51$ and $63$.

They all have a factor in common with the diameter. But this is not the whole rule, for with $21$ the chance $27$ does not pass in each row. And twelve rows are no proof. With the diameter $209$ the chance $15$ passes in all twelve, by luck, and is hit only later.
:::

*Luck changes from row to row. What stays in every row, however many one writes, must have a reason.*

## Why some chances always pass

[A positive integer is a sum of two squares exactly if each prime that is $3$ modulo $4$ occurs in it an even number of times](/read/dev.nt.squares.which.three-comes-twice). Call these primes, $3, 7, 11, 19, 23, 31, \dots$, the *bad* primes. In a sum of two squares they [come only in pairs][^pairs]. So a chance passes as soon as one bad prime occurs in $m^2 + t$ an odd number of times. The division by $4$ changes nothing in this.

[^pairs]: If a bad prime $q$ divides $x^2 + y^2$, it divides $x$ and $y$, for otherwise $-1$ would be a square modulo $q$. So $q^2$ can be taken out, again and again.

:::pause
With the diameter $21$, the numbers $m^2 + t$ for $t = 3, 7, 15$ are $444$, $448$ and $456$. Which bad primes spoil them? Would these primes do the same for each odd multiple of $21$?
+++
$444 = 2^2 \cdot 3 \cdot 37$, $448 = 2^6 \cdot 7$ and $456 = 2^3 \cdot 3 \cdot 19$. At $3$ it is the prime $3$, and at $7$ the prime $7$. At $15$ both $3$ and $19$ do it.

For $m = 21c$ one has
$$\begin{aligned}m^2 + 3 &= 3\,(147c^2 + 1), \\ m^2 + 7 &= 7\,(63c^2 + 1), \\ m^2 + 15 &= 3\,(147c^2 + 5).\end{aligned}$$
No bracket is divisible by the prime in front of it, so this prime occurs exactly once, for each $c$. The $19$ was luck.
:::

Now build a chance $t$ into the diameter: $m = tc$. Then

$$m^2 + t = t\,(tc^2 + 1) .$$

The bracket leaves the remainder $1$ when it is divided by a prime factor of $t$. So each prime of $t$ occurs in $m^2 + t$ exactly as often as in $t$ itself. *The number $t$ hands on its primes, and nothing is added to them.* So the chance passes if $t$ contains a bad prime an odd number of times. Which of the chances $3, 7, 11, 15, \dots$ do?

:::pause
Look at $t = 3, 7, 11, 15, 19, 23, 27, 35$. Then decide it for all of them.
+++
All do. A chance $t$ is odd and leaves the remainder $3$ modulo $4$. If each bad prime occurred in it an even number of times, $t$ would be a product of squares of odd numbers and of primes that are $1$ modulo $4$. Then it would leave the remainder $1$.
:::

So none of the numbers $3, 7, 11, 15, \dots$ is itself a sum of two squares. *Each chance of the paper carries in itself the prime that spoils it.* You only have to build the number in.

So with a diameter divisible by $3, 7, 11, \dots, 4k - 1$ the first $k$ chances pass, and this is no luck. They tested the numbers $n + 1, \dots, n + k$, with $4n + 1 = m^2$.

:::atom nt.counting-squares.gaps | Gaps as long as one likes
For each $k \ge 1$ there are infinitely many positive integers $n$ such that none of the numbers $n + 1, \dots, n + k$ is a sum of two squares.
:::

There are infinitely many, since each odd multiple of such a diameter will do as well. The step across this gap, from one sum of two squares to the next, has at least the length $k + 1$. More generally, [the Chinese remainder theorem](/read/dev.ring.crt.family.many-ideals) can give each of finitely many neighbours, before $n$ or after it, a bad prime of its own, which divides it exactly once. The problem “Lonely numbers” needs this.

:::recall guess
This was your guess:
:::

An odd diameter that is divisible by the numbers $3, 7, 11, \dots, 1273239$ lets $318310$ chances pass. The empty ring around it covers more than a million squares, and nobody has to search for it.

:::pause
In the table you multiplied the diameter by $3$, by $5$, by $7$. Write one more row under it, for the factor $0$. What are the numbers $m^2 + t$ there, and which of them are sums of two squares?
+++
They are the chances $3, 7, 11, 15, \dots$ themselves, and none of them is a sum of two squares. This row has no dot, however far one goes to the right.

There is no circle with the diameter $0$. But $0$ is the only number that is divisible by *all* the chances.
:::

This row is the pattern for your diameters. You cannot build in all chances, but you can build in the first $k$, and then the bad primes that spoil $3, 7, \dots, 4k - 1$ also spoil $m^2 + 3, m^2 + 7, \dots, m^2 + 4k - 1$, as if $m^2$ were not there.

*To these primes a well-built diameter looks like $0$.*

So the beginning of the empty row stands once more far out, as long as you like.

## The trap at 27

Build in all bad primes up to $23$. The diameter is $3 \cdot 7 \cdot 11 \cdot 19 \cdot 23 = 100947$. At $15$ the $3$ helps, so all chances up to $23$ pass. And then it loses at $27$.

:::pause
$27$ consists of nothing but threes, and $3$ is built in. Why can the paper hit here? What is the smallest factor with which you get past $27$ for certain?
+++
We have $m = 3u$, and $u$ is not divisible by $3$. So $m^2 + 27 = 9\,(u^2 + 3)$. The number $27$ brings three threes, but $m^2$ has only two, and so has the sum. In pairs a bad prime spoils nothing.

One more factor $3$ is enough. With $m = 9v$ one gets $m^2 + 27 = 27\,(3v^2 + 1)$, and now the $3$ occurs exactly three times. The diameter $3 \cdot 100947 = 302841$ gets past $27$.
:::

So one need not build in the whole number $t$. *A chance passes for certain, if a bad prime occurs in it an odd number of times, and in $m^2$ more often than that.* For then it occurs in $m^2 + t$ exactly as often as in $t$. [Seen from this prime, $m^2$ is nearer to $0$ than $t$ is][^near], and adding it changes nothing.

The diameter $302841$ is safe up to $27$, and the small diameter $73$ gets past $27$ too, by luck. Design does not win by length, but by certainty.

[^near]: The more often a prime $q$ divides a number, the nearer the number is to $0$ for $q$, and $0$ itself is divisible by $q$ as often as one likes. This way of measuring is called *$q$-adic*.

::drills guard

## What a chance costs

Certainty has its price, for the diameters become large. The product of the first fourteen chances, $3 \cdot 7 \cdot 11 \cdots 55$, has $19$ digits. Does one really need so much?

:::pause
The diameter has to be divisible by $3, 7, 11, \dots, 4k - 1$. Which number, much smaller than their product, is surely divisible by all of them?
+++
Their least common multiple. It is a divisor of the least common multiple of all numbers $1, 2, 3, \dots, 4k - 1$. In the product the $3$ of $15$, of $39$ and of $51$ is paid again each time, and here only once.
:::

[The least common multiple of $1, 2, \dots, N$ is at most $3.1^N$, if $N$ is large](/atom/nt.irrational.lcm-upper). So for large $k$ there is a diameter below $3.1^{4k}$ that lets the first $k$ chances pass. Since $3.1^4 < 100$, it is below $100^k$: *each chance costs at most two digits of the diameter.*

We only wanted to know that there are long gaps, and now the same circle also says where. The sums of two squares inside it are smaller than $\frac{m^2}4$, so they have at most $4k$ digits. So infinitely often the step from a sum $s$ to the next one is [longer than a quarter of the number of digits of $s$][^digits]. This number is, up to rounding, the logarithm of $s$ to the base $10$.

[^digits]: By the rule of the trap it is cheaper still. For fourteen chances $3^2 \cdot 7 \cdot 11 \cdot 19 \cdot 23 \cdot 31 \cdot 43 \cdot 47 = 18973291491$ is enough, with $11$ digits.

## The paper strikes back

Now change sides. Somebody who knows all that we know draws a circle with an odd diameter. You are the paper and want to hit soon, but you may look at one column of crossings only.

::live nt-squares/column

:::pause
Suppose you have to name your column before you see the diameter, for instance “the one through the centre”. Which do you take? Why does no circle escape you for long there?
+++
Take the last column that begins inside the circle. In a column, the step from the height $y - 1$ to the height $y$ makes $a^2 + b^2$ larger by $y^2 - (y - 1)^2 = 2y - 1$, and it does not matter which column it is. So the step that leaves the circle leads at most this far beyond it, and the lower it is, the better. In the last column it is lowest.

For a single circle another column may be better: with the diameter $207$ the column $102$ lets $15$ chances pass, and the last one, $103$, lets $17$. But the best column changes from circle to circle. The last one is not always the best. It has the best promise.
:::

How soon does this column hit? Let $m = 2h + 1$. The circle has the radius $h + \frac12$, and the last column is the one with the number $h$. Its crossing at the height $y$ lies outside exactly if $h^2 + y^2 > (h + \frac12)^2$, that is, if $y^2 > h$.

:::pause
Let $y$ be the smallest such height. How many chances come before this crossing? How many can they be at most, if you know only $h$?
+++
$4(h^2 + y^2) - m^2 = 4(y^2 - h) - 1$. In the list $3, 7, 11, \dots$ this stands at the place $y^2 - h$, so $y^2 - h - 1$ chances come before it. The crossing below is not outside, so $(y - 1)^2 \le h$, and $y \le \sqrt h + 1$. So
$$\begin{aligned}y^2 - h - 1 &\le \left(\sqrt h + 1\right)^2 - h - 1 \\ &= 2\sqrt h .\end{aligned}$$
:::

Since $2\sqrt h = \sqrt{2m - 2}$, *no circle with an odd diameter $m$ lets more than $\sqrt{2m}$ chances pass*, whatever factors it has. For $m = 9$ it is exactly $2\sqrt4 = 4$ that pass.

The last column works for [every circle around a crossing][^column]. In numbers: take the largest square $x^2$ that fits into $n$. It misses $n$ by at most $2\sqrt n$. *The second square repairs the error of the first*, and only its own error remains, of the size of a root of a root.

[^column]: ![column]
  The ring of the beginning, to the right of the centre. In the column $38$ one step, from the height $7$ to the height $8$, leads across the whole ring.

:::atom nt.counting-squares.next | The next one is near
For each integer $n \ge 1$ there are integers $x, y \ge 0$ with
$$n \le x^2 + y^2 < n + 2\sqrt2\,\sqrt[4]n + 1 .$$
:::

:::pause
Prove this. Now the circle has the radius $\sqrt n$. How high does one have to climb in its last column?
+++
Let $x$ be the largest integer with $x^2 \le n$, and $r = n - x^2$. From $n < (x + 1)^2$ follows $r \le 2x \le 2\sqrt n$. Let $y \ge 0$ be the smallest height with $y^2 \ge r$.

If $r > 0$, then $y - 1 < \sqrt r$. So $y^2 < r + 2\sqrt r + 1$, and this also holds for $r = 0$, where $y = 0$. Add $x^2$:
$$\begin{aligned}x^2 + y^2 &< n + 2\sqrt r + 1 \\ &\le n + 2\sqrt{2\sqrt n} + 1 ,\end{aligned}$$
and $2\sqrt{2\sqrt n} = 2\sqrt2\,\sqrt[4]n$.
:::

::drills promise

## Both on one circle

So each of the two players has a promise. If you may choose a diameter with a hundred digits, the rule of the trap makes more than a hundred chances pass. The paper promises that no such diameter $m$ lets more than $\sqrt{2m}$ pass, a number with about fifty digits.

Draw a circle about as large as the way of the earth around the sun, on paper with squares of one centimetre. Take the diameter
$$\begin{aligned}&30224453345163 \\ &\ = 3^5 \cdot 7 \cdot 11 \cdot 19 \cdot 23 \cdot 31 \cdot 43 \cdot 47 \cdot 59 .\end{aligned}$$
By its factors the first $16$ chances pass, and the last column lets $1955443$ pass before it hits.

:::pause
How many chances does this circle really let pass? Guess a number from $16$ to $1955443$.
+++
It lets $26$ pass: after the $16$ safe ones ten more, by luck. Until the paper hits, the radius has grown by less than $10^{-12}$ centimetres. This is about the width of an atomic nucleus.
:::

*The empty rings may be as large as one likes, but far out they are thin.* From the diameter $m$ on, the area is at most of the size of $\sqrt m$, and it has to go all the way around a circle with the length $\pi m$.

## What nobody knows

Which of the two promises is nearer to the truth?

:::figure both
To the right the diameter, and upwards how many chances the paper needs until it hits. On both scales each power of ten takes the same room. The light dots are $121$ odd diameters, from $7$ on at about equal distances on this scale. Above the curve the last column lets nothing pass. Up to the stairs, from the diameter $3$ on, a well-built diameter of this size makes the chances safe. Most of the light dots are not built, so many lie lower. The dark dot is the way of the earth.
:::

The dots stay low, but each speaks of one circle, and the question is about the worst one. What should one expect? About $16$ of a hundred numbers up to $10^{10}$ are sums of two squares. Toss a coin instead, once for each number, that falls on the good side in $16$ of a hundred cases. Then the longest wait should be [about $120$][^coin]. The longest step up to $10^{10}$ really has the length $105$, and it begins at $6067500388$. The column promises only that no step there is longer than about $900$, and design gives us a step of at least $7$.

[^coin]: A computer counted $1637624157$ sums of two squares from $0$ to $10^{10}$, a share of $p \approx 0.164$. With the coin a wait is longer than $\ell$ in a share $(1 - p)^\ell$ of the cases. From $\ell = 119$ on, one expects less than one such case.

So the truth seems to lie far below the fourth root. Landau showed in $1908$ that [the share of sums of two squares falls very slowly to $0$](/read/dev.nt.squares.which.three-comes-twice), like [a constant times $\frac1{\sqrt{\log n}}$](https://arxiv.org/abs/1712.07243). With such a coin the longest steps would grow only like $(\log n)^{3/2}$. This is a guess from chance and not a theorem, for the sums of two squares are not drawn by lot.

Where is the proof missing? Ours uses one column, and there are about $\sqrt n$ of them. In each of them the first crossing outside has an $a^2 + b^2$ that is too large by something between $0$ and, at most, about $2\sqrt n$. These amounts look random, and with so many columns some should miss by very little. But *should* is not *must*. In the last column the miss is small because the step is small. Nobody can exclude that on some circles far out none of the others comes much nearer.

So no smaller power of $n$ has been proved since [$1947$][^bambah], and [it is not even known whether the longest steps become small compared with $\sqrt[4]n$](https://arxiv.org/abs/1706.07380). Ben Green has the question in [his list of a hundred open problems](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf): *is there always a sum of two squares between $X - \frac1{10}\sqrt[4]X$ and $X$?* (For small $X$ it fails, so ask it for large ones.)

[^bambah]: R. P. Bambah and S. Chowla, *On numbers which can be expressed as a sum of two squares*, Proceedings of the National Institute of Sciences of India 13 (1947), 101–103.

On your side, infinitely many steps are longer than $c \log n$, with the natural logarithm. Ian Richards proved it in $1982$ for each $c < \frac14$, and [his proof](https://arxiv.org/abs/1810.03203) has the same heart as ours. [A. B. Kalmynin and S. V. Konyagin](https://arxiv.org/abs/1906.09100) reached each $c < \frac{390}{449} \approx 0.87$.

And the ring of the beginning? Divide the length of each step by $\sqrt[4]n$, where $n$ is the sum at which it begins. In the $1960$s it was conjectured that no quotient is larger than $2.364$, the one from $20$ to $25$. But from $1493$ to $1508$ it is $\frac{15}{\sqrt[4]{1493}} \approx 2.413$, and up to a hundred million [nothing worse was found](https://arxiv.org/abs/1712.07243). So, as far as anybody has looked, it is this small ring, with a radius of not quite $39$ squares, that has kept the paper waiting longest.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If something happens, change what does not seem to matter and look again. Luck changes, and a reason stays.
- If $t$ divides $m$, then $m^2 + t$ has the primes of $t$ as often as $t$ itself, as if $m$ were $0$. Each number that is $3$ modulo $4$ has a bad prime to hand on. So an odd diameter divisible by $3, 7, \dots, 4k - 1$ lets $k$ chances pass.
- To find a crossing soon, climb in the last column. There one step leads hardly beyond the circle.
:::

*What comes next?* [How many ways does a number have, if it has one?](/read/dev.nt.squares.ways.twenty-four-points)

## Problems

:::write both-sides proof | Lonely numbers
Show that for each $k \ge 1$ there is a sum of two squares $s$ such that none of the $k$ numbers after $s$ and none of the $k$ numbers before $s$ is a sum of two squares.
+++ hint
Here the diameter does not help: inside the circle its square has to shrink by $1, 5, 9, 13, 17, \dots$, and the first of these numbers, up to $17$, have no bad prime to hand on. So give each of the $2k$ neighbours a bad prime of its own, which divides it exactly once. [Remainders for several moduli may be prescribed at will, if no two of the moduli have a common factor](/read/dev.ring.crt.family.many-ideals). Which remainder modulo $q^2$ makes sure that $q$ occurs exactly once? And which numbers are surely sums of two squares? (Squares will not do, for $t^2 + 1^2$ comes right after $t^2$.)
+++ hint
Let $s$ be a prime that is $1$ modulo $4$. By a theorem of Dirichlet there are infinitely many primes that leave a given remainder modulo a number $M$, if this remainder and $M$ have no common factor. Which $M$ do you need?
+++
Choose $2k$ different bad primes $q_i$, one for each $i$ with $1 \le |i| \le k$, all of them larger than $k$. There are enough, since [by Dirichlet's theorem](/atom/nt.analytic.dirichlet) infinitely many primes are $3$ modulo $4$. By the Chinese remainder theorem there is a number $s_0$ with $s_0 + i \equiv q_i$ modulo $q_i^2$ for all these $i$, and $s_0 \equiv 1$ modulo $4$. Let $M$ be $4$ times the product of the $q_i^2$.

The number $s_0$ has no common factor with $M$: it is odd, and modulo $q_i$ it is $-i$, which is not $0$, since $1 \le |i| \le k < q_i$. So by Dirichlet's theorem there is a prime $s$ with $s \equiv s_0$ modulo $M$ and $s > k$. It is $1$ modulo $4$, so it is a sum of two squares. And each $s + i$ with $1 \le |i| \le k$ is positive and contains $q_i$ exactly once. So it is not one.
:::

::problem x.nt.counting-squares.three-neighbours
