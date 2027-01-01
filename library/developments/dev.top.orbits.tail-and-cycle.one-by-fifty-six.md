---
id: dev.top.orbits.tail-and-cycle.one-by-fifty-six
title: When does a repeated step come back to where it began?
status: draft
commission: the reading "tail-and-cycle" of the inquiry "first-orbits" in docs/proposals/levels
checks: dev.top.orbits.tail-and-cycle.one-by-fifty-six/checks/
mathematics: dev.top.orbits.tail-and-cycle.one-by-fifty-six/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

Divide $1$ by $7$ by hand. You get $0.142857\,142857\dots$, and the same six digits come again and again, from the very first one. Divide $1$ by $12$, and you get $0.08333\dots$ Here the $3$ comes for ever, but the $0$ and the $8$ come once and never again.

Now divide $1$ by $56$.

:::write guess line
Will the digits repeat? From the first one, or from a later one? Is there a way to know it before one divides?
:::

## What the division remembers

Do the division with $12$ slowly. $1$ is too small, so write $0$ and bring down a zero: $10$. Again too small, write $0$, bring down a zero: $100$. Now $12$ goes into $100$ eight times, and $4$ is left. From $4$ one gets $40$: three times, and $4$ is left. From now on everything is the same for ever.

Look at the last sentence again. How do we know? The digit $3$ came twice. Is that the reason?

:::pause digits
The digits of $\frac1{56}$ begin with $0.017857\dots$ The digit $7$ has come twice. Does it follow that the block $785$ will now be repeated?
+++
No. The next digit is $1$, and after the first $7$ there was an $8$. A digit that comes back need not bring back the digits that followed it. Here the first $7$ comes from $440 = 7 \cdot 56 + 48$ and the second from $400 = 7 \cdot 56 + 8$, and different remainders are left.
:::

What comes back in the division by $12$ is the *remainder* $4$. The rest of the work depends only on the remainder, on nothing that was before. So the same remainder is followed by the same digits. With $56$ the remainders are
$$1,\ 10,\ 44,\ 48,\ 32,\ 40,\ 8,\ 24,\ 16,\ 48,\ \dots$$
and there it is: [$48$ has come back][^rho]. From the fourth place on the digits are $857142$, for ever. The first three places hold $017$ and belong to no block. The remainders $1, 10, 44$ are the *tail* of this walk, three of them, and the six from $48$ to $16$ are its *cycle*. (If a division comes out even, as with $\frac18 = 0.125$, the remainder $0$ follows itself for ever: a cycle of one.)

[^rho]: ![rho]
  The remainders of the division of $1$ by $56$. Each step multiplies by $10$ and takes the remainder.

So forget the digits, and even the division. There are places, here the numbers from $0$ to $55$. There is a step, a rule that leads from each place to exactly one next place. One follows it for ever.

::live top-orbits/division

::drills division

## A set and a step

Let $X$ be any set and $T : X \to X$ any map. The points $x,\ T(x),\ T(T(x)),\ \dots$ are the *orbit* of $x$. Write $T^n(x)$ for the point after $n$ steps, and $T^0(x) = x$. A point is *periodic* if the orbit comes back to it: $T^n(x) = x$ for some $n \ge 1$. We think of $n$ as a time and ask: *which two times show the same point?*

If the times $i$ and $j$ show the same point, so do $i + 1$ and $j + 1$, and $i + k$ and $j + k$ for every $k \ge 0$. The step knows only where it is, not how it came there.

:::pause finite
Let $X$ have $N$ points. Why must some point of the orbit come twice? After how many steps at the latest?
+++
The times $0, 1, \dots, N$ are $N + 1$ times, and there are only $N$ points. So two of these times show the same point, and this has happened after $N$ steps at the latest.
:::

This way to conclude is called the *pigeonhole principle*. So in a finite set every orbit repeats itself. One would like to say that it comes back to its beginning. The division by $12$ shows that this is wrong, and the smallest example has two points: $a \mapsto b \mapsto b$. The orbit of $a$ never sees $a$ again.

What can one say in general? Let $t$ be the first time whose point is shown again at some later time, and let $p$ be the number of steps after which it comes back for the first time. With $56$ we have $t = 3$ and $p = 6$. The points at the times $0, \dots, t - 1$ are the *tail*, and from the time $t$ on the orbit walks round a *cycle* of $p$ points. The number $p$ is called the *period*. A point whose orbit repeats is also called *eventually periodic*, as the tail comes before the cycle.

But have we seen all repetitions? Perhaps the orbit meets some point a third time in between, after a number of steps that does not fit.

:::write tail-cycle proof | No other repetition
Let $t$ and $p$ be as above, and let $i < j$ be two times with $T^i(x) = T^j(x)$. Show that $i \ge t$ and that $j - i$ is a multiple of $p$.
+++ hint
The first part is one line. For the second, one would like to compare with the time $t$. But $i$ may be later than $t$, and one cannot always walk backwards.
+++ hint
Walk forwards instead, along the cycle, until you stand on the point of the time $t$ again.
+++
*First part.* The point at the time $i$ is shown again at the later time $j$, and $t$ is the first time of this kind. So $i \ge t$.

*Second part.* From the time $t$ on, $p$ steps change nothing: $T^{n + p}(x) = T^n(x)$ for all $n \ge t$, because it is true for $n = t$. Choose $k$ so large that $t + kp \ge i$. Take $t + kp - i$ more steps from the times $i$ and $j$. This gives
$$\begin{aligned} T^t(x) &= T^{t + kp}(x) \\ &= T^{t + kp + (j - i)}(x) = T^{t + (j - i)}(x) . \end{aligned}$$
So after $j - i$ steps the point of the time $t$ is back. Write $j - i = ap + r$ with $0 \le r < p$. We may leave out the $a$ full rounds, so the point is back after $r$ steps already. But $p$ was the least number of steps, at least one, after which it is back. Hence $r = 0$.
:::

The trick is worth a second look. *One cannot go back, so one goes on round the cycle until one has arrived.* On a cycle, forwards and backwards lead to the same places.

:::atom top.orbits.tail-and-cycle | Tail and cycle
Let $T : X \to X$ be a map and $x \in X$. Either all points $T^n(x)$ are different, or there are numbers $t \ge 0$ and $p \ge 1$ such that for all times $0 \le i < j$
$$\begin{aligned} & T^i(x) = T^j(x) \\ & \text{exactly if } i \ge t \text{ and } p \text{ divides } j - i . \end{aligned}$$
In the second case the orbit has exactly $t + p$ points. If $X$ has $N$ points, the second case holds for each $x$, and $t + p \le N$.
:::

So two numbers tell the whole story of an orbit in a finite set. It is drawn like the Greek letter $\rho$.

## When there is no tail

Look at the point where the tail runs into the cycle. [Two arrows arrive there][^joined], one from the tail and one from the cycle.

[^joined]: ![joined]
  If there is a tail, some point is reached from two different points.

:::pause no-tail
Prove that this is always so: if $T$ never sends two different points to the same point, an orbit that repeats has no tail.
+++
Suppose that $t \ge 1$. The points at the times $t - 1$ and $t + p - 1$ are different, because $t - 1 < t$. But one step later both are the point of the time $t$. So $T$ joins two different points.
:::

::live top-orbits/arrows

If at most one arrow arrives at each point, $T$ is called *injective*, if at least one arrives, *surjective*, and if exactly one arrives, *bijective*. In a finite set with $N$ points there are $N$ arrows. So if no point gets two of them, none is left without one, and the other way round.

:::atom top.orbits.no-tail | Only cycles
Let $T : X \to X$ be a map. If $T$ is injective, then every point whose orbit repeats is periodic. And if every point is periodic, $T$ is bijective. For a finite set $X$ all of these say the same: $T$ is injective, $T$ is surjective, every point is periodic.
:::

That is why [a shuffle of cards](/read/dev.grp.permutations.cycle-decomposition.eight-shuffles) falls into cycles and nothing else, and why [the powers of a group element](/read/dev.grp.foundations.order-of-power.come-back), if they repeat at all, come back to the beginning: multiplying by a group element never joins two points.

::drills tails

## Before one divides

Now the question of the beginning. Can one read off the tail and the cycle from the number $56$?

Let us take base two, where the bookkeeping is lighter: there only one prime number, $2$, can make trouble, and not two as with ten. The places after the point count $\frac12, \frac14, \frac18, \dots$, so for instance $\frac13 = \frac14 + \frac1{16} + \frac1{64} + \cdots = 0.010101\dots$ To drop the first binary digit of a number between $0$ and $1$ means to double it and to forget the whole part. So let the points be the numbers from $0$ to $1$, with $1$ counted as the same point as $0$. This is [a circle][^circle], and the step is $D(x) = 2x$, taken modulo $1$. This means that only the part after the point counts.

[^circle]: ![circle]
  The orbit of $\frac1{12}$ under doubling: $\frac1{12}, \frac16, \frac13, \frac23, \frac13, \dots$

When do two times show the same point? $2^ix$ and $2^jx$ are the same point of the circle exactly if they differ by a whole number.

:::pause fraction
Let $x = \frac km$ be a fraction in lowest terms, and let $i < j$. Show: the times $i$ and $j$ show the same point exactly if $m$ divides $2^i(2^{j-i} - 1)$. Read off the tail and the cycle for $m = 12$.
+++
$2^jx - 2^ix = \frac{2^i(2^{j-i} - 1)\,k}m$. As $k$ has no common factor with $m$, this is whole exactly if $m$ divides $2^i(2^{j-i} - 1)$.

For $m = 12 = 4 \cdot 3$: the factor $2^{j-i} - 1$ is odd, so the $4$ must divide $2^i$. This says $i \ge 2$. And $3$ must divide $2^{j-i} - 1$. This says that $j - i$ is even. So the tail has the length $2$ and the cycle the length $2$.
:::

In this way every factor of the denominator gets its task. The twos are responsible for the tail, and the odd part is responsible for the cycle.

:::atom top.orbits.fractions | Fractions under doubling
A point $x$ of the circle has an orbit that repeats under doubling exactly if $x$ is a fraction. If $x = \frac km$ in lowest terms and $m = 2^sq$ with $q$ odd, the tail has the length $s$. The length of the cycle is the least $p \ge 1$ for which $q$ divides $2^p - 1$.
:::

Why is there such a $p$? The remainders of $1, 2, 4, 8, \dots$ after division by $q$ are an orbit in a finite set. The step $r \mapsto 2r$ joins no two remainders, since $q$ is odd: if $q$ divides $2r - 2r'$, it divides $r - r'$. So there is no tail, and the orbit comes back to the remainder of $1$. (For $q = 1$ the only remainder is $0$, and $p = 1$.) *The theorem on orbits proves that the theorem on fractions speaks about something.*

And a number that is not a fraction? If two times $i < j$ show the same point, $2^i(2^{j-i} - 1)\,x$ is whole, and $x$ is a fraction. So the points of its orbit are all different. Then its digits cannot become periodic either. For if the digits from two times on were the same for ever, the two points would have the same digits, and [they would be the same point][^same]. [The number $\sqrt2$ is no fraction][^root]. So its binary digits never become periodic, although nobody has seen all of them.

[^same]: Write each point as a number $y$ with $0 \le y < 1$, and let $b$ be the base. The next digit is the whole part of $by$, and the next point is $by$ minus this digit. If two points have the same first $N$ digits, both lie in the same interval of the length $\frac1{b^N}$. If this is so for every $N$, they are equal.

[^root]: Suppose that $\sqrt2 = \frac uv$ in lowest terms. Then $u^2 = 2v^2$, so $u$ is even, $u = 2w$. Then $v^2 = 2w^2$, so $v$ is even as well. This contradicts the lowest terms.

::drills predict

:::recall guess
This was your guess about $\frac1{56}$. Compare:
:::

For decimal digits the step is $x \mapsto 10x$. Now both $2$ and $5$ can cause a tail, and $56 = 2^3 \cdot 7$. The factor $2^3$ needs three multiplications by $10$ before it is used up. After that only the $7$ is left, and $\frac1{56}$ goes round in the cycle of the sevenths. As $7$ divides $999999$ and none of $9, 99, 999, 9999, 99999$, this cycle has the length $6$. So there are three digits in front, and then a block of six for ever. The proof is yours.

:::write base-ten proof | Decimal digits, with nothing in front of you
Let $m = 2^a5^bq$, where $q$ has no common factor with $10$, and let $\frac km$ be in lowest terms, between $0$ and $1$. Prove that the orbit of $\frac km$ under $x \mapsto 10x$ modulo $1$ has a tail of the length $\max(a, b)$, and that the length of its cycle is the least $p \ge 1$ for which $q$ divides $10^p - 1$. What does this say about the digits?
+++ hint
When is $10^jx - 10^ix$ a whole number?
+++
Let $i < j$. The times $i$ and $j$ show the same point exactly if $10^i(10^{j-i} - 1)\frac km$ is whole, that is, if $m$ divides $10^i(10^{j-i} - 1)$, because $k$ and $m$ have no common factor. The three factors $2^a$, $5^b$ and $q$ have no common factors with each other, so each of them must divide the product. The number $10^{j-i} - 1$ ends with the digit $9$, so it is divisible neither by $2$ nor by $5$. Hence $2^a$ and $5^b$ must divide $10^i$, which says $i \ge a$ and $i \ge b$. And $q$ has no common factor with $10^i$, so it must divide $10^{j-i} - 1$.

The multiples of $q$ among the numbers $10^n - 1$: the step $r \mapsto 10r$ on the remainders modulo $q$ joins no two remainders, because $q$ has no common factor with $10$. So the remainder of $1$ is periodic. (For $q = 1$ it is $0$, the only one.) Let $p$ be its least period. Then $10^n$ and $1$ have the same remainder exactly if $p$ divides $n$, that is, $q$ divides $10^n - 1$ exactly for these $n$. So the times $i < j$ show the same point exactly if $i \ge \max(a, b)$ and $p$ divides $j - i$. By the theorem on tail and cycle these are the two lengths.

Write the points as numbers from $0$ on that are smaller than $1$. The digit number $n + 1$ is the whole part of $10$ times the point at the time $n$. So the digits repeat with blocks of $p$ digits after the first $\max(a, b)$ digits.

Can the blocks begin earlier or be shorter? Suppose that the digits from the place $i + 1$ on repeat with blocks of $h \ge 1$ digits. Then the points at the times $i$ and $i + h$ have the same digits for ever. If the first $N$ digits agree, the two points lie in the same interval of the length $\frac1{10^N}$. So they are the same point. By the theorem on tail and cycle $i \ge \max(a, b)$, and $p$ divides $h$. So neither is possible.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Ask first what the step really depends on. In a division it is the remainder and not the digit.
- An orbit in a finite set is a tail, walked once, and a cycle, walked for ever. Two times show the same point exactly if both lie on the cycle and differ by a multiple of its length.
- A tail needs a place where two arrows meet. No meeting, no tail.
- When you cannot go back, go on round the cycle.
:::

## Problems

:::write once-is-enough proof | A power that is enough
Let $X$ be a finite set and $T : X \to X$ any map. Show that there is a number $n \ge 1$ for which $T^n$, done twice, is the same map as $T^n$ done once. What does this map do to a point?
+++ hint
How large must $n$ be so that every tail is over at the time $n$? And how can the next $n$ steps be a whole number of rounds on each cycle?
+++
Let $n \ge 1$ be a common multiple of the lengths of all cycles that is at least as large as the length of every tail. There are finitely many points, so there is such an $n$. Let $x$ be a point. At the time $n$ its tail is over, and $n$ is a multiple of the length of its cycle. By the theorem $T^{n}(x) = T^{2n}(x)$. So $T^n \circ T^n = T^n$.

The map $T^n$ sends each point into its cycle and leaves every periodic point where it is. It is the identity exactly if there are no tails.
:::

:::write one-arrival proof | How many arrows arrive?
A set $X$ is infinite, and $T : X \to X$ is a map such that at every point exactly one arrow arrives. Must every point be periodic? What if every point is periodic: must the lengths of the cycles be bounded?
+++
*No.* On the whole numbers, with the negative ones, let $T(n) = n + 1$. At each number exactly one arrow arrives, and no orbit repeats. The theorem speaks about orbits that repeat, and in an infinite set none need do so.

*No again.* Put the numbers $1, 2, 3, \dots$ into blocks of the lengths $1, 2, 3, \dots$, and let $T$ run round each block. Every point is periodic, and there are cycles of every length.
:::

::problem x.top.orbits.two-runners
