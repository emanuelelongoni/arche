---
id: dev.nt.squares.next.fifteen-steps
title: How far is it to the next sum of two squares?
status: draft
commission: the reading "how-far-to-next" of the inquiry "sums-squares" in docs/proposals/levels/designs/sums-squares.yaml
mathematics: dev.nt.squares.next.fifteen-steps/mathematics.yaml
assumes: []
raised: 2026-12-30
mathematics-changed: yes
---

Put the point of a compass on a crossing of a large sheet of squared paper, and open the compass slowly. Again and again the pencil meets crossings. But between the radii $\sqrt{1493} \approx 38.64$ and $\sqrt{1508} \approx 38.83$ [it meets none][^ring].

The ring between these two circles covers as much as $47$ squares of the paper. [In a large disc the number of crossings is about the area](/read/dev.nt.squares.circle.three-hundred-and-sixteen). So one would expect about $47$ crossings in this ring, and it is empty.

[^ring]: ![ring]
  A part of the ring. The dark crossing, $32$ to the right of the centre and $22$ above it, lies on the outer circle. The area is $1508\pi - 1493\pi = 15\pi \approx 47.1$.

::live nt-squares/ring

The crossing $a$ to the right and $b$ above the centre has the distance $\sqrt{a^2 + b^2}$ from it. So the circle with the radius $\sqrt s$ meets a crossing exactly if $s$ is a sum of two squares. Here $1493 = 38^2 + 7^2$ and $1508 = 38^2 + 8^2$, and none of the $14$ numbers in between is such a sum. *An empty ring, made as wide as possible, is a step from one sum of two squares to the next.* A step of the length $\ell$ gives a ring with the area $\pi\ell$.

:::write guess line
Let the sheet go on for ever. Is there an empty ring that covers a million squares? And are there empty rings a tenth of a square wide as far out as one likes?
:::

## To spoil many neighbours

Let $n$ always be a positive integer, and let squares be squares of integers, where $0$ is allowed. For a large empty ring we need many neighbours $n + 1, n + 2, \dots$ that are not sums of two squares. [A positive integer is a sum of two squares exactly if each prime that is $3$ modulo $4$ occurs in it an even number of times](/read/dev.nt.squares.which.three-comes-twice). So to spoil a number it is enough that *one* such prime divides it exactly once.

After $1493$ this happens by luck: $23$ spoils $1495$, $11$ spoils $1496$, and [so it goes on up to $1507$][^luck]. We want to bring it about on purpose, and give each neighbour a prime of its own. With $3$ and $7$ we look for an $n$ such that $n + 1$ is a multiple of $3$ and $n + 2$ a multiple of $7$.

[^luck]: From $1494$ to $1507$ one can take the primes $83$, $23$, $11$, $3$, $7$, $1499$, $3$, $19$, $751$, $167$, $47$, $7$, $3$, $11$. Each of them divides its number exactly once.

:::pause
$n = 5$, $n = 26$ and $n = 89$ have this property. Are both neighbours spoiled each time? What must one ask for?
+++
For $n = 5$ the neighbours are $6$ and $7$, and both are spoiled. For $n = 26$ they are $27$ and $28$. In $27$ the prime $3$ occurs three times, and in $28$ the prime $7$ occurs once. So both are spoiled here too.

For $n = 89$ one gets $90$ and $91$. Here $90 = 9^2 + 3^2$ is not spoiled: $3$ occurs twice, and no other prime does harm. But $91 = 7 \cdot 13$ is spoiled by the $7$. For $3$ to spoil $n + 1$, it must occur in it an odd number of times. The simplest way to make sure of this is to ask that $3$ divides $n + 1$, but $9$ does not.
:::

So for the $i$-th neighbour $n + i$ it is not enough to ask for a *multiple* of $q$. We ask for a remainder modulo $q^2$:

$$n + i \equiv q \pmod{q^2} .$$

Then $n + i$ is a multiple of $q$ and not of $q^2$. The prime $q$ occurs exactly once.

:::pause
Which numbers $n$ satisfy $n + 1 \equiv 3$ modulo $9$ and $n + 2 \equiv 7$ modulo $49$? Find the smallest positive one. How do the others follow?
+++
$n \equiv 2$ modulo $9$ and $n \equiv 5$ modulo $49$. The numbers $5, 54, 103, 152, 201, 250, 299$ leave the remainder $5$ modulo $49$. Modulo $9$ they are $5, 0, 4, 8, 3, 7, 2$. So $n = 299$, with $300 = 2^2 \cdot 3 \cdot 5^2$ and $301 = 7 \cdot 43$. The others follow in steps of $9 \cdot 49 = 441$.
:::

## As many as one likes

[Remainders for several moduli may be prescribed at will, if no two of the moduli have a common factor](/read/dev.ring.crt.family.many-ideals). This is the Chinese remainder theorem. The squares $q_1^2, q_2^2, \dots, q_k^2$ of different primes have no common factors.

:::atom nt.counting-squares.gaps | Arbitrarily long steps
For each $k \ge 1$ there are infinitely many positive integers $n$ such that none of the numbers $n + 1, \dots, n + k$ is a sum of two squares.
:::

:::pause
Prove this. What does one need to know about the primes that are $3$ modulo $4$?
+++
One needs $k$ different ones, for each $k$. So there have to be infinitely many. Then take $q_1, \dots, q_k$ and ask for $n + i \equiv q_i$ modulo $q_i^2$ for $i = 1, \dots, k$. There is such an $n$, and one may add any multiple of $q_1^2 \cdots q_k^2$. So there are infinitely many positive ones. In $n + i$ the prime $q_i$ occurs exactly once.
:::

[There are infinitely many such primes][^inf]. So *the steps become as long as one likes.* For take the last sum of two squares up to $n$ and the first one from $n + k + 1$ on. (Both exist, since squares are such sums.) They are neighbours, and the step between them has at least the length $k + 1$. With $k = 318309$ the empty ring covers more than a million squares.

[^inf]: Let $q_1, \dots, q_k$ be some of them. The number $4q_1 \cdots q_k - 1$ is $3$ modulo $4$. It is larger than $1$ and odd. If all its prime factors were $1$ modulo $4$, so would be their product. So one of them is $3$ modulo $4$, and it is none of the $q_i$, for these leave the remainder $-1$.

But this construction goes very far out. Already for $14$ neighbours, with the first $14$ primes that are $3$ modulo $4$, in their order, the smallest positive $n$ has $42$ digits. And yet a gap with $14$ numbers begins at $1494$. The construction shows that there are gaps, and not where the first one is.

::drills spoil

## A promise in three lines

Now stand at some number $n$. How far can it be, at worst, to the next sum of two squares?

:::pause
Stand at $n = 10050$. The next square is $101^2 = 10201$, and this is $151$ further. Now you may add two squares. Build a sum that is much nearer, without trying one number after the other.
+++
$100^2 = 10000$ still fits, and $50$ is left. For this rest one takes a square again. $7^2 = 49$ is too small by $1$, and $8^2 = 64$ is enough. So $100^2 + 8^2 = 10064$ is a sum of two squares, and it is only $14$ further.
:::

So take the largest square that fits, $x^2 \le n < (x + 1)^2$. It misses $n$ by the rest $r = n - x^2$, and this is at most $2x$. Then take [the first square $y^2$ that is at least $r$][^repair].

*The second square repairs the error of the first, and only its own error remains.* Near $n$ the squares lie about $2\sqrt n$ apart. For large $n$ the rest $r$ is a much smaller number, and near $r$ the squares lie only about $2\sqrt r$ apart. So the error is now at most of the size of a root of a root.

[^repair]: ![repair]
  Above, the squares near $10050$. Below, the shaded piece enlarged, measured from $100^2$ on. There the marks are squares again. The rest $50$ lies between $7^2$ and $8^2$.

:::pause
Make this exact. Show that $y^2 < r + 2\sqrt r + 1$. How much larger than $n$ can $x^2 + y^2$ be?
+++
If $r > 0$, then $y - 1 < \sqrt r$, since $y^2$ is the *first* square that is large enough. So $y^2 < (\sqrt r + 1)^2 = r + 2\sqrt r + 1$. For $r = 0$ one has $y = 0$, and this is true too. So $x^2 + y^2 < n + 2\sqrt r + 1$. And $r \le 2x \le 2\sqrt n$. So the excess is less than $2\sqrt{2\sqrt n} + 1 = 2\sqrt2\,\sqrt[4]n + 1$.
:::

:::atom nt.counting-squares.next | The next one is near
For each integer $n \ge 1$ there are integers $x, y \ge 0$ with
$$n \le x^2 + y^2 < n + 2\sqrt2\,\sqrt[4]n + 1 .$$
:::

::drills promise

## Large and thin

The steps can become longer and longer, but at most about as fast as $\sqrt[4]n$. Back to the sheet. A step from $s$ to the next sum $t$ is a ring from the radius $\sqrt s$ to the radius $\sqrt t$.

:::pause
How wide can this ring be, if $s$ is large? Use $(\sqrt t - \sqrt s)(\sqrt t + \sqrt s) = t - s$.
+++
Let $r = \sqrt s$ be the inner radius, and $s \ge 1$. The theorem for $n = s + 1$ gives $t - s < 2\sqrt2\,\sqrt[4]{s + 1} + 2$. So the width is
$$\begin{aligned}\sqrt t - \sqrt s &= \frac{t - s}{\sqrt t + \sqrt s} < \frac{t - s}{2r} \\ &< \frac{\sqrt2\,\sqrt[4]{r^2 + 1} + 1}r .\end{aligned}$$
For large $r$ the right side is about $\frac{\sqrt2}{\sqrt r}$. It tends to $0$.
:::

The area of an empty ring with the inner radius $r$ is at most of the size of $\sqrt r$, and it has to be spread along a circle whose length grows like $r$. So far out the ring is at most about $\frac{\sqrt2}{\sqrt r}$ wide. *Empty rings can be as large as one likes, but the wide ones all lie near the centre.*

:::recall guess
This was your guess:
:::

So a million squares are possible. [That the crossings are about as many as the squares][^rule] is a rule for large discs, and not for thin rings. And from the radius $220$ on no empty ring is a tenth of a square wide. Up to there [a computer can look at all of them][^last]. The last one that is at least a tenth of a square wide is the ring from $\sqrt{5165}$ to $\sqrt{5184} = 72$. It lies on the small sheet at the beginning.

[^rule]: In a large disc the error is small compared with the area of the disc. But it can be as large as the area of a thin ring. The disc up to the inner circle of the beginning, with its edge, has $4709$ crossings, about $18.6$ more than its area. Up to the outer circle, without its edge, there are still $4709$, about $28.5$ fewer than the area.

[^last]: At $r = 220$ the bound in the answer above is less than $0.0999$, and it falls when $r$ grows. So only the sums of two squares up to $220^2 = 48400$ are left. Write them down in order, and for each two neighbours $s < t$ look whether $\sqrt t - \sqrt s \ge 0.1$. The last such pair is $5165, 5184$, with the width $0.132$.

Now let the squares of the paper be one centimetre wide, and let the circle be as large as the way of the earth around the sun, with a radius of about $1.5 \cdot 10^{13}$ squares. A ring there with the width of four millionths of a millimetre is thinner than any virus. It covers more than $37$ million squares. And *it must contain a crossing*, wherever one draws it at this distance or further out.

:::pause
The circle is about $940$ million kilometres long. Where on it would you begin to look for the crossing? Find a distance, much shorter than the circle, that is always enough.
+++
Do as the proof does, and take $x$ as large as possible. So begin exactly to the right of the centre, in the last column of crossings that begins inside the circle or on it. [Go up this column][^column]. Its crossings come nearer to the circle one after the other, and the first one outside is the one you look for.

Let $r$ be the inner radius, $x$ the number of the column and $y$ the height of this crossing. The crossing below it is not outside. So
$$\begin{aligned}(y - 1)^2 &\le r^2 - x^2 \\ &< (x + 1)^2 - x^2 = 2x + 1 .\end{aligned}$$
So $y < \sqrt{2r + 1} + 1$, and this is about $5.5$ million. So you never have to go further than about $55$ kilometres.

And the last step does not lead too far. In it the square of the distance grows by $y^2 - (y - 1)^2 = 2y - 1$. So the new distance is larger than $r$ by less than $\frac{2y - 1}{2r}$, and this is less than $4 \cdot 10^{-7}$ squares, the width of the ring.

Exactly to the right of the centre the circle runs nearly along a column of crossings. So the step with which the column leaves the disc, a whole square long, changes the distance from the centre only very little. It cannot jump over the ring.
:::

[^column]: ![column]
  The ring of the beginning, to the right of the centre. In the column $38$ the crossing at the height $7$ lies on the inner circle, and the next one lies on the outer circle. Here one step of the column leads across the whole ring.

## What nobody knows

Up to two million [the longest step][^count] has the length $48$, from $1853866$ to $1853914$. The theorem promises only that this step is shorter than $107$. Is the truth much smaller?

[^count]: A computer finds it like this. Mark $a^2 + b^2$ for all integers $0 \le b \le a \le 1414$ with $a^2 + b^2 \le 2000000$. This reaches every sum of two squares up to two million, since signs and order do not matter. Then go through the marked numbers in order and look at the differences.

The bound with the fourth root is in [a paper of R. P. Bambah and Sarvadaman Chowla][^bambah] from $1947$. On the great circle above, our proof looks only at a piece of about $55$ kilometres. One would expect that the rest of the circle helps. But nobody has found a smaller power of $n$. [It is not even known whether the longest steps become small compared with $\sqrt[4]n$](https://arxiv.org/abs/1706.07380).

[^bambah]: *On numbers which can be expressed as a sum of two squares*, Proceedings of the National Institute of Sciences of India 13 (1947), 101–103.

From the other side, [Ian Richards showed in $1982$](https://doi.org/10.1016/0001-8708%2882%2990051-2), on two pages, that there is a fixed number $c > 0$ such that infinitely many steps, from $n$ to the next sum, are longer than $c \log n$, with the natural logarithm. Here $c$ can be any number below $\frac14$, and [since then also any number below $\frac{390}{449} \approx 0.87$](https://arxiv.org/abs/1906.09100). Between the logarithm and the fourth root everything is open.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To spoil many neighbours, give each a prime of its own that is $3$ modulo $4$. Do not ask for a multiple of $q$, but for the remainder $q$ modulo $q^2$. The Chinese remainder theorem does the rest.
- To come near a number, take the largest square that fits, and let the next square repair the error.
- Measure a thing against its place. The steps become as long as one likes, and still each empty ring far out is thin.
:::

*What comes next?* [How many ways does a number have, if it has one?](/read/dev.nt.squares.ways.twenty-four-points)

## Problems

:::write both-sides proof | Lonely numbers
Show that for each $k \ge 1$ there is a sum of two squares $s$ such that none of the $k$ numbers after $s$ and none of the $k$ numbers before $s$ is a sum of two squares.
+++ hint
Use $2k$ different primes that are $3$ modulo $4$, one for each neighbour. Why can $s$ not be a square? Which other numbers are surely sums of two squares?
+++ hint
Let $s$ be a prime that is $1$ modulo $4$. By a theorem of Dirichlet there are infinitely many primes that leave a given remainder modulo a number $M$, if this remainder and $M$ have no common factor. Which $M$ do you need?
+++
Choose $2k$ different primes $q_i$, one for each $i$ with $1 \le |i| \le k$, all of them $3$ modulo $4$ and larger than $k$. By the Chinese remainder theorem there is a number $s_0$ with $s_0 + i \equiv q_i$ modulo $q_i^2$ for all these $i$, and $s_0 \equiv 1$ modulo $4$. Let $M$ be $4$ times the product of the $q_i^2$.

The number $s_0$ has no common factor with $M$: it is odd, and modulo $q_i$ it is $-i$, which is not $0$, since $1 \le |i| \le k < q_i$. So by [Dirichlet's theorem](/atom/nt.analytic.dirichlet) there is a prime $s$ with $s \equiv s_0$ modulo $M$ and $s > k$. It is $1$ modulo $4$, so it is a sum of two squares. And each $s + i$ with $1 \le |i| \le k$ is positive and contains $q_i$ exactly once. So it is not one. (The hint asked why $s$ cannot be a square. If $s = t^2$, then $s + 1 = t^2 + 1^2$ is a sum of two squares.)
:::

::problem x.nt.counting-squares.three-neighbours
