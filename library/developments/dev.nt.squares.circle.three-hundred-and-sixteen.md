---
id: dev.nt.squares.circle.three-hundred-and-sixteen
title: What has a circle to do with the odd numbers?
status: draft
commission: the reading "what-circle-knows" of the inquiry "sums-squares" in docs/proposals/levels/designs/sums-squares.yaml
mathematics: dev.nt.squares.circle.three-hundred-and-sixteen/mathematics.yaml
assumes: []
raised: 2026-12-30
mathematics-changed: yes
---

Divide $100$ by the odd numbers $1, 3, 5, 7, \dots$ and drop the fractions. This gives

$$100,\ 33,\ 20,\ 14,\ 11,\ 9,\ 7,\ 6,\ 5,\ 5,\ 4,\ 4,\ \dots$$

Subtract and add in turn, $100 - 33 + 20 - 14 + \cdots$, up to $100$ divided by $99$. Multiply the result by $4$. It is $316$.

Now draw a circle with the radius $10$ on squared paper, around a crossing. Count the crossings inside and on the circle, without the centre. There are $316$.

:::write guess line
Is this an accident? And $316$ is close to $100\pi \approx 314.16$. Where is the circle hidden in the first calculation?
:::

::live nt-squares/circle

## The same number, counted twice

A crossing $(x, y)$ lies in the disc if $x^2 + y^2 \le 100$. So let us sort the crossings by the number $n = x^2 + y^2$. For each $n$ there are $r(n)$ of them, and [we know this number](/read/dev.nt.squares.ways.twenty-four-points): $r(n) = 4$ times the sum of the signs $\chi(d)$ of all divisors $d$ of $n$. Here $\chi(d) = 1$ for $d = 1, 5, 9, \dots$, $\chi(d) = -1$ for $d = 3, 7, 11, \dots$, and $\chi(d) = 0$ for even $d$.

:::pause
Add up $\sum_{d \mid n}\chi(d)$ for $n = 1, \dots, 100$. How often does the divisor $d = 3$ occur? And a general $d$?
+++
$3$ divides the $33$ numbers $3, 6, \dots, 99$. So $\chi(3) = -1$ is added $33$ times. In general $d$ divides $\left\lfloor\frac{100}d\right\rfloor$ of the numbers. So the sum is
$$100 - 33 + 20 - 14 + \cdots,$$
and this is the first calculation.
:::

So it is no accident. For each $N$

$$\sum_{n=1}^N r(n) = 4\left(\left\lfloor\tfrac N1\right\rfloor - \left\lfloor\tfrac N3\right\rfloor + \left\lfloor\tfrac N5\right\rfloor - \cdots\right) .$$

*Do not go through the numbers and ask for their divisors. Go through the divisors and ask for their multiples.* This change of order is used again and again in number theory.

## The left side is an area

Around each crossing of the disc with the radius $R$ draw a square with the side $1$ and the crossing in the middle. The number of crossings is the area of all these squares together.

:::pause
A point of such a square is at most $\frac{\sqrt2}2$ away from its crossing. Between which two discs does the figure of the squares lie? What follows for its area?
+++
The figure lies inside the disc with the radius $R + \frac{\sqrt2}2$. And it covers the disc with the radius $R - \frac{\sqrt2}2$: a point of this disc lies in the square of some crossing, and this crossing is at most $R$ away from the centre. So for $R \ge \frac{\sqrt2}2$ the number lies between $\pi\left(R - \frac{\sqrt2}2\right)^2$ and $\pi\left(R + \frac{\sqrt2}2\right)^2$.
:::

:::atom geo.lattice.gauss-circle | Crossings in a disc
For $r \ge 0$ let $N(r)$ be the number of points $(x, y)$ with integer coordinates and $x^2 + y^2 \le r^2$. Then
$$|N(r) - \pi r^2| \le \sqrt2\,\pi r + \frac\pi2 .$$
:::

This goes back to Carl Friedrich Gauss. The error is at most of the size of [the edge][^disc], and the area grows like its square. So $N(R)$ divided by $R^2$ goes to $\pi$. For large discs the error is in truth much smaller than the edge. How small it really is, is a famous open question, the *Gauss circle problem*.

[^disc]: ![disc]
  Unit squares around the crossings of a disc. Only at the edge does the figure differ from the disc.

::drills area

## The right side is a series

With $N = R^2$ we now want to let $N$ grow in

$$\frac1N\left(\left\lfloor\tfrac N1\right\rfloor - \left\lfloor\tfrac N3\right\rfloor + \left\lfloor\tfrac N5\right\rfloor - \cdots\right) .$$

If one simply leaves out the rounding, this is $L = 1 - \frac13 + \frac15 - \frac17 + \cdots$ Then $4L = \pi$. It is tempting to stop here.

:::pause
Each single rounding costs less than $1$. Is this enough? Take $N = 2500$. How many roundings are there?
+++
There are $1250$ odd numbers up to $2500$. The sizes of the errors add up to about $523$. Compared with $2500$ this is not little, and for larger $N$ it is always about a fifth of $N$. So the sum of the errors might not be small.
:::

The size of each error is not enough. But the terms have *signs*, and they become smaller and smaller. For such a sum there is a simple rule: *if the signs change in turn and the sizes do not grow, a sum with finitely many terms is at least $0$ and not larger than its first term.* For

$$\begin{aligned}&c_1 - c_2 + c_3 - c_4 + \cdots\\
&= c_1 - (c_2 - c_3) - (c_4 - c_5) - \cdots\\
&= (c_1 - c_2) + (c_3 - c_4) + \cdots\end{aligned}$$

is at most $c_1$, as the second line shows, and at least $0$, as the third line shows. (If a last term is left over there, it is added and not negative.) A sum that goes on for ever need not have a value at all, for example $1 - 1 + 1 - 1 + \cdots$. But if the sizes go to $0$, the sums of the first terms come together to one value, because from any place on every finite piece of what follows is at most as large as its first term. This value too lies between $0$ and $c_1$. So $L$ has a value. The rule holds for the rounded numbers as well, since they do not grow either, and from some place on they are $0$.

:::pause
Cut the sum at $d = \sqrt N$. How many terms stand before the cut? How large is the first term behind it?
+++
Before the cut there are at most $\frac{\sqrt N + 1}2$ odd numbers. Behind it $d > \sqrt N$, so $\left\lfloor\frac Nd\right\rfloor \le \frac Nd < \sqrt N$.
:::

So before the cut we make at most $\frac{\sqrt N + 1}2$ errors, each less than $1$. Behind the cut we need not compare term by term. The rest of the rounded sum is at most $\sqrt N$ in size, and the rest of $N \cdot L$ too. Together

$$\begin{aligned}&\Bigl|\left\lfloor\tfrac N1\right\rfloor - \left\lfloor\tfrac N3\right\rfloor + \cdots - N L\Bigr|\\
&\quad\le \frac{\sqrt N + 1}2 + \sqrt N + \sqrt N \le 3\sqrt N .\end{aligned}$$

*Few large terms in front, a long alternating rest behind.* One cuts where both are equally harmless.

:::atom nt.counting-squares.pi-from-counting | Odd numbers and the area of a disc
Let $r(n)$ be the number of pairs $(x, y)$ of integers with $x^2 + y^2 = n$, and $L = 1 - \frac13 + \frac15 - \frac17 + \cdots$ Then for every integer $N \ge 1$
$$\Bigl|\sum_{n=1}^N \frac{r(n)}4 - N L\Bigr| \le 3\sqrt N,$$
and $L = \frac\pi4$.
:::

:::pause
Put the two counts together. Why is $4L$ exactly $\pi$, and not only nearly?
+++
$\frac1N\sum_{n \le N} r(n)$ differs from $4L$ by at most $\frac{12}{\sqrt N}$, and from $\pi$ by at most a constant times $\frac1{\sqrt N}$. So $|4L - \pi|$ is smaller than a constant times $\frac1{\sqrt N}$ for *each* $N$. The two numbers do not depend on $N$. So they are equal.
:::

:::recall guess
This was your guess:
:::

The odd numbers come in as divisors, their signs come from the remainders modulo $4$, and these come from the question which primes are sums of two squares. The circle comes in, because $x^2 + y^2$ is the square of a distance.

As a way to calculate $\pi$ this is bad. After a hundred terms four times the sum is about $3.1316$. The radius $30$ gives $2820$ crossings besides the centre, and $\frac{2820}{900} = 3.133\dots$ The series was known in Kerala in India long before Gottfried Wilhelm Leibniz found it around $1674$. It is usually proved with the arc tangent.

::drills signs

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To add up over all divisors of all numbers up to $N$, take each $d$ and count its multiples.
- The crossings in a disc are counted by its area, up to an error like the length of the edge.
- If the signs change in turn and the sizes do not grow, a finite sum lies between $0$ and its first term. If the sizes go to $0$, so does the infinite one.
- Cut at $\sqrt N$: few terms in front, a small rest behind.
- So $1 - \frac13 + \frac15 - \frac17 + \cdots = \frac\pi4$, because one set has been counted twice.
:::

*What comes next?* With two squares many numbers are left out. [Why are four always enough?](/read/dev.nt.squares.four.the-bad-case)

## Problems

:::write quarter proof | The number of divisors on average
Let $\tau(n)$ be the number of all positive divisors of $n$. Show that $\tau(1) + \dots + \tau(N)$ differs from $N\left(1 + \frac12 + \frac13 + \dots + \frac1N\right)$ by at most $N$. Why does the cut at $\sqrt N$ not make the rest small here, as it did above?
+++ hint
Go through the divisors and count the multiples.
+++
Each $d \le N$ divides $\left\lfloor\frac Nd\right\rfloor$ of the numbers. So the sum is $\sum_{d=1}^N \left\lfloor\frac Nd\right\rfloor$. Each term differs from $\frac Nd$ by less than $1$, and there are $N$ terms. This gives the claim.

Above the rest behind the cut was small, because its terms had alternating signs. Here all terms are positive, and the rest is a large part of the whole sum.
:::

::problem x.nt.counting-squares.hexagons
