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

A crossing $(x, y)$ lies in the disc if $x^2 + y^2 \le 100$. Leave out the centre, and sort the other crossings by the number $n = x^2 + y^2$. Here $n$ goes from $1$ to $100$. For each $n$ there are $r(n)$ of them, and [we know this number](/read/dev.nt.squares.ways.twenty-four-points): $r(n) = 4$ times the sum of the signs $\chi(d)$ of all positive divisors $d$ of $n$. Here $\chi(d) = 1$ for $d = 1, 5, 9, \dots$, $\chi(d) = -1$ for $d = 3, 7, 11, \dots$, and $\chi(d) = 0$ for even $d$.

:::pause
Add up $\sum_{d \mid n}\chi(d)$ for $n = 1, \dots, 100$. How often does the divisor $d = 3$ occur? And a general $d$?
+++
$3$ divides the $33$ numbers $3, 6, \dots, 99$. So $\chi(3) = -1$ is added $33$ times. In general $d$ divides $\left\lfloor\frac{100}d\right\rfloor$ of the numbers. So the sum is
$$100 - 33 + 20 - 14 + \cdots = 79 .$$
This is the first calculation before the last step, and $4 \cdot 79 = 316$.
:::

So it is no accident. For each integer $N \ge 1$

$$\sum_{n=1}^N r(n) = 4\left(\left\lfloor\tfrac N1\right\rfloor - \left\lfloor\tfrac N3\right\rfloor + \left\lfloor\tfrac N5\right\rfloor - \cdots\right) .$$

On the right one divides by all positive odd numbers up to $N$. (For larger ones the rounded quotient is $0$.)

*Do not go through the numbers and ask for their divisors. Go through the divisors and ask for their multiples.* This change of order is used again and again in number theory.

## The left side is an area

The left side is the number of crossings in the disc with the radius $R = \sqrt N$, without the centre. Now take the centre too. So the number becomes larger by $1$.

Around each crossing of this disc draw a square with the side $1$ and the crossing in the middle, and with sides parallel to the lines of the paper. Such squares around *all* crossings of the paper fill it, and they overlap only at their edges. So the number of crossings in the disc is the area of the figure that their squares form together.

:::pause
A point of such a square is at most $\frac{\sqrt2}2$ away from its crossing. Let $R \ge \frac{\sqrt2}2$. Between which two discs does the figure of the squares lie? What follows for its area?
+++
The figure lies inside the disc with the radius $R + \frac{\sqrt2}2$. And it covers the disc with the radius $R - \frac{\sqrt2}2$: a point of this disc lies in the square of some crossing, and this crossing is at most $R$ away from the centre. So the number lies between $\pi\left(R - \frac{\sqrt2}2\right)^2$ and $\pi\left(R + \frac{\sqrt2}2\right)^2$.
:::

:::atom geo.lattice.gauss-circle | Crossings in a disc
For $r \ge 0$ let $N(r)$ be the number of points $(x, y)$ with integer coordinates and $x^2 + y^2 \le r^2$. Then
$$|N(r) - \pi r^2| \le \sqrt2\,\pi r + \frac\pi2 .$$
:::

For $r \ge \frac{\sqrt2}2$ this is what we have just seen, with the brackets multiplied out. For a smaller $r$ the upper bound holds for the same reason. The lower bound $\pi r^2 - \sqrt2\,\pi r - \frac\pi2$ is negative then, and $N(r)$ is not.

This goes back to Carl Friedrich Gauss. For $R \ge 1$ the error is at most as large as the length $2\pi R$ of [the edge][^disc], and the area grows like the square of this length. So $N(R)$ divided by $R^2$ goes to $\pi$. For large discs the error is in truth much smaller than the edge: Wacław Sierpiński proved in $1906$ that it is at most a constant times $R^{2/3}$. We do not show this here. How small the error really is, is a famous open question, the *Gauss circle problem*.

[^disc]: ![disc]
  Unit squares around the crossings of a disc. The figure differs from the disc only at places that are at most $\frac{\sqrt2}2$ away from the circle.

::drills area

## The right side is a series

With $N = R^2$ we now want to let $N$ grow in

$$\frac1N\left(\left\lfloor\tfrac N1\right\rfloor - \left\lfloor\tfrac N3\right\rfloor + \left\lfloor\tfrac N5\right\rfloor - \cdots\right) .$$

If one simply leaves out the rounding, this is $L = 1 - \frac13 + \frac15 - \frac17 + \cdots$ Then $4L = \pi$. It is tempting to stop here.

:::pause
Look first only at the odd $d \le N$. Each single rounding costs less than $1$. Is this enough? Take $N = 2500$. How many roundings are there?
+++
There are $1250$ odd numbers up to $2500$. The sizes of the errors add up to about $523$. Compared with $2500$ this is not little. And for larger $N$ the share does not go to $0$: if $d$ is odd and $\frac N2 < d \le \frac{2N}3$, the quotient $\frac Nd$ lies between $\frac32$ and $2$, so at least $\frac12$ is lost. There are at least $\frac N{12} - 1$ such $d$. So the sizes add up to at least $\frac N{24} - \frac12$, and for $N \ge 24$ this is at least $\frac N{48}$. If one looks only at the sizes, the sum of the errors might not be small.

(And in $L$ there are also the $d$ that are larger than $N$. We shall deal with them separately.)
:::

The size of each error is not enough. But the terms have *signs*, and they become smaller and smaller. For such a sum there is a simple rule: *if the first term is not negative, the signs change in turn and the sizes do not grow, a sum with finitely many terms is at least $0$ and not larger than its first term.* For

$$\begin{aligned}&c_1 - c_2 + c_3 - c_4 + \cdots\\
&= c_1 - (c_2 - c_3) - (c_4 - c_5) - \cdots\\
&= (c_1 - c_2) + (c_3 - c_4) + \cdots\end{aligned}$$

is at most $c_1$, as the second line shows, and at least $0$, as the third line shows. (If a last term is left over there, it is added and not negative.) If the first term is negative, change all signs: then the sum lies between its first term and $0$. *So in both cases the sum is in size at most as large as its first term.*

A sum that goes on for ever need not have a value at all, for example $1 - 1 + 1 - 1 + \cdots$. But if the sizes go to $0$, the sums of the first terms come together to one value, because from any place on every finite piece of what follows is in size at most as large as its first term. The value too lies between $0$ and the first term. So $L$ has a value. The rule holds for the rounded numbers as well, since they do not grow either, and from some place on they are $0$.

:::pause
Cut the sum behind the last odd $d \le \sqrt N$. Find a bound for the number of terms before the cut, and a bound for the size of the first term behind it.
+++
There are $\left\lfloor\frac{\sqrt N + 1}2\right\rfloor$ odd numbers $d$ with $1 \le d \le \sqrt N$, so at most $\frac{\sqrt N + 1}2$. Behind the cut $d > \sqrt N$, so $\left\lfloor\frac Nd\right\rfloor \le \frac Nd < \sqrt N$.
:::

So before the cut we make at most $\frac{\sqrt N + 1}2$ errors, each less than $1$. Behind the cut we do not compare term by term, for the errors themselves need not become smaller and smaller. We use the rule twice: the rest of the rounded sum is at most $\sqrt N$ in size, and the rest of $N \cdot L$, with all $d > \sqrt N$, too. Together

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
$\frac1N\sum_{n \le N} r(n)$ differs from $4L$ by at most $\frac{12}{\sqrt N}$, and from $\pi$ by at most a constant times $\frac1{\sqrt N}$. (In the second count the centre is missing. This makes a difference of $\frac1N$, and this is at most $\frac1{\sqrt N}$.) So $|4L - \pi|$ is smaller than a constant times $\frac1{\sqrt N}$ for *each* $N$. The two numbers do not depend on $N$. So they are equal.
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
- The crossings in a disc with the radius $R \ge 1$ are counted by its area, up to an error that is at most as large as the length of the edge.
- If the signs change in turn and the sizes do not grow, a finite sum lies between $0$ and its first term. If the sizes also go to $0$, the sum that goes on for ever has a value, and this value lies between $0$ and the first term too.
- Cut at $\sqrt N$: few terms in front, a small rest behind.
- So $1 - \frac13 + \frac15 - \frac17 + \cdots = \frac\pi4$, because one set has been counted twice.
:::

*What comes next?* With two squares many numbers are left out. [Why are four always enough?](/read/dev.nt.squares.four.the-bad-case)

## Problems

:::write root-thirty proof | The radius $\sqrt{30}$
How many crossings lie in the disc with the radius $\sqrt{30}$ around a crossing, the centre included? Find the number with the odd numbers. Then draw the disc on squared paper and count column by column.
+++ hint
Divide $30$ by $1, 3, 5, \dots, 29$.
+++
$30 - 10 + 6 - 4 + 3 - 2 + 2 - 2 + 1 - 1 + 1 - 1 + 1 - 1 + 1 = 24$, for the divisors $1, 3, \dots, 29$. Four times this is $96$, and with the centre $97$.

Column by column: for $x = 0$, $\pm1$ and $\pm2$ we have $|y| \le 5$, for $x = \pm3$ it is $|y| \le 4$, for $x = \pm4$ it is $|y| \le 3$, and for $x = \pm5$ it is $|y| \le 2$. Together $11 + 22 + 22 + 18 + 14 + 10 = 97$.
:::

:::write another-centre proof | Another centre
Now let the centre of the circle be any point of the paper, and not a crossing. Two things were said about the number of crossings in the disc: it is close to the area, and it is $1$ more than four times an alternating sum. Which of them is still true, and why?
+++ hint
Go through both proofs. Where does the centre come in?
+++
The first one stays true, with the same bound. The proof put a square around each *crossing* of the disc and compared the figure with two discs around the centre. It never used that the centre is a crossing.

The second one does not stay true. It sorted the crossings by $n = x^2 + y^2$, the square of the distance from the centre, and this is an integer only because the centre is a crossing. For example, in the disc with the radius $\frac12$ around the middle of a small square there is no crossing at all. And $0$ is not $1$ more than a multiple of $4$.
:::

:::write quarter proof | The number of divisors on average
Let $\tau(n)$ be the number of all positive divisors of $n$. Show that $\tau(1) + \dots + \tau(N)$ differs from $N\left(1 + \frac12 + \frac13 + \dots + \frac1N\right)$ by at most $N$. Why does the cut at $\sqrt N$ not make the rest small here, as it did above?
+++ hint
Go through the divisors and count the multiples.
+++
Each $d \le N$ divides $\left\lfloor\frac Nd\right\rfloor$ of the numbers. So the sum is $\sum_{d=1}^N \left\lfloor\frac Nd\right\rfloor$. Each term differs from $\frac Nd$ by less than $1$, and there are $N$ terms. This gives the claim.

Above the rest behind the cut was small, because its terms had alternating signs. Here all terms are positive, and nothing cancels. Let $m$ be the largest integer with $m \le \sqrt N$, and let $T$ be the rest, the sum of the $\left\lfloor\frac Nd\right\rfloor$ with $m < d \le N$. For $N \ge 4$ it contains all $d$ with $\frac N2 < d \le N$. These are at least $\frac N2$ terms, each equal to $1$. So $T \ge \frac N2$, and $T$ divided by $N$ does not become small.

The rest is even at least a quarter of the whole sum. For this sum counts the pairs $(a, b)$ of positive integers with $ab \le N$. In $m^2$ of them both numbers are at most $m$, in $T$ of them $a > m$, and in $T$ of them $b > m$. Both cannot be larger than $m$. So the sum is $m^2 + 2T \le N + 2T \le 4T$.
:::

::problem x.nt.counting-squares.hexagons

:::write forty-per-cent proof | Forty per cent
Edmund Landau proved that the share of the sums of two squares among $1, \dots, N$ goes to $0$. Show without this theorem that from some $N$ on it is below $40$ per cent.
+++
The text says something about the *average* of $r(n)$: it goes to $\pi$. If many numbers were sums of two squares, and each of them had many ways, the average would be too large. So one needs a lower bound for $r(n)$. At first one sees $r(n) \ge 4$, because with $(x, y)$ also $(-y, x)$, $(-x, -y)$ and $(y, -x)$ are ways. This gives the share $\frac\pi4$, which is about $79$ per cent. It is not enough. But mostly there are *eight*.

*A proof.* Let $n = x^2 + y^2 \ge 1$. If $x \ne 0$, $y \ne 0$ and $|x| \ne |y|$, then order and signs give $8$ different ways. Otherwise $n$ is a square or twice a square. Up to $N$ there are at most $\sqrt N$ squares and at most $\sqrt N$ doubles of squares. Let $B$ be the number of the sums of two squares from $1$ to $N$. At least $B - 2\sqrt N$ of them have $8$ ways or more. So
$$8\left(B - 2\sqrt N\right) \le \sum_{n=1}^N r(n), \quad\text{that is,}\quad \frac BN \le \frac18 \cdot \frac1N\sum_{n=1}^N r(n) + \frac2{\sqrt N} .$$
For $N \to \infty$ the right side goes to $\frac\pi8 = 0.3926\dots$ So from some $N$ on it is below $0.4$.

(For Landau's theorem one has to look at the prime factors.)
:::
