---
id: dev.ana.fractals.measure.two-copies
title: How large is a set of measure zero?
status: draft
commission: the reading "how-large-set-measure-zero" of the inquiry "measure" in docs/proposals/levels, written in the lane "c2" of issue 1645
mathematics: dev.ana.fractals.measure.two-copies/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Make the photograph of a segment three times as large. You get three copies of the segment. A square gives nine copies, a cube gives twenty-seven. These are $3^1$, $3^2$ and $3^3$, and the exponent is the dimension.

Now take the [Cantor set][^three] $C$: from $[0, 1]$ cut out the open middle third, from each of the two rests again the middle third, and so on for ever.

[^three]: ![three]
  Above the Cantor set after five steps. Below it the same set, three times as large, with the same middle third cut out: two copies.

:::pause
Make $C$ three times as large. How many copies of $C$ do you get? Which dimension would this give?
+++
Two copies, one over $[0, 1]$ and one over $[2, 3]$. So we would need $3^s = 2$, that is, $s = \frac{\ln2}{\ln3} \approx 0.63$.
:::

This looks strange, but not foolish. $C$ has the length $0$, because $2^n$ intervals of the length $\frac1{3^n}$ cover it, for each $n$. And it has more points than one can count. So it lies between a few points and a segment. Is $0.63$ the right number for this?

:::write guess line
What would you have to define and to prove before you can say that $C$ has the dimension $\frac{\ln2}{\ln3}$?
:::

## The calculation proves too much

Try the same trick with another set. Let $D$ be the set of all numbers in $[0, 1)$ that have finitely many decimal digits after the point.

:::pause
Make $D$ ten times as large. How many copies of $D$ do you get? Which dimension does the equation give? What do you think of it?
+++
Ten times a number in $D$ is one of the digits $0$ to $9$ plus a number in $D$, and every such sum occurs. So there are ten copies, $10^s = 10$ and $s = 1$. But $D$ is countable. One can write its points in a list. It should not have the dimension of a segment.
:::

So the trick is no proof. What did it assume? It assumed that there is a size $H^s$ that is multiplied by $3^s$ if the set is made three times as large, and that this size is [neither $0$ nor infinite][^cancel] for our set. Only then can one divide by it.

[^cancel]: $3^sH^s(C) = 2H^s(C)$ says $3^s = 2$ only if one can divide by $H^s(C)$. For $0$ and for $\infty$ the equation is true for every $s$.

## Another price for small pieces

We build this size. Remember [how length was built][^outer]: cover the set by a sequence of pieces, add up their lengths, and take the greatest lower bound over all covers. A piece was paid for with its length. Now change the price.

[^outer]: [What is length for a complicated set?](/read/dev.ana.length.dust.half-a-stick)

Let $|U|$ be the diameter of a set $U$, and let $s \ge 0$. A piece $U$ costs $|U|^s$. For $s = 1$ this is the length of a segment, for $s = 2$ it goes with the area of a square. (For $s = 0$ each piece that is not empty costs $1$.)

:::pause
A thread of length $10$ lies crumpled up in a square with side $1$. For $s = 1$, what does the cheapest cover cost at most, if any pieces are allowed? What must one ask for, to see the length of the thread?
+++
One piece, the square itself, covers everything, and it costs its diameter $\sqrt2$. A large piece does not see how the thread is folded. So one must ask for pieces of diameter at most $\delta$, and let $\delta$ go to $0$.
:::

Let $H^s_\delta(E)$ be the greatest lower bound of $\sum_i|U_i|^s$ over all covers of $E$ by a sequence of sets with diameters of at most $\delta$. If $\delta$ gets smaller, there are fewer covers, and the number can only grow. Its limit for $\delta \to 0$ is $H^s(E)$, the *$s$-dimensional Hausdorff measure* of $E$. It may be infinite.

:::pause
Suppose that $H^s(E)$ is finite, and let $t > s$. Compare the prices $|U|^t$ and $|U|^s$ for pieces with $|U| \le \delta$. What is $H^t(E)$?
+++
$|U|^t = |U|^{t - s}|U|^s \le \delta^{t - s}|U|^s$. So $H^t_\delta(E) \le \delta^{t - s}H^s(E)$, and this tends to $0$. So $H^t(E) = 0$.
:::

So for each set there is [one place][^jump] at which $H^s(E)$ falls from infinity to $0$, when $s$ grows. This place is the *Hausdorff dimension* $\dim E$. At the place itself all is possible: $0$, a positive number, or infinite.

[^jump]: ![jump]
  $H^s(E)$ for different $s$. Only at one place can it be positive and finite.

:::atom ana.fractals.rules | Rules for the dimension
In $\mathbb R^d$ the following holds.

- The dimension of the union of a sequence of sets is the least upper bound of their dimensions. So countable sets have the dimension $0$.
- A set that contains a ball has the dimension $d$.
- If $|f(x) - f(y)| \le c\,|x - y|^\alpha$ on $E$, with $c, \alpha > 0$, then $\dim f(E) \le \frac1\alpha\dim E$.
:::

The first rule settles the case of the finite decimals: their dimension is $0$. The third rule comes from carrying a cover along with the map. In particular, maps that stretch distances at most by a fixed factor never raise the dimension.

::drills price

## One cover is not all covers

Now let us find $\dim C$. One half is easy.

:::pause
Let $s = \frac{\ln2}{\ln3}$. Use the intervals that remain after $n$ steps. What do they cost? What follows for $\dim C$?
+++
There are $2^n$ intervals with the diameter $\frac1{3^n}$. They cost $2^n \cdot 3^{-ns} = 2^n \cdot 2^{-n} = 1$, for each $n$. So $H^s(C) \le 1$ and $\dim C \le s$.
:::

For an upper bound one good cover for each fineness is enough. But for a lower bound we have to show that *no* cover is cheap. And covers can be wild: pieces of different sizes, overlapping, not intervals. How can one say anything about all of them at once?

:::pause
Pour a mass of $1$ onto $C$. Suppose that no small piece $U$ carries more than $c\,|U|^s$ of it. What do you know about the price of a cover by small pieces?
+++
The pieces cover $C$, so together they carry the whole mass. So $1 \le \sum_ic\,|U_i|^s$, and every cover by small pieces costs at least $\frac1c$.
:::

This is all. *A mass speaks about all covers at once.*

:::atom ana.fractals.mass | The mass distribution principle
Let $\mu$ be a measure on $\mathbb R^d$ and $E$ a Borel set with $0 < \mu(E) < \infty$. Suppose that $\mu(U) \le c\,|U|^s$ for all closed sets $U$ whose diameter is at most some $\delta > 0$. Then $H^s(E) \ge \frac{\mu(E)}c$. So the dimension of $E$ is at least $s$.
:::

What mass should we take on $C$? The fairest one. Throw a fair coin again and again, independently. At each step go to the left part for heads and to the right part for tails. After $n$ steps each of the $2^n$ intervals has the mass $\frac1{2^n}$. [This decides the measure.][^decide]

[^decide]: The intervals of all steps are enough to know a finite measure on $C$. [How few sets decide a measure?](/read/dev.ana.measure.generator.four-boxes)

:::pause
Let $U$ be a piece with $\frac1{3^{n + 1}} \le |U| < \frac1{3^n}$. How many intervals of the $n$-th step can it meet? Compare its mass with $|U|^s$.
+++
Two different intervals of the $n$-th step are at least $\frac1{3^n}$ apart, for the gap between them is as long as they are, or longer. So $U$ meets at most one of them, and its mass is at most $\frac1{2^n}$. Now $\frac1{2^n} = \left(\frac1{3^n}\right)^s \le (3|U|)^s = 2\,|U|^s$, because $3^s = 2$.
:::

A single point has the mass $0$, so pieces with the diameter $0$ do no harm. The principle gives $H^s(C) \ge \frac12$. Together with the upper bound: $\frac12 \le H^s(C) \le 1$, and

$$\dim C = \frac{\ln2}{\ln3} .$$

:::recall guess
One needs a size that behaves well when a set is made larger, and a proof that for our set it is neither $0$ nor infinite. The first bound came from a cover, the second one from a mass. After this the calculation of the opening is allowed.
:::

::drills mass

## Sets made of smaller copies

The same works for many other sets. A map that multiplies all distances by a fixed number $r > 0$ is called a *similarity* with the ratio $r$. $C$ consists of two images of itself under similarities with the ratio $\frac13$. In general the ratios may be different.

:::pause
A set $K$ consists of a copy with the ratio $\frac12$ and a copy with the ratio $\frac14$. Suppose that the copies do not get in each other's way and that $H^s(K)$ is positive and finite. Which equation do you get for $s$?
+++
$H^s(K) = \left(\frac12\right)^sH^s(K) + \left(\frac14\right)^sH^s(K)$. So $q + q^2 = 1$ with $q = 2^{-s}$. This gives $2^s = \frac{1 + \sqrt5}2$ and $s \approx 0.69$.
:::

:::atom ana.fractals.self-similar | Self-similar sets
(Moran, Hutchinson) Let $S_1, \dots, S_m$ be similarities of $\mathbb R^d$ with ratios $r_1, \dots, r_m < 1$, and $m \ge 2$. Suppose that there is a bounded open set $V \ne \varnothing$ whose images $S_i(V)$ lie in $V$ and have no common points. Then there is exactly one closed and bounded set $K \ne \varnothing$ that is the union of the images $S_i(K)$. For the number $s$ with $r_1^s + \cdots + r_m^s = 1$ the measure $H^s(K)$ is positive and finite. So $\dim K = s$.
:::

The proof is the one for $C$ with one new idea. The mass goes to the $i$-th copy with the part $r_i^s$, and these parts add up to $1$. But after $n$ steps the pieces now have different sizes. So do not cut all branches after the same number of steps. Cut each branch as soon as its piece is smaller than $\rho$. Then all pieces have about the same size, and a set of diameter $\rho$ meets [only a limited number of them][^volumes].

[^volumes]: Each piece lies in the closure of an image of $V$, and this image contains a ball with a radius of about $\rho$. The open images have no common points, and only a limited number of such balls fits near $U$. ([The proof](/atom/ana.fractals.self-similar.proof))

For example, [this curve][^koch] consists of four copies of itself with the ratio $\frac13$. So it has the dimension $\frac{\ln4}{\ln3} \approx 1.26$. It is more than a line and less than a surface.

[^koch]: ![koch]
  Replace the middle third of each segment by two sides of a triangle, again and again. The condition on open sets holds for the open triangle over the base with the angles of $30$ degrees.

The condition with $V$ is needed. If two copies lie on top of each other, they are counted twice, and the equation gives a number that is too large. For the finite decimals of the beginning another thing fails: the set is not closed. The closed set for the same ten maps is $[0, 1]$, and for it the dimension $1$ is right.

::drills copies

::live ana-fractals/own-copies

## Is it a measure?

We called $H^s$ a measure. Does it add up over disjoint sets? If two sets have a positive distance, then small pieces never meet both, so a cover of the union splits into two covers. But two disjoint sets can come arbitrarily close to each other. Then the assumption gives nothing directly.

The help is [a picture with rings][^rings]. Let $A$ be closed. The points outside $A$ with a distance of more than $\frac1n$ from $A$ do no harm. The rest lies in rings that get narrower. Two rings with another ring between them have a positive distance. So the sizes of every second ring add up, and their sum is finite if we begin with a set of finite size. So the last rings together are as small as you like.

[^rings]: ![rings]
  Rings around a closed set, cut at the distances $1, \frac12, \frac13, \dots$ Two dark rings never touch each other.

:::atom ana.length.metric | An outer measure that adds up over a distance
Let an outer measure on a metric space add up for any two sets with a positive distance. Then it is a measure on the Borel sets. In particular each $H^s$ is a measure on the Borel sets of $\mathbb R^d$.
:::

One warning at the end. If $A$ has the dimension $a$ and $B$ the dimension $b$, one would like $A \times B$ to have the dimension $a + b$. For $C \times C$ this is true: it consists of four copies with the ratio $\frac13$. But there are [closed and bounded sets][^product] $A$ and $B$ of numbers with the dimension $0$ whose product has at least the dimension $1$. They are thin at different scales, and a cover of the product cannot use both.

[^product]: [Two sets that are thin at different scales](/atom/ana.fractals.false-product.witness)

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Pay for a small piece with a power of its diameter. For each set there is one exponent at which the size falls from infinity to zero: its dimension.
- One cover for each fineness gives an upper bound. For a lower bound put a mass on the set of which no small piece carries too much.
- For copies with the ratios $r_i$ that do not overlap too much, the dimension solves $r_1^s + \cdots + r_m^s = 1$. This is a theorem with a condition.
- A nice equation is no proof, if one has divided by something that may be zero or infinite.
:::

:::write proof proof | From memory
Let $\mu$ be a measure on the line and $E$ a Borel set with $\mu(E) = 1$. Suppose that $\mu(U) \le 5\sqrt{|U|}$ for each closed set $U$ with $|U| \le 1$. Show that $\dim E \ge \frac12$.
+++ hint
Take any cover of $E$ by pieces of diameter at most $1$. How much mass do they carry together?
+++
Let the sets $U_i$ cover $E$, with diameters of at most $\delta \le 1$. Their closures $\overline{U_i}$ have the same diameters. So $1 = \mu(E) \le \sum_i\mu(\overline{U_i}) \le 5\sum_i\sqrt{|U_i|}$. So each such cover costs at least $\frac15$ for $s = \frac12$. So $H^{1/2}(E) \ge \frac15 > 0$. If the dimension were smaller than $\frac12$, this number would be $0$.
:::

## Problems

:::write connected proof | Dust
Let $E$ be a connected set in the plane that contains two points $x \ne y$. Show that $H^1(E) \ge |x - y|$. Conclude that a set with a dimension less than $1$ contains no connected set with more than one point. What does this say about the connected parts of $C \times C$, whose dimension is larger than $1$?
+++ hint
Look at the map $f(z) = |z - x|$. What is the image of $E$?
+++
The map $f$ is continuous, so $f(E)$ is connected. It contains $f(x) = 0$ and $f(y) = |x - y|$, so it contains the interval between them. Covers of an interval of length $L$ cost at least $L$ for $s = 1$. And $|f(z) - f(z')| \le |z - z'|$, so a cover of $E$ is carried to a cover of $f(E)$ that costs no more. So $H^1(E) \ge |x - y|$. If $\dim E < 1$, then $H^1(E) = 0$, and the same holds for all parts of $E$. For $C \times C$ this says nothing. Still a connected part of it has only one point: its two shadows on the axes are connected parts of $C$, and $C$ contains no interval. So a dust can have a large dimension. ([The problem on its own](/atom/x.ana.fractals.connected).)
:::

:::write nines proof | Numbers without a nine
Let $E$ be the set of the numbers $0.d_1d_2d_3\dots$ in $[0, 1]$ with digits from $0$ to $8$. Find $\dim E$ from the theorem. Then prove the lower bound directly with a mass. Take care: here neighbouring pieces nearly touch.
+++ hint
Give each digit the chance $\frac19$. How many pieces of the $n$-th step can a set of diameter less than $\frac1{10^n}$ meet?
+++
$E$ is closed and consists of nine copies with the ratio $\frac1{10}$, under $x \mapsto \frac{x + i}{10}$ for $i = 0, \dots, 8$. The interval $V = (0, 1)$ satisfies the condition. So $9 \cdot 10^{-s} = 1$ and $s = \frac{\ln9}{\ln10} \approx 0.95$. For the direct proof choose the digits independently, each with the chance $\frac19$. The numbers whose first $n$ digits are given lie in an interval of length $\frac1{10^n}$, and they have the mass $\frac1{9^n}$. A set $U$ with $\frac1{10^{n + 1}} \le |U| < \frac1{10^n}$ meets at most two of these intervals, for between the first and the third of three neighbours lies a whole interval. So its mass is at most $\frac2{9^n} = 2\left(\frac1{10^n}\right)^s \le 2\,(10|U|)^s = 18\,|U|^s$. A point has the mass $0$. So $H^s(E) \ge \frac1{18}$ and $\dim E \ge s$.
:::
