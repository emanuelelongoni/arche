---
id: dev.geo.incidence.meet.thousand-and-nine
title: How often can points and lines meet?
status: draft
commission: the reading "how-often-can-points-lines" of the inquiry "incidence" in docs/proposals/levels (issue 3234)
mathematics: dev.geo.incidence.meet.thousand-and-nine/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes: [dev.geo.incidence.two.cut-out-piece]
---

Calculate modulo the prime number $1009$. The plane of all pairs $(x, y)$ of remainders has $1\,018\,081$ points and $1\,019\,090$ lines. Each line has $1009$ points. So points and lines meet $1\,028\,261\,810$ times.

Now take real paper, and draw as many points and as many lines on it, as cleverly as you like. *They meet fewer than $416$ million times.* No cleverness gets you to half of what the small plane has for nothing.

:::write guess line | Write your guess
Two points have only one line, on paper as well as modulo $1009$. What do you think makes the difference?
:::

## Count pairs of points

First a bound that holds in every plane. Let there be $n$ points and $m$ lines, and let $I$ be the number of *meetings*: pairs of a point and a line on which it lies. At most there could be $nm$. But then all points would lie on all lines.

:::pause
Let the line $\ell$ contain $k_\ell$ of the points. Then $I = \sum k_\ell$. Count the pairs of different points $(p, q)$ that lie together on one of the lines. What do you learn about the numbers $k_\ell$?
+++
On $\ell$ there are $k_\ell(k_\ell - 1)$ ordered pairs. No pair is counted for two lines, since two points have only one line. So

$$\sum_\ell k_\ell(k_\ell - 1) \le n(n - 1) \le n^2 .$$
:::

If there is no line, then $I = 0$. So let $m \ge 1$. The mean of the $k_\ell$ is $\frac Im$. *The square of a mean is at most the mean of the squares*: the mean of the numbers $\left(k_\ell - \frac Im\right)^2$ is not negative, and it is the mean of the $k_\ell^2$ minus $\left(\frac Im\right)^2$. So

$$\frac{I^2}{m} \le \sum_\ell k_\ell^2 \le n^2 + I .$$

If $n$ and $m$ are large and $m$ is much smaller than $n^2$, the last $I$ hardly counts, and we get about $I \le n\sqrt m$. With $n$ points and $n$ lines this is $n^{3/2}$, instead of the $n^2$ that one might fear.

:::atom comb.incidence.lines | In every plane
Let $P$ be a finite set of points and $\mathcal{L}$ a finite set of lines in the plane $F^2$ over a field $F$. Let $I$ be the number of pairs $(p, \ell)$ with $p \in P$, $\ell \in \mathcal{L}$ and $p \in \ell$. Then
$$I \le |\mathcal{L}| + |P|\sqrt{|\mathcal{L}|} \qquad\text{and}\qquad I \le |P| + |\mathcal{L}|\sqrt{|P|} .$$
:::

One tends to go on from here and look for a sharper estimate. Perhaps one lost something with the squares?

:::pause
Test it modulo a prime $q$, with *all* points and all lines. There are $q^2$ points and $q^2 + q$ lines with $q$ points each. Compare the number of meetings with the second bound.
+++
(The lines are the $q^2$ lines $y = ax + b$ and the $q$ lines $x = c$. On each of them one coordinate can be chosen freely, and it determines the other. So there are $q$ points.)

There are $q(q^2 + q) = q^3 + q^2$ meetings. The bound is $q^2 + (q^2 + q)\,q = q^3 + 2q^2$. For large $q$ their quotient is nearly $1$.
:::

*So nearly nothing was lost.* As long as we use only that two points have one line, the main term cannot be made smaller, because the small plane obeys this rule, too. For paper we need something that paper has and the small plane has not.

:::atom comb.incidence.false-real | One bound for all fields
There is a number $C$ such that for every field $F$ and all finite sets $P$ of points and $\mathcal{L}$ of lines in $F^2$ the number of incidences is at most $C\bigl(|P|^{2/3}|\mathcal{L}|^{2/3} + |P| + |\mathcal{L}|\bigr)$.
:::

::drills pairs

## Nobody can draw the small plane

What does paper have? One can *draw* on it. Look at the picture as [a drawing of a graph][^graph]. The points are the vertices. On each line join each point to the next one, and forget the two ends of the line that run away.

[^graph]: ![graph]
  Nine points and eight lines. Each line with three points gives two edges.

:::pause
A line with $k \ge 1$ points gives how many edges? How many edges are there together, if there are $m$ lines and each contains at least one point? And how many crossings can there be at most?
+++
It gives $k - 1$ edges, and so there are $I - m$ edges together. Two lines cross at most once. So there are at most $\frac{m(m-1)}2$ crossings of edges.
:::

*Many meetings mean many edges, but there are only few crossings.* Can this be? We need to know how many crossings a drawing with many edges must have.

From now on, each edge of a graph joins two different vertices, and no two vertices are joined twice. In a drawing no edge passes through other vertices, no two edges have a whole piece in common, and edges with a common end do not cross. For pieces of straight lines the last rule holds by itself. We count the *pairs of edges* that cross.

There is a famous beginning. By Euler's formula a drawing *without* crossings has at most $3n - 6$ edges for $n \ge 3$ vertices. This is quoted here. It is attained if all faces are triangles.

So if there are $e$ edges, more than $3n$, some of them must cross. How many crossings? Take away one edge of each crossing pair. Then no crossing is left, and at least $e - \mathrm{cr}$ edges are. So $e - \mathrm{cr} \le 3n$, or

$$\mathrm{cr} \ge e - 3n .$$

:::pause
Take $100$ points, no three of them on one line, and join them in all ways by segments. What does this bound say? Do you believe that it is near the truth?
+++
There are $4950$ edges, so there are at least $4650$ crossings, about one for each edge.

But look at any *five* of the points. They have ten edges among them, and without crossings there could be only $3 \cdot 5 - 6 = 9$. So each five have a crossing. There are $75\,287\,520$ choices of five points, and a crossing with its four ends belongs to only $96$ of them. So there are at least $784\,245$ crossings. *The bound was applied to small parts, and it became much stronger.*
:::

## Throw coins

The bound counts each edge once, and an edge may have a thousand crossings. It is good only if there are few edges more than $3n$. *So make the drawing smaller until it is good.* With the hundred points one could take five at a time. In a general drawing five points may have no edge at all. Which part should one take? Take a random one, of the right size.

Throw a coin for each vertex, and let no throw depend on the others. If the coin shows heads, keep the vertex. An edge stays if both its ends stay. A crossing stays if both of its edges do.

:::pause
Let the coin show heads with the probability $p$. With what probability does an edge stay? A crossing?
+++
An edge has two ends, so it stays with the probability $p^2$. The two edges of a crossing have *four* different ends. For edges with a common end do not cross, as we have agreed. So a crossing stays only with the probability $p^4$.
:::

::live geo-incidence/own-coins

*Crossings disappear much faster than edges.* That is why the smaller drawing is a better witness. The bound $\mathrm{cr} \ge e - 3n$ holds for the part that is left, whatever the coins show. So it holds for the means, and [the mean of a sum is the sum of the means](/atom/prob.finite.expectation):

$$p^4\,\mathrm{cr} \ge p^2 e - 3\,p\,n .$$

Let $p > 0$, and divide by $p^4$. Now you may choose $p$. If $p$ is too large, there is nothing new, and if it is too small, the right side becomes negative.

:::pause
Let $n \ge 1$ and $e \ge 1$. Take $p = \frac{4n}e$. When is this allowed? What comes out?
+++
It has to be at most $1$, so $e \ge 4n$. Then

$$\mathrm{cr} \ge \frac{e}{p^2} - \frac{3n}{p^3} = \frac{e^3}{16n^2} - \frac{3e^3}{64n^2} = \frac{e^3}{64n^2} .$$
:::

:::atom comb.probabilistic.crossing | The crossing lemma
Consider drawings of a finite graph in the plane in which the vertices are different points, the edges are curves that pass through no other vertices, and edges with a common end do not cross. Let $\operatorname{cr}$ be the number of pairs of edges that cross.

(a) For $n$ vertices and $e$ edges $\operatorname{cr} \ge e - 3n$.

(b) If $e \ge 4n$ and $n \ge 1$, then $\operatorname{cr} \ge \dfrac{e^3}{64n^2}$.
:::

For the $100$ points joined in all ways this gives more than $189\,000$ crossings instead of $4650$. The count by fives was better there, but this one works for every drawing with $n \ge 1$ and $e \ge 4n$. [Nothing was put in but the weak bound and some coins.][^ajtai]

[^ajtai]: The lemma was found by Ajtai, Chvátal, Newborn and Szemerédi, and by Leighton. The proof with coins came later. It is one of the favourite examples of what chance can do in a proof that is not about chance.

::drills coins

## Back to the lines

Now everything is there. There are $n \ge 1$ points and $m$ lines, $e = I - m$ edges and at most $\frac{m^2}2$ crossings. (Lines without points can be left out. No two points are joined twice, since they have only one line.)

:::pause
Finish it. Treat the cases $e < 4n$ and $e \ge 4n$ one after the other.
+++
If $e < 4n$, then $I < m + 4n$.

If $e \ge 4n$, the lemma gives $\frac{e^3}{64n^2} \le \frac{m^2}2$. So $e^3 \le 32\,m^2n^2$, and $e \le 32^{1/3}\,(mn)^{2/3} \le 4\,(mn)^{2/3}$. So $I \le 4\,(mn)^{2/3} + m$.

In both cases $I \le 4\,(mn)^{2/3} + m + 4n$.
:::

:::atom comb.probabilistic.incidences | The theorem of Szemerédi and Trotter
Let $P$ be a set of $n \ge 1$ points and $L$ a set of $m \ge 1$ lines in the plane. The number $I$ of pairs $(p, \ell)$ with $p \in P$, $\ell \in L$ and $p \in \ell$ satisfies
$$I \le 4(mn)^{2/3} + m + 4n .$$
:::

Szemerédi and Trotter proved this in 1983 with much work. [The proof that you have just read is by László Székely][^szekely].

[^szekely]: L. Székely, *Crossing numbers and hard Erdős problems in discrete geometry*, Combinatorics, Probability and Computing 6 (1997).

:::pause
With as many points as lines the bound in every plane is about $n^{3/2}$, and on paper it is about $4\,n^{4/3}$. For which $n$ is the new main term smaller? What does the bound give for the plane of the beginning?
+++
$4\,n^{4/3} < n^{3/2}$ means $4 < n^{1/6}$, or $n > 4^6 = 4096$. With all terms one compares $4\,n^{4/3} + 5n$ and $n^{3/2} + n$, and then the new bound is smaller from $n = 5682$ on. (Put $x = n^{1/6}$. Then the comparison says $x^2(x - 4) > 4$. The left side is not positive up to $x = 4$, and from there on it grows. For $n = 5681$ it is a little less than $4$, about $3.9993$, and for $n = 5682$ a little more, about $4.0017$.) *For small numbers the simple count is better.* The new bound is about growth.

For $n = 1\,018\,081$ points and $m = 1\,019\,090$ lines $4(mn)^{2/3} + m + 4n$ is about $415$ million.
:::

Can one do still better with another idea? Not in the exponent. Let $k \ge 1$ be a whole number. Take the points $(x, y)$ with whole coordinates, $1 \le x \le k$ and $1 \le y \le 2k^2$, and [the lines $y = sx + t$][^grid] with whole numbers $1 \le s \le k$ and $1 \le t \le k^2$. For $x$ from $1$ to $k$ the number $sx + t$ is whole and at most $2k^2$. So each line passes through $k$ of the points.

[^grid]: ![rich]
  The case $k = 3$: $54$ points and a few of the $27$ lines. Each of them contains three of the points.

:::pause
Count points, lines and meetings, and compare with the theorem.
+++
There are $n = 2k^3$ points, $m = k^3$ lines and $k^4$ meetings. And $(mn)^{2/3} = (2k^6)^{2/3} = 2^{2/3}k^4$. So the true number can be about a sixth of the first term, however large $k$ is. The exponent $\frac23$ cannot be made smaller. Whether the factor $4$ can be, the example does not say.
:::

:::write whole-proof proof | From the weak bound to the strong one
You know that a drawing with $n$ vertices and $e$ edges, in which nothing crosses, each edge joins two different vertices and no two vertices are joined twice, has at most $3n$ edges. Prove without looking back that $n \ge 1$ points and $m \ge 1$ lines of the real plane meet at most $4(mn)^{2/3} + m + 4n$ times.
+++ hint
First show $\mathrm{cr} \ge e - 3n$. Then, if $e \ge 4n$, keep each vertex with the probability $\frac{4n}e$.
+++ hint
The edges are the pieces of the lines between neighbouring points.
+++
*Few crossings are impossible.* Let a drawing have $n$ vertices and $e$ edges, let edges with a common end not cross, and let $\mathrm{cr}$ pairs of edges cross. Remove one edge of each such pair. Nothing crosses any more, so $e - \mathrm{cr} \le 3n$.

Let $e \ge 4n$ and $p = \frac{4n}e \le 1$. Keep each vertex with the probability $p$, independently, and the edges between kept vertices. The means of the numbers of vertices, edges and crossings that are left are $pn$, $p^2e$ and $p^4\mathrm{cr}$, because a crossing has four different ends. The first bound holds for each outcome, so it holds for the means: $p^4\mathrm{cr} \ge p^2e - 3pn$. Hence $\mathrm{cr} \ge \frac{e^3}{16n^2} - \frac{3e^3}{64n^2} = \frac{e^3}{64n^2}$.

*Points and lines.* Leave out the lines without points; this does not change $I$ and makes the bound smaller. (If no line is left, $I = 0$.) Join neighbouring points on each line. No two points are joined twice, because they have only one line. A line with $k$ points gives $k - 1$ edges, so $e = I - m$. Two edges can cross only if they lie on two different lines, and these meet at most once. So $\mathrm{cr} \le \frac{m^2}2$. Edges with a common end do not cross.

If $e < 4n$, then $I < m + 4n$. Otherwise $\frac{e^3}{64n^2} \le \frac{m^2}2$, so $e \le (32m^2n^2)^{1/3} \le 4(mn)^{2/3}$, and $I = e + m$.
:::

:::recall guess
On paper the lines are a drawing. A drawing with many edges must have many crossings, but two lines cross at most once. The lines modulo $1009$ meet the points so often that no drawing on paper can show them in this way. This was your guess about the difference between paper and the small plane:
:::

The bound is used where nobody sees points and lines at first. If one draws numbers as points, it says something about [sets of numbers with few sums and few products](/read/dev.geo.incidence.sums.nineteen-and-forty-two). With circles in place of lines it bounds [how often the same distance can occur](/read/dev.geo.incidence.distance.root-sixty-five). And in space, [where lines meet in three directions](/read/dev.geo.incidence.joints.five-planes), one needs another idea.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To bound meetings, count pairs of points on common lines. This uses only that two points have one line, and it holds in every plane.
- If a bound is reached somewhere, better arithmetic will not help. Look for a property that this example does not have.
- Lines on paper are a drawing. If there are many edges, many must cross, but two lines cross at most once.
- A weak bound for all parts of a thing becomes a strong one for the whole. Take a random part, and choose its size such that the weak bound still says something about it.
:::

## Problems

::problem x.geo.incidence.rich-lines

:::write equal-triangles proof | Triangles of equal area
Let $n \ge 3$ points be given in the plane. Show that at most $5\,n^{7/3}$ triangles with corners among them have the area $1$.

(There are about $\frac{n^3}6$ choices of three points altogether.)
+++ hint
Hold one corner $p$. For another corner $q$, where can the third one be?
+++ hint
Count the pairs $(q, r)$ for a fixed $p$ as meetings of the points $r$ with certain lines. How often does each line occur?
+++
Let $p$ be one of the points, and count the ordered pairs $(q, r)$ of the points for which $pqr$ has the area $1$. For given $q \ne p$ the point $r$ must have the distance $\frac{2}{|pq|}$ from the line $pq$. So it lies on one of two lines that are parallel to $pq$. Let $L_p$ be the set of all these lines, for all $q$. It has at most $2(n - 1) < 2n$ members.

A line $\ell$ of $L_p$ can come from at most two points $q$: its direction is that of $pq$, and its distance from $p$ is $\frac2{|pq|}$. So the number of the pairs $(q, r)$ is at most twice the number of meetings of the $n$ points with the lines of $L_p$, and this is at most

$$\begin{aligned}
2\left(4\,(2n \cdot n)^{2/3} + 2n + 4n\right) &= 8 \cdot 2^{2/3}\,n^{4/3} + 12n \\
&\le 13\,n^{4/3} + 12\,n^{4/3} = 25\,n^{4/3} .
\end{aligned}$$

Add this for all $n$ points $p$. Each triangle is counted six times, once for each order of its corners. So there are at most $\frac{25}6\,n^{7/3} < 5\,n^{7/3}$ triangles.
:::

:::write small-planes proof | How many lines can be missing?
Let $q$ be a prime number, and let $P$ be a set of points of the plane modulo $q$ which meets *every* line. Show that $P$ has more than $q$ points. Find such a set with $2q - 1$ points.
+++ hint
How many lines pass through one point of the plane?
+++
Each point lies on $q + 1$ lines, one for each direction. So $P$ lies on at most $|P|(q + 1)$ lines, counted with repetition. All $q^2 + q = q(q + 1)$ lines are among them. So $|P| \ge q$. If $|P| = q$, then no line would contain two points of $P$. But any two points have a line, and $q \ge 2$. So $|P| > q$.

For the example take all points on two lines that cross, $x = 0$ and $y = 0$. These are $2q - 1$ points. A line that misses $x = 0$ is parallel to it, so it has an equation $x = c$ and meets $y = 0$.
:::
