---
id: comb.probabilistic.incidences
status: draft
reading:
  - id: dev.geo.incidence.meet.thousand-and-nine
    says: From counting pairs to the drawing with coins, step by step.
  - id: dev.geo.incidence.sums.nineteen-and-forty-two
    says: What the theorem says about sums and products of numbers.
says: |-
  Take $n \ge 1$ points and $m \ge 1$ lines in the real plane. Let $I$ be the number of pairs of a point and a line on which it lies. *Then*
  $$I \le 4(mn)^{2/3} + m + 4n .$$
  The exponent cannot be improved.
needs: 'What the *mean* of a number is that depends on chance, and that the mean of a sum is the sum of the means. That a drawing with $n \ge 3$ vertices and without crossings has at most $3n - 6$ edges.'
techniques:
  - name: Draw it
    says: 'Make the points the vertices and the pieces between neighbours the edges. Many meetings are many edges, and two lines give only one crossing.'
  - name: A weak bound for a random part
    says: 'If a bound is good only for small parts, apply it to a random part of the right size, and take means. What needs more ends disappears faster.'
  - name: Two cases for two terms
    says: 'If $x \le a + b$, then $a \ge \frac x2$ or $b \ge \frac x2$. Solve each case alone.'
neighbours:
  same:
    items:
      - atom: x.geo.incidence.rich-lines
        name: Few lines are rich
        says: 'For $k \ge 2$ at most about $\frac{n^2}{k^3} + \frac nk$ lines contain $k$ or more of $n$ points, up to a constant factor.'
  stronger:
    items:
      - name: Curves in place of lines
        says: 'The bound holds for all curves that are drawn from left to right, if any two of them meet at most once. This is a claim below.'
  weaker:
    items:
      - atom: comb.incidence.lines
        name: The bound of every plane
        says: '$I \le m + n\sqrt m$, by counting pairs of points. For few points or lines it is even the better one.'
  elsewhere:
    items:
      - atom: geo.incidence.unit-distances
        name: Equal distances
        how: the same drawing, with circles
        says: 'Among $n$ points one distance occurs at most $4n^{4/3} + 5n$ times.'
      - atom: geo.incidence.sums-products
        name: Sums and products
        how: an application
        says: 'A set of $n$ real numbers has at least $\frac1{10}n^{5/4}$ sums or as many products.'
  confused:
    items:
      - atom: comb.incidence.false-real
        name: The same bound over every field
        says: 'Modulo a large prime, all points and all lines meet far more often.'
      - name: The number of crossings of the lines
        says: '$m$ lines can have $\frac{m(m-1)}2$ crossings. Here one counts only what happens in the given points, but with each line that passes.'
  next:
    items:
      - atom: comb.incidence.joints
        name: Lines in space
        says: 'For points in which three directions meet a drawing sees too little, and a polynomial helps.'
      - atom: comb.probabilistic.crossing
        name: The crossing lemma
        says: 'The step in which chance is used, for all drawings.'
---

## A list that cannot be drawn

:::note
![nolist]
*Six of the seven rows can be drawn.* For the seventh the curve has to be bent.
:::

Somebody gives you a list: which points shall lie on which lines. You are to draw it, with straight lines. When is this possible?

There is one rule that one can check in the list itself. *Two different points may not be together on two lines.* If this is violated, there is no drawing. But a list can obey the rule and still have none. The smallest famous example has seven points and seven lines with three points each. Any two points are on exactly one line. By the theorem of [Sylvester and Gallai](/atom/geo.plane.sylvester-gallai) it cannot be drawn, because no line has exactly two points.

Now take a longer list, with $10\,201$ points and $10\,302$ lines, $101$ points on each line, and any two points on exactly one line. Again the rule is obeyed. This time let somebody remove a few points here and there, so that some lines have two points and others have $90$. *Is there a test that notices that the list is still far from everything that can be drawn?*

:::claim long-list | Too many meetings
There is a list of $10\,201$ points and $10\,302$ lines, $101$ points on each line, with any two points on exactly one line. In every drawing of as many points and lines with straight lines at least $90\,000$ of its $1\,040\,502$ meetings are missing.
+++
The list is the plane modulo the prime number $101$. It has $101^2$ points and $101^2 + 101$ lines with $101$ points each. So there are $10\,302 \cdot 101 = 1\,040\,502$ meetings.

In the real plane there are at most $4(mn)^{2/3} + m + 4n$ of them. Here $mn = 10\,302 \cdot 10\,201 = 105\,090\,702 < 473^3$. So $(mn)^{2/3} < 473^2 = 223\,729$, and the bound is smaller than $894\,916 + 10\,302 + 40\,804 = 946\,022$. The difference is more than $94\,000$.
:::

The test is only a count. It does not look at the list at all, and it does not depend on how the points are named. *The larger the prime, the clearer is the result.* For a prime $q$ the list has about $q^3$ meetings, and a drawing has at most about $4q^{8/3}$.

:::pause
For the plane modulo $q$ with a small prime $q$ the count says nothing. For which $q$ does it begin to work, roughly?
+++
$q^3$ must be larger than $4q^{8/3} + 5q^2$. Without the last term this means $q^{1/3} > 4$, or $q > 64$. The last term moves this to about $q > 80$. For $q = 101$ it works.

For small $q \ge 3$ there is no drawing either, by the theorem of Sylvester and Gallai, since each line has $q$ points. (For $q = 2$ there is one: four points and their six lines.) *The two theorems complement each other: one sees that something is missing, and the other sees how much.*
:::

::drills use

## Why it is true

*Leave out the lines without points.* On each line join each point to the next one. A line with $k$ points gives $k - 1$ edges, so there are $e = I - m$ edges. Two lines meet at most once, so there are at most $\frac{m^2}2$ crossings.

*A drawing with many edges has many crossings.* If there are $n$ vertices and $e \ge 4n$ edges, there are at least $\frac{e^3}{64n^2}$ crossings. To see it, begin with the weak bound $e - 3n$, which holds since one can remove one edge of each crossing pair. Keep each vertex with the probability $p$. Then the means of vertices, edges and crossings are $pn$, $p^2e$ and $p^4\mathrm{cr}$. So $p^4\mathrm{cr} \ge p^2e - 3pn$, and $p = \frac{4n}e$ gives the strong bound.

*Together.* If $e < 4n$, then $I < m + 4n$. Otherwise $\frac{e^3}{64n^2} \le \frac{m^2}2$, so $e \le 4(mn)^{2/3}$ and $I \le 4(mn)^{2/3} + m$.

::proofs meetings

*Where does one use that the lines are straight?* Only in two sentences: two points are joined at most once, and two lines cross at most once. So the theorem is about more than lines.

:::claim curves | Curves that meet at most once
Let $m \ge 1$ continuous functions $g_1, \dots, g_m$ on the whole real line be given, such that the graphs of any two of them have at most one common point. Then $n \ge 1$ points and these $m$ graphs have at most $4(mn)^{2/3} + m + 4n$ meetings.
+++
Leave out the graphs without points. On each graph join each point to the next one on the right by the piece of the graph between them. A graph with $k$ points gives $k - 1$ edges, so there are $e = I - m$ edges, where $m$ is the number of the graphs that are left.

No two points are joined twice, because two graphs through the same two points would have two common points. The edges pass through no other vertices. Two edges of one graph have at most an end in common. Two edges of different graphs have at most one common point. So at most $\frac{m(m-1)}2$ pairs of edges cross. If two edges of different graphs have a common end, this is their only common point, so they do not cross.

So the drawing has all properties that are needed, and the rest of the proof can be repeated word for word.
:::

*For example, all shifts of the parabola $y = x^2$ are such curves,* and $n$ points and $m$ of them meet no more often than points and lines can.

:::pause
Take the parabolas $y = x^2 + bx + c$. Any two of them meet at most once. Can you see without the claim that the bound for lines holds for them?
+++
Apply the map $(x, y) \mapsto (x, y - x^2)$ to the plane. It is a bijection, and it carries the parabola to the line $y = bx + c$. So points and these parabolas are nothing but points and lines in disguise. All shifts of $y = x^2$ are of this form.
:::

::drills proof

## When the simple count is enough

:::claim simple | Few lines, or few points
Let $n$ points and $m$ lines be given in the plane over any field. If $m \le \sqrt n$, there are at most $2n$ meetings. If $n \le \sqrt m$, there are at most $2m$.
+++
By the [bound of every plane](/atom/comb.incidence.lines) $I \le n + m\sqrt n$, and also $I \le m + n\sqrt m$. If $m \le \sqrt n$, the first is at most $2n$. If $n \le \sqrt m$, the second is at most $2m$.
:::

So the term $(mn)^{2/3}$ is interesting only between these cases, for $\sqrt n < m < n^2$. There it is larger than $n$ and $m$, and there the real plane differs from the small ones.

The factor $4$ is not the best one. With more care in the crossing lemma one gets a smaller factor. That the exponent $\frac23$ is right is shown by a grid: the points $(x, y)$ with $1 \le x \le k$ and $1 \le y \le 2k^2$, and the lines $y = sx + t$ with $1 \le s \le k$ and $1 \le t \le k^2$. Each line contains $k$ of the points.

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

::problem x.geo.incidence.rich-lines

:::write three-each proof | A list with few points on each line
Let $k \ge 2$, and suppose that $n$ points and $n$ lines are drawn in the real plane such that each line contains exactly $k$ of the points. Show that $n \ge \frac{(k-5)^3}{64}$. Compare this with what the rule "two points have one line" gives.
+++ hint
There are $kn$ meetings.
+++
By the theorem $kn \le 4n^{4/3} + 5n$, so $k - 5 \le 4n^{1/3}$. If $k \le 5$, the claim is clear, since the right side is not positive. Otherwise raise both sides to the third power: $(k-5)^3 \le 64n$.

The rule gives that $n\,\frac{k(k-1)}2 \le \frac{n(n-1)}2$, so $n \ge k^2 - k + 1$. *For large $k$ the first is much stronger, since it grows like $k^3$.* For small $k$ the second one is better.
:::

:::write rich-points proof | Rich points
(a) Let $m \ge 1$ lines be drawn in the real plane, and let $k \ge 5$. Show that at most $\frac{512\,m^2}{(k-4)^3} + \frac{2m}{k-4}$ points lie on at least $k$ of the lines.

(b) Show that for each $k \ge 1$ there are $m = 2k^3$ lines and $k^3$ points, each of which lies on $k$ of the lines. Compare with (a).
+++ hint
For (a) count the meetings of these points with the lines. For (b) take the lines $y = -ax + b$ with $1 \le a \le k$ and $1 \le b \le 2k^2$.
+++
(a) Let $n \ge 1$ be the number of these points, or of finitely many of them. They have at least $kn$ meetings with the lines. So $kn \le 4(mn)^{2/3} + m + 4n$, and $(k-4)n \le 4(mn)^{2/3} + m$. One of the two terms on the right is at least $\frac{(k-4)n}2$. If it is $m$, then $n \le \frac{2m}{k-4}$. If it is the other one, then $n^{1/3} \le \frac{8m^{2/3}}{k-4}$, so $n \le \frac{512\,m^2}{(k-4)^3}$.

(b) Take the points $(s, t)$ with $1 \le s \le k$ and $1 \le t \le k^2$. The point $(s, t)$ lies on the line $y = -ax + b$ exactly if $b = as + t$. For each $a$ from $1$ to $k$ this is a whole number between $1$ and $2k^2$. So each of the $k^3$ points lies on exactly $k$ of the $2k^3$ lines. Here $\frac{m^2}{k^3} = 4k^3$, so the number of points is a quarter of $\frac{m^2}{k^3}$. *For large $k$ the bound in (a) has the right order, and only the factor is far too large.*
:::
