---
id: dev.ana.near.unit-ball.no-dents
title: When does a distance come from a length?
status: draft
commission: the reading "what-lengths-say" of the inquiry "nearness" in docs/proposals/levels, written in the lane "analysis" of docs/commissions/first-readings/README.md
checks: dev.ana.near.unit-ball.no-dents/checks/
mathematics: dev.ana.near.unit-ball.no-dents/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Ask a map on your telephone what you can reach by car in fifteen minutes. Often it colours a star. Along the fast roads it has long arms, and between them deep dents.

Now take a city drawn on squared paper. You go from corner to corner. One step leads to one of the four corners beside yours. [The corners within ten steps][^cities] fill a diamond. Let us be generous, and let a step to the upper right, or back to the lower left, count as one step too. Then they fill a hexagon. If both diagonals are allowed, as for the king in chess, they fill a square.

[^cities]: ![cities]
  The corners within ten steps: with four kinds of steps, with six, and with eight.

There is no dent anywhere. Perhaps we have chosen the wrong steps. Let us try to build a star. Allow long steps along the streets, three corners at a time, and short ones along the diagonals, to the next corner. The places that you reach with one step are the tips and the dents of a star. But look at [two steps, and at six][^fills]. The dents fill up more and more. What remains is a frayed edge, and a single corner missing here and there.

[^fills]: ![fills]
  All places within one, two and six steps, drawn so that the arms look equally long.

:::write guess line
Why does the star on squared paper fill itself, while the one on the telephone may keep its dents? Guess in one line.
:::

## A share of each arm

Say that from $P$ one comes to the tip $P + v$ with the length $1$ or less, and to the tip $P + w$ too. Go only half of the first shift, to $P + \tfrac12v$. Then add half of the second. If half a shift costs half the length, and if the second one costs as much from here as it did from $P$, then the whole journey has at most the length $1$. And you stand [in the middle between the two tips][^star].

[^star]: ![star]
  Half of one arm, then half of the other. With other shares one comes to the other points between the tips.

Take the share $1 - s$ of the first arm and the share $s$ of the second, for any $s$ between $0$ and $1$. You arrive at $P + (1 - s)v + sw$. These are all the points on the straight line between the two tips. So what lies between two places that you can reach, you can reach too. A dent is impossible.

On squared paper one cannot take half a step, and so the star of the first step has its dents. But of many steps one can take one part along one arm and the rest along the other. Of $n$ steps, take the whole number nearest to $ns$ along the second arm. Then the share is wrong by at most $\tfrac1{2n}$. So with many steps every share is met as closely as you like, and the dents fill up. (Further in, single corners may still be missed, but the dots come close to every place. In the drawing all coordinates are divided by $n$. For a place $(a, b)$ of it with $|a| + |b| \le 3$ take $\tfrac{n|a|}3$ long steps to the side and $\tfrac{n|b|}3$ up or down, both rounded down to whole numbers. These are at most $n$ steps. They lead to a dot whose two coordinates differ from $a$ and $b$ by less than $\tfrac3n$ each.)

::live ana-near/own-shape

On the telephone dents are possible, because the second arm need not be as good from there: in the middle of one fast road there is usually no fast road in the direction of the other.

Lengths of journeys add up when one follows the other. Besides this we have used two things about the country. It is the same everywhere. And a part of the way costs the same part of the length. Which distances are of this kind?

## Lengths belong to shifts

Let the points be those of the line, the plane, or any space with at least one point whose points can be [moved by vectors][^affine]. Let $d$ be a [distance][^metric] of points. Our two demands are, for all points $P$, $Q$, all vectors $v$ and all real numbers $t$:

- *the same everywhere:* $d(P + v,\, Q + v) = d(P, Q)$;
- *in proportion:* $d(P,\, P + tv) = |t|\,d(P, P + v)$.

[^affine]: $P + v$ is the point to which the shift $v$ takes $P$. The shift $0$ moves nothing, first $v$ and then $w$ is the shift $v + w$, and from any point to any other there is exactly one shift. [Nothing tells us how to add points, but shifts can be added](/read/dev.grp.actions.torsor.points-without-origin). A vector space is such a space too: it moves itself.

[^metric]: That is, $d(P, Q)$ is a real number and never negative, it is $0$ exactly if $P = Q$, it is the same in both directions, and [a detour is never shorter](/read/dev.ana.near.limits.distances-alone).

:::pause
A shift $v$ moves every point. Show that by the first demand it moves all points equally far.
+++
Let $P$ and $Q$ be points, and $u$ the shift from $P$ to $Q$. Then $d(Q, Q + v) = d(P + u,\, (P + v) + u) = d(P, P + v)$.
:::

So the number $d(P, P + v)$ does not belong to a point. It belongs to $v$. Let us call it the *length* of $v$, and write $\|v\|$. A point has no length of its own, but a shift has one. And what do the laws of a distance say about it? The detour from $P$ to $P + v + w$ by way of $P + v$ is not shorter than the direct way, so $\|v + w\| \le \|v\| + \|w\|$. We have found this list:

:::atom ana.near.norm | A length for vectors
Let $V$ be a vector space over the real numbers. A *norm* gives to each $v$ in $V$ a real number $\|v\| \ge 0$ such that for all $v$ and $w$ in $V$ and all real $t$

- $\|v\| = 0$ only for $v = 0$;
- $\|tv\| = |t|\,\|v\|$;
- $\|v + w\| \le \|v\| + \|w\|$.
:::

:::atom ana.near.norm-metric | Which distances come from lengths
Let the points of $X$ be moved by the vectors of $V$, and let there be at least one point. Write $Q - P$ for the shift from $P$ to $Q$. If $\|\cdot\|$ is a norm on $V$, then $d(P, Q) = \|Q - P\|$ is a distance that is the same everywhere and in proportion. And each distance on $X$ with these two properties comes in this way from exactly one norm.
:::

(For the first half: $R - P = (R - Q) + (Q - P)$, so the third law of a norm is the law of the detour. The second law gives $\|0\| = 0$ for $t = 0$, so $d(P, P) = 0$, and $\|-v\| = \|v\|$ for $t = -1$, so $d$ is the same in both directions. The shift from $P + v$ to $Q + v$ is $Q - P$ again, and the shift from $P$ to $P + tv$ is $tv$. For the second half we have found the norm, and there is no other, because $\|v\|$ must be $d(P, P + v)$.)

:::pause
Here are three distances. None of them keeps both demands. What goes wrong?

- On the line, $\sqrt{|x - y|}$.
- In the plane, let each straight line through $0$ be a railway, and let there be no others. Take the distance along the rails: the usual one for two points on one of these lines, and by way of $0$ for all others.
- Among the integers, negative ones included, the *halving distance*: $\tfrac1{2^k}$ if the difference can be halved exactly $k$ times, and $0$ for equal numbers.
+++
The root is the same everywhere. But what is four times as far is only twice as long.

The trains fail both. From $0$ the shift $(0, 1)$ has the length $1$. From $(1, 0)$ it leads to another line, by way of $0$, and the length is $1 + \sqrt2$. And from $(1, 0)$ twice this shift has the length $1 + \sqrt5$, which is less than twice $1 + \sqrt2$.

The halving distance is the same everywhere. But if a difference is doubled, the distance is *halved*. (Among the integers not every real multiple of a shift is a shift again, but its double is.)
:::

::drills shifts

## A length is a shape

What can be reached with length at most $1$? Forget the starting point, and collect all vectors $v$ with $\|v\| \le 1$. This set is called the *unit ball*, even if it has corners. The shares of two arms have shown that it has no dents: with any two vectors $v$ and $w$ it contains all $(1 - s)v + sw$ with $0 \le s \le 1$. Such a set is called *convex*.

Now the other way round. Somebody shows us a formula $N(v) \ge 0$ that is $0$ only for $v = 0$ and grows in proportion, $N(tv) = |t|\,N(v)$. We do not know whether it obeys the triangle inequality. But we see the set $B$ of all $v$ with $N(v) \le 1$, and it has no dents. Is that enough?

Take $v$ and $w$, not $0$, with $N(v) = a$ and $N(w) = b$. We want $N(v + w) \le a + b$. In $B$ lie $\tfrac va$ and $\tfrac wb$, since $N$ is $1$ there. And now

$$\frac{v + w}{a + b} = \frac a{a + b}\cdot\frac va + \frac b{a + b}\cdot\frac wb .$$

The two shares add up to $1$. So this vector lies between two vectors of $B$, and hence in $B$. That is, $N(v + w) \le a + b$.

:::atom ana.near.unit-ball | The triangle inequality is a shape
Let $N(v) \ge 0$ be defined for all $v$ in a real vector space, with $N(v) = 0$ only for $v = 0$, and $N(tv) = |t|\,N(v)$ for all real $t$. Let $B$ be the set of all $v$ with $N(v) \le 1$. Then $N$ is a norm if and only if $B$ is convex. And $B$ determines $N$.
:::

So one can [see the triangle inequality][^balls]. And the shape gives the length back: for $v \ne 0$, enlarge or shrink $B$ from $0$ by a factor $r > 0$. It contains $v$ exactly if $\tfrac vr$ is in $B$, that is, if $N(v) \le r$. So the smallest factor that will do is the length of $v$.

::live ana-near/own-shape show=length

[^balls]: ![balls]
  Value at most $1$, for $|x| + |y|$, for $\sqrt{x^2 + y^2}$ and for the larger of $|x|$ and $|y|$. The star belongs to $\left(\sqrt{|x|} + \sqrt{|y|}\right)^2$. It has dents: $(1, 0)$ and $(0, 1)$ get $1$, but their sum gets $4$.

Let $N(v) \ge 0$ and $N(tv) = |t|\,N(v)$. Then what $N$ does and what the shape has are two languages for the same thing. (For the second row let $N$ be $0$ only for $v = 0$, as in the theorem.)

| $N$ | shape |
|---|---|
| $N(-v) = N(v)$ | with $v$ it contains $-v$ |
| $N(v + w) \le N(v) + N(w)$ | it has no dents |
| $N(v) = 0$ only for $v = 0$ | it contains no whole line through $0$ |

(For the last row: all $tv$ lie in the shape exactly if $|t|\,N(v) \le 1$ for all $t$, that is, if $N(v) = 0$.)

:::pause
How long is a circle? In the plane, all vectors of length exactly $1$ are the *circle* of that length. For $|x| + |y|$ it is the edge of the diamond. Measure it with its own length, side by side, and divide by the diameter. This is $2$, since $\|v - w\| \le 1 + 1$ for vectors of length $1$, and for $w = -v$ it is $2$. What number do you get in the place of $\pi$? And if the circle is the hexagon with the corners $\pm(1, 0)$, $\pm(0, 1)$, $\pm(1, 1)$, again measured with its own length?
+++
From $(1, 0)$ to $(0, 1)$ goes the shift $(-1, 1)$, and its length is $2$. Four such sides give $8$, and $\tfrac82 = 4$.

In the hexagon the side from $(1, 0)$ to $(1, 1)$ is the shift $(0, 1)$. It is itself a corner, so its length is $1$. It is the same for all six sides. So one gets $\tfrac62 = 3$.

(Stanisław Gołąb proved [in 1932](https://arxiv.org/abs/0708.2900) that for every norm in the plane this number lies between $3$ and $4$, ends included. We only quote this.)
:::

::live ana-near/own-shape show=pi

::drills ball

## Can two lengths disagree about a limit?

You measure with one length and I with another. You say that vectors $v_k$ converge to $v$, that is, that the length of $v_k - v$ goes to $0$. Must I agree?

If there is a number $C > 0$ with $\|v\|_{\text{mine}} \le C\,\|v\|_{\text{yours}}$ for all $v$, then I must, for this holds for $v_k - v$ too. What is short for you is at most $C$ times as long for me. In pictures: your ball, enlarged or shrunk by the factor $\tfrac1C$, [fits into mine][^inside].

[^inside]: ![inside]
  The diamond lies in the disc, the disc in the square, and the square in the diamond with the corners $(\pm2, 0)$ and $(0, \pm2)$. So these three agree about all limits.

Now let $\|\cdot\|$ be *any* length on $\mathbb R^n$, with $n \ge 1$. Let $t_1, \dots, t_n$ be the coordinates of $v$. Compare the length with the sum $|v|_1 = |t_1| + \cdots + |t_n|$ of their absolute values. One direction is quick. Let $b_1, \dots, b_n$ be the vectors of the [usual basis][^basis], and $C$ the largest of their lengths. Then

$$\|v\| = \|t_1b_1 + \cdots + t_nb_n\| \le |t_1|\,\|b_1\| + \cdots + |t_n|\,\|b_n\| \le C\,|v|_1 .$$

[^basis]: $b_i$ has a $1$ in the $i$th place and $0$ elsewhere. In any vector space with a finite [basis](/read/dev.lin.bases.basis.one-name) the same argument works with that basis. If the basis is empty, there is only the vector $0$, and nothing to compare.

The other direction asks: can a vector with $|v|_1 = 1$ be as short as you like? Suppose so. Then for each $k \ge 1$ there is a $v_k$ with $|v_k|_1 = 1$ and $\|v_k\| < \tfrac1k$.

All their coordinates lie between $-1$ and $1$. From every sequence of numbers in a bounded interval one can [choose a subsequence that converges][^pile]. So we can keep infinitely many of the $v_k$, in their order, whose first coordinates converge, and throw the others away. Among those that we kept, we can keep infinitely many whose second coordinates converge too. After $n$ rounds all coordinates converge. In every coordinate, those that are left converge to that of a vector $v$.

[^pile]: Halve the interval. One half, with its ends, contains infinitely many terms. Halve this half again, and go on. The pieces lie in each other and shrink to one point. Choose a term from each, always a later one. These terms converge to the point. [This](/atom/ana.line.bolzano-weierstrass) is the theorem of Bolzano and Weierstrass.

:::pause
What is $|v|_1$? What is $\|v\|$? Find the contradiction.
+++
The sums $|v_k|_1$ are all $1$, so $|v|_1 = 1$, and $v$ is not $0$. But for those $v_k$ that are left the quick direction gives
$$\|v\| \le \|v - v_k\| + \|v_k\| \le C\,|v - v_k|_1 + \tfrac1k ,$$
and the right side becomes as small as we like when $k$ grows. So $\|v\| = 0$ and $v = 0$.
:::

So there is a $c > 0$ such that $\|v\| \ge c$ whenever $|v|_1 = 1$. In proportion, $\|v\| \ge c\,|v|_1$ for all $v$. If two people compare their lengths with $|v|_1$, they can compare them with each other. And for a given $v$ we have $v_k \to v$ for the one length exactly if each coordinate of $v_k$ converges to the same coordinate of $v$. For let $u = v_k - v$. If all $n$ coordinates of $u$ are small, so is $\|u\| \le C\,|u|_1$. If $\|u\|$ is small, so is each coordinate, because its absolute value is at most $|u|_1 \le \tfrac1c\,\|u\|$.

:::atom ana.near.finite-dimension | In finite dimension there is one nearness
Let $V$ be a real vector space with a finite basis. For any two norms on $V$ there are numbers $c, C > 0$ with $c\,\|v\| \le \|v\|' \le C\,\|v\|$ for all $v$. A sequence converges, for any norm, exactly if each coordinate converges.
:::

In $\mathbb R^n$ we shall never disagree about a limit, however strange our lengths are.

::live ana-near/own-shape show=compare

## Where they disagree

How different were two days? Compare the curves of their temperatures. You may take the largest gap between them, or the area between them. Both are lengths, [on the vector space][^functions] of continuous functions $f$ for $0 \le x \le 1$: the *height* $\max|f(x)|$ and the *area* $\int_0^1|f(x)|\,dx$.

[^functions]: [Functions can be added and multiplied by numbers](/read/dev.lin.spaces.laws.adding-and-scaling). A continuous function on this interval has [a largest value](/atom/ana.cont.extreme) and [an integral](/atom/ana.integral.continuous). If $f$ is not the zero function, then $|f|$ lies above some positive number on a whole piece, and the area is not $0$. Since $|tf(x)| = |t|\,|f(x)|$, both numbers are multiplied by $|t|$ if $f$ is multiplied by $t$. And $|f(x) + g(x)| \le |f(x)| + |g(x)|$ at each $x$. The right side is at most $\max|f| + \max|g|$, so the largest value of the left side is too. For the area integrate the inequality $|f(x) + g(x)| \le |f(x)| + |g(x)|$ [and add the integrals on the right](/atom/ana.integral.rules).

Now look at [the functions $x, x^2, x^3$][^thin] and so on. Each has the height $1$. The areas are $\tfrac12, \tfrac13, \tfrac14, \dots$, because $\tfrac{x^{n + 1}}{n + 1}$ has the derivative $x^n$, and so the integral of $x^n$ is [the change of this function](/atom/ana.integral.fundamental-two) from $0$ to $1$. For the area this sequence converges to $0$. For the height it does not.

[^thin]: ![thin]
  $x^n$ for $n = 1, 3, 9, 27$. The height stays, and the area goes.

:::atom ana.near.false-one-nearness | Is each length bounded by a multiple of every other?
Let $\|\cdot\|$ and $\|\cdot\|'$ be two norms on the same real vector space. Then there is a number $C$ with $\|v\| \le C\,\|v\|'$ for all $v$.
:::

Where does our proof break? We have vectors of size $1$ for one length, the height, and as short as we like for the other. In $\mathbb R^n$ some subsequence of them had to converge. Here none converges for the height. For if one had a limit $g$, they would converge to $g$ for the area too, because an area is never larger than the height. There they converge to $0$. So $g = 0$. But the height of $g$ would be $1$.

::proofs one-nearness

That the area is at most the height gives one direction for nothing: what converges for the height converges for the area. For functions, then, ask first: *for which length?*

::drills compare

:::note
*Without looking back.* One half uses the sum of two vectors, the other a share of each. Say where you divide, and why you may.
:::

:::write whole-proof proof | No dents
On a real vector space let $N(v) \ge 0$ be $0$ only for $v = 0$, and $N(tv) = |t|\,N(v)$ for all real $t$. Let $B$ consist of the $v$ with $N(v) \le 1$. Prove: $N(v + w) \le N(v) + N(w)$ holds for all $v$ and $w$ exactly if $B$ is convex.
+++ hint
If $v$ and $w$ are not $0$, for which positive multiples of them has $N$ the value $1$?
+++
Let the inequality hold, let $v$ and $w$ be in $B$ and $0 \le s \le 1$. Then $N((1 - s)v + sw) \le (1 - s)N(v) + sN(w) \le (1 - s) + s = 1$. So $B$ is convex.

Let $B$ be convex. If $v = 0$ or $w = 0$, the inequality is clear. Otherwise let $a = N(v)$ and $b = N(w)$. They are positive, and $\tfrac va$ and $\tfrac wb$ lie in $B$. So $\frac{v + w}{a + b} = \frac a{a + b}\cdot\frac va + \frac b{a + b}\cdot\frac wb$ lies in $B$, since the two shares are not negative and add up to $1$. Hence $N(v + w) \le a + b$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Points have distances, and shifts have lengths. If a distance is the same everywhere and in proportion, it is the length of the shift from one point to the other.
- To understand a length, draw what has length at most $1$.
- An inequality may be a shape. The triangle inequality says: no dents.
- To compare two lengths, ask by which factors one ball can be enlarged or shrunk so that it fits into the other.
- If finitely many coordinates are enough, all lengths agree about limits. If not, say which length you mean.
:::

## Problems

:::write hexagon proof | Six kinds of steps
On squared paper six kinds of steps are allowed: $\pm(1, 0)$, $\pm(0, 1)$ and $\pm(1, 1)$. Let $h(x, y)$ be the largest of $|x|$, $|y|$ and $|x - y|$. Show that $h$ is a norm on the plane, and that for integers $x$ and $y$, negative ones included, it is the smallest number of steps from $(0, 0)$ to $(x, y)$. How many places can one reach with at most ten steps, the start included?
+++ hint
How much can one step change $h$?
+++ hint
If $x$ and $y$ are both positive, take the step $(1, 1)$. What if they are not?
+++
If $(x, y)$ is multiplied by $t$, each of $|x|$, $|y|$ and $|x - y|$ is multiplied by $|t|$, also for $t < 0$. And each obeys the triangle inequality. So does the largest of them. And $h(x, y) = 0$ only for $x = y = 0$. So $h$ is a norm.

Each step has the length $1$. So after $k$ steps one is at a place with $h \le k$, and one needs at least $h(x, y)$ steps. This many are enough, because from each place but $(0, 0)$ some step back makes $h$ smaller by $1$. If $x$ and $y$ are both positive or both negative, go back along the diagonal: $|x|$ and $|y|$ lose $1$, and $|x - y|$ was smaller than one of them. Otherwise $h(x, y) = |x| + |y|$, and a step along a street towards $0$ does it.

In the square with $|x|, |y| \le 10$ there are $21^2 = 441$ places with integer coordinates. Those with $x - y > 10$ form a triangle of $1 + 2 + \cdots + 10 = 55$, and so do those with $y - x > 10$. So there are $441 - 110 = 331$. ([The same hexagon, with more questions](/atom/x.ana.near.hexagon).)
:::

:::write own-shape proof | A length from your own shape
Draw a set $B$ in the plane that is convex, bounded and closed (it contains its limit points), that a half-turn round $0$ does not change, and that contains a small disc round $0$. Show that there is exactly one norm whose unit ball is $B$. Which of the properties do you use where?
+++ hint
Let $N(v)$ be the smallest $r \ge 0$ such that $v = rb$ for some $b$ in $B$.
+++
A possible shape is the full diamond with the corners $(\pm2, 0)$ and $(0, \pm1)$.

Let $v \ne 0$, and look at all $r > 0$ with $\tfrac vr$ in $B$. There are some, because $B$ *contains a disc*. If $r$ is one of them, so is each larger $r'$, because $\tfrac v{r'}$ lies between $0$ and $\tfrac vr$ and $B$ is *convex*. They do not come close to $0$, because $B$ is *bounded*: if it lies in the disc of radius $R$, then $r \ge \tfrac1R\sqrt{x^2 + y^2}$ for $v = (x, y)$. So their greatest lower bound $a$ is positive. And $a$ is one of them, because $B$ is *closed*: choose some of them, $r_j$, that converge to $a$, and then the points $\tfrac v{r_j}$ of $B$ converge to $\tfrac va$. So there is a smallest one. Call it $N(v)$, and let $N(0) = 0$.

So $N(v) \le r$ holds exactly if $\tfrac vr$ is in $B$, for $r > 0$. In particular $N(v) \le 1$ exactly if $v$ is in $B$. And $N(tv) = tN(v)$ for $t > 0$, because the $r$ for $tv$ are $t$ times the $r$ for $v$. That $N(-v) = N(v)$ is the *half-turn*. Since $B$ is *convex*, the triangle inequality follows. There is only one such norm, because the unit ball determines the norm.
:::

:::write proportion proof | One demand was too many
Let $d$ be a distance on $\mathbb R^n$ with $d(P, P + tv) = |t|\,d(P, P + v)$ for all points $P$, all vectors $v$ and all real $t$. Show that $d$ is then the same everywhere. So of our two demands the second alone would do, if it holds from *every* point.
+++ hint
Two people set out from $P$ and from $Q$ in the same direction $v$ and go very far. From far away $P$ and $Q$ are nearly the same place.
+++ hint
Compare $d(P,\, Q + tv)$ with $d(Q,\, Q + tv)$, and divide by $t$.
+++
Let $u = Q - P$ and $t > 0$. By the triangle inequality the numbers $d(P, Q + tv)$ and $d(Q, Q + tv)$ differ by at most $d(P, Q)$. The second is $t\,d(Q, Q + v)$. The first is $t\,d\left(P, P + v + \tfrac ut\right)$, because $Q + tv = P + t\left(v + \tfrac ut\right)$. Divide by $t$:

$$\left|\,d\left(P, P + v + \tfrac ut\right) - d(Q, Q + v)\,\right| \le \tfrac1t\,d(P, Q) .$$

And $d\left(P, P + v + \tfrac ut\right)$ differs from $d(P, P + v)$ by at most $d\left(P + v, P + v + \tfrac ut\right) = \tfrac1t\,d(P + v, P + v + u)$. Let $t$ grow. Then $d(P, P + v) = d(Q, Q + v)$. So $v$ moves all points equally far. And $d(P + v, Q + v) = d(P, Q)$, since both are the distance by which $u$ moves a point.
:::
