---
id: dev.ana.fractals.roof-length.shorter-steps
title: How long is a curve without slopes?
status: draft
commission: the reading "how-long-is-a-curve-without-slopes" of the inquiry "measure" in docs/proposals/levels, for docs/commissions/on-trust/curves.md
checks: dev.ana.fractals.roof-length.shorter-steps/checks/
mathematics: dev.ana.fractals.roof-length.shorter-steps/mathematics.yaml
assumes: []
raised: 2026-12-28
mathematics-changed: yes
---

A mountain ridge is one kilometre wide. It is made of roofs. The first roof stands on the whole width and is $500$ metres high. On its two sides lie two roofs, each half as wide and half as high, on their sides four roofs, again half as wide and half as high, and so on without end.

Somebody [crosses the ridge][^ridge] with strides of $250$ metres, measured along the map, and adds up all metres that they go up or down. The total is $1$ km. With strides four times shorter they notice more of the small roofs. The total is $1.5$ km. Again four times shorter, and it is $1.875$ km. Then $2.1875$ km.

[^ridge]: ![steps]
  The ridge, and the ways with $4$ and with $16$ strides.

The additions are $\frac12$, $\frac38$, $\frac5{16}$. They become smaller each time. So do the roofs.

:::write guess line
How many metres up and down does the ridge have in the end? Make a guess.
:::

## The curve inside the curve

Let $s(u)$ be the distance from $u$ to the nearest whole number. The graph of $s$ is a zigzag, and $s(2^nx)$ is the same zigzag, $2^n$ times finer. We let the heights shrink by any fixed factor $r$ with $0 < r < 1$, and put all zigzags on top of each other:

$$\begin{aligned}f(x) = s(x) &+ r\,s(2x) + r^2s(4x)\\&+ r^3s(8x) + \cdots\end{aligned}$$

For $r = \frac12$ this is the ridge. We have [met it before](/read/dev.ana.exchange.double-sum.coins-and-debts) as a continuous function with a corner on a corner on a corner. For every $r < 1$ the heights $\frac{r^n}2$ have a finite sum, so $f$ is continuous.

Cut $[0, 1]$ into $2^n$ equal parts and call them the *cells* of level $n$. (As $f(x + 1) = f(x)$, it is enough to look at $[0, 1]$.) What does the curve do over one cell $[a, b]$?

:::pause
Split the sum into the first $n$ zigzags and the rest. What is each of the two parts over a cell of level $n$?
+++
The corners of the first $n$ zigzags all lie at multiples of $\frac1{2^n}$. So over the cell their sum is a straight line. The rest is $r^n\bigl(s(2^nx) + r\,s(2^{n + 1}x) + \cdots\bigr) = r^nf(2^nx)$. This is the whole curve again, $2^n$ times narrower and with the heights multiplied by $r^n$. It is $0$ at both ends of the cell. So the straight line is the chord of the curve.
:::

So [over each cell the curve is its chord, plus a small copy of the whole curve][^copy]. Since $f(\frac12) = \frac12$, the copy is $\frac{r^n}2$ high in the middle of the cell. With this one can calculate all heights at the corners, halving again and again.

[^copy]: ![halving]
  A cell of level $n$ with its chord. The curve passes $\frac{r^n}2$ above the middle of the chord. So the slope of the left half is greater by $(2r)^n$ than that of the chord, and the slope of the right half is smaller by the same number.

::drills heights

## What a halving does to a slope

A chord over a cell $[a, b]$ of level $n$ has some slope $\sigma$. Halve the cell. The curve passes $\frac{r^n}2$ above the middle of the chord, and half a cell is $\frac1{2 \cdot 2^n}$ wide. So the left half has a chord with the slope

$$\sigma + \frac{r^n}2 \cdot 2 \cdot 2^n = \sigma + (2r)^n ,$$

and the right half has the slope $\sigma - (2r)^n$.

The chord over $[0, 1]$ has the slope $0$. So after $m$ halvings the $2^m$ slopes are the numbers

$$\pm1 \pm 2r \pm (2r)^2 \pm \cdots \pm (2r)^{m - 1} ,$$

and *each* choice of the signs occurs exactly once, since each cell is reached by one sequence of left and right.

Everything now hangs on $2r$. If $r < \frac12$, the changes become small so fast that they have a finite sum. All slopes lie between $-\frac1{1 - 2r}$ and $\frac1{1 - 2r}$. If $r \ge \frac12$, no change is smaller than $1$.

:::pause
Let $r \ge \frac12$. Could $f$ have a slope, a finite number, at some point $x$?
+++
No. For each $n$ choose a cell $[a_n, b_n]$ of level $n$ that contains $x$, each one a half of the one before. If $f$ had the slope $f'(x)$, the slopes of the chords over these cells [would tend to it][^chord]. But each differs from the next one by $(2r)^n \ge 1$. Such numbers do not converge.
:::

[^chord]: A chord over $[a, b]$ with $a < x < b$ has a slope between those of the two chords from $x$ to the ends. If $x$ is an end, it is one of them.

:::atom ana.fractals.roofs | Slopes everywhere or nowhere
Let $0 < r < 1$ and $f(x) = \displaystyle\sum_{n = 0}^\infty r^ns(2^nx)$.

- If $r < \frac12$, then $|f(x) - f(y)| \le \dfrac{|x - y|}{1 - 2r}$ for all $x$ and $y$.
- If $r \ge \frac12$, then $f$ has a finite slope at no point.
:::

::live ana-fractals/roofs

::drills slopes

## Tossing coins on a mountain

Back to the walk. With $2^m$ strides each stride is $\frac1{2^m}$ wide, and goes up or down by $\frac1{2^m}$ times the size of its slope. So the total of all metres up and down is the *average* size of the slopes, of

$$\bigl|{\pm1} \pm 2r \pm \cdots \pm (2r)^{m - 1}\bigr| ,$$

averaged over all $2^m$ choices of signs. Call it $C_m$. For the ridge, with $r = \frac12$, all terms are $\pm1$. This is a game: toss a coin $m$ times, go one step forward for heads and one step back for tails. How far from the beginning is one, on average? So the climber on the ridge and the player with the coin ask the same question.

The squares are easy. If one multiplies out $(\pm c_0 \pm c_1 \pm \cdots \pm c_{m - 1})^2$, the products $c_ic_j$ with $i \ne j$ have a plus as often as a minus. On average they cancel, and what remains is

$$A = c_0^2 + c_1^2 + \cdots + c_{m - 1}^2 .$$

If all $c_i$ are at least $1$, this is at least $m$. So the average of the squares grows beyond all bounds.

:::pause no
Does it follow from this that the average *size* grows beyond all bounds, too?
+++
Not from this alone. Let a random number $X_m$ be $m^3$ in one of $2m^4$ equally likely cases, $-m^3$ in another, and $0$ in all the rest. Then the average of $X_m^2$ is $\frac{m^6}{m^4} = m^2$, but the average size of $X_m$ is $\frac{m^3}{m^4} = \frac1m$. A few huge values can carry the whole average of the squares.
:::

So we must show that the sums are not almost always small and now and then huge. Huge values would be seen in the *fourth* powers. In $(\pm c_0 \pm \cdots \pm c_{m - 1})^4$ only those products survive in which no sign is left over: $c_i^4$, and $c_i^2c_j^2$, which occurs $6$ times for each pair. So the average of the fourth powers is

$$\begin{aligned}\sum_ic_i^4 + 6\sum_{i < j}c_i^2c_j^2 &\le 3\Bigl(\sum_ic_i^2\Bigr)^2\\&= 3A^2 .\end{aligned}$$

This is not large compared with $A^2$. So there is no room for [a few huge values][^bars].

[^bars]: ![bars]
  All sums of $16$ signs. The average of the squares is $16$, and the average size is about $3.14$.

:::write squeeze short | From squares and fourth powers to sizes
Let $S$ be a random number with finitely many values. Let the average of $S^2$ be $A > 0$ and the average of $S^4$ at most $3A^2$. Show that the average of $|S|$ is at least $\sqrt{A/3}$.
+++ hint
Let $b > 0$. How large can $by - y^3$ be for $y \ge 0$? Multiply by $y$, put $y = |S|$, and take averages. Then choose $b$.
+++
For $y \ge 0$ the function $by - y^3$ is largest at $y = \sqrt{b/3}$, and there it is $2\,(b/3)^{3/2}$. Multiply by $y$. So $by^2 - y^4 \le 2\,(b/3)^{3/2}\,y$. Put $y = |S|$ and take averages:

$$2\Bigl(\frac b3\Bigr)^{3/2} \cdot \text{average of } |S| \ge bA - 3A^2 .$$

For $b = 9A$ the right side is $6A^2$, and the factor on the left is $2\,(3A)^{3/2} = 6\sqrt3\,A\sqrt A$. So the average of $|S|$ is at least $\dfrac{\sqrt A}{\sqrt3}$.
:::

With $A \ge m$ we get what we wanted: $C_m \ge \sqrt{\frac m3}$ for $r \ge \frac12$. It does not matter how little each new halving of the strides adds. The total passes every number.

What about a piece of the ridge? Each interval in $[0, 1]$ that is more than a point contains a cell. Over a cell of level $k$ the chord has some slope $\sigma$, and all slopes of the small chords in it are $\sigma + S$, with $S = \pm(2r)^k \pm \cdots$ The number $\sigma$ does no harm. The sums $S$ and $-S$ occur equally often, and $|\sigma + S| + |\sigma - S| \ge 2|S|$. So the average size of $\sigma + S$ is not smaller than that of $S$.

A stride is at least as long as its height, and at most as long as its height and its width together. So the length of a polygon with its corners on the curve is unbounded exactly if the metres up and down are.

:::atom ana.fractals.roof-length | No piece of the curve has a length
Let $0 < r < 1$ and $a < b$. The *length* of the graph of $f$ over $[a, b]$ is the least upper bound of the lengths of all polygons with finitely many corners on this graph, taken in their order from $a$ to $b$.

- If $r \ge \frac12$, the length is infinite.
- If $r < \frac12$, it is at most $(b - a)\sqrt{1 + \dfrac1{(1 - 2r)^2}}$.
:::

:::recall guess
There is no such number. But the ridge hides it well. With $4^{17}$ equal strides, [each shorter than a ten-millionth of a metre][^tiny], the total is still less than $5$ km. With $4^q$ strides it does not pass $100$ km before $q = 7000$.
:::

[^tiny]: Each is about $6 \cdot 10^{-8}$ metres wide. The total in kilometres with $4^q$ strides is $\frac{2q}{4^q}\binom{2q}q$, which is about $2\sqrt{q/\pi}$.

::drills length

## A curve with a length has slopes

We know two facts about the ridge: it has no slope at any point, and no piece of it has a length. Is this one fact or two?

Suppose that the graph of some continuous function $h$ over $[a, b]$ has a finite length. Let $v(x)$ be the least upper bound of all metres up and down that one can count from $a$ to $x$, with any strides. This is a finite number, because it is at most the length. The function $v$ only rises: it never falls, though it may stay level. And between $x$ and $y > x$ it rises by at least $|h(y) - h(x)|$, because one can take this one stride more. So $w = v - h$ only rises, too. We have found

$$h = v - w ,$$

a [difference of two functions that only rise][^updown].

[^updown]: ![updown]
  A curve $h$, all metres up and down so far, $v$, and the difference $w = v - h$. Where the curve falls, $w$ rises twice as much.

Both are continuous, because $h$ is. For let $\varepsilon > 0$, and choose strides whose total is greater than $v(b) - \varepsilon$. Between two neighbouring points of these strides nobody can gain more than $\varepsilon$ over the single stride. So for $x < y$ in the piece between them, its two ends included, $v(y) - v(x) \le |h(y) - h(x)| + \varepsilon$. As $h$ is continuous and $\varepsilon$ was arbitrary, $v$ has no jump, and then $w$ has none.

A continuous function that only rises [has a finite slope at almost every point](/atom/ana.lebesgue.monotone): the exceptions can be covered by intervals of an arbitrarily small total length. So there are points where both $v$ and $w$ have a slope, and there $h$ has one.

:::pause
What does this say about the ridge, and about the other curves with $r \ge \frac12$?
+++
They have no slope anywhere. So no piece of them can have a finite length. This is a second proof that the length is infinite, and it needs no calculation with signs.
:::

::proofs length

The first proof counts, and so it knows how fast the total grows. The second one tells us something about all curves: a continuous function whose graph has a length cannot avoid slopes.

## Counting squares

The curves with $r = \frac12$ and with $r = 0.7$ both have an infinite length. But they do not look alike. [The second one is much rougher.][^three] Length cannot tell them apart any more. What can?

[^three]: ![three]
  From below: the curves for $r = 0.3$, $0.5$ and $0.7$.

Take squared paper with squares of the side $\frac1{2^n}$, and count the squares that one needs to cover the curve over $[0, 1]$. Let $Q_n$ be their number. For a straight line $Q_n$ grows like $2^n$. For a full square it is $4^n$. Our curve is somewhere between.

[Look at one column][^column], over a cell of level $n$. The curve passes $\frac{r^n}2$ above the middle of its chord. So it is at least this much higher in the middle than at one of the two ends, and it takes all heights between. That needs at least $\frac{r^n}2 \cdot 2^n = \frac{(2r)^n}2$ squares, one above the other. There are $2^n$ columns.

[^column]: ![column]
  One column of the paper. The curve must climb from an end to the middle, and each square catches only a height of $\frac1{2^n}$.

:::pause
Let $r > \frac12$. Find a bound from the other side: how much can the heights over one cell of level $n$ differ at most?
+++
The slope of the chord is at most

$$1 + 2r + \cdots + (2r)^{n - 1} < \frac{(2r)^n}{2r - 1} ,$$

so over the width $\frac1{2^n}$ the chord rises or falls by less than $r^n \cdot \frac1{2r - 1}$. On top of the chord sits the small copy. It is never higher than $r^n\bigl(\frac12 + \frac r2 + \frac{r^2}2 + \cdots\bigr) = r^n \cdot \frac1{2(1 - r)}$. Together the heights differ by at most $K\,r^n$, where

$$K = \frac1{2r - 1} + \frac1{2(1 - r)} .$$

So a column needs at most $K(2r)^n + 2$ squares.
:::

For $\frac12 < r < 1$ we have found

$$\tfrac12(4r)^n \le Q_n \le (K + 2)(4r)^n .$$

So $Q_n$ grows like $(4r)^n = (2^n)^{2 + \log_2r}$. The exponent for a line is $1$, for a full square $2$, and here it is $2 + \log_2r$. This exponent is called the [*box dimension*](/atom/ana.fractals.box) of the curve.

:::atom ana.fractals.roof-dimension | The dimension of the curve
Let $\frac12 \le r < 1$ and $a < b$. The graph of $f$ over $[a, b]$ has the box dimension

$$2 + \log_2r .$$

If $0 < r < \frac12$, the dimension is $1$. For all $r$ with $0 < r < 1$ the graph has the area $0$.
:::

For $r = 0.7$ the dimension is about $1.49$. If $r$ comes near to $1$, it comes near to $2$. But the curve never gets an area: the squares have the total area $Q_n \cdot \frac1{4^n} \le (K + 2)\,r^n$, and this tends to $0$.

The ridge itself is the case between. Its dimension is $2 + \log_2\frac12 = 1$, the same as for a line. So [it has the dimension of a line and no length](/atom/ana.fractals.false-dimension-length). The number of squares shows why there is room for this: $Q_n$ lies between $2^n$ and $(n + 3)\,2^n$, and the exponent does not notice a factor $n$.

::live ana-fractals/roofs show=squares

::drills squares

## Heights drawn by lot

The roofs need not all have the same height. Let chance decide: over each cell of level $n$ put a roof whose height is $\dfrac1{2 \cdot 2^{n/2}}$ times a random number, positive or negative, drawn from [the bell curve][^bell], and all of them independent. So the typical heights shrink by the factor $\frac1{\sqrt2} \approx 0.707$ from one level to the next.

[^bell]: The normal distribution with the mean $0$ and the variance $1$.

:::atom prob.brownian.bridge | A random path that comes back
With probability $1$ these sums of roofs converge uniformly on $[0, 1]$. The limit is a continuous path $b$ with $b(0) = b(1) = 0$, and with probability $1$ it has a finite slope at no point. If $B$ is a Brownian motion, then $B_t - tB_1$ for $0 \le t \le 1$ is a random path of the same kind.
:::

It is called a *Brownian bridge*. Here the jitter of a grain in water, forced to be back at time $1$, is a ridge like ours, with roofs of random heights.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- That each new addition is smaller than the last does not bound the total.
- If a curve contains small copies of itself, ask what one step changes. Here a halving changes a slope by $(2r)^n$, and the rest follows from this number.
- An average of squares bounds an average size from above, but not from below. The fourth powers can show that no few huge values are behind it.
- A continuous function whose graph has a finite length has a slope at almost every point.
- Where the length is infinite, count squares and look at the exponent. A curve with the exponent of a line can still be infinitely long.
:::

Lengths and squares can be counted for other sets than curves. [How long is a dust?](/read/dev.ana.length.dust.half-a-stick)

## Problems

:::write highest proof | The highest places of the ridge
Let $T(x) = \displaystyle\sum_{n = 0}^\infty\frac{s(2^nx)}{2^n}$ be the ridge, for $0 \le x \le 1$.

1. Show that $s(x) + \frac12s(2x) \le \frac12$. For which $x$ in $[0, 1]$ is it equal to $\frac12$?
2. Show that $T(x) \le \frac23$ for all $x$.
3. Find all points where $T(x) = \frac23$. How many are there?
+++ hint
Put the terms of the sum into pairs. For the last part write $x$ in base $4$.
+++
1. For $0 \le x \le \frac14$ the sum is $x + \frac12 \cdot 2x = 2x \le \frac12$. For $\frac14 \le x \le \frac12$ it is $x + \frac12(1 - 2x) = \frac12$. The other half is symmetric. So the sum is $\frac12$ exactly for $\frac14 \le x \le \frac34$.
2. Let $g(x) = s(x) + \frac12s(2x)$. Then $T(x) = \displaystyle\sum_{k = 0}^\infty\frac{g(4^kx)}{4^k} \le \frac12\Bigl(1 + \frac14 + \frac1{16} + \cdots\Bigr) = \frac23$.
3. There is equality exactly if for every $k$ the part of $4^kx$ behind the point lies between $\frac14$ and $\frac34$, with both ends allowed. Write $x = 0.d_1d_2d_3\ldots$ in base $4$. If all digits are $1$ or $2$, the condition holds, because then each of these parts lies between $0.111\ldots = \frac13$ and $0.222\ldots = \frac23$. Now let the condition hold. The part is never exactly $\frac14$ or $\frac34$, because the next one would be $0$. So it always lies strictly between $\frac14$ and $\frac34$, and so its first digit is $1$ or $2$.

   So the highest places are the points whose digits in base $4$ are all $1$ or $2$. There are as many as sequences of two signs, so they cannot be put into a list. They form a dust. $\frac13 = 0.111\ldots$ is the first of them and $\frac23 = 0.222\ldots$ the last.
:::

::problem x.ana.fractals.climb
