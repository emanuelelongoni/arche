---
id: dev.ana.fourier.tiles.cuts-that-move
title: How can one bound all cuts at once?
status: draft
commission: docs/commissions/trust-2026-12/19-carleson.md
mathematics: dev.ana.fourier.tiles.cuts-that-move/mathematics.yaml
raised: 2026-12-28
mathematics-changed: yes
assumes: []
---

Take a function made of waves, and drop all waves whose frequency is $N$ or more. This is a *cut* at $N$. A cut can only make the function smaller in the mean, since it leaves something out. That costs nothing to prove.

Now let the height of the cut move. At each point $x$ somebody else decides where to cut, with full knowledge of the function, and as maliciously as possible. How large can the result be? If there is a bound for this, with one constant for all functions and all choices, then the Fourier series of every function with an integrable square [converges at almost every point](/read/dev.ana.fourier.carleson.running-intervals). This is what Lennart Carleson proved in 1966.

There are far too many choices to go through them. One needs an order in which they all look alike.

:::write guess line
A function has the frequencies $0, 1, \dots, 2^k - 1$. Into how few blocks of neighbouring frequencies could one cut it in advance, so that every cut can be put together from a few of these blocks? Guess how many blocks one cut needs.
:::

## Every number writes its own cut

Below $13$ there are thirteen frequencies. But $13 = 8 + 4 + 1$, and this sum [says how to take them][^cut]: first the eight from $0$ to $7$, then the four from $8$ to $11$, then the single $12$.

[^cut]: ![cut]
  The frequencies below $13$, in three pieces. Each piece is the lower half of a longer interval, and $13$ lies in the upper half of it.

The three pieces belong to a fixed stock. Call the intervals $[j2^k, (j + 1)2^k)$ with whole numbers $j$ and $k$ *dyadic*. Two dyadic intervals are disjoint, or one contains the other. Each of them has a lower and an upper half, which are dyadic again.

:::pause
Let $0 \le y < \xi$. Among the dyadic intervals that contain both numbers there is a shortest one. Where do $y$ and $\xi$ lie in it?
+++
In different halves. If they were in the same half, this half would be a shorter dyadic interval that contains both. As $y < \xi$, the number $y$ lies in the lower half and $\xi$ in the upper half.
:::

So for each $\xi > 0$ the frequencies from $0$ up to $\xi$ fall into pieces, and the pieces are the lower halves of those dyadic intervals that have $\xi$ in their upper half. No frequency is met twice, for two numbers lie in different halves of only one dyadic interval. And of each length there is at most one piece.

::drills pieces

This gives a first bound for all cuts together. It holds for any functions that are orthogonal to each other, not only for waves.

:::atom ana.fourier-mean.halving | A bound with a logarithm
Let $f = g_0 + g_1 + \dots + g_{M - 1}$ with $M = 2^k$, where the functions $g_n$ have integrable squares and are orthogonal to each other. Let $s_N = g_0 + \dots + g_{N - 1}$. Then

$$\int\max_{0 \le N \le M}|s_N|^2 \le (k + 1)^2\int|f|^2 .$$
:::

:::write halving proof | From a stock of blocks
Prove this bound.
+++ hint
There are $M$ cuts, but only $k + 1$ lengths of blocks. For numbers $c_1, \dots, c_r$ one has $|c_1 + \dots + c_r|^2 \le r\bigl(|c_1|^2 + \dots + |c_r|^2\bigr)$.
+++
For $0 \le j \le k$ cut the whole list into blocks of the length $2^j$, and let $Q$ be the sum of the squares $|b|^2$ of all these blocks $b$, for all $j$.

1. Each $s_N$ is a sum of at most $k + 1$ of these blocks, one for each power of two that occurs in $N$. So at every point $|s_N|^2 \le (k + 1)Q$. On the right side $N$ does not occur any more. So this holds for the largest $|s_N|$, too.
2. For one fixed $j$ the integrals of the squares of the blocks add up to $\int|f|^2$, because the $g_n$ are orthogonal. There are $k + 1$ values of $j$. So $\int Q = (k + 1)\int|f|^2$.

Together this is the bound.
:::

[This bound][^menshov] is close to what is needed. The constant grows, but only like the logarithm of the number of waves. One needs a constant that does not grow, and for orthogonal functions in general there is none. So something about waves must still come in.

[^menshov]: Hans Rademacher and Dmitrii Menshov found this about 1922. Menshov also showed that for general orthogonal functions the logarithm cannot be avoided.

## A piece needs its time

What has been wasted? The proof counts every block at every point, as if the cut could use all of them everywhere. But the cut at the point $x$ needs only the blocks that belong to *its* height $\xi(x)$. To use this, one must know what a block does near $x$, and not only in the mean.

Here waves have a property of their own. Take a function whose frequencies fill an interval of the length $L$, and take out one wave from this interval. What is left changes little over times that are much shorter than $\frac1L$. So one can cut the time into intervals of the length $\frac1L$, and on each of them one number tells nearly everything. [Long in frequency means short in time.][^shapes] The product of the two lengths is $1$.

[^shapes]: ![shapes]
  Tiles of four shapes. All have the area $1$. The lower half of each is shaded.

:::atom ana.tiles.tile | Tiles and packets
A *tile* $s$ is a rectangle $I_s \times \omega_s$ of two dyadic intervals with $|I_s| \cdot |\omega_s| = 1$. We read $I_s$ as time and $\omega_s$ as frequency. Its *packet* $\varphi_s$ is a short piece of a wave with $\int|\varphi_s|^2 = c$, for a fixed number $c > 0$. It is concentrated near $I_s$, and all its frequencies lie in the lower half of $\omega_s$.
:::

It is a score. Time runs to the right, pitch goes up, and a tile is a note. A long note has a well defined pitch. A very short one is only a click.

The number $\langle f, \varphi_s\rangle = \int f\bar\varphi_s$ says how loudly $f$ plays the note $s$. What does the cut do with this score? At the time $x$ it lies at the height $\xi(x)$ and keeps what is below. By the first section it keeps the lower half of every tile over $x$ that has $\xi(x)$ in its upper half. So one expects that the cut of $f$ at $x$ behaves like the sum

$$\sum_{s:\ \xi(x)\text{ in the upper half of }\omega_s}\langle f, \varphi_s\rangle\,\varphi_s(x) .$$

For waves on the line the two are not equal. The dyadic intervals have borders in arbitrary places. No dyadic interval contains both $-1$ and $1$, and a packet does not quite end where its tile ends. The remedy is to [move the grid][^average]: shift it in time and in frequency, stretch it, and take the average over all positions. Then no place is a border any more, and what remains is exactly the sharp cut, up to a constant factor.

[^average]: This is [exact](/atom/ana.tiles.average), and not only nearly so. An average over all shifts in time commutes with shifts in time, so it can only multiply each frequency by a number. One computes this number, and after the average over the other two motions it is the same for all frequencies below the cut, and $0$ above it.

So it is enough to bound such sums over finitely many tiles, for every grid with the same constant. To test the size of the sum, one multiplies it by a function $h$ and integrates. Let $E$ be a set of finite length, and let $|h| \le 1$ on $E$ and $h = 0$ outside. We ask for a bound of

$$\Lambda(f, h) = \sum_s\Bigl|\langle f, \varphi_s\rangle\int_{A_s}\varphi_s\bar h\Bigr| ,$$

where $A_s$ is the set of all $x$ with $\xi(x)$ in the upper half of $\omega_s$.

## Tops

Which tiles belong together? For two tiles $s$ and $u$ write $s \le u$ if $I_s \subseteq I_u$ and $\omega_u \subseteq \omega_s$. So $u$ lasts longer, and its pitch is known better.

:::pause
[When do two tiles][^meet] have a point in common?
+++
If and only if $s \le u$ or $u \le s$. Suppose that they have a common point. Then $I_s$ and $I_u$ meet, so one contains the other. The same is true of $\omega_s$ and $\omega_u$. As both tiles have the area $1$, the one that lasts longer has the shorter interval of frequencies. If both last equally long, they are the same tile. The other direction is clear.
:::

[^meet]: ![meet]
  Two tiles that meet form a cross. The long one is the larger in this order.

A *tree* is a finite set of tiles that all lie under one tile, its *top*. The top $t$ has a short interval of frequencies $\omega_t$, and it is contained in the interval $\omega_s$ of every tile $s$ of the tree. So all tiles of a tree contain a common pitch. If one turns this pitch down to $0$, by multiplying with a wave, the tiles are arranged around the frequency $0$ in all scales, like the pieces of one single cut.

:::figure tree
A tree. The tiles are of three lengths, and the thin line is the pitch that they share. The top is framed. In this tree the line runs through the upper half of each tile, so the lower halves of tiles of different lengths have no frequency in common.
:::

::live ana-fourier/score

A line at rest needs one round of tops. This is the case of a single cut. A restless line needs more, but it pays for it: every top must be used by some point of the line, and a line has only one height at each time.

::drills order

## Two measures of a tree

How much can one tree contribute? This depends on two things, and they have nothing to do with each other.

The first is how loudly $f$ plays on it. Say that a set of tiles has the *size* at most $\sigma$ if, for every tree in it on which the line of the top runs through the upper halves as in the picture, the sum of all $|\langle f, \varphi_s\rangle|^2$ is at most $\sigma^2$ times the length $|I_t|$ of the top. The size does not know the line $\xi$.

The second is how much the line $\xi$ stays there. The *mass* of a tile $s$ is, roughly, the share of the time $I_s$ which $x$ spends in $E$ while $\xi(x)$ is in $\omega_s$. One takes the largest such share for $s$ and all tiles above it. [The mass is at most $1$][^mass], and it does not know $f$.

[^mass]: The exact definition counts points outside of $I_s$ too, with a weight that falls quickly, because a packet has tails. It is with the [tiles](/atom/ana.tiles.tile).

:::atom ana.tiles.tree | One tree
Let $T$ be a tree with the top $t$, with a size of at most $\sigma$ and a mass of at most $m$. Then its part of the sum $\Lambda(f, h)$ is at most $C\sigma m|I_t|$, with a constant $C$ that does not depend on the tree, on $f$, on $h$ or on $\xi$.
:::

[The proof][^one] uses that a tree has only one pitch. After this pitch is turned to $0$, the moving cut is not a moving cut any more. What still depends on $x$ is only at which length of tiles one stops. And stopping at a certain length is harmless, since it can be compared with averages over intervals around $x$.

[^one]: See [the proof for one tree](/atom/ana.tiles.tree.proof).

## Heavy and loud tiles are few

A bound for one tree does not help if there are too many trees. So one wants to say: trees with much mass, or with large size, have tops of small total length.

For the mass one can see this at once, if one forgets the tails.

:::pause
Let $t_1, \dots, t_r$ be tiles of which no two meet. For each of them let the points $x$ of $E \cap I_{t_i}$ with $\xi(x) \in \omega_{t_i}$ have at least the length $m|I_{t_i}|$. How long can all the $I_{t_i}$ be together?
+++
At most $\frac{|E|}m$. If $x$ is counted for the tile $t_i$, then the point $(x, \xi(x))$ lies in $t_i$. This point cannot lie in two of the tiles. So no $x$ is counted twice, and $m\sum|I_{t_i}| \le |E|$.
:::

Here it matters that $\xi$ is a function. All that the malicious choice can do is to put the line somewhere, and at each time it can be in one place only.

For the size there is a bound of the same kind, with orthogonality in place of disjoint sets: loud trees can be chosen so that they hardly disturb each other, and then together they cannot contain more than a constant times $\int|f|^2$. One takes them away in a definite order, [the one with the lowest pitch first][^orthogonal].

[^orthogonal]: See [large trees have few tops](/atom/ana.tiles.size.proof). The order is what makes the chosen trees nearly orthogonal.

:::atom ana.tiles.mass | Heavy tiles
Let a finite set of tiles have a mass of at most $m$. After taking away trees whose tops have a total length of at most $\frac Cm|E|$, the mass of the rest is at most $\frac m4$.
:::

:::atom ana.tiles.size | Loud trees
Let a finite set of tiles have a size of at most $\sigma$. After taking away trees whose tops have a total length of at most $\frac C{\sigma^2}\int|f|^2$, the size of the rest is at most $\frac\sigma2$.
:::

## Adding up

Let $\int|f|^2 = 1$. Now take the trees away layer by layer. In the layer $n$ let the size be at most $2^n$ and the mass at most $4^n|E|$. Then both rules say the same about the tops: their total length is at most a constant times $4^{-n}$. Go down from large $n$ to small $n$, and take away in each layer what is too loud or too heavy for the next one. [After finitely many layers][^sorting] only tiles on which $f$ is silent are left.

[^sorting]: See [sorting the tiles](/atom/ana.tiles.sorting).

The mass is also at most $1$. So by the bound for one tree, the layer $n$ contributes at most a constant times

$$2^n \cdot \min\bigl(4^n|E|, 1\bigr) \cdot 4^{-n} = \min\bigl(2^n|E|,\ 2^{-n}\bigr) .$$

[This is a hill.][^layers] For small $n$ the terms double from step to step, for large $n$ they halve.

[^layers]: ![layers]
  The bounds $\min(2^n|E|, 2^{-n})$ for $|E| = \frac1{64}$ and $n$ from $-1$ to $7$. The highest is at $n = 3$, where it is $\sqrt{|E|} = \frac18$.

:::write layers proof | The sum of the layers
Show that $\sum_n\min\bigl(2^n|E|, 2^{-n}\bigr) < 4\sqrt{|E|}$, where $n$ runs through all whole numbers and $|E| > 0$.
+++ hint
Take the whole number $q$ with $2^q \le \frac1{\sqrt{|E|}} < 2^{q + 1}$, and use the first bound up to $q$ and the second one after it.
+++
The terms with $n \le q$ add up to at most $|E|\bigl(2^q + 2^{q - 1} + \cdots\bigr) = 2 \cdot 2^q|E| \le 2\sqrt{|E|}$. The terms with $n > q$ add up to at most $2^{-q - 1} + 2^{-q - 2} + \cdots = 2^{-q} < 2\sqrt{|E|}$.
:::

No logarithm is left. The first proof paid the same price for every length of blocks. Here the layers have different prices, and nearly the whole price is paid near one layer.

:::atom ana.tiles.square | The bound for all lines
There is a constant $C$ such that for every $f$ with an integrable square, every $E$ of finite length, every measurable $\xi$, every $h$ with $|h| \le 1$ on $E$ and $h = 0$ outside, and every finite set of tiles

$$\Lambda(f, h) \le C\sqrt{|E|}\,\Bigl(\int|f|^2\Bigr)^{1/2} .$$
:::

::drills layers

## Back to the points

Let $Tf(x)$ be the cut of $f$ at the height $\xi(x)$, where $\xi$ has finitely many values. Where is $|Tf|$ larger than a number $\lambda > 0$? Let $E$ be the set of these points, and choose $h$ on $E$ with $|h| = 1$ and $Tf \cdot \bar h = |Tf|$. By the average over the grids, the bound for $\Lambda$ holds for $Tf$ itself, with another constant:

$$\begin{aligned}\lambda|E| &\le \int_E|Tf| = \int Tf \cdot \bar h\\ &\le C\sqrt{|E|}\,\Bigl(\int|f|^2\Bigr)^{1/2} .\end{aligned}$$

If $|E| = 0$, there is nothing to show. Otherwise divide by $\lambda\sqrt{|E|}$ and take squares:

$$|E| \le \frac{C^2}{\lambda^2}\int|f|^2 .$$

[The constant does not know $\xi$.][^finite] So let $\xi(x)$ be the worst height at $x$, first among the first ten fractions, then among the first hundred, and so on. The bound holds [for the largest of all cuts](/atom/ana.tiles.line). A bound of this form is also what is needed on the circle, where the frequencies are whole numbers. One gets it [by looking at the periodic function through a wide window](/atom/ana.fourier-mean.largest).

[^finite]: Here $|E|$ is finite, since $Tf$ has an integrable square: there are only finitely many heights, and each single cut of $f$ has one.

:::atom ana.fourier-mean.carleson | The theorem of Carleson and Hunt
Let $f$ have the period $1$ and let $|f|^p$ be integrable over a period for some $p > 1$. Then the partial sums $\sum_{|n| \le N}\hat f(n)e^{2\pi inx}$ tend to $f(x)$ for almost every $x$.
:::

For $p = 2$ this is what we have followed. For $p < 2$ one needs [another bound for the size][^below], and Richard Hunt found the first proof in 1968. For $p = 1$ it is false: there is an integrable function whose Fourier series [diverges at every point](/atom/ana.fourier-mean.kolmogorov).

[^below]: Suppose that $|f| \le 1$ on a set $F$ and $f = 0$ outside. If the time of each tile contains a point at which no average of $F$ over an interval is larger than $d$, the size is at most a constant times $d$. See [sets instead of functions](/atom/ana.tiles.sets).

Carleson's own proof looks different, and it was famous for being hard to read. Charles Fefferman gave another one in 1973, in which trees of tiles are sorted. The one that we have followed goes back to [Michael Lacey and Christoph Thiele][^lacey], who needed ten pages for it in 2000.

[^lacey]: M. Lacey, C. Thiele, *A proof of boundedness of the Carleson operator*, Mathematical Research Letters 7 (2000), 361–370.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To control many choices at once, build them from a small stock that is fixed in advance.
- If a logarithm remains, ask whether the same price was paid on every scale, and whether it had to be.
- Sort by size before you add up. If the bounds rise like a geometric series on one side and fall like one on the other, the sum is at most a constant times its largest term.
- Of a function that somebody else chooses, a single fact may be enough: at each point it has one value.
:::

:::recall guess
One cut below $2^k$ needs at most $k$ blocks, one for each power of two that occurs in it. All blocks together are fewer than $2^{k + 1}$.
:::

## Problems

:::write few proof | Few places to cut
Let $f = g_0 + \dots + g_{M - 1}$ with orthogonal functions $g_n$ as before, but let $M$ be any positive whole number. Suppose that cuts are allowed only at $r = 2^k$ given places $0 < N_1 < N_2 < \dots < N_r = M$. Show that

$$\int\max_{1 \le i \le r}|s_{N_i}|^2 \le (k + 1)^2\int|f|^2 .$$

So it does not matter how many waves there are, but only how many cuts.
+++ hint
Which functions are orthogonal to each other, and are never cut?
+++
Let $N_0 = 0$ and $G_i = g_{N_{i - 1}} + \dots + g_{N_i - 1}$ for $1 \le i \le r$. These are $r = 2^k$ functions with integrable squares, and they are orthogonal to each other, since no $g_n$ belongs to two of them. Moreover $s_{N_i} = G_1 + \dots + G_i$ and $f = G_1 + \dots + G_r$. The bound for all cuts, applied to $G_1, \dots, G_r$, is the claim.
:::

:::write weak proof | Only one measure
Suppose that the rule about loud trees were missing, and one knew only the following. The size of every tile set is at most $1$. The mass is at most $1$. In the layer $n = 0, 1, 2, \dots$ the mass is at most $4^{-n}$ and the total length of the tops is at most $4^n|E|$.

1. What does the bound for one tree give for the layer $n$?
2. What can one conclude for finitely many layers, and what for all?
3. Suppose that the size in the layer $n$ were at most $2^{-n}$. What would change?
+++
1. At most $C \cdot 1 \cdot 4^{-n} \cdot 4^n|E| = C|E|$, the same for every layer.
2. For $k$ layers one gets $Ck|E|$. If the number of scales is $k$, this is again a bound with a logarithm of the number of waves. For infinitely many layers one gets no bound.
3. The layer $n$ would contribute at most $C2^{-n}|E|$, and all layers together at most $2C|E|$. So it is enough that one of the two measures falls a little faster than it has to.
:::
