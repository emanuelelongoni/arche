---
id: dev.geo.eight.bound.counted-twice
title: How can one function judge every packing?
status: draft
commission: the reading "how-one-function-bounds-all" of the inquiry "nothing-better" in docs/proposals/levels
mathematics: dev.geo.eight.bound.counted-twice/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Cars of the length $1$ stand on a ring road of the length $6$. Seven of them do not fit. That is plain enough: go round once, and at every car you use up a piece of the road.

:::note
![ring]
Four cars. Two of them overlap by a quarter, and one is drawn a little outside so that both can be seen.
:::

Now try to say the same about oranges in a box. Nobody goes round once, and there is no next orange. Between the oranges are gaps of a shape that is hard to describe, and how small they can be made is the whole question. So let us look for another reason why seven cars do not fit. It may use how far any two cars are from each other, and nothing else.

:::write guess line
Which quantity would you calculate from the distances of the cars, so that seven cars betray themselves? Guess in one line.
:::

## Each with each

Let two cars have the distance $d$ from middle to middle, by the shorter way round. If $d < 1$, they overlap, and [the length of the overlap is $1 - d$][^tent]. Otherwise there is none. So the overlap is $f(d)$, where

$$f(x) = \max(0,\ 1 - |x|) .$$

[^tent]: ![tent]
  The graph of $f$ is a tent above the piece from $-1$ to $1$.

Let there be $N$ cars. Add up the overlaps of every car with every car, itself included. If no two cars overlap, only the $N$ pairs of a car with itself count, each with $1$. The sum is $N$.

But the same sum can be found by walking along the road. At each place $t$ let $n(t)$ be the number of cars that stand above it. A pair of cars contributes the length of the places where both of them stand, and at the place $t$ there are $n(t)^2$ such pairs. So the sum is

$$\int_0^6 n(t)^2\,dt .$$

All cars together have the length $N$, so on average $\frac N6$ cars stand above a place. And [the mean of a square is at least the square of the mean][^mean]. The sum is therefore at least $6\left(\frac N6\right)^2 = \frac{N^2}6$, wherever the cars stand.

[^mean]: Let $m$ be the mean of $n(t)$. The mean of $(n(t) - m)^2$ is not negative, and it is the mean of $n(t)^2$ minus $m^2$.

If no two of them overlap, we get $\frac{N^2}6 \le N$, and so $N \le 6$. Seven cars betray themselves by the number $\frac{49}6 = 8.17$, which is more than $7$.

::drills pairs

## Wave by wave

We asked only for distances, and still a road was needed to walk along, and the length of a car. What if we forget the cars and keep the function $f$?

On a ring every reasonable function is a mixture of waves. The waves that fit on this ring are $e^{2\pi ikx/6}$ with whole numbers $k$, and the tent is

$$f(x) = \frac16\sum_{k} \left(\frac{\sin(\pi k/6)}{\pi k/6}\right)^2 e^{2\pi ikx/6} ,$$

where the bracket is $1$ for $k = 0$. Now let us ask of a single wave what it contributes to the sum over all pairs. Let the cars stand at $p_1, \dots, p_N$, and write $y$ for $\frac k6$. Then

$$\begin{aligned} \sum_{j,\,l} e^{2\pi iy(p_j - p_l)} &= \sum_j e^{2\pi iyp_j} \cdot \sum_l e^{-2\pi iyp_l} \\ &= \Bigl|\sum_j e^{2\pi iyp_j}\Bigr|^2 . \end{aligned}$$

[A square, and so never negative.][^arrows] The wave with $k = 0$ is constant. All its arrows point the same way, and its square is $N^2$, wherever the cars stand.

[^arrows]: ![arrows]
  Each car gives an arrow of the length $1$, which points in the direction of the wave at its place. The number is the square of the length of $S$.

So the sum over all pairs is at least $\frac16N^2$. It is the old bound, but see how little has gone into it. Pair by pair, different cars gave nothing positive. Wave by wave, no share of $f$ is negative. That is all we used.

::live geo-eight/ring

:::pause no
Is it important that the tent is $0$ beyond $1$?
+++
It may just as well be negative there. The sum over the pairs is then at most $N$ all the same, since a negative number only makes it smaller. What it must not be is positive.
:::

::drills waves

## Balls

A *packing* is a set of balls of the radius $1$ without common inner points, so that any two centres have at least the distance $2$. Its *density* is the share of space that the balls fill, [measured in large balls][^density]. Let us first suppose that the packing repeats itself: there are a lattice $\Lambda$ and $N$ centres $v_1, \dots, v_N$, no two of which differ by a vector of $\Lambda$, and all centres are the $v_j + x$ with $x$ in $\Lambda$.

[^density]: Take the balls whose centres lie within the distance $R$ of $0$, and divide their volume by the one of the ball of radius $R$. If this has no limit for $R \to\infty$, take the largest number to which it returns again and again. That is the *upper* density.

:::note
![repeat]
One piece of space, and the same piece again and again. Its volume $D$ is the *covolume* of $\Lambda$.
:::

The lattice takes the place of the ring. The waves that fit are $e^{2\pi i\langle y, x\rangle}$, where $\langle y, x\rangle$ is a whole number for all $x$ in $\Lambda$. These $y$ form the *dual lattice* $\Lambda^*$. What is the share of each wave? This is the content of [Poisson’s formula](/atom/ana.transform.poisson-lattice).

:::atom ana.transform.poisson-lattice | Poisson’s formula
Let $f$ be a continuous function on $\mathbb R^n$ such that $|f(x)|$ and [$|\hat f(x)|$][^hat] are at most $C(1 + |x|)^{-n-1}$ for some number $C$. Then for every $v$

$$\sum_{x \in \Lambda} f(x + v) = \frac1D \sum_{y \in \Lambda^*} \hat f(y)\,e^{2\pi i\langle y, v\rangle} .$$
:::

[^hat]: The *Fourier transform* $\hat f(y) = \int f(x)\,e^{-2\pi i\langle x, y\rangle}\,dx$ measures how much of the wave with the frequency $y$ is in $f$. In particular $\hat f(0) = \int f$.

And now nothing has to be invented any more. Suppose that any two centres have at least the distance $r$, that $f(x) \le 0$ wherever $|x| \ge r$, and that $\hat f$ is nowhere negative. Add $f$ over the differences of all centres, where one of the two centres runs through the $v_l$ only. Pair by pair this is at most $Nf(0)$, once $f(0)$ for each $v_l$ with itself. Wave by wave it is

$$\frac1D \sum_{y \in \Lambda^*} \hat f(y)\,\Bigl|\sum_j e^{2\pi i\langle y, v_j\rangle}\Bigr|^2 \ \ge\ \frac1D\,\hat f(0)\,N^2 .$$

So $\frac ND \le \frac{f(0)}{\hat f(0)}$. On the left is the number of centres for each unit of volume. A packing with the smallest distance $2$ becomes one with the smallest distance $r$ if we multiply everything by $\frac r2$, and one ball then has the volume $V_n\left(\frac r2\right)^n$, where $V_n$ is the volume of the unit ball.

:::atom geo.eight.linear-bound | One function for all packings (Cohn and Elkies)
Let $f : \mathbb R^n \to \mathbb R$ be continuous, with $|f(x)|$ and $|\hat f(x)|$ at most $C(1 + |x|)^{-n-1}$. Let $r > 0$. Suppose that $f(x) \le 0$ for all $x$ with $|x| \ge r$, that $\hat f$ is real and nowhere negative, and that $\hat f(0) > 0$. Then every packing of equal balls in $\mathbb R^n$ has at most the density

$$V_n\left(\frac r2\right)^n \frac{f(0)}{\hat f(0)} .$$
:::

It says *every* packing, and we have looked only at those that repeat themselves. But these come as near as one likes to all the others. [Cut a large cube out of a packing, keep the balls that lie inside, and repeat the cube.][^cut] The balls that are lost stand at the walls, and in a large cube they are few compared with those inside.

[^cut]: One has to choose a cube in which the packing is about as dense as it is as a whole. [That there always is one](/atom/geo.eight.periodic) is an argument with a mean.

::drills bound

## The overlap of two balls

For cars the tent gave the best bound there is. What is the tent of the oranges? Two balls of the radius $\frac r2$ with the distance $|x|$ between their centres have [a common part][^lens], and its volume shall be $f(x)$. It is $0$ from the distance $r$ on.

[^lens]: ![lens]

Count as on the road. Let $n(t)$ be the number of balls around the point $t$, and let $B = f(0)$ be the volume of one ball. In one piece of the repeating packing, of the volume $D$, the integral of $n(t)^2$ is at least $\frac{(NB)^2}D$. Without overlaps it is $NB$. So

$$\frac{NB}D \le 1 .$$

The balls fill at most the whole space. That is true in every dimension, and nobody needed to be told. On the line it is also the best one can say. But in the plane discs fill at most [$0.9069\dots$](/atom/geo.packing.hexagonal) of it, and in eight dimensions the densest packing known fills [about a quarter][^quarter]. The overlap of two balls does not see the gaps.

[^quarter]: It is $\frac{\pi^4}{384} = 0.2536\dots$, and it belongs to the lattice $E_8$.

So we need functions that go on beyond the distance $r$, with negative values, and still have a transform that is nowhere negative. There are many, and for each of them the theorem gives a bound for all packings at once. In 2003 Henry Cohn and Noam Elkies let a computer search among them. In eight dimensions they came so near that the bound is at most $1.000001$ times as large as the density of $E_8$.

A number so close to the truth is hard to take for an accident. If there were a function that leaves nothing over, not even one part in a million, then nobody would ever find a denser packing in eight dimensions. In the plane one expects such a function too, and as far as we know in December 2026 nobody has it.

:::recall guess
This was your guess. We calculated the sum of $f$ over all pairs, where $f$ measures the overlap. What did yours measure?
:::

:::write ring-proof proof | Seven cars, with nothing in front of you
Prove that at most $L$ cars of the length $1$ stand on a ring road of the length $L \ge 2$ without overlapping, and use only the distances of the cars.
+++ hint
How long is the overlap of two cars with the distance $d$? Add this up over all pairs, a car with itself included.
+++ hint
How many pairs of cars stand above a place where $n(t)$ cars stand?
+++
Let $f(d) = \max(0, 1 - d)$. This is the overlap of two cars with the distance $d$, as $L \ge 2$. The sum of $f$ over all $N^2$ pairs is $N$ if no two different cars overlap. It is also $\int_0^L n(t)^2\,dt$, where $n(t)$ is the number of cars above $t$. Since $\int_0^L n(t)\,dt = N$, the mean of $n$ is $\frac NL$, and the mean of $n^2$ is at least $\left(\frac NL\right)^2$. So $\frac{N^2}L \le N$, and $N \le L$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To bound a number of things, find a sum over all pairs that can be counted in two ways. The number appears once in one count and as a square in the other.
- A sum over pairs of a single wave is a square. So a function whose shares are not negative has a sum that cannot be small.
- A proof that uses only distances holds for all arrangements at once, also for those that nobody has thought of.
- When a method gives only what one knew, ask what it leaves free. Here it was the values beyond the smallest distance.
:::

## Problems

:::write six proof | Six cars
Six cars of the length $1$ stand on the ring road of the length $6$ and do not overlap. Show with the sum over all pairs, and without going round, that every place of the road lies under a car, except perhaps for finitely many.
+++ hint
Where does the bound lose something? Look at the mean of $(n(t) - 1)^2$.
+++
The sum is $6$, so $\int_0^6 n(t)^2\,dt = 6$. Also $\int_0^6 n(t)\,dt = 6$. So $\int_0^6 (n(t) - 1)^2\,dt = 6 - 12 + 6 = 0$. The function $(n(t) - 1)^2$ is constant between the finitely many ends of the cars and nowhere negative. So it is $0$ there, and exactly one car stands above each such place.
:::

::problem x.geo.eight.line
