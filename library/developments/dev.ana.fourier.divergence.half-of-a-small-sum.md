---
id: dev.ana.fourier.divergence.half-of-a-small-sum
title: What can go wrong?
status: draft
commission: the reading "what-can-go-wrong" of the inquiry "fourier-converge" in docs/proposals/levels, issue 1634, by the rules of docs/commissions/first-readings/README.md
checks: dev.ana.fourier.divergence.half-of-a-small-sum/checks/
mathematics: dev.ana.fourier.divergence.half-of-a-small-sum/mathematics.yaml
assumes: []
raised: 2026-12-27
mathematics-changed: yes
---

Let $e_n(x) = e^{2\pi inx}$. Take the sum

$$\begin{aligned}&\frac{e_{-1}}1 + \frac{e_{-2}}2 + \dots + \frac{e_{-n}}n\\&\qquad- \frac{e_1}1 - \frac{e_2}2 - \dots - \frac{e_n}n .\end{aligned}$$

It is never large. Its size is at most $2\pi$, at every place $x$ and [for every $n$][^sines]. Now take away the second line. At $x = 0$ there remains

$$1 + \frac12 + \frac13 + \dots + \frac1n ,$$

and this [passes every bound](/read/dev.ana.series.blocks.over-the-edge) if $n$ grows. So a small function can have a large half.

[^sines]: The terms with $k$ and $-k$ together make $-2i\frac{\sin2\pi kx}k$. The sums of $\frac{\sin2\pi kx}k$ stay between $-\pi$ and $\pi$. [We have seen why](/read/dev.ana.fourier.gibbs.getting-worse): beside a jump they rise only a little above their limit.

:::write guess line
A partial sum $S_Nf$ is a piece of $f$, too: one keeps the slow waves and drops the fast ones. For a continuous function $f$, can the numbers $S_Nf(0)$ with $N = 0, 1, 2, \dots$ be unbounded? What does the example suggest, and what is missing?
:::

## Move the cut

The partial sum cuts at $N$ and at $-N$. It keeps what lies in the middle. In our example the harmful cut lies between the negative and the positive frequencies, at $0$. No partial sum cuts there.

:::pause
How can one move all frequencies, without changing the size of the function at any place?
+++
Multiply by a wave. The product of $e_k$ with $e_{2n}$ is $e_{2n + k}$, and $|e_{2n}(x)| = 1$ everywhere. So the frequencies from $-n$ to $n$ become [the frequencies from $n$ to $3n$][^blocks], and the cut now lies at $2n$.
:::

[^blocks]: ![blocks]
  The shares of $Q_6$, in the order of the frequencies. The partial sum $S_{12}$ keeps the part to the left of the dashed line.

So let

$$Q_n = \sum_{k = 1}^n\frac{e_{2n - k} - e_{2n + k}}k .$$

Then $|Q_n| \le 2\pi$ everywhere, and $Q_n(0) = 0$. The partial sum $S_{2n}Q_n$ keeps exactly the waves $e_{2n - k}$, and at $0$ it is $1 + \frac12 + \dots + \frac1n$. This is more than $\ln n$.

::live ana-fourier/cut

## One function for all

Each $Q_n$ is only a finite sum of waves. In the end its partial sums are $Q_n$ itself, and nothing goes wrong. We want *one* function for which the partial sums are large again and again. So take infinitely many of the $Q_n$ at once, made smaller so that the sum converges.

:::pause
Let $f = \sum_{j \ge 1}\frac1{j^2}Q_{n_j}$. Why is $f$ continuous, whatever the numbers $n_j$ are? How can one choose them so that in $S_{2n_j}f(0)$ the term with the number $j$ is large and the others do not disturb it?
+++
The terms are at most $\frac{2\pi}{j^2}$ in size, and the sum of these numbers is finite. So the series converges uniformly, and $f$ is continuous.

Now look at $S_{2n_j}f(0)$. The term with the number $j$ gives more than $\frac{\ln n_j}{j^2}$. This passes every bound if $\ln n_j$ grows faster than $j^2$. And let the blocks of frequencies from $n_i$ to $3n_i$ not overlap. Then the cut at $2n_j$ meets only the block $j$. Every other block is dropped, or it is kept as a whole and gives $0$ at the place $0$.
:::

Both wishes come true if the $n_j$ grow fast enough, for example with $n_j = 2^{j^3}$.

:::atom ana.fourier.divergence | A continuous function with unbounded partial sums
There is a continuous function $f$ with the period $1$ for which the sequence $S_0f(0), S_1f(0), S_2f(0), \dots$ is not bounded. So the Fourier series of $f$ diverges at $0$.
:::

:::write function proof | Read it off
Show that $f = \sum_{j \ge 1}\frac1{j^2}Q_{n_j}$ with $n_j = 2^{j^3}$ has this property.
+++ hint
What do the blocks with $i < j$ contribute to $S_{2n_j}f(0)$? What do those with $i > j$?
+++
The next number satisfies $n_{j + 1} \ge 2^7n_j$. So for $i < j$ all frequencies of $Q_{n_i}$ are at most $3n_i < 2n_j$. The partial sum $S_{2n_j}$ keeps the whole block, and at $0$ it gives $\frac1{i^2}Q_{n_i}(0) = 0$. For $i > j$ all frequencies are at least $n_i > 2n_j$, and nothing is kept. As the series for $f$ converges uniformly, its shares are the sums of the shares of the terms. Hence

$$\begin{aligned}S_{2n_j}f(0) &= \frac1{j^2}\Bigl(1 + \frac12 + \dots + \frac1{n_j}\Bigr)\\&\ge \frac{\ln n_j}{j^2} = j\ln2 .\end{aligned}$$

This passes every bound.
:::

:::recall guess
Yes, they can, along a sequence of numbers $N$. In between these sums return to $0$ again and again: $S_{3n_j}f(0) = 0$, since every block is then kept as a whole or not at all. A small function may have a large half, and the half can be moved to a place where a partial sum cuts. To do it again and again one needs the freedom of infinitely many frequencies.
:::

It takes patience to see this function misbehave. For the value $10$ this estimate needs $j = 15$, and then $N = 2n_j$ is $2^{3376}$, a number with more than a thousand digits. No experiment would find this. Only a proof does.

::drills pieces

## Was it an accident?

The function was made for this purpose. Perhaps one only has to avoid such strange formulas. Let us look for the reason.

The partial sum at $0$ is [an average with a weight](/read/dev.ana.fourier.pointwise.far-half-changed),

$$\begin{aligned}S_Nf(0) &= \int_{-1/2}^{1/2}f(t)D_N(t)\,dt,\\D_N(t) &= \frac{\sin((2N + 1)\pi t)}{\sin\pi t} ,\end{aligned}$$

where $D_N(0) = 2N + 1$. Let $|f| \le 1$. How large can this be? The best choice would be $f = 1$ where $D_N$ is positive and $f = -1$ where it is negative. For $N \ge 1$ this function jumps, but one can make the jumps a little less steep, and one loses as little as one likes. So the least upper bound of $|S_Nf(0)|$ is

$$L_N = \int_{-1/2}^{1/2}|D_N(t)|\,dt .$$

:::pause
Use $|\sin\pi t| \le \pi|t|$ and put $s = (2N + 1)t$. What do you get for $L_N$?
+++
$$L_N \ge \frac2\pi\int_0^{N + 1/2}\frac{|\sin\pi s|}s\,ds .$$

Between $k - 1$ and $k$ we have $\frac1s \ge \frac1k$, and the area under $|\sin\pi s|$ is $\frac2\pi$. So

$$L_N \ge \frac4{\pi^2}\Bigl(1 + \frac12 + \dots + \frac1N\Bigr) ,$$

and there is the harmonic sum again.
:::

So for each $N$ there is a continuous function $f_N$ with $|f_N| \le 1$ and a large value of $S_Nf_N(0)$. The number $L_N$ is called the [*norm*](/read/dev.ana.operators.exponential.carousel) of the map $f \mapsto S_Nf(0)$: the least upper bound of its size on functions of the size at most $1$.

:::pause
Does this prove that there is one continuous $f$ for which all these values together are not bounded?
+++
Not yet. For each $N$ we have found *another* function. Perhaps every single function is harmless in the end. To find one $f$ that is bad for infinitely many $N$ one must put functions together. And one must take care that a later one does not repair the damage of an earlier one.
:::

This putting together can be done once and for all. It does not depend on waves.

:::atom ana.fourier.uniform-boundedness | Bounded at each vector, bounded together
Let $X$ be a [complete][^complete] normed space, and let $\mathcal T$ be a set of continuous linear maps from $X$ to normed spaces. If for every $x$ in $X$ the numbers $\|Tx\|$ with $T$ in $\mathcal T$ are bounded, then the norms $\|T\|$ with $T$ in $\mathcal T$ are bounded.
:::

[^complete]: Let there be, for every $\varepsilon > 0$, a place in the sequence after which any two members have a distance less than $\varepsilon$. In a complete space every such sequence has a limit in the space. [When is there nowhere to meet?](/read/dev.ana.near.nested.nowhere-to-meet) The continuous functions with the period $1$ and the norm $\max|f|$ are such a space.

:::write hump proof | A step for each map
Suppose that the norms are not bounded. Choose maps $T_1, T_2, \dots$ with $\|T_n\| \ge 4^n$. Construct an $x$ for which the numbers $\|T_nx\|$ are not bounded.
+++ hint
First show: in each ball with the radius $r$ around any point there is a point $x'$ with $\|T_nx'\| \ge \frac23r\|T_n\|$. Then go in steps of the lengths $\frac13, \frac19, \frac1{27}, \dots$
+++
Let $\|h\| \le r$ with $\|T_nh\| \ge \frac23r\|T_n\|$. Such an $h$ exists, by the definition of the norm. As $2T_nh = T_n(x + h) - T_n(x - h)$, one of the two points $x + h$ and $x - h$ has an image of the size at least $\|T_nh\|$.

Begin with $x_0 = 0$. Choose $x_n$ with $\|x_n - x_{n - 1}\| \le 3^{-n}$ and $\|T_nx_n\| \ge \frac23 \cdot 3^{-n}\|T_n\|$. As the steps have a finite sum and $X$ is complete, the $x_n$ have a limit $x$. All later steps together are at most $3^{-n - 1} + 3^{-n - 2} + \dots = \frac12 \cdot 3^{-n}$. So they cannot destroy what was reached:

$$\|T_nx\| \ge \Bigl(\frac23 - \frac12\Bigr)3^{-n}\|T_n\| \ge \frac16\Bigl(\frac43\Bigr)^n .$$
:::

Take for $X$ the continuous functions with the period $1$, and for $\mathcal T$ the maps $f \mapsto S_Nf(0)$. Their norms $L_N$ are not bounded. So there must be a continuous $f$ whose partial sums at $0$ are not bounded.

Now we have two proofs. The first one shows the function and the numbers $N$. The second one shows none, but it says *why*: the weights have an unbounded absolute integral. It works in the same way for every other method that gives the value at $0$ by an average with a continuous weight. If the absolute integrals of these weights are not bounded, the method fails for some continuous function. And for the partial sums the point $0$ is not special: a translation of the function gives the same norms at every other point. So it was no accident.

::proofs two-proofs

:::pause
The averages $\sigma_Nf(0)$ use the weight $F_N \ge 0$ with the integral $1$. What is the norm of $f \mapsto \sigma_Nf(0)$? Which theorem fits to this?
+++
It is $\int|F_N| = \int F_N = 1$ for every $N$. The norms are bounded, so from here no harm can come. This alone does not make the averages converge to $f(0)$, but indeed [the averages come back for every continuous function](/read/dev.ana.fourier.unique.invisible-to-powers).
:::

::drills norms

## What does not go wrong

So a continuous function may have a series that does not converge. Now ask the other way round. Let any numbers $c_n$ be given, and let the series of waves $\sum c_ne_n$ converge at every point $x$. Nobody has said that the $c_n$ are the shares of a function. There are such series that do not come from any continuous function:

$$\sum_{n = 1}^\infty\frac{\sin2\pi nx}{\sqrt n}$$

converges for every $x$, but the squares of the sizes of the shares of a continuous function [have a finite sum](/read/dev.ana.fourier.bessel.the-constant-stays), and here they would not.

Let two such series have the same sum at every point. Must they have the same coefficients? We cannot integrate to find the coefficients, since we only know convergence at each point. But the answer is good.

:::atom ana.fourier-pointwise.uniqueness | Cantor's theorem
Let $c_n$ be complex numbers for all whole numbers $n$, and let

$$\lim_{N \to \infty}\sum_{n = -N}^Nc_ne^{2\pi inx} = 0$$

for every real $x$. Then $c_n = 0$ for all $n$.
:::

The idea is Riemann's: if a series is too wild to be integrated, integrate each term *twice* first. The terms get the factor $-\frac1{4\pi^2n^2}$, and the new series

$$F(x) = \frac{c_0x^2}2 - \sum_{n \ne 0}\frac{c_n}{4\pi^2n^2}e^{2\pi inx}$$

converges uniformly, as soon as the $c_n$ are bounded. The old series should be the second derivative of $F$, and so $F'' = 0$ in a sense that has to be made exact.

:::pause
Suppose we already know that $F$ is a straight line, $F(x) = ax + b$. How does it follow that all $c_n$ are $0$?
+++
Then $\frac{c_0x^2}2 - ax - b$ is equal to $\sum\frac{c_n}{4\pi^2n^2}e_n(x)$ for all $x$. The right side has the period $1$ and is continuous, so it is bounded. The left side is only bounded if $c_0 = 0$ and $a = 0$. So the right side is the constant $-b$. As it converges uniformly, we may now integrate against $e_{-n}$, and this gives $\frac{c_n}{4\pi^2n^2} = 0$ for all $n \ne 0$.
:::

Two steps are left. That $F$ is a straight line follows from [second differences](/atom/ana.fourier-pointwise.second-differences) in the place of second derivatives. That the $c_n$ are bounded, even tend to $0$, follows from the convergence at every point. [This step](/atom/ana.fourier-pointwise.uniqueness.proof) needs one of [the theorems on limits of integrals](/read/dev.ana.measure.dominated.moving-block).

::drills unique

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A small sum can have large pieces. Whoever cuts something off must ask about the size of the piece.
- To make one object with infinitely many bad properties, put finite ones together, each much later than the one before.
- The norm of an average with a continuous weight is the integral of the absolute value of the weight. If these norms are not bounded, some continuous function has averages that are not bounded.
- If continuous linear maps on a complete space are bounded at each vector, their norms are bounded. So unbounded norms *prove* that a bad vector exists.
- If a series is too wild, integrate it twice.
:::

The bad function needed whole blocks of neighbouring frequencies. What if there are no neighbours? [What if most frequencies are missing?](/read/dev.ana.fourier.lacunary.weighing-with-powers-of-three)

## Problems

:::write slow proof | Not too fast either
Let $f$ be continuous with the period $1$.

1. Show that $L_N \le 3 + \ln N$ for $N \ge 1$.
2. Show that $\dfrac{S_Nf(0)}{\ln N} \to 0$ for $N \to \infty$.
3. Compare with the function $f = \sum_{j \ge 1}\frac1{j^2}Q_{n_j}$ from above: how large are $S_Nf(0)$ and $\ln N$ for $N = 2n_j$?
+++ hint
$|D_N|$ is at most $2N + 1$, and also at most $\frac1{2|t|}$ for $0 < |t| \le \frac12$. For the second part take a finite sum of waves that is close to $f$.
+++
1. Use the first bound for $|t| \le \frac1{2N + 1}$ and the second for the rest:

   $$\begin{aligned}L_N &\le 2 + 2\int_{1/(2N + 1)}^{1/2}\frac{dt}{2t}\\&= 2 + \ln\bigl(N + \tfrac12\bigr) .\end{aligned}$$

   As $N + \frac12 \le \frac32N$ and $\ln\frac32 < 1$, this is at most $3 + \ln N$.

2. Let $\varepsilon > 0$. There is a finite sum $p$ of waves with $|f - p| \le \varepsilon$ everywhere, for example an average $\sigma_Mf$. For large $N$ we have $S_Np = p$. So $|S_Nf(0)| \le |p(0)| + |S_N(f - p)(0)| \le |p(0)| + \varepsilon(3 + \ln N)$. Divide by $\ln N$. For large $N$ the result is less than $2\varepsilon$.
3. The harmonic sum up to $n$ is at most $1 + \ln n$, so $S_Nf(0)$ is between $j\ln2$ and $j\ln2 + \frac1{j^2}$. And $\ln N = (j^3 + 1)\ln2$. So here $S_Nf(0)$ grows like $\sqrt[3]{\ln N}$. With other weights and numbers $n_j$ one comes closer to $\ln N$. But one never reaches a fixed part of it.
:::

:::write rules proof | Rules for computing areas
To compute $I(f) = \int_0^1f(x)\,dx$ with a machine one takes values of $f$ at finitely many points and adds them with weights:

$$Q_n(f) = \sum_iw_{n,i}\,f(x_{n,i}) .$$

Let the $n$th rule be exact for all polynomials of degree at most $n$.

1. Show that the norm of $f \mapsto Q_n(f)$ on the continuous functions on $[0, 1]$ is $\sum_i|w_{n,i}|$, if the points of the rule are different.
2. Suppose that these norms are not bounded. Show that there is a continuous $f$ for which $Q_n(f)$ does not tend to $I(f)$.
3. Suppose that they are bounded. Show that $Q_n(f) \to I(f)$ for every continuous $f$. (You may use that polynomials come as near as one likes to every continuous function on $[0, 1]$.)
4. Suppose that all weights are positive. Which case holds?
+++ hint
For the third part compare $f$ with a polynomial $p$ and use $Q_n(p) = I(p)$.
+++
1. If $|f| \le 1$, then $|Q_n(f)| \le \sum|w_{n,i}|$. A continuous function that is $1$ or $-1$ at the finitely many points, with the sign of the weight, and stays between $-1$ and $1$, gives equality.
2. The continuous functions on $[0, 1]$ with the norm $\max|f|$ are a complete space. So if $Q_n(f)$ were bounded for each $f$, the norms would be bounded. Hence there is an $f$ for which $Q_n(f)$ is not bounded, and it has no limit at all.
3. Let the norms be at most $C$, and let $\varepsilon > 0$. Take a polynomial $p$ with $|f - p| \le \varepsilon$. For all $n$ from the degree of $p$ on we have $Q_n(p) = I(p)$. So

   $$\begin{aligned}|Q_n(f) - I(f)| &\le |Q_n(f - p)| + |I(p - f)|\\&\le (C + 1)\varepsilon .\end{aligned}$$

4. The second one. As the constant $1$ is computed exactly, $\sum w_{n,i} = 1$. If all weights are positive, this is the norm. So such rules work for every continuous function. Negative weights are the danger, here as for $D_N$.
:::
