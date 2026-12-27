---
id: dev.ana.ends.singular.hanging-chain
title: What do solutions do near a point where the equation breaks down?
status: draft
commission: the reading "what-near-singular-point" of the inquiry "two-ends" in docs/proposals/levels, written in the lane "c5" of issue 1645
checks: dev.ana.ends.singular.hanging-chain/checks/
mathematics: dev.ana.ends.singular.hanging-chain/mathematics.yaml
assumes: []
---

Hold a thin chain at its upper end, a necklace for instance, and let it hang. Move your hand a little to and fro. In one rhythm the whole chain swings, much like a pendulum. In a rhythm more than twice as fast there is a [still point][^swings] in its lower part, and the end whips about.

[^swings]: ![swings]
  The first three ways to swing, each with its thread and small weight. Threads and chain are drawn to the same scale.

Now hang a small weight on a thread, and make the thread so long that the weight swings just as fast as the chain. For the first rhythm the thread must have $0.692$ of the length of the chain. For the second rhythm it has $0.131$, for the third $0.053$, for the fourth $0.029$, and so on without end. Put all these threads one after the other. Together they are *exactly as long as the chain*.

:::write guess line
A rope that is held at both ends has only certain tones, for a shape that starts well at one end must also arrive well at the other. The lower end of the chain is not held at all. What could decide its tones?
:::

## No pull at the end

Let the chain have length $1$, and let $x$ be the height above its lower end. The pull at $x$ is the weight of what hangs below, so it grows like $x$. For a small sideways swing $u(x)\cos\omega t$ we get [the equation of the rope][^rope] with the pull $p(x) = x$:

$$\begin{gathered} -(xu')' = \lambda u \quad (0 < x \le 1), \\ u(1) = 0 . \end{gathered}$$

[^rope]: For a rope with the pull $p$ and the mass per length $w$ it is $-(pu')' = \omega^2wu$. Divide by the weight per length, which is $gw$. For a chain of length $\ell$ whose heights are measured in parts of $\ell$ this gives $\lambda = \frac{\ell\omega^2}g$. [Which tones does an uneven string have?](/read/dev.ana.ends.tones.half-turns)

At $x = 0$ the pull is $0$, and there the equation breaks down. Write it as $xu'' + u' + \lambda u = 0$: the factor in front of $u''$ disappears. All we knew about ropes was for pulls that are positive everywhere, the ends included.

Could we nail the lower end down all the same? Give the rope a small pull $\varepsilon$ at the bottom, so that $p = \varepsilon + x$, and move the nail sideways by $1$. At rest $(\varepsilon + x)u'$ is constant. So the shape that is $1$ at the bottom and $0$ at the top is

$$1 - \frac{\ln(1 + x/\varepsilon)}{\ln(1 + 1/\varepsilon)} .$$

:::pause
Take $\varepsilon = 10^{-6}$. How far does the place $x = \frac1{100}$, very near to the nail, follow it?
+++
$1 - \frac{\ln10001}{\ln1000001} = 1 - \frac{9.2104}{13.8155} \approx \frac13$. A hundredth of the length away, only a third of the move is left. And for smaller $\varepsilon$ it is even less, since at every fixed $x > 0$ the quotient tends to $1$.
:::

[The nail loses its hold][^nail]. In the limit the chain does not feel what is done to its last point. So a condition $u(0) = 0$ cannot be the right one. What does the equation itself say near $0$?

[^nail]: ![nail]
  The rope at rest when the nail at the bottom, on the left, is moved by $1$: for $\varepsilon = 10^{-1}$, $10^{-3}$ and $10^{-6}$.

## Looking for two series

Try a power series, $u = a_0 + a_1x + a_2x^2 + \cdots$ There should be two free numbers, as in every equation of second order.

:::pause
Put the series into $(xu')' + \lambda u = 0$ and compare the coefficients of $x^n$. Which numbers may you choose?
+++
$xu' = \sum na_nx^n$, so $(xu')'$ has the coefficient $(n + 1)^2a_{n + 1}$ at $x^n$. So

$$(n + 1)^2\,a_{n + 1} = -\lambda\,a_n .$$

Only $a_0$ is free. It fixes $a_1 = -\lambda a_0$, then $a_2 = \frac{\lambda^2}4a_0$, and all the others.
:::

With $a_0 = 1$ we get $a_n = \frac{(-\lambda)^n}{(n!)^2}$. So everything is [one single function][^bessel]

$$B(z) = 1 - z + \frac{z^2}{(2!)^2} - \frac{z^3}{(3!)^2} + \cdots,$$

:::aloud
$(n!)^2$ | n factorial, squared
$B(\lambda x)$ | B of lambda x
:::

and the solution is $B(\lambda x)$. The series converges for every $z$, for the factorials win against every power. But it is one solution, and there must be two. Where is the other one?

[^bessel]: In other books you find it as $B(z) = J_0(2\sqrt z)$, with the function $J_0$ of Bessel. Daniel Bernoulli treated the hanging chain in the volume of the Academy in St Petersburg for the years 1732 and 1733, printed in 1738.

We have a tool for that. Two solutions $u$ and $y$ of one equation [exchange a constant][^exchange]: here $x\,(yu' - y'u) = k$ for all $x > 0$.

[^exchange]: The slope of $y\,(xu') - u\,(xy')$ is $y\,(xu')' - u\,(xy')' = -\lambda yu + \lambda uy = 0$. [What does a push at one place do everywhere?](/read/dev.ana.ends.green.two-places)

:::pause
Let $y = B(\lambda x)$, which is close to $1$ near $x = 0$. Divide by $y^2$. What is the slope of $\frac uy$, and what does it say about $u$ if $k \ne 0$?
+++
$\left(\dfrac uy\right)' = \dfrac{yu' - y'u}{y^2} = \dfrac k{x\,y^2}$. Near $0$ this is close to $\frac kx$. So $\frac uy$ behaves like $k\ln x$, and it grows beyond all bounds for $x \to 0$.
:::

There it is. The other solution contains [a logarithm][^log], and no power series has one. So we could not find it by looking for series.

[^log]: One can write it as $B(\lambda x)\ln x$ plus a power series. A problem below finds this series.

For the chain this decides everything. The end of a chain does not fly off to infinity. *That the shape stays bounded is the second condition*, and it leaves one shape up to a factor, just as a held end does.

::drills one

## The tones of the chain

So start at the lower end with the only bounded shape, $B(\lambda x)$, and see whether it arrives at the hand with the value $0$. It does if $B(\lambda) = 0$.

:::atom ana.ends.chain | The tones of a hanging chain
There is a bounded solution $u \ne 0$ of $-(xu')' = \lambda u$ with $u(1) = 0$ exactly if $B(\lambda) = 0$. The zeros of $B$ are real and positive and form a sequence $\mu_1 < \mu_2 < \cdots$ that tends to $\infty$.

The shape $u_n(x) = B(\mu_nx)$ has exactly $n - 1$ still points between the ends. The shapes are perpendicular to each other, and every shape is a mixture of them, in the mean.

And $\displaystyle\sum_n\frac1{\mu_n} = 1$.
:::

The first zeros are $1.446$, $7.618$, $18.72$ and $34.76$. All shapes are [one and the same curve][^curve], stretched more and more. So the still points come for free: $B(\mu_nx) = 0$ says that $\mu_nx$ is one of the earlier zeros.

[^curve]: ![curve]
  The function $B$ from $0$ to $36$. To get the shape of the $n$-th tone, cut the curve off at its $n$-th zero. The left end is the lower end of the chain.

:::pause
At what height is the still point of the second tone? Is it in the lower part, as with the necklace?
+++
At $\frac{\mu_1}{\mu_2} = \frac{1.446}{7.618} \approx 0.19$ of the length above the lower end. Yes.
:::

Why are there enough of these tones? For a rope the reason was the function $G(x, s)$, which tells how far $x$ gives way when one pushes at $s$, and here [it is the same][^same]. Without a swing the shapes are $\alpha + \beta\ln x$. The one that fits the lower end is $1$, for it is bounded. The one that fits the hand is $-\ln x$. So

$$G(x, s) = -\ln\max(x, s) .$$

[^same]: Integration against $G$ is a compact operator that is its own adjoint, for $\iint G^2$ is finite. The bounded shapes with $u(1) = 0$ are exactly what it produces from loads. [All steps](/atom/ana.ends.chain.proof), and the idea in [Is every shape a mixture of tones?](/read/dev.ana.ends.basis.turned-round)

:::pause
For the rope, the sum of the reciprocals of all tones is the integral of $G(x, x)$. What does this give here?
+++
$G(x, x) = -\ln x$, and $\int_0^1(-\ln x)\,dx = 1$. The diagonal is not bounded any more, so this needs [a proof of its own][^own], but the result is right.
:::

[^own]: Write $G(x, s) = \int_0^1k(x, t)\,k(s, t)\,dt$ with $k(x, t) = \frac1{\sqrt t}$ for $t > x$ and $0$ else. Then the sum is $\iint k^2$ ([Hilbert and Schmidt](/atom/ana.fredholm.hilbert-schmidt)), and this is $\int_0^1\frac1t \cdot t\,dt = 1$.

And the threads? A small weight on a thread of length $L$ swings with $\omega^2 = \frac gL$. The chain of length $\ell$ has $\omega^2 = \frac{g\mu_n}\ell$. So the thread has the length $\frac\ell{\mu_n}$, and all threads together have the length $\ell$.

:::recall guess
That the shape stays bounded. Near the lower end one of the two solutions grows like a logarithm, and a chain cannot do that. This is one condition, and it works like a held end.
:::

You can [test it at home][^test] with a necklace and a thread that has $0.69$ of its length.

[^test]: We have not done it. The chain should be thin, the swing small, and the hand almost still. For a chain of $60$ cm the thread has $41.5$ cm.

::drills chain

## A mild breakdown

How special is this? In $xu'' + u' + \lambda u = 0$ the factor $x$ disappears at $0$. Multiply by $x$. We get an equation of the form

$$x^2u'' + x\,b(x)\,u' + c(x)\,u = 0,$$

:::aloud
$u''$ | u double prime
$x^r$ | x to the r
:::

where $b$ and $c$ are power series. For the chain $b = 1$ and $c = \lambda x$. This is the mild way to break down. The powers $x^2$ and $x$ just make up for what is lost when one takes slopes: each of $x^2u''$, $xu'$ and $u$ turns a power $x^r$ into a multiple of $x^r$.

:::pause
Put in $u = x^r(1 + a_1x + a_2x^2 + \cdots)$ and look only at the lowest power, $x^r$. Which $r$ are possible? What are they for the chain?
+++
The factor of $x^r$ is $I(r) = r(r - 1) + b(0)\,r + c(0)$, and it must be $0$. For the chain $I(r) = r(r - 1) + r = r^2$. So $r = 0$ is a double root.
:::

So there are at most two starting powers, the roots $r_1$ and $r_2$ of $I$. Then each further power $x^{r + n}$ gives one equation, and in it stands $I(r + n)\,a_n$ plus things that are known already. As long as $I(r + n) \ne 0$, one can go on.

:::atom ana.ends.power-series | Near a point where the equation breaks down mildly
(Frobenius) Let the series $b$ and $c$ converge for $|x| < R$, and let $r_1, r_2$ be the roots of $I$, with $r_1$ the one [with the larger real part][^real].

There is a solution $u_1 = x^{r_1}(1 + a_1x + a_2x^2 + \cdots)$ on $(0, R)$, and its series converges for $|x| < R$.

If $r_1 - r_2$ is not a whole number, there is a second solution of the same kind with $r_2$. If it is a whole number, there is a second solution

$$K\,u_1\ln x + x^{r_2}(d_0 + d_1x + \cdots) .$$

For $r_1 = r_2$ the number $K$ is not $0$.
:::

[^real]: The roots may be complex. For $x > 0$ one puts $x^r = e^{r\ln x}$.

Why does the series converge? Look at the divisor. To find $a_n$ one divides by $I(r + n)$, and this [grows like $n^2$][^divisor]. On the other side one has the earlier coefficients with factors that grow at most like $n$. That is a gain, and it is enough to keep the $a_n$ under control.

[^divisor]: Take $\varrho < R$. Then the numbers $|a_n|\varrho^n$ grow at most like a power of $n$, and so $\sum a_nx^n$ converges for $|x| < \varrho$. [All steps](/atom/ana.ends.power-series.proof)

And the logarithm need not appear when the difference is a whole number and not $0$. The equation $x^2u'' + 2xu' + x^2u = 0$ has $I(r) = r(r + 1)$, with the roots $0$ and $-1$. Its solutions are $\frac{\sin x}x$ and $\frac{\cos x}x$. No logarithm there.

::drills powers

## A violent breakdown

Whenever one has a recursion, one has a series. Is it then a solution? One might hope so:

:::atom ana.ends.false-formal | Not true
*If the coefficients of a power series fit an equation $A\,u'' + B\,u' + C\,u = 0$ with polynomials $A \ne 0$, $B$, $C$, one after the other, then the series converges for some $x \ne 0$.*
:::

Euler looked at the series with the factorials:

$$1 + x + 2x^2 + 6x^3 + \cdots = \sum n!\,x^n .$$

:::pause
Put $\sum a_nx^n$ into $x^2u'' + (3x - 1)u' + u = 0$. What is the recursion? And for which $x$ does the series converge?
+++
The coefficient of $x^n$ is $n(n - 1)a_n + 3na_n + a_n - (n + 1)a_{n + 1} = (n + 1)^2a_n - (n + 1)a_{n + 1}$. So $a_{n + 1} = (n + 1)\,a_n$, and $a_n = n!\,a_0$. For $x \ne 0$ the terms $n!\,x^n$ do not even tend to $0$. The series converges only for $x = 0$.
:::

What is different? Divide $3x - 1$ by $x$ to compare with the mild form: $b(x) = 3 - \frac1x$ is not a power series. The term $-u'$ is too strong near $0$. And now see what it does to the divisor. To find $a_{n + 1}$ one divides by $n + 1$ only, and on the other side stands $(n + 1)^2$. The gain has become a loss. In the mild case the divisor wins, in the violent case it loses.

Every coefficient is right, and yet there is no function for them to belong to, at least not as the sum of the series. The strange thing is that for small $x > 0$ the first few terms are still [very useful][^useful].

[^useful]: That is a story of its own. It belongs to the question what a series can tell that converges nowhere.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Where the factor in front of $u''$ disappears, one can no longer choose value and slope. Ask the equation which powers of $x$ are possible.
- One solution is a power times a series. The second one comes from the constant that two solutions exchange, and it often has a logarithm.
- At such an end one need not hold anything. That the shape stays bounded can be the condition, and then tones and mixtures come as before.
- A recursion gives coefficients, not yet a function. Look at the divisor: if it grows faster than what it divides, the series converges.
:::

:::write proof proof | From memory
Find the power series $y$ with $(xy')' + \lambda y = 0$ and $y(0) = 1$. Then let $u$ be another solution for $x > 0$, not a multiple of $y$. Show that $|u(x)| \to \infty$ for $x \to 0$.
+++ hint
What is the slope of $x\,(yu' - y'u)$? Then look at $\frac uy$.
+++
The coefficients satisfy $(n + 1)^2a_{n + 1} = -\lambda a_n$, so $y = \sum\frac{(-\lambda x)^n}{(n!)^2}$, which converges for all $x$. The slope of $x\,(yu' - y'u)$ is $y\,(xu')' - u\,(xy')' = 0$. So this is a constant $k$. Near $0$ we have $y \ne 0$ and $\left(\frac uy\right)' = \frac k{xy^2}$. If $k = 0$, then $u$ is a multiple of $y$ near $0$, and so everywhere on $x > 0$, because value and slope at one point $x > 0$ fix a solution. So $k \ne 0$. As $y^2 \to 1$, we have $\frac1{y^2} \ge \frac12$ for $0 < x \le \delta$. So from $x$ to $\delta$ the quotient $\frac uy$ changes by at least $\frac{|k|}2\ln\frac\delta x$ in absolute value, and this tends to $\infty$. As $y \to 1$, also $|u| \to \infty$. (Here $\lambda$ and $u$ are real. For complex ones use $\frac1{y^2} = 1 + O(x)$.)
:::

## Problems

::problem x.ana.ends.harmonic-numbers

:::write irrational proof | A number from the chain
The function of the chain has at the point $-1$ the value $B(-1) = 1 + \frac1{(1!)^2} + \frac1{(2!)^2} + \frac1{(3!)^2} + \cdots \approx 2.2796$. Show that this number is irrational.
+++ hint
Suppose it is $\frac pq$ with whole numbers $p$ and $q \ge 1$. Multiply by $(q!)^2$. Which terms become whole numbers, and how large is the rest?
+++
Suppose that $B(-1) = \frac pq$. Then $(q!)^2B(-1)$ is a whole number, and so are the products of $(q!)^2$ with the terms $\frac1{(n!)^2}$ for $n \le q$. So the rest $R = \sum_{n > q}\left(\frac{q!}{n!}\right)^2$ is a whole number too. It is positive. For $n = q + j$ we have $\frac{q!}{n!} \le \frac1{(q + 1)^j} \le \frac1{2^j}$. So $R \le \frac14 + \frac1{16} + \frac1{64} + \cdots = \frac13$. But no whole number $R$ satisfies $0 < R \le \frac13$. This is a contradiction.
:::
