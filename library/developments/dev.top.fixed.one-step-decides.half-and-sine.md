---
id: dev.top.fixed.one-step-decides.half-and-sine
title: What can one still see of a motion if the points may be renamed at will, but continuously?
status: draft
commission: the reading "names-on-the-line" of the inquiry "fixed" in docs/proposals/levels
checks: dev.top.fixed.one-step-decides.half-and-sine/checks/
mathematics: dev.top.fixed.one-step-decides.half-and-sine/mathematics.yaml
assumes: []
raised: 2026-12-30
mathematics-changed: yes
---

Halve a number again and again: from $1$ it falls to zero like $2^{-n}$, and after a hundred steps it is smaller than $10^{-30}$. Press the sine key again and again: from $1$ the number falls to zero [like $\sqrt{3/n}$](/read/dev.top.fixed.slow.hundred-times-as-many), and after a hundred steps it is still about $0.17$.

[Two motions are the same, up to the names of the points](/read/dev.top.orbits.map-of-systems.shadow-of-a-circle), if a homeomorphism $h$ translates one into the other: first step and then rename is the same as first rename and then step,
$$h(f(x)) = g(h(x)) .$$

:::write guess line
Can the sine key and halving, both on the numbers from $0$ to $1$, be the same motion under other names?
:::

## Try to write the dictionary

Suppose that there is such a dictionary $h$, with $f = \sin$ and $g(x) = \frac x2$. We want it to be increasing, with $h(0) = 0$ and $h(1) = 1$. What must $h(\sin 1)$ be?
$$h(\sin 1) = \tfrac12h(1) = \tfrac12 .$$
And $h(\sin\sin 1) = \frac14$, and so on. The orbit of $1$ on one side is translated into the orbit of $1$ on the other. But what about the numbers between $\sin 1 \approx 0.841$ and $1$? What must $h(0.9)$ be?

:::pause free
What does the equation $h(f(x)) = g(h(x))$ say about $h(0.9)$? Is there any condition?
+++
It says what $h(\sin 0.9)$ is, once $h(0.9)$ is chosen: half of it. The number $0.9$ itself is the sine of no number of the interval, since it lies between $\sin 1$ and $1$. So the equation prescribes nothing for $h(0.9)$. Only the order does: as $h$ increases, $h(0.9)$ lies between $h(\sin 1) = \frac12$ and $h(1) = 1$. Each value strictly between them can occur, as we shall see.
:::

So here we are free. Choose any strictly increasing bijection $h_0$ from $[\sin 1, 1]$ onto $[\frac12, 1]$, for example two straight pieces that meet at the name you want for $0.9$. Then everything else is forced. A number between $\sin\sin 1$ and $\sin 1$ is $\sin x$ for one $x$ of the first piece, and its name must be $\frac12h_0(x)$. The next piece gets the names $\frac14h_0(x)$, and so on. [Stair by stair the dictionary is carried down to $0$][^stairs].

[^stairs]: ![stairs]
  Each stair on the left goes to the stair with the same number on the right. On the first stair the names are chosen, on all others they are forced.

::live top-fixed/stairs

It may look like cheating. We have not found any connection between the sine and halving. We have only said: the names on the first stair are chosen, and each point of a lower stair gets half the name of the one point that the sine carries to it. But that is all the equation asks for.

:::write carry proof | It works
Let $a_n$ be the points of the orbit of $1$ under the sine. Let $h$ be defined by $h(0) = 0$ and $h(\sin^n(x)) = 2^{-n}h_0(x)$ for $a_1 < x \le 1$, where $\sin^n$ means $n$ presses. Show that $h$ is defined for each number from $0$ to $1$, increasing, continuous, and satisfies $h(\sin x) = \frac12h(x)$.
+++ hint
Why do the stairs $(a_{n+1}, a_n]$ fill everything except $0$? For continuity: can an increasing function that takes all values have a jump?
+++
The sine is increasing on this interval, with $0 < \sin x < x$ for $x > 0$. So the $a_n$ fall, and their limit is a number that the sine keeps, that is, $0$. So each $x > 0$ lies in exactly one stair $(a_{n+1}, a_n]$. The function $\sin^n$ maps the first stair $(a_1, 1]$ one to one and increasingly onto this one. So $h$ is defined everywhere.

On the stair $(a_{n+1}, a_n]$, which is reached from the first one by $n$ presses, $h$ increases strictly from $2^{-n-1}$ (not included) to $2^{-n}$. As the stairs lie in the same order on both sides, $h$ is increasing, and it takes each value from $0$ to $1$ once. An increasing function without a gap in its values has no jump. So it is continuous, and the inverse too.

If $x = \sin^n(z)$ with $z$ in the first stair, then $h(\sin x) = 2^{-n-1}h_0(z) = \frac12h(x)$.
:::

Where did we use that it is the sine? Only here: it is continuous and strictly increasing, it keeps $0$, and it moves every other point nearer to $0$.

:::atom top.fixed.one-step-decides | One stair decides everything
Let $a, b > 0$, and let $f : [0, a] \to [0, a]$ and $g : [0, b] \to [0, b]$ be continuous and strictly increasing with $f(0) = 0$, $g(0) = 0$, and $f(x) < x$, $g(x) < x$ for all other $x$. Let $h_0$ be an increasing bijection from $[f(a), a]$ to $[g(b), b]$. There is exactly one increasing bijection $h : [0, a] \to [0, b]$ that agrees with $h_0$ on $[f(a), a]$ and satisfies
$$h(f(x)) = g(h(x)) \qquad\text{for all } x .$$
Both $h$ and its inverse are continuous. So $f$ and $g$ are conjugate.
:::

:::recall guess
This was your guess about the sine and halving. Compare:
:::

Yes, they are the same motion under other names, and there are even infinitely many dictionaries. A continuous change of names does not see how fast a motion comes to rest. For steps like these it sees only that the motion comes to rest.

::drills stairs

## Seven kinds

So how much does it see? Take the simplest maps of the whole line, $x \mapsto \lambda x$. Are $\frac12$ and $\frac13$ the same?

:::pause power
Look for a dictionary of the form $h(x) = x^\alpha$ for $x \ge 0$, and in the mirror for $x < 0$. Which $\alpha$ turns $\frac x2$ into $\frac x3$?
+++
$h\bigl(\frac x2\bigr) = \bigl(\frac12\bigr)^\alpha h(x)$. So one needs $2^\alpha = 3$, that is, $\alpha = \frac{\ln 3}{\ln 2} \approx 1.585$. This $h$ is continuous and increasing and has a continuous inverse.
:::

In this way all $\lambda$ between $0$ and $1$ give the same motion. What can never be translated into each other? A motion that comes in and one that goes out. A motion that stays on its side of $0$ and one that jumps from side to side. And the special numbers: $0$ sends everything to one point, $1$ moves nothing, and $-1$ comes back after two steps. This makes *seven kinds* of multiplication, and no more, as the last problem shows.

Outside the three special numbers $\lambda$ itself has disappeared. One still sees its sign and whether $|\lambda|$ is less or greater than $1$.

::drills kinds

## When the number comes back

The dictionary with $\alpha = \log_2 3 \approx 1.585$ has the slope $0$ at the point $0$. The one with the exponent $\frac1\alpha$ that leads back has a vertical tangent there. Is this by accident?

:::write chain proof | A slope other than zero keeps the number
Let $h(f(x)) = g(h(x))$ near $0$, with $f(0) = g(0) = h(0) = 0$. Suppose that $f$, $g$ and $h$ have derivatives at $0$, and that $h'(0) \ne 0$. Show that $f'(0) = g'(0)$. What becomes of this in $\mathbb R^n$?
+++ hint
Differentiate both sides at $0$.
+++
By the chain rule the derivatives of both sides at $0$ are $h'(0)f'(0)$ and $g'(0)h'(0)$. They are equal, and one may divide by $h'(0)$.

In $\mathbb R^n$ the derivatives are matrices, and one gets $H\,DF(0) = DG(0)\,H$ with $H = Dh(0)$. If $H$ is invertible, then $DG(0) = H\,DF(0)\,H^{-1}$. The two matrices need not be equal, but they are similar. So they have the same eigenvalues.
:::

:::atom top.fixed.derivative-kept | An invertible derivative keeps the eigenvalues
Let $F$ and $G$ be maps of $\mathbb R^n$ to itself that fix $0$ and are differentiable at $0$. Let $h(F(x)) = G(h(x))$ for all $x$ near $0$, where $h(0) = 0$ and $h$ is differentiable at $0$ with an invertible derivative $H$. Then $DG(0) = H\,DF(0)\,H^{-1}$, and $DF(0)$ and $DG(0)$ have the same eigenvalues with the same multiplicities.
:::

For the sine and halving the numbers at $0$ are $1$ and $\frac12$. So *none* of the infinitely many dictionaries has a slope other than $0$ at the point $0$. It could still have no slope there at all. But the stairs show more: all of them start out flat, and the dictionaries that lead back start out vertically.

:::pause how-flat
You know how the two orbits fall. About how large is $h(x)$ for a small $x$, for a dictionary from the sine to halving?
+++
A dictionary sends the only fixed point $0$ to $0$. So it increases, and $h(1) = 1$. After $n$ presses one is at $a_n$, and the name is $2^{-n}$. For $a_{n+1} < x \le a_n$ the name $h(x)$ lies between $2^{-n-1}$ and $2^{-n}$. Since $n\,a_n^2 \to 3$, the exponent $-\log_2 h(x)$ divided by $\frac3{x^2}$ tends to $1$ for $x \to 0$. For $x = 0.1$ this exponent lies between $294$ and $295$. (The value $h(x)$ itself is not close to $2^{-3/x^2}$. Only the exponents are, in proportion.)

Such a function is flatter at $0$ than every power. For on this stair $\frac{h(x)}{x^k} \le \frac{2^{-n}}{a_{n+1}^k}$ for every $k \ge 0$, and this tends to $0$, because $a_{n+1}$ falls only like $\sqrt{3/n}$. With $k = 1$ this says $h'(0) = 0$. And for the way back $\frac x{h(x)} \to \infty$.
:::

*The coarser the changes that one allows, the less one sees.* Of the multiplications of the line, continuous names see only seven kinds. Names with an invertible derivative at the fixed point see the eigenvalues. This is not a defect of the coarse view. What it still sees does not depend on any measuring.

::drills smooth

What is left open is the other half of the question. The sine near $0$ is not the same as its own linear part $x \mapsto x$, which moves nothing. [When is a map the same as its linear part?](/read/dev.top.hyperbolic-dynamics.hartman.four-is-two-squared)

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Take two intervals $[0, a]$ and $[0, b]$ with $a, b > 0$, each with a continuous and strictly increasing step into itself that keeps $0$ and moves every other point down. To write a dictionary between them, choose the names on the first stair. The rest is forced.
- So two such steps are always the same up to names, however different their speeds.
- A dictionary with an invertible derivative at the fixed point keeps the eigenvalues there.
- What one sees depends on which changes of names one allows.
:::

## Problems

:::write explicit proof | A dictionary in one line
Let $f(x) = \frac x{1 + x}$ and $g(x) = \frac x2$ on $[0, 1]$, where $g$ is used on $[0, 1]$ too. Find a dictionary $h$ with $h(f(x)) = g(h(x))$ by a formula.
+++ hint
In the ruler $u = \frac1x$ the step $f$ becomes $u \mapsto u + 1$. How does one turn adding into halving?
+++
$\frac1{f(x)} = \frac1x + 1$. So $h(x) = 2^{1 - 1/x}$ for $x > 0$ and $h(0) = 0$ satisfies $h(f(x)) = 2^{1 - 1/x - 1} = \frac12h(x)$ and $h(1) = 1$. It increases, and $2^{1 - 1/x} \to 0$ for $x \to 0$, so it is continuous, a bijection of $[0, 1]$, and so is its inverse. Its slope at $0$ is $0$: with $t = \frac1x$ we have $\frac{h(x)}x = 2t\,2^{-t} \to 0$ for $x \to 0$. A slope other than $0$ was impossible, since the multipliers $1$ and $\frac12$ differ.
:::

:::write self proof | Translate a motion into itself
Find all increasing bijections $h$ of $[0, \infty)$ with $h\bigl(\frac x2\bigr) = \frac12h(x)$ that are differentiable at $0$. Are there others that are only continuous?
+++ hint
Look at $\frac{h(x)}x$ along the sequence $x, \frac x2, \frac x4, \dots$
+++
Let $q(x) = \frac{h(x)}x$ for $x > 0$. Then $q\bigl(\frac x2\bigr) = q(x)$, so $q(x) = q(2^{-n}x)$ for all $n$. If $h$ has the slope $c$ at $0$, the right side tends to $c$. So $q(x) = c$ for all $x$, and $h(x) = cx$. As $h$ is a bijection and increases, $c > 0$. These all work.

Yes, there are others. Choose on the stair $[\frac12, 1]$ any increasing bijection $h_0$ of this stair to itself, and put $h(2^kx) = 2^kh_0(x)$ for all integers $k$, and $h(0) = 0$. For example let $h_0$ consist of two straight pieces, with a name $h_0(\frac34) \ne \frac34$ between $\frac12$ and $1$. Then $\frac{h(x)}x$ is not the same at $\frac34$ and at $1$, so $h$ is not linear, and it has no derivative at $0$. One condition at a single point excludes all of these.
:::

:::write outside proof | Going out
Let $f$ be continuous and strictly increasing on $[0, \infty)$ with $f(0) = 0$, $f(x) > x$ for $x > 0$, and no upper bound for its values. Show that $f$ is conjugate to $x \mapsto 2x$ on $[0, \infty)$.
+++ hint
Which stairs are there now? They go in both directions.
+++
$f$ is a bijection of $[0, \infty)$. Let $a_n = f^n(1)$ for all integers $n$, where $f^{-1}$ is the inverse. The $a_n$ increase with $n$. A finite limit for $n \to \infty$, or a positive one for $n \to -\infty$, would be a positive fixed point, and there is none, since $f(x) > x$ for $x > 0$. So the stairs $[a_n, a_{n+1})$ fill $(0, \infty)$. Choose an increasing bijection $h_0$ from $[1, a_1]$ to $[1, 2]$ and put $h(f^n(x)) = 2^nh_0(x)$ for $1 \le x < a_1$, $h(0) = 0$. As before, $h$ is an increasing bijection of $[0, \infty)$, hence continuous in both directions, and $h(f(x)) = 2h(x)$.
:::

::problem x.top.fixed.seven-kinds
