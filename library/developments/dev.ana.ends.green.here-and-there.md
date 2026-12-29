---
id: dev.ana.ends.green.here-and-there
title: What does a push at one place do everywhere?
status: draft
commission: the reading "what-one-push-does" of the inquiry "two-ends" in docs/proposals/levels
checks: dev.ana.ends.green.here-and-there/checks/
mathematics: dev.ana.ends.green.here-and-there/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

A rope hangs in a stairwell from the ceiling to the floor. Its lower end is tied down with a pull of a seventh of the rope’s own weight. Higher up the rope also carries what hangs below, so at the top the pull is eight sevenths of the weight.

Push it sideways at one seventh of its height, and measure how far it gives way at three sevenths. Now change the places: push equally strongly at three sevenths, and measure at one seventh.

The first time you push where the rope is soft, the second time where it is stiffer. The two shapes look quite different.

:::write guess line
Which of the two numbers is larger? Say also why you think so.
:::

## What holds a load

Let the rope have the length $1$ and the weight $1$, and let $x$ be the height. The pull is $p(x) = \frac17 + x$. Let $u(x)$ be how far the rope is moved sideways at the height $x$. We look only at small shapes: the rope stays nearly upright, and the pull stays nearly the same.

Now let a sideways force press on it, $f(x)$ for each piece of length.

:::pause
Look at the [short piece][^piece] between the heights $x$ and $x + h$. The pull at its upper end points along the rope, so its sideways part is about $p(x + h)\,u'(x + h)$. What is it at the lower end? The piece is at rest. Which equation follows for $h \to 0$?
+++
At the lower end the rest of the rope pulls downwards, along the rope, with the sideways part $-p(x)\,u'(x)$. The three forces balance:
$$p(x + h)\,u'(x + h) - p(x)\,u'(x) + h\,f(x) \approx 0 .$$
Divide by $h$ and let $h \to 0$. This gives $-(pu')' = f$.
:::

[^piece]: ![piece]
  Two pulls and a load. If the rope were straight, the sideways parts of the two pulls would cancel.

So the load is held by the change of $p\,u'$, that is, by the bend. And both ends are held: $u(0) = u(1) = 0$.

A motion under a law of the second order is [fixed by its place and its speed at one moment](/read/dev.ana.contract.picard.one-future). Here we ask differently. We know nothing about the slope at the bottom. Instead we know something about the other end.

## One push on an even string

First take an easier rope, a string with the pull $1$ everywhere, and push only at one point $s$, with the strength $1$. Away from $s$ there is no load, so $u'' = 0$, and the string is straight. At $s$ [it has a kink][^triangle], and there the slope falls by $1$.

[^triangle]: ![triangle]
  A push at $s$. Straight on both sides, and the slope falls by $1$ at the kink.

:::pause
On the left the shape is $\alpha x$, on the right $\beta(1 - x)$. Find $\alpha$ and $\beta$.
+++
The string does not break: $\alpha s = \beta(1 - s)$. The slope falls by $1$: $\alpha - (-\beta) = 1$. So $\alpha = 1 - s$ and $\beta = s$. The string moves by $x(1 - s)$ at a place $x \le s$, and by $s(1 - x)$ at a place $x \ge s$.
:::

Call this number $G(x, s)$: push at $s$, measure at $x$. For an even string it is $(\text{the left place}) \cdot (1 - \text{the right place})$. It does not matter which of the two is pushed.

But an even string is the same everywhere, and this may be the only reason.

::drills triangle

## One push on the uneven rope

Back to the stairwell. Without a load $p\,u'$ is constant, so $u' = \frac\beta{1/7 + x}$, and the shapes without a load are

$$u = \alpha + \beta\ln(1 + 7x) .$$

Two of them are useful. The shape $u_1 = \ln(1 + 7x)$ is $0$ at the bottom, and $u_2 = \ln8 - \ln(1 + 7x)$ is $0$ at the top.

:::pause
Push at $s$ with the strength $1$. Below $s$ the shape is a multiple of $u_1$, above it a multiple of $u_2$. The rope does not break at $s$, and $p\,u'$ falls there by $1$. Find both multiples. Then calculate the two numbers from the beginning.
+++
If the shape is $k\,u_2(s)\,u_1(x)$ below and $k\,u_1(s)\,u_2(x)$ above, both sides agree at $x = s$. And $p\,u_1' = 1 \cdot \frac{(1 + 7x)}7 \cdot \frac7{1 + 7x} = 1$, $p\,u_2' = -1$. So $p\,u'$ falls by $k\,u_2(s) + k\,u_1(s) = k\ln8$. This has to be $1$, so $k = \frac1{\ln8}$.

Push at $\frac37$ and measure at $\frac17$: $\frac1{\ln8}\,u_1\bigl(\tfrac17\bigr)\,u_2\bigl(\tfrac37\bigr) = \frac{\ln2 \cdot (\ln8 - \ln4)}{\ln8} = \frac{\ln2}3 \approx 0.231$.

Push at $\frac17$ and measure at $\frac37$: $\frac1{\ln8}\,u_1\bigl(\tfrac17\bigr)\,u_2\bigl(\tfrac37\bigr)$. It is the same product.
:::

The two numbers are *equal*. In both cases one multiplies $u_1$ at the lower place by $u_2$ at the upper place. Try other places.

::live ana-ends/push

Look back at where this comes from. The factor $k$ could have been different for each place of the push. Then the product would not be symmetric. But $k = \frac1{\ln8}$ serves for all of them. Why?

## What two shapes exchange

Let us take a more general equation, with a second function $q$, for a rope that is also held by springs, or pushed away:

$$Lu = -(pu')' + qu = f .$$

Take two shapes $u$ and $v$ and the quantity $W = p\,(uv' - u'v)$.

:::pause
Differentiate $W = u \cdot (pv') - v \cdot (pu')$. What remains if $Lu = 0$ and $Lv = 0$?
+++
The terms $u'pv'$ and $-v'pu'$ cancel. So
$$\begin{aligned}W' &= u\,(pv')' - v\,(pu')' \\[2pt] &= u\,(qv - Lv) - v\,(qu - Lu) \\[2pt] &= v\,Lu - u\,Lv .\end{aligned}$$
If neither shape carries a load, $W' = 0$, and $W$ is the same number everywhere.
:::

:::atom ana.ends.identity | Two shapes exchange a constant
Let $p > 0$ have a continuous derivative and let $q$ be continuous. For $u, v$ with continuous second derivatives let $W = p\,(uv' - u'v)$. Then $W' = v\,Lu - u\,Lv$. If $u$ and $v$ both satisfy $\alpha u + \beta u' = 0$ at an end, with the same real numbers that are not both $0$, then $W = 0$ at this end.
:::

This explains both facts. The fall of $pu'$ at the push is $k$ times $p\,(u_1'u_2 - u_1u_2')$, and this is a constant $c$ for *two shapes without a load*. So one $k = \frac1c$ serves for all places. For the whole rope between two held ends $W$ is $0$ at both ends, so $\int v\,Lu = \int u\,Lv$: the load $f$ does as much work on the shape of the load $g$ as $g$ does on the shape of $f$.

A load that is spread out is a sum of many small pushes. At $s$ it pushes with $f(s)\,ds$.

:::atom ana.ends.green | One push, seen everywhere
Let there be a condition $\alpha u + \beta u' = 0$ at each end, and suppose that only $u = 0$ satisfies both and $Lu = 0$. Let $u_1 \ne 0$ with $Lu_1 = 0$ satisfy the condition on the left, and $u_2 \ne 0$ with $Lu_2 = 0$ the one on the right. Then $c = p\,(u_1'u_2 - u_1u_2')$ is a constant and not $0$. Let $G(x, s) = \frac1c\,u_1(x)\,u_2(s)$ for $x \le s$ and $G(x, s) = \frac1c\,u_1(s)\,u_2(x)$ for $x \ge s$. For each continuous $f$ there is exactly one $u$ with $Lu = f$ that satisfies both conditions, namely
$$u(x) = \int_a^bG(x, s)\,f(s)\,ds .$$
Moreover $G(x, s) = G(s, x)$.
:::

$G$ is called **Green’s function**. One function of two places answers every load.

:::pause
Test it. Load the even string with $f = 1$ everywhere. What does the integral give?
+++
$$\begin{aligned}\int_0^xs(1 - x)\,ds + \int_x^1x(1 - s)\,ds &= \frac{x^2(1 - x)}2 + \frac{x(1 - x)^2}2 \\[2pt] &= \frac{x(1 - x)}2 .\end{aligned}$$
Indeed its second derivative is $-1$, and it is $0$ at both ends.
:::

You can try the symmetry on a washing line, with a coat on a hanger and two marks. We have not done it. The theorem speaks of small sags, of a line that is pulled much more strongly than the coat pulls, and of a coat that hardly changes this pull.

::drills rope

## A shape that stands by itself

There are two free constants in a shape, and two ends that ask for something. Is there not always exactly one solution?

Take a skipping rope between two hands, and turn it. At the place $x$ it is pulled outwards, with a force that grows with the distance $u$ from the axis and with the square of the speed. In suitable units a rope with the pull $1$, turned with the angular speed $\pi$, follows $-u'' = \pi^2u$, and if there is also a steady wind $f = 1$ that turns with it,

$$-u'' - \pi^2u = 1 , \qquad u(0) = u(1) = 0 .$$

:::pause
Multiply by $\sin\pi x$ and integrate from $0$ to $1$. What do you find?
+++
Integrate twice by parts. Since $u$ and $\sin\pi x$ are $0$ at both ends, $\int_0^1u''\sin\pi x\,dx = -\pi^2\int_0^1u\sin\pi x\,dx$. So the left side gives $0$. The right side gives $\int_0^1\sin\pi x\,dx = \frac2\pi$. So $0 = \frac2\pi$. *There is no solution.*
:::

The reason is that at this speed the rope can stand out by itself, without any load: $\sin\pi x$ solves $-u'' - \pi^2u = 0$ with both ends held, and so does each multiple. In Green’s theorem this was excluded, and here $c = 0$.

:::atom ana.ends.alternative | A shape that can stand by itself
Suppose that some $y \ne 0$ satisfies both conditions and $Ly = 0$. Then all such shapes are multiples of $y$. There is a $u$ with $Lu = f$ that satisfies both conditions if and only if $\int_a^bf\,y\,dx = 0$. In this case the solutions are the $u + ty$ with all numbers $t$.
:::

Only a load that does no work on the shape $y$ can be held, and then in infinitely many ways.

:::pause
Why is the condition enough? Start on the left, with $u(a) = u'(a) = 0$ and $Lu = f$, and look at the quantity $W = p\,(uy' - u'y)$ on the way to the right end.
+++
$W(a) = 0$ and $W' = y\,Lu - u\,Ly = fy$. So $W(b) = \int_a^bfy\,dx = 0$. This says that at $b$ the pair $(u, u')$ is a multiple of the pair $(y, y')$, which is not $(0, 0)$. The shape $y$ satisfies the condition at $b$, so $u$ satisfies it too.
:::

So for a problem with two ends there are three possibilities: one solution, none, or infinitely many. If nothing can stand by itself, it is always one.

::drills stand

## Against the push

Push a rope, and it moves in the direction of the push. This is true for a rope at rest, with $q \ge 0$, and you can prove it below. It is not true for a rope that turns.

:::pause
Let a rope turn faster than the skipping rope, $-u'' - \omega^2u = f$ with $\omega = \frac{3\pi}2$ and held ends. Take $u_1 = \sin\omega x$ and $u_2 = \sin\omega(1 - x)$, and calculate $G\bigl(\tfrac12, \tfrac12\bigr)$.
+++
At $x = 0$ we have $u_1 = 0$, so $c = u_1'(0)\,u_2(0) = \omega\sin\omega = -\frac{3\pi}2$. And $u_1\bigl(\tfrac12\bigr) = u_2\bigl(\tfrac12\bigr) = \sin\frac{3\pi}4 = \frac1{\sqrt2}$. So
$$G\bigl(\tfrac12, \tfrac12\bigr) = \frac{1/2}{-3\pi/2} = -\frac1{3\pi} \approx -0.106 .$$
Push the middle to the right, and the shape that balances has its middle on the left.
:::

But $G$ is still symmetric. This does not need that the rope gives way in the right direction, only that nothing stands by itself.

:::recall guess
This was your guess about the two numbers.
:::

:::write whole-proof proof | One function for every load, with nothing in front of you
Let $p > 0$ have a continuous derivative on $[a, b]$ and let $q$ be continuous. Let $Lu = -(pu')' + qu$, and suppose that $u = 0$ is the only function with $Lu = 0$ and $u(a) = u(b) = 0$. Let $u_1, u_2 \ne 0$ with $Lu_1 = Lu_2 = 0$, $u_1(a) = 0$, $u_2(b) = 0$. Define $c$ and $G$, and show that $u(x) = \int_a^bG(x, s)f(s)\,ds$ is the only solution of $Lu = f$ with $u(a) = u(b) = 0$, for each continuous $f$. Show that $G$ is symmetric. (You may use that a solution of $Lu = 0$ with $u(a) = u'(a) = 0$ is $0$.)
+++ hint
Write $c\,u(x)$ as a sum of two terms, each a function outside of an integral with the moving end $x$. Differentiate, and see which terms cancel.
+++
Let $c = p\,(u_1'u_2 - u_1u_2')$. Its derivative is $(pu_1')'u_2 - u_1(pu_2')' = qu_1u_2 - u_1qu_2 = 0$, so $c$ is constant. At $a$ it is $p(a)\,u_1'(a)\,u_2(a)$. Here $u_1'(a) \ne 0$, since otherwise $u_1 = 0$, and $u_2(a) \ne 0$, since otherwise $u_2$ would be $0$ at both ends. So $c \ne 0$.

Let $G(x, s) = \frac1cu_1(x)u_2(s)$ for $x \le s$ and $\frac1cu_1(s)u_2(x)$ for $s \le x$. For $x = s$ both agree. Exchanging $x$ and $s$ exchanges the two lines, so $G$ is symmetric.

We have
$$c\,u(x) = u_2(x)\int_a^xu_1f\,ds + u_1(x)\int_x^bu_2f\,ds .$$
Differentiate. The terms $u_2u_1f$ and $-u_1u_2f$ cancel, so
$$c\,pu' = pu_2'\int_a^xu_1f\,ds + pu_1'\int_x^bu_2f\,ds .$$
Once more, with $(pu_i')' = qu_i$:
$$c\,(pu')' = q \cdot c\,u + p\,(u_2'u_1 - u_1'u_2)f = c\,qu - c\,f .$$
So $Lu = f$. At $a$ the first integral is $0$ and $u_1(a) = 0$, so $u(a) = 0$. In the same way $u(b) = 0$.

If $v$ is another solution, $L(u - v) = 0$ and $u - v$ is $0$ at both ends. So $u = v$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Between two ends one first solves for a single push: a shape that fits the left end, one that fits the right end, and a kink where they meet.
- All loads follow by adding pushes: $u(x) = \int G(x, s)f(s)\,ds$.
- $p\,(uv' - u'v)$ is constant for two shapes without a load. So $G(x, s) = G(s, x)$, however uneven the rope is.
- This holds if no shape stands by itself. If one does, only loads that do no work on it have an answer, and then infinitely many.
- A push need not move the place forwards.
:::

## Problems

:::write forwards proof | In the direction of the push
Let $p > 0$ have a continuous derivative on $[a, b]$, and let $q \ge 0$ be continuous. Let $u$ have a continuous second derivative with $-(pu')' + qu \ge 0$ and $u(a) = u(b) = 0$. Show that $u \ge 0$. Conclude that $G \ge 0$ for held ends.
+++ hint
Suppose that $u < 0$ somewhere, and take the whole interval around this place on which $u < 0$. In which direction does $pu'$ change there?
+++
Suppose that $u$ is negative somewhere. Let $(c, d)$ be the largest interval around this place with $u < 0$. Then $u(c) = u(d) = 0$. In $(c, d)$ we have $(pu')' \le qu \le 0$, so $pu'$ does not increase. At $c$ the function goes from $0$ to negative values, so $u'(c) \le 0$. So $pu' \le 0$ on $[c, d]$, and $u$ does not increase there. Then $u(d) \le u(x) < 0$ for $x \in (c, d)$. This contradicts $u(d) = 0$.

In particular $Lu = 0$ and $u(a) = u(b) = 0$ give $u \ge 0$ and $-u \ge 0$, so $u = 0$, and $G$ exists. If $G(x_0, s_0) < 0$ somewhere, then by continuity $G(x_0, s) < 0$ for all $s$ in a short interval around $s_0$. Take a continuous $f \ge 0$ that is $0$ outside this interval and positive at $s_0$. Then $u(x_0) = \int G(x_0, s)f(s)\,ds < 0$, a contradiction.
:::

:::write rings proof | Two rings without friction
A rope is stretched between two rings, and each ring slides without friction on a rail across the rope. So the ends are free, $u'(0) = u'(1) = 0$. Let $f$ be continuous and consider $-u'' = f$.

(a) For which $f$ is there a solution, and how many are there? Prove it without the theorem.

(b) What does this mean for the rope?
+++ hint
Integrate the equation from $0$ to $1$.
+++
(a) If $u$ is a solution, $\int_0^1f = -\int_0^1u'' = u'(0) - u'(1) = 0$. So this is necessary. Conversely let $\int_0^1f = 0$ and $F(x) = \int_0^xf$. Then $F(0) = F(1) = 0$. The function $u(x) = -\int_0^xF$ has $u' = -F$, so it is free at both ends, and $-u'' = f$. If $v$ is another solution, $(u - v)'' = 0$ and $(u - v)'(0) = 0$, so $u - v$ is constant. So there are infinitely many solutions, and they differ by constants.

(b) The shape that stands by itself is the straight rope, moved as a whole. The rails cannot hold a force along themselves. So the rope is at rest only if the total sideways force is $0$, and then it does not matter where the rope as a whole stands.
:::

:::write walker proof | A walker and a string
A walker stands at one of the places $0, 1, \ldots, N$ with $N \ge 2$. At each step they go one place to the left or to the right, each with the chance $\frac12$, independently of everything before. At $0$ and at $N$ they stop for ever. For $0 < x, s < N$ let $g(x, s)$ be the mean number of times at which a walker who starts at $x$ is at $s$, the start counted. You may use that it is finite.

Find $g(x, s)$. What has it to do with the string?
+++ hint
Fix $s$ and let $g(0, s) = g(N, s) = 0$. What does the first step say about $g(x, s)$, $g(x - 1, s)$ and $g(x + 1, s)$?
+++
After the first step the walker is at $x - 1$ or at $x + 1$. So for $0 < x < N$
$$g(x, s) = \tfrac12g(x - 1, s) + \tfrac12g(x + 1, s) + \begin{cases}1 & x = s\\ 0 & x \ne s .\end{cases}$$
So between the places $0$ and $s$, and between $s$ and $N$, the numbers lie on a straight line, and at $s$ the slope falls by $2$. With $g = \alpha x$ on the left and $g = \beta(N - x)$ on the right we need $\alpha s = \beta(N - s)$ and $\alpha + \beta = 2$. So $\alpha = \frac{2(N - s)}N$ and $\beta = \frac{2s}N$:
$$g(x, s) = \begin{cases}\frac{2x(N - s)}N & x \le s\\[4pt] \frac{2s(N - x)}N & x \ge s .\end{cases}$$
This is $2N\,G\bigl(\tfrac xN, \tfrac sN\bigr)$ for the even string. The mean number of visits has the shape of a string that is pushed at $s$ and held where the walker stops. In particular the walker from $x$ visits $s$ as often, on average, as the walker from $s$ visits $x$.
:::
