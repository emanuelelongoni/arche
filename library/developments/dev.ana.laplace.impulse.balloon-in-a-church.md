---
id: dev.ana.laplace.impulse.balloon-in-a-church
title: How does a system answer a sudden push?
status: draft
commission: the reading "how-sudden-push" of the inquiry "to-algebra" in docs/proposals/levels, written in the lane "c5" of issue 1645
checks: dev.ana.laplace.impulse.balloon-in-a-church/checks/
mathematics: dev.ana.laplace.impulse.balloon-in-a-church/mathematics.yaml
assumes: []
---

In the year 2010 [somebody popped a balloon][^icons] in Hagia Sophia, the great domed building in Istanbul, and recorded what the building made of the bang. It went on sounding for more than ten seconds.

[^icons]: The project is called *Icons of Sound*, at Stanford. Its pages name four recordings of balloons, on the 5th and 6th of May and the 9th of December 2010. [What they did with them](https://ccrma.stanford.edu/groups/iconsofsound/auralizations/).

Some years later a choir sang in a concert hall in California. Microphones took up the voices, a computer calculated, and the audience heard the choir as it would sound under the dome in Istanbul. The choir had not sung there for this. All that the computer knew about the building was the bang.

:::write guess line
How can one bang know what a building does with every voice? What must be true of the building for this to work?
:::

## A recording is a list of numbers

A digital recording is a sequence $u = (u_0, u_1, u_2, \ldots)$, one number for each short step of time. Think of the shortest sound there is, one click: $\delta = (1, 0, 0, \ldots)$. Let a small room answer the click by

$$k = (1, 0, \tfrac12, 0, 0, \ldots) .$$

So one hears the click, and two steps later an echo that is half as strong.

:::pause
What does this room make of the recording $u = (2, 4, 0, 0, \ldots)$? What have you used about the room?
+++
The first number is a click that is twice as loud. It gives $(2, 0, 1, 0, \ldots)$. The second is a click that is four times as loud and one step later. It gives $(0, 4, 0, 2, 0, \ldots)$. [Together][^echoes] they are $(2, 4, 1, 2, 0, \ldots)$. We have used that a louder click has a louder answer, that a later click has the same answer later, and that answers add up.
:::

[^echoes]: ![echoes]
  Above, the answers to the two clicks. Below, their sum.

Let $T$ be what a room does with recordings. We need two things. First, $T$ is linear. Second, the room does not know what time it is: whoever sings one step later is heard one step later. If $S$ is [the delay][^delay] by one step, then $TS = ST$.

:::aloud
$\delta$ | delta
$TS = ST$ | T S is S T
:::

[^delay]: $S(u_0, u_1, \ldots) = (0, u_0, u_1, \ldots)$. After a delay of one step there is silence in the first moment.

:::atom ana.laplace.machine | One click is enough
Let $T$ be a linear map on the space of all sequences with $TS = ST$, and let $k = T\delta$ be its answer to one click. Then for every sequence $u$

$$(Tu)_n = \sum_{j = 0}^nk_{n - j}\,u_j .$$
:::

Read the sum aloud. What is heard at the time $n$ comes from all earlier times $j$. What was sung at the time $j$ has by now the age $n - j$, and the room answers it with $k_{n - j}$.

Is this clear from what we did above? Not quite. A recording can have infinitely many numbers, and "linear" speaks of finite sums only.

:::pause
Fix a time $n$. Split $u$ into finitely many clicks and a rest that has not begun yet at the time $n$. What does $T$ do with the rest?
+++
$u = \sum_{j \le n}u_jS^j\delta + S^{n + 1}w$ with some sequence $w$. Then $Tu = \sum_{j \le n}u_jS^jk + S^{n + 1}Tw$. The last term is silent up to the time $n$. So at the time $n$ only the finite sum is heard, and this is the formula.
:::

That *the future is not heard in the present* has not been assumed. It follows, because the room has no clock.

The sum in the theorem is one that you know. It is the rule for the product of two power series:

$$\begin{aligned} &(k_0 + k_1z + \cdots)(u_0 + u_1z + \cdots) \\ &\quad= k_0u_0 + (k_0u_1 + k_1u_0)z + \cdots \end{aligned}$$

So a room is [a multiplication][^multiply]. Two rooms one after the other are again a product, and it does not matter which one comes first.

[^multiply]: In [What happens to objects when their series are multiplied?](/read/dev.comb.genfun.operations.series-multiply) the same sum counts pairs of objects with a given total size. Here the sizes are times.

:::pause
Which of these could you learn from one click? A device that multiplies the $n$-th number by $n$. One that cuts everything above $1$ down to $1$. One that takes the mean of the last two numbers.
+++
Only the third. The first one has a clock: a click at the time $0$ is not heard at all, and one at the time $5$ is. The second one is not linear: a click of the size $1$ goes through as it is, and one of the size $10$ does not.
:::

::drills click

## A tap on a swing

Now let time flow without steps. A swing with friction is pushed with the force $g(t)$:

$$x'' + 2c\,x' + x = g(t), \quad x(0) = x'(0) = 0 .$$

What is a click here? Something short and strong. If the force is $\frac1\varepsilon$ during the short time $\varepsilon$, then $x'$ grows by about $\frac1\varepsilon\cdot\varepsilon = 1$, and $x$ has no time to move. So after the tap the swing is still in its place, but it has the speed $1$. After that nobody pushes. *The answer to a sudden push is a free motion*, namely [the one][^free] with $x(0) = 0$ and $x'(0) = 1$.

[^free]: ![free]
  The answer to a tap for $c = 0$ (dotted), $c = \frac15$ and $c = 1$.

:::pause
Find the answer $k$ to a sudden push for $c = 0$ and for $c = 1$.
+++
For $c = 0$ the free motions are combinations of $\cos t$ and $\sin t$, so $k(t) = \sin t$. For $c = 1$ they are combinations of $e^{-t}$ and $t\,e^{-t}$, so $k(t) = t\,e^{-t}$.
:::

Cut a push $g$ into short pieces. The piece around the time $s$ is a tap of the strength $g(s)\,ds$. At the time $t$ it has the age $t - s$, and its answer is $k(t - s)\,g(s)\,ds$. [Add them up][^taps]:

$$x(t) = \int_0^tk(t - s)\,g(s)\,ds .$$

[^taps]: ![taps]
  A push that is cut into five taps, the answer to each tap, and above them the sum.

This is the sum over $j$ from before, with an integral. It is called the *convolution* of $k$ and $g$, and one writes $k * g$. The way we found it is not a proof, but it is easy to check.

:::aloud
$k * g$ | the convolution of k and g, or: k star g
:::

:::pause
Differentiate the formula twice and put it into the equation. Use $k(0) = 0$ and $k'(0) = 1$.
+++
The time $t$ stands at two places. So $x' = k(0)g(t) + \int_0^tk'(t - s)g(s)\,ds$, and the first term is $0$. Then $x'' = k'(0)g(t) + \int_0^tk''(t - s)g(s)\,ds$, and here the first term is $g(t)$. So $x'' + 2cx' + x = g + \int_0^t(k'' + 2ck' + k)(t - s)\,g(s)\,ds = g$, since $k$ is a free motion.
:::

Nothing here is special to a swing.

:::atom ana.laplace.impulse | The answer to one push knows the answer to all
Let $P$ be a polynomial of the degree $n \ge 1$ with the leading coefficient $1$, and let $D$ be the derivative. Let $k$ be the solution of $P(D)k = 0$ for which $k, k', \ldots, k^{(n - 2)}$ are $0$ at $0$ and $k^{(n - 1)}(0) = 1$.

For every continuous $g$ the equation $P(D)x = g$ has exactly one solution [from rest][^rest], and it is $x = k * g$.
:::

[^rest]: This means that $x, x', \ldots, x^{(n - 1)}$ are $0$ at $0$. There is only one, because a free motion that begins at rest stays at rest. That short pushes really have answers close to $k$ is part (b) of [the theorem](/atom/ana.laplace.impulse).

For $n = 1$ and $x' + x = g$ the answer to a push is $k = e^{-t}$. The thing forgets each push, fast in the beginning, then more slowly, and never quite. For $x'' = g$ it is $k = t$: a body without friction that is hit goes on for ever.

## One over the polynomial

[Prices](/read/dev.ana.laplace.unique.price-of-promises) turned derivatives into multiplications. Write $K(p) = \int_0^\infty e^{-pt}k(t)\,dt$.

:::pause
What is $K$ for the swing? Take the price of $k'' + 2ck' + k = 0$, with $k(0) = 0$ and $k'(0) = 1$.
+++
The price of $k'$ is $pK$, and that of $k''$ is $p\cdot pK - k'(0) = p^2K - 1$. So $(p^2 + 2cp + 1)K = 1$.
:::

In general $K = \frac1P$. And from the equation $P(D)x = g$, from rest, we get $P(p)\,X = G$, so

$$X = \frac1P\cdot G = K\cdot G .$$

The price of a convolution is [the product of the prices][^product]. So the sum over the whole past is a product again, as it was for sequences.

[^product]: The product of two integrals is an integral over all pairs of times $(r, s)$. The weight $e^{-p(r + s)}$ depends on the sum only. Collect the pairs with the same sum $t$. [The proof](/atom/ana.laplace.rules.proof) has this as its last step.

Now one can read the behaviour off the polynomial. If $P$ has the root $\lambda$, then $k$ contains $e^{\lambda t}$, perhaps with powers of $t$. If all roots have a negative real part, $k$ dies out fast, and the push of last year does not matter any more.

:::pause
Let all roots have a negative real part, and let $|g| \le M$ for all times. Why is the answer $x$ bounded? And if the push is $g = 1$ for ever, where does $x$ go?
+++
$|x(t)| \le M\int_0^\infty|k|$, and this is finite. For $g = 1$ we get $x(t) = \int_0^tk$, which tends to $\int_0^\infty k = K(0) = \frac1{P(0)}$. For the swing this is $1$. There the pull of the swing and the push are in balance.
:::

And if a root is *not* on the left? The swing without friction has the roots $i$ and $-i$, and $k = \sin t$ stays bounded for ever. One could think that this is harmless.

:::write harmless line
Can a push that is never stronger than $1$ move this swing as far as you like?
:::

Push with $g(t) = \sin t$, in its own rhythm. We calculated [the answer][^resonance] before: $\frac12(\sin t - t\cos t)$. It grows without a bound.

[^resonance]: In the convolution one sees why. $\int_0^t\sin(t - s)\sin s\,ds$ at the times $t = \pi, 2\pi, \ldots$ has an integrand that never changes its sign. All taps work together.

:::atom ana.laplace.impulse | When a bounded push is harmless
Every bounded continuous push $g$ has a bounded answer from rest if and only if all roots of $P$ have a negative real part.
:::

:::recall harmless
Yes. A root on the imaginary axis is enough. It has a rhythm of its own, and whoever pushes in this rhythm gets as far as they like.
:::

::drills push

## Take the echo away

A room is a multiplication. Can one divide? Then a recording from a room with an echo could be cleaned. Take a room that adds one echo, $d$ steps later and $c$ times as strong. It is the multiplication by $1 + cz^d$. As a power series

$$\frac1{1 + cz^d} = 1 - cz^d + c^2z^{2d} - \cdots$$

So one adds a second echo with the opposite sign, which kills the first one but makes an echo of its own, and so on. This works for *every* $c$, if the recording is exact. But microphones make errors.

:::pause
Let $c = 1$, and let each number of the recording have an error of at most $\frac1{1000}$. How large can the error be after the room has been taken away?
+++
As large as you like. If the errors at the times $0, d, 2d, \ldots$ are $+\frac1{1000}, -\frac1{1000}, +\frac1{1000}, \ldots$, then after $m$ rounds they have added up to $\frac{m + 1}{1000}$.
:::

For $c < 1$ the errors add up like a geometric series, to less than $\frac1{1 - c}$ times the largest one. [An echo that is weaker][^weaker] than the sound itself can be taken away safely. In general the question is the same as before: does the answer of the inverse to one click die out?

[^weaker]: This is worked out in the first problem below. A room whose first answer $k_0$ is $0$ cannot be undone at all: at the first moment nothing is heard, whatever was sung.

:::recall guess
The room adds up answers, and it does not change with time. Then every sound is a row of clicks, and the answer is the sum of the answers, each as old as its click.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If a rule is linear and does not know what time it is, its answer to one click contains all its answers: $\sum_jk_{n - j}u_j$, or $\int_0^tk(t - s)g(s)\,ds$.
- This sum over the past is a product, of power series or of prices. So rooms can be exchanged, and sometimes undone.
- The answer to a sudden push is a free motion that begins in its place with the speed $1$. Its price is one over the polynomial.
- Bounded pushes have bounded answers exactly if all roots of the polynomial have a negative real part.
:::

:::write proof proof | From memory
Let $T$ be a linear map on the space of all sequences with $TS = ST$, where $S$ is the delay by one step. Show that $(Tu)_n = \sum_{j = 0}^nk_{n - j}u_j$ with $k = T\delta$. Where do you use that $u$ may have infinitely many numbers different from $0$?
+++ hint
At the time $n$ only finitely many clicks have been heard. Write the rest as $S^{n + 1}w$.
+++
Let $\delta = (1, 0, 0, \ldots)$. Then $S^j\delta$ has its $1$ at the place $j$. So $u = \sum_{j = 0}^nu_jS^j\delta + S^{n + 1}w$ with $w = (u_{n + 1}, u_{n + 2}, \ldots)$. As $T$ is linear and $TS = ST$, we get $Tu = \sum_{j = 0}^nu_jS^jk + S^{n + 1}Tw$. The last sequence begins with $n + 1$ zeros, so it does not matter at the place $n$. And $S^jk$ has the number $k_{n - j}$ there. The rest $S^{n + 1}w$ was needed because a linear map can be applied term by term to finite sums only.
:::

## Problems

::problem x.ana.laplace.echo

:::write stairs short | How many taps for a stop?
A swing without friction, $x'' + x = g$, is at rest. You tap it at the time $0$, so that it moves as $\sin t$. At which later time and with which strength can a single second tap bring it to rest for ever? You may also tap in the other direction. Now you have three equal taps in the same direction, at equal distances in time. How do you choose the distance so that the swing stands still after the third one?
+++ hint
After the last tap the motion is a sum of functions $\sin(t - s_j)$. Think of $\sin(t - s)$ as an arrow with the angle $s$.
+++
After a tap at $s$ with the strength $a$ the motion is $\sin t + a\sin(t - s)$. This is $0$ for all $t$ only if $s$ is a multiple of $\pi$. For $s = 2\pi m$ one needs $a = -1$, and for $s = \pi(2m + 1)$ one needs $a = 1$. So one taps when the swing goes through its place: against its motion, and just as strongly as the first time. For three equal taps at $0, s, 2s$ the motion is $\sin t + \sin(t - s) + \sin(t - 2s) = (1 + 2\cos s)\sin(t - s)$. It is $0$ for $\cos s = -\frac12$. The shortest distance is $s = \frac{2\pi}3$, a third of a full swing. The three arrows then form a triangle.
:::
