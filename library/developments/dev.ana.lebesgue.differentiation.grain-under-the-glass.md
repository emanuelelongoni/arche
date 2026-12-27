---
id: dev.ana.lebesgue.differentiation.grain-under-the-glass
title: What do small averages say?
status: draft
commission: the reading "what-small-averages-say" of the inquiry "averages" in docs/proposals/levels, written in the lane "c2" of issue 1645
mathematics: dev.ana.lebesgue.differentiation.grain-under-the-glass/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Here is [the dust][^dust] again. It is what remains of a stick of length $1$ if one cuts out the middle quarter, then a sixteenth out of the middle of each rest, and so on for ever. It has the length $\frac12$, and it contains no interval of positive length.

[^dust]: ![glass]
  Above the stick after five steps. Below it one of the small sticks, magnified again and again. The gaps never disappear, but they take up less and less room. [What is length for a complicated set?](/read/dev.ana.length.dust.half-a-stick)

Stand on one of the grains and look at your neighbourhood through a magnifying glass. However strong the glass is, you always see gaps. How much of the picture is dust?

:::pause
After $n$ steps there are $2^n$ sticks, each of the length $\frac12\left(\frac1{2^n} + \frac1{4^n}\right)$. The dust is shared out evenly among them. Which part of a stick is dust?
+++
Each stick contains dust of the length $\frac12 \cdot \frac1{2^n}$. So the part is $\frac1{1 + 2^{-n}}$. For $n = 0, 1, 2, 3$ this is $\frac12, \frac23, \frac45, \frac89$, and it tends to $1$.
:::

So the stronger the glass, the more the picture looks as if there were no gaps at all. This was a calculation for a very regular dust, and the picture was always one of its sticks. What if somebody gives you another set, of which you know nothing?

:::write guess line
Take any Borel set $A$ on the line and a point $x$ of $A$. Look at the part of the interval from $x - r$ to $x + r$ that belongs to $A$, and let $r$ go to $0$. What do you expect? For which points?
:::

## Averages instead of parts

Let us ask a little more. For a function $f$ look at its average over a small interval around $x$, or in the plane over a small disc. We write $B(x, r)$ for the ball around $x$ with radius $r$ and $\lambda$ for the volume, on the line for the length. The average is

$$\frac1{\lambda(B(x, r))}\int_{B(x, r)}f(y)\,dy .$$

If $f$ is $1$ on $A$ and $0$ elsewhere, this is just the part of the ball that belongs to $A$. Is $f(x)$ the limit of these averages when $r$ tends to $0$?

:::pause
Try three cases: a continuous function; a function that is $0$ to the left of $x$ and $1$ from $x$ on; a function that is $0$ everywhere except at the point $x$ itself.
+++
If $f$ is continuous, all values near $x$ are close to $f(x)$, and so is their average. The answer is yes. At a jump from $0$ to $1$ all averages are $\frac12$, and this is not the value. In the last case all averages are $0$, whatever $f(x)$ is.
:::

So one cannot hope for every point. But perhaps for [almost every point][^almost]? This would be a strong statement. A measurable function can jump at every single point, and still its small averages would find its values.

[^almost]: That is, for all points outside a set of volume $0$.

## Close is not close enough

Everything is clear for continuous functions. And continuous functions [come close to all others][^dense]: for each integrable $f$ and each $\varepsilon > 0$ there is a continuous $g$ such that $h = f - g$ has $\int|h| < \varepsilon$. So the plan is: the averages of $g$ do the right thing, and $h$ is so small that it does not matter.

[^dense]: In the sense of areas: $\int|f - g|\,d\lambda$ is as small as one likes. For $f$ on the whole space one first looks only at a large ball. [What fills the gaps between functions?](/read/dev.ana.integrate.in-measure.running-block)

:::pause
Let $h$ be a tower of height $1000$ on an interval of length $\frac1{1000000}$, and $0$ elsewhere. How large is $\int|h|$? And how large are the averages of $h$ at the foot of the tower?
+++
The integral is $\frac1{1000}$, very small. But if you stand beside the tower and take a window that is only four times as long as the tower is wide, the tower fills a quarter of it. The average is $250$.
:::

So the plan fails. A function with a tiny integral can have huge averages. But look *where* they are huge: only close to the tower. A tower with a small integral is either low or narrow. So perhaps the averages of $h$ are large only on a small set. This would be enough, for we give away small sets.

So here is the right question. Let $h$ be integrable, and let $t > 0$. *How large is the set of all points around which some ball has an average of $|h|$ larger than $t$?*

## Disjoint balls cannot hold more than there is

Call such a point *bad*. Each bad point $x$ has a ball $B$ around it with

$$\int_B|h|\,d\lambda > t\,\lambda(B) .$$

So each of these balls contains much of the total $\int|h|$, in comparison with its volume. How many such balls can there be?

:::pause
Suppose that finitely many of these balls have no common points. What can you say about their volume altogether?
+++
Their volumes add up to less than $\frac1t$ times the sum of the integrals over them. As they are disjoint, this sum is at most $\int|h|$. So together they have a volume of less than $\frac1t\int|h|$.
:::

But the balls around the bad points overlap, and then the same part of $\int|h|$ is counted many times. One would like to throw balls away until the others are disjoint, and still know something about the ones that were thrown away. In which order should one choose?

:::pause
Finitely many balls lie before you, and some overlap. Choose some that have no common points, such that the others are [not far away][^greedy]. Which one do you take first?
+++
The largest one. Throw away all balls that meet it. Then take the largest of those that remain, throw away what meets it, and go on. A ball that was thrown away meets a chosen one that is at least as large. So it lies in the ball with the same centre as the chosen one and three times its radius.
:::

[^greedy]: ![greedy]
  Dark the chosen discs, the largest first. Each other disc meets a chosen one that is at least as large, and so it lies in the dashed one with three times the radius.

:::atom ana.lebesgue.vitali | The largest first
(Vitali) Among finitely many balls in a metric space one can choose some that have no common points, such that the chosen balls with three times their radius cover all the balls.
:::

This is all we need. If $n$ is the dimension of the space, a ball with three times the radius has $3^n$ times the volume.

:::atom ana.lebesgue.maximal | Large averages are rare
(Hardy and Littlewood) Let $h$ be integrable on $\mathbb R^n$ and $t > 0$. The points around which some ball has an average of $|h|$ larger than $t$ form an open set with a volume of at most

$$\frac{3^n}t\int|h|\,d\lambda .$$
:::

*Proof.* If $x$ is bad, a slightly larger ball around $x$ is still good enough, and it does the same for all points close to $x$. So the bad points form an open set. Take [a compact part][^compact] $K$ of it. Each of its points is the centre of a ball as above, and finitely many of these balls cover $K$. Choose among them disjoint balls $B_1, \dots, B_m$ as in the lemma. Then

$$\begin{aligned}\lambda(K) &\le 3^n\bigl(\lambda(B_1) + \cdots + \lambda(B_m)\bigr) \\ &\le \frac{3^n}t\int|h|\,d\lambda .\end{aligned}$$

This bound does not depend on $K$, and the open set is the union of a growing sequence of such $K$. So it holds for the whole set. $\blacksquare$

[^compact]: A closed and bounded set in $\mathbb R^n$. Of any open sets that cover it, finitely many are enough.

:::pause
Why does one not say more simply that the function of the largest averages has a small integral? Take for $h$ the block of height $1$ over $\left[-\frac12, \frac12\right]$ and a point $x$ far to the right.
+++
The interval around $x$ that just contains the block has the length $2x + 1$. So the largest average at $x$ is at least $\frac1{2x + 1}$, and this has an infinite integral. The largest averages of one harmless block are not integrable. But the points where they are larger than $t$ form a set of a length of at most $\frac3t$. This is the kind of smallness that is true.
:::

::drills balls

## The theorem in five lines

Now the plan works. Let $f$ be integrable. Fix $t > 0$ and $\varepsilon > 0$, and write $f = g + h$ with a continuous $g$ and $\int|h| < \varepsilon$. The *error* at $x$ is the average of $|f(y) - f(x)|$ over the ball. It is at most the sum of three things: the same error for $g$, which tends to $0$; the average of $|h|$; and $|h(x)|$ itself.

:::pause
At which points can the upper limit of the error be larger than $2t$? How large is this set at most?
+++
Either some average of $|h|$ around $x$ is larger than $t$, or $|h(x)| > t$. The first happens on a set of volume at most $\frac{3^n}t\varepsilon$, the second on a set of volume at most $\frac1t\varepsilon$. Together this is at most $\frac{(3^n + 1)\varepsilon}t$. But the set of the points where the error of $f$ has an upper limit larger than $2t$ does not know anything about $\varepsilon$. And $\varepsilon$ is as small as one likes. So this set has the volume $0$.
:::

Do this for $t = 1, \frac12, \frac13, \dots$ A sequence of sets of volume $0$ has a union of volume $0$. And if $f$ is only integrable on every ball, look at the balls of radius $1, 2, 3, \dots$ around the origin one after the other.

:::atom ana.lebesgue.differentiation | Small averages find the function
(Lebesgue) Let $f$ be a measurable function on $\mathbb R^n$ that is integrable on every ball. At almost every point $x$

$$\lim_{r \to 0}\frac1{\lambda(B(x, r))}\int_{B(x, r)}|f(y) - f(x)|\,dy = 0 .$$

So the averages of $f$ over $B(x, r)$ tend to $f(x)$. If $A$ is a Borel set, the part of $B(x, r)$ that belongs to $A$ tends to $1$ at almost every point of $A$, and to $0$ at almost every other point.
:::

:::recall guess
At almost every point of $A$ the part tends to $1$. A Borel set may be full of holes, but if one comes close enough to almost any of its points, the holes nearly disappear.
:::

There is no set of middle density. Every Borel set is, from close by, almost everywhere full or empty. And there can be exceptions. The left end $0$ of the stick is a grain of the dust. But around it at least one half of each small interval is not dust, for it lies outside the stick.

On the line [averages are slopes][^slope]. If $F(x) = \int_0^xf(y)\,dy$, then the average of $f$ over the interval from $x$ to $x + r$ is the quotient $\frac{F(x + r) - F(x)}r$. So the theorem says that the area function has the slope $f(x)$ at almost every $x$. For continuous functions this was the first great theorem of the calculus. Now it holds for every integrable function, at almost every point.

[^slope]: [Why are area and slope inverse to each other?](/read/dev.ana.integral.fundamental-one.broken-milometer) An interval with $x$ at its end is half of one with $x$ in the middle. So the average of $|f(y) - f(x)|$ over it is at most twice as large, and it tends to $0$ too.

::drills limits

::live ana-lebesgue/glass

## What one can do with it

"Almost full near almost every point" sounds like a small thing. But it is a tool. If you look for a pattern in a set of positive length, go to a place where the set is almost full. There is no room there to avoid the pattern.

:::pause
Is there a Borel set $A$ in $[0, 1]$ that is mixed so well that every interval in $[0, 1]$ contains exactly as much of $A$ as of the rest?
+++
No. The part of $A$ in every interval would be $\frac12$. But at almost every point of $[0, 1]$ this part tends to $1$ or to $0$ when the interval shrinks. You may paint the line as finely as you like: whoever comes close enough sees one colour at almost every point.
:::

In the same way one finds again that [a set of positive length has all small distances][^steinhaus].

[^steinhaus]: There one needed an interval of which the set fills more than three quarters. Now almost every point of the set has such intervals around it, as short as one likes. [Which sets have no length?](/read/dev.ana.length.no-length-inside.numbered-pieces)

::drills patterns

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- At almost every point the small averages of an integrable function tend to its value. A Borel set is, from close by, full at almost every one of its points and empty at almost every other point.
- To pass from continuous functions to all, it is not enough that the error has a small integral. One needs that its averages are large only on a small set.
- The contents of disjoint balls add up to at most the whole. To get disjoint balls take the largest first, and three times the radius covers what was thrown away.
- To find a pattern in a set of positive length, look at a place where the set is almost full.
:::

:::write proof proof | From memory
Let $h$ be integrable on the line and $t > 0$, and let $K$ be a closed and bounded set of points, each of which is the middle of an open interval $I$ with $\int_I|h| > t\,\lambda(I)$. Show that $\lambda(K) \le \frac3t\int|h|$.
+++ hint
Finitely many of the intervals cover $K$. Which ones do you keep?
+++
Finitely many of these intervals cover $K$. Take the longest one, throw away all that meet it, take the longest one that is left, and so on, to the end. The chosen intervals $I_1, \dots, I_m$ have no common points. Each interval that was thrown away meets a chosen one that is at least as long, so it lies in the interval with the same middle and three times the length. So $K$ is covered by these, and $\lambda(K) \le 3\bigl(\lambda(I_1) + \cdots + \lambda(I_m)\bigr) \le \frac3t\bigl(\int_{I_1}|h| + \cdots + \int_{I_m}|h|\bigr) \le \frac3t\int|h|$, where the last step uses that the chosen intervals are disjoint.
:::

## Problems

:::write three proof | Three points at equal distances
Let $A$ be a Borel set of numbers with positive length. Show that there are $x$ and $t > 0$ such that $x$, $x + t$ and $x + 2t$ all belong to $A$.
+++ hint
Go to an interval $I$ of which $A$ fills more than nine tenths. Which part of $I$ do the conditions $x \in A$, $x + t \in A$, $x + 2t \in A$ take away, if $t$ is small?
+++
At almost every point of $A$ the part of small intervals around it that belongs to $A$ tends to $1$. So there is an interval $I$ of a length $\ell > 0$ of which $A$ misses less than $\frac\ell{10}$. Let $t = \frac\ell{10}$. The points $x$ for which $x$, $x + t$ and $x + 2t$ are all in $I$ form an interval of the length $\frac8{10}\ell$. Among them the points with $x$ not in $A$ have a length of less than $\frac\ell{10}$, and the same holds for $x + t$ and for $x + 2t$. So more than $\frac5{10}\ell$ remains, and each point $x$ there does it. In the same way one finds a small copy of every finite set of numbers.
:::

:::write periods proof | A set with very many periods
Let $A$ be a Borel set of numbers. Suppose that there are numbers $t$ in every interval of positive length for which $A + t = A$. Show that $A$ or its complement has the length $0$.
+++ hint
Look at $A$ through windows of the same width at different places. How does the part of $A$ in the window depend on the place?
+++
For $r > 0$ let $s_r(x)$ be the part of the interval from $x - r$ to $x + r$ that belongs to $A$. If $A + t = A$, then $s_r(x + t) = s_r(x)$. Also $s_r$ is continuous, for if the window is moved by $\delta$, its content changes by at most $2\delta$. As the periods $t$ lie in every interval, $s_r$ is constant. Suppose that $A$ and its complement both have positive length. Then there is a point $x$ in $A$ at which $s_r(x)$ tends to $1$ when $r$ tends to $0$, and a point $y$ outside $A$ at which $s_r(y)$ tends to $0$. But $s_r(x) = s_r(y)$ for each $r$. This is a contradiction. The fractions are such a set, and so is their complement. ([The problem on its own](/atom/x.ana.density.many-periods).)
:::
