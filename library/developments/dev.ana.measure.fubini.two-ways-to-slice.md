---
id: dev.ana.measure.fubini.two-ways-to-slice
title: May one integrate in either order?
status: draft
commission: the reading "may-one-integrate-either-order" of the inquiry "limit-integral" in docs/proposals/levels, written in the lane "c2" of issue 1645
mathematics: dev.ana.measure.fubini.two-ways-to-slice/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Here is a function on the square $0 < x \le 1$, $0 < y \le 1$:

$$f(x, y) = \frac{x^2 - y^2}{(x^2 + y^2)^2} .$$

We want the volume under its graph, where volume below the ground counts as negative. So cut it into thin slices and add them up. One can cut in two directions. Fix $x$ first and integrate over $y$. This is easy, for $\frac y{x^2 + y^2}$ has just this function as its slope in $y$. The slice at $x$ has the area

$$\int_0^1 f(x, y)\,dy = \frac1{1 + x^2} .$$

All slices together give $\displaystyle\int_0^1\frac{dx}{1 + x^2} = \frac\pi4$.

:::pause
Now cut in the other direction: integrate first over $x$ and then over $y$. You need not calculate again.
+++
If one exchanges $x$ and $y$, the function changes its sign: $f(y, x) = -f(x, y)$. So the other order gives $-\frac\pi4$.
:::

Both calculations are right. But a loaf of bread does not change its volume if one cuts it lengthwise. What went wrong?

:::write guess line
Where in the square do you suspect the trouble? And what would you forbid, so that it cannot happen?
:::

## Two infinite heaps

Look at [the signs][^signs]. Below the diagonal, where $y < x$, the function is positive, and above it negative. Close to the corner $(0, 0)$ it becomes as large as one likes, on both sides.

[^signs]: ![signs]
  Positive below the diagonal, negative above it. The darker, the larger is the absolute value. In the corner both are without bound.

:::pause
Find the volume of the positive part alone. The slice at $x$ goes from $y = 0$ to $y = x$.
+++
The area of the slice is $\frac x{x^2 + x^2} = \frac1{2x}$. And $\int_0^1\frac{dx}{2x}$ is infinite. The negative part is its mirror image, so it is infinite too.
:::

So we have a heap of infinite volume and a hole of infinite volume, and we ask how much more earth is in the heap than in the hole. This question has no answer. *Infinity minus infinity can be made to come out as one likes.* Within each slice heap and hole nearly cancel, but in one direction they do it differently from the other.

One sees it clearly if one takes the corner away. Leave out the points with $x^2 + y^2 < r^2$, for some small $r > 0$. Then nothing is infinite, and both orders give the same number. This number must be $0$, for an exchange of $x$ and $y$ changes the sign. So for each $r > 0$ the answer is $0$. It is $0$ for every $r$, as small as one likes, and $\frac\pi4$ and $-\frac\pi4$ if the corner is not cut out.

::live ana-measure/own-corner

We have seen this with an [endless table of coins and debts][^table], which gave two sums, by rows and by columns.

[^table]: [May one add infinitely many numbers in any order?](/read/dev.ana.exchange.double-sum.coins-and-debts) A sum is an integral too, for the measure that counts points. So that page is a case of this one.

## The size of a set by its slices

What can be saved? Let us begin with the simplest functions, those that are $1$ on a set $E$ and $0$ elsewhere. The volume under such a function is the area of $E$. Cut $E$ into [upright slices or into level ones][^slices]. Is the sum of the lengths the same?

[^slices]: ![slices]
  The set $E$ with an upright slice $E_x$ and a level slice $E^y$. One adds up the lengths of the first ones over all $x$, or of the second ones over all $y$.

It does not cost more to ask this for any two spaces $X$ and $Y$ with [measures][^measure] $\mu$ and $\nu$. Let first both have finite size. A *rectangle* is a set $A \times B$ of all pairs $(x, y)$ with $x$ in $A$ and $y$ in $B$, where $A$ and $B$ are measurable. They may be dusts. We take all sets $E$ of pairs that arise from rectangles by complements and unions of sequences, and call them measurable. [In the plane][^plane] these are the Borel sets, if $A$ and $B$ are Borel sets.

[^measure]: A measure gives sizes from $0$ to $\infty$ to the measurable sets, and sizes add up along sequences of sets without common points.

[^plane]: Every open set of the plane is a union of a sequence of rectangles whose sides are intervals.

For a point $x$ of $X$ let $E_x$ be the slice of all $y$ with $(x, y)$ in $E$, and for $y$ in $Y$ let $E^y$ be the slice of all $x$ with $(x, y)$ in $E$. We ask whether

$$\int\nu(E_x)\,d\mu(x) = \int\mu(E^y)\,d\nu(y) .$$

:::pause
Check it for a rectangle $E = A \times B$. Then remember: how few sets are enough to know something about all?
+++
For $x$ in $A$ the slice is $B$, and for other $x$ it is empty. So the left side is $\nu(B)\mu(A)$, and in the same way the right side is $\mu(A)\nu(B)$. [What two rectangles have in common][^few] is a rectangle. So it is enough to show that the sets $E$ for which all goes well are closed under differences and under unions of growing sequences.
:::

[^few]: Let a collection contain some simple sets, among them the whole space and with two sets what they have in common. If it is closed under differences $E \setminus F$ with $F$ in $E$ and under unions of growing sequences, it contains everything that arises from the simple sets. [How few sets decide a measure?](/read/dev.ana.measure.generator.four-boxes)

*Differences.* If $F$ lies in $E$, the slice of $E \setminus F$ is $E_x \setminus F_x$. Its size is $\nu(E_x) - \nu(F_x)$, because all sizes are finite. So the integrals are subtracted on both sides.

*Growing unions.* The slices grow too, and their sizes grow to the size of the slice of the union. For growing functions the limit of the integrals is the integral of the limit. This holds on both sides.

So the two sides agree for all measurable sets $E$. (That the slices are measurable, and that their sizes are measurable functions of $x$ and of $y$, goes along in the same steps.) The common value is the size of $E$. We write it $(\mu \times \nu)(E)$. It is the only measure that gives each rectangle the product of the sizes of its sides.

:::pause
Push a stack of paper sideways, with a cat painted on its side. Why does the cat keep its area?
+++
Each level slice of the cat is only moved sideways, by an amount that depends on the height. So it keeps its length. The area is the integral of these lengths over the height, and so it does not change. One need not even push evenly: the sheets may be moved as one likes, if the pushed cat is still a measurable set.
:::

And if the spaces are infinite, as the line is? Take [growing windows][^windows]. It is enough if each of the spaces is the union of a sequence of sets of finite size.

[^windows]: If $X_n$ grows to $X$ and $Y_n$ to $Y$, all of finite size, use the result for the part of $E$ in $X_n \times Y_n$, and let $n$ grow.

## From sets to functions

Now the rest goes by itself. The equation holds for functions that are $1$ on a set and $0$ elsewhere. So it holds for sums of finitely many multiples of such functions. Each measurable function $f \ge 0$ is a limit of a growing sequence of such sums, and growing limits pass through all integrals. So for functions that are nowhere negative the order never matters, even if the result is infinite.

For a function with both signs take the positive part and the negative part, use the result for each, and subtract.

:::pause
Subtract? When may one do this?
+++
Only if both parts have a finite integral. This means that $|f|$ has a finite integral. Then the slices of both parts have finite integrals too, for almost every $x$ and almost every $y$, and all differences make sense. For the function of the opening both parts are infinite, and there the last step fails.
:::

:::atom ana.measure.fubini | Either order
Let $X$ and $Y$ each be the union of a sequence of sets of finite size, and let $f$ be a measurable function on the pairs $(x, y)$.

- (Tonelli) If $f \ge 0$, then

$$\begin{aligned}&\int\!\Bigl(\int f(x, y)\,d\nu(y)\Bigr)d\mu(x) \\ &\quad= \int\!\Bigl(\int f(x, y)\,d\mu(x)\Bigr)d\nu(y),\end{aligned}$$

and both are the integral of $f$ for the measure $\mu \times \nu$.

- (Fubini) The same is true for $f$ with real or complex values, if the integral of $|f|$ is finite. Then the inner integrals exist for almost every value of the other variable.
:::

The two halves work together. *First look at $|f|$, in the order that is easier.* This is allowed, for $|f| \ge 0$. If the result is finite, you may take $f$ in either order.

:::recall guess
The trouble sits in the corner, where the positive and the negative part both have infinite volume. If the function has one sign, or if the volume under $|f|$ is finite, it cannot happen.
:::

::drills orders

## What a second integral is good for

It sounds silly to make a double integral out of a single one. But one can win a lot by it. What is

$$\int_0^\infty\frac{e^{-x} - e^{-3x}}x\,dx \;?$$

There is no simple function with this slope. But the quotient is itself an integral: $\frac{e^{-x} - e^{-3x}}x = \int_1^3e^{-xy}\,dy$, for $x > 0$.

:::pause
Put it in, and exchange the order. Is it allowed?
+++
The function $e^{-xy}$ is positive, so it is allowed. For fixed $y$ we have $\int_0^\infty e^{-xy}\,dx = \frac1y$. So the result is $\int_1^3\frac{dy}y = \ln 3$.
:::

In the same way the area under the bell curve $e^{-x^2}$ comes [from a volume][^bell].

[^bell]: Its square is the volume under $e^{-x^2 - y^2}$, and this hill looks the same from all sides. [Which areas can be calculated?](/read/dev.ana.integral.gaussian.under-the-bell)

And here is an old friend. Let $f \ge 0$ be a measurable function on $X$. Look at the set of all pairs $(x, t)$ with $0 \le t < f(x)$. It is [the region under the graph][^layers].

[^layers]: ![layers]
  The region under a graph, with an upright and a level slice. The level slice at the height $t$ is the set of all $x$ with $f(x) > t$.

:::pause
Find its size in both ways, by upright and by level slices.
+++
The upright slice at $x$ has the length $f(x)$. The level slice at the height $t$ has the size $\mu(\{x : f(x) > t\})$. So

$$\int f\,d\mu = \int_0^\infty\mu(\{x : f(x) > t\})\,dt .$$

To add up by columns or by layers is the same thing.
:::

The new integral [was invented][^sorted] by sorting the values instead of the points. Now we see that both ways are two orders of one double integral.

[^sorted]: [What if one cuts the values and not the domain?](/read/dev.ana.measure.monotone.sorted-coins) There the formula is proved for every measure, also for those that are too large for this page.

::drills use

## One condition that nobody sees

For functions that are nowhere negative we have asked only that the spaces are made of a sequence of pieces of finite size. Is this just a convenience? Take the square with $0 \le x \le 1$ and $0 \le y \le 1$, and in it [the diagonal][^diagonal]. Measure the $x$-axis by length. But on the $y$-axis count points.

[^diagonal]: ![diagonal]
  The diagonal. Each upright slice is one point, and so is each level slice. On one axis a point has the size $1$, on the other $0$.

:::pause
Find the size of the diagonal by its upright slices, and then by its level slices.
+++
The upright slice at $x$ is one point of the $y$-axis. We count it: $1$. The integral of $1$ over $0 \le x \le 1$ is $1$. The level slice at $y$ is one point of the $x$-axis, and its length is $0$. The integral of $0$ is $0$.
:::

:::atom ana.integrate.false-any-measure | Not true
*For functions that are nowhere negative the order of two integrals never matters, whatever the two measures are.*
:::

Nothing is negative here, and nothing is infinite in the results. But if one counts points, sets of finite size are finite sets, and no sequence of finite sets fills an interval. So there are no windows. For the length, for counting on a sequence of points and for chances the condition is satisfied, and in practice one meets it nearly always.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To cut a volume into slices, in either direction, gives the same result if the function is nowhere negative. If it has both signs, the volume under $|f|$ must be finite. If it is not, the two orders may differ.
- So look at $|f|$ first, in the order that is easier.
- The proof begins with rectangles, where the size is a product. Few sets are enough to decide a measure, and then sums and growing limits do the rest.
- An integral that one cannot do may be half of a double integral that one can do.
- Each of the two spaces has to be the union of a sequence of sets of finite size. If one counts points on an interval, this fails.
:::

:::write proof proof | From memory
Let $\mu$ and $\nu$ be measures with $\mu(X)$ and $\nu(Y)$ finite. Say that a measurable set $E$ of pairs is *fair* if the sizes of its upright and level slices are measurable functions and $\int\nu(E_x)\,d\mu(x) = \int\mu(E^y)\,d\nu(y)$. Show that rectangles are fair, that $E \setminus F$ is fair if $E$ and $F$ are and $F$ lies in $E$, and that the union of a growing sequence of fair sets is fair. Why does this show that all measurable sets are fair? You may take for granted that all slices are measurable.
+++ hint
What are the slices of a difference and of a union?
+++
For $E = A \times B$ the slice $E_x$ is $B$ for $x$ in $A$ and empty for other $x$, so both integrals are $\mu(A)\nu(B)$. If $F$ lies in $E$, then $\nu((E \setminus F)_x) = \nu(E_x) - \nu(F_x)$, because the sizes are finite, and in the same way for the level slices. The integrals are finite, so one may subtract the two equations. If $E_1, E_2, \dots$ grow to $E$, the slices grow to the slice of $E$, so $\nu((E_n)_x)$ grows to $\nu(E_x)$, and the integrals grow to the integral of the limit, on both sides. What two rectangles have in common is a rectangle, and $X \times Y$ is one. A collection that contains such sets and is closed under these two steps contains everything that arises from them by complements and unions of sequences.
:::

## Problems

:::write lattice proof | Whole points in a moving set
Let $E$ be a Borel set of the plane. Move it by a vector $v = (s, t)$ with $0 \le s < 1$ and $0 \le t < 1$, and count the points with whole coordinates in it. Let $N(v)$ be their number.

1. Show that the average of $N(v)$ over all these $v$ is the area of $E$.
2. Let the area of $E$ be larger than $1$. Show that $E$ contains two different points whose difference has whole coordinates.
+++ hint
$N(v)$ is a sum over all points $g$ with whole coordinates. Exchange the sum and the integral.
+++
1. A point $g$ lies in the moved set exactly if $g - v$ lies in $E$. So $N(v)$ is the sum over all $g$ of a function of $v$ that is $1$ if $g - v$ is in $E$, and $0$ if not. Nothing is negative, so one may integrate first over $v$. For fixed $g$ the points $g - v$ run through a unit square $Q_g$, and the integral is the area of the part of $E$ in $Q_g$. The squares $Q_g$ cover the plane, each point once. So the sum is the area of $E$. The square of all $v$ has the area $1$, so this is the average.
2. If the average of $N(v)$ is larger than $1$, some value is larger than $1$, and so at least $2$. Then for some $v$ two different whole points $g$ and $h$ satisfy that $g - v$ and $h - v$ are in $E$. Their difference is $g - h$. This is the pigeonhole principle for areas, and the geometry of numbers begins with it. [Counting with tiles](/read/dev.ana.lebesgue.linear.slanted-cat) uses the same squares.
:::

:::write overlap proof | How much do two sets overlap?
Let $A$ and $B$ be Borel sets of the line of finite length. Move $B$ by $t$ and measure the overlap $h(t) = \lambda\bigl(A \cap (B + t)\bigr)$. Show that $\int h(t)\,dt = \lambda(A)\lambda(B)$. What follows if both lengths are positive?
+++ hint
The overlap is an integral over $x$. For which $t$ does a fixed point $x$ of $A$ count?
+++
A point $x$ lies in $B + t$ exactly if $x - t$ is in $B$. So $h(t) = \int k(x, t)\,dx$, where $k(x, t)$ is $1$ if $x$ is in $A$ and $x - t$ in $B$, and $0$ if not. This function is not negative, and it is measurable, since the pairs with $k = 1$ form a Borel set. Integrate first over $t$. For $x$ in $A$ the numbers $t$ with $x - t$ in $B$ form a mirrored and shifted copy of $B$ of the length $\lambda(B)$. So the result is $\lambda(A)\lambda(B)$. If both are positive, $h$ is not $0$ everywhere. So some shift of $B$ meets $A$ in a set of positive length, however thin the two dusts are.
:::
