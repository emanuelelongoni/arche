---
id: dev.ana.fractals.projections.dust-in-the-light
title: Can one see how large a dust is from its shadows?
status: draft
commission: the reading "how-is-dimension-seen-from-below" of the inquiry "measure" in docs/proposals/levels, written in the lane "c2" of issue 1645
mathematics: dev.ana.fractals.projections.dust-in-the-light/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Take all points of the plane whose two coordinates both lie in the [Cantor set][^cantor] $C$. This is a dust $E = C \times C$: no two of its points are joined by a curve in it.

[^cantor]: The numbers in $[0, 1]$ that can be written in base three without the digit $1$. [How large is a set of measure zero?](/read/dev.ana.fractals.measure.two-copies)

Let light fall on it from above. Its shadow on the floor is $C$, a dust again. Now [turn the light][^shadows] by $45$ degrees. What is the shadow now?

[^shadows]: ![shadows]
  The dust after three steps. The light from above leaves gaps. The light along the other diagonal leaves none.

:::pause
In this direction the shadow of $(x, y)$ is given by the number $x + y$, up to a scale. Which numbers are sums of two numbers from $C$? Take $\frac t2$ in base three, for a number $t$ in $[0, 2]$.
+++
All numbers in $[0, 2]$. The digits of $\frac t2$ are $0$, $1$ or $2$. So the digits of $t$, before one carries, are $0$, $2$ or $4$, and each of them is a sum of two digits $0$ or $2$. So $t = x + y$ with $x$ and $y$ in $C$. *The shadow has no gap at all.*
:::

So a dust can throw the shadow of a solid segment. $E$ has the dimension $\frac{\ln4}{\ln3} \approx 1.26$, more than a line. From above the shadow has only the dimension $\frac{\ln2}{\ln3} \approx 0.63$. Along the diagonal it has the dimension $1$, and more is not possible on a line.

::live ana-fractals/turn-light

:::write guess line
A closed and bounded set $E$ in the plane has the dimension $d$. What do you expect for the dimension of its shadow in most directions?
:::

## Counting boxes sees too much

First a wrong turn, since it is so tempting. To find the dimension of a set one can count. Let $N(\delta)$ be the smallest number of pieces with diameters of at most $\delta$ that cover the set. For a segment $N(\delta)$ grows like $\frac1\delta$, for a square like $\frac1{\delta^2}$. So look at the exponent, that is, at the limit of

$$\frac{\ln N(\delta)}{\ln\frac1\delta} \qquad\text{for } \delta \to 0 ,$$

if it exists. It is called the *box dimension*. For the Cantor set one gets $\frac{\ln2}{\ln3}$.

:::pause
Calculate it for the set of the fractions between $0$ and $1$. Compare with the Hausdorff dimension.
+++
Finitely many pieces cover the fractions. Their closures have the same diameters, and they cover the closure of the set, which is all of $[0, 1]$. So $N(\delta)$ is at least $\frac1\delta$, and the box dimension is $1$. But the set is countable, and its Hausdorff dimension is $0$.
:::

:::atom ana.fractals.box | Counting boxes
Let $E$ be a bounded set in $\mathbb R^d$ that is not empty. Its Hausdorff dimension is at most the lower limit of $\frac{\ln N(\delta)}{\ln\frac1\delta}$ for $\delta \to 0$. A set and its closure have the same numbers $N(\delta)$, if one uses closed pieces.
:::

The reason for the difference is that the counted pieces all have about the same size. The Hausdorff measure may pay for the first point with a small piece, for the second one with a much smaller one, and so on. So counting gives upper bounds, never lower ones.

For shadows we need a lower bound. We have to show that they are *not* small.

::drills boxes

## A mass on the dust

There is one tool for lower bounds: a mass of which no small piece carries too much. If $\mu(U) \le c\,|U|^s$ for all small closed sets $U$ and $\mu(E) > 0$, then $\dim E \ge s$. For $C \times C$ we know such a mass, from throwing coins. But is there one on *every* closed and bounded set with the dimension $d$?

:::atom ana.fractals.frostman | Frostman's lemma
Let $E \subseteq [0, 1]^d$ be closed and $s > 0$ with $H^s(E) > 0$. Then there are a measure $\mu$ with $0 < \mu(E) < \infty$ that gives nothing to the complement of $E$, and a number $c$ with $\mu(U) \le c\,|U|^s$ for all Borel sets $U$.
:::

The idea is a tree. Divide the unit square into four squares, each of them into four, and so on, $m$ times. Give each of the smallest squares that meet $E$ as much mass as it may have, $2^{-ms}$. Now go up the tree.

:::pause
At the next level some square with side $2^{-k}$ may have more than the $2^{-ks}$ that it is allowed to have. What do you do? At the end, why is the whole mass not very small?
+++
Make all the mass inside this square smaller by one factor, such that it has exactly $2^{-ks}$. Go on to the next level. At the end each point of $E$ lies in some square that is *full*, that is, one that has all the mass it may have. The largest full squares cover $E$, and they have no common inner points. Their masses are the $s$-th powers of their sides, up to a constant factor the price of a cover. And no cover of $E$ is arbitrarily cheap, since $H^s(E) > 0$.
:::

Then let $m$ grow and pass to a limit of the masses. That this works is [a proof of its own][^frost].

[^frost]: One chooses a subsequence for which the mass of every square converges. [The proof of Frostman's lemma](/atom/ana.fractals.frostman.proof). A similar thought decides how much water flows through a network: the largest flow is as large as the smallest cut.

So covers and masses are two sides of one thing. A closed and bounded set is large exactly if it can carry a mass that is well spread out.

## Energy

Now carry the mass along with the light. The image of $\mu$ on the floor is a mass on the shadow. If it is well spread out too, the shadow is large. But is it? From above whole columns fall onto one point.

For a single direction we cannot say much. So let us ask about the average over all directions. A condition like "no small piece carries more than …" is hard to average. We need *a number* that is finite if the mass is well spread out.

:::pause
Think of the mass as a charge. Parts of it that are very close to each other cost much energy. Suppose that $\mu(U) \le c\,|U|^s$ for all Borel sets $U$ in the plane, and let $0 < t < s$. Is $\int\frac{d\mu(y)}{|x - y|^t}$ finite?
+++
Cut the space around $x$ into rings with the distances between $2^{-k-1}$ and $2^{-k}$. Each ring lies in a disc with the diameter $2 \cdot 2^{-k}$. So it has at most the mass $c\,2^s2^{-ks}$, and there $\frac1{|x - y|^t} \le 2^t2^{kt}$. So the ring contributes at most a constant times $2^{-k(s - t)}$. The sum over all $k \ge 0$ is finite, because $t < s$. What is farther away than $1$ contributes at most the whole mass.
:::

The bound does not depend on $x$. So the *energy*

$$I_t(\mu) = \iint\frac{d\mu(x)\,d\mu(y)}{|x - y|^t}$$

is finite for each $t$ with $0 < t < s$. There is also a way back.

:::pause
Suppose that $I_t(\mu)$ is finite for a finite mass $\mu > 0$ on a set $F$. Why does $F$ have at least the dimension $t$?
+++
The inner integral is finite for almost every $x$. So there is a number $M$ such that it is at most $M$ for all $x$ in a part $F'$ with positive mass. Keep only the mass on $F'$. If a small set $U$ contains a point $x$ of $F'$, all points $y$ of $U$ have $\frac1{|x - y|^t} \ge \frac1{|U|^t}$. So $U$ carries at most $M\,|U|^t$ of this mass. This is the bound we know.
:::

::drills energy

## The average over all directions

For an angle $\theta$ let $p_\theta(x) = x_1\cos\theta + x_2\sin\theta$ be the shadow of $x = (x_1, x_2)$. Let $\mu_\theta$ be the image of $\mu$ under $p_\theta$. What is its energy?

:::pause
[Two points][^two] have the distance $|x - y|$, and the line through them has the angle $\beta$. How far apart are their shadows?
+++
$|p_\theta(x) - p_\theta(y)| = |x - y|\,|\cos(\theta - \beta)|$.
:::

[^two]: ![two]
  Two points and their shadows. If the light falls along the line through them, both shadows are the same.

So the energy of the shadow is

$$I_t(\mu_\theta) = \iint\frac{d\mu(x)\,d\mu(y)}{|x - y|^t\,|\cos(\theta - \beta)|^t} ,$$

where $\beta$ depends on $x$ and $y$. (Pairs with $x = y$ do not count, for they have no mass if $I_t(\mu)$ is finite.) For a fixed $\theta$ the second factor can be terrible. Now integrate over $\theta$ from $0$ to $\pi$. Everything is positive, so [the order does not matter][^order].

[^order]: [May one integrate in either order?](/read/dev.ana.measure.fubini.two-ways-to-slice)

:::pause
Do the integral over $\theta$ first. What is left of the angle $\beta$? For which $t$ is the result finite?
+++
$|\cos|$ has the period $\pi$. So $\int_0^\pi\frac{d\theta}{|\cos(\theta - \beta)|^t}$ is the same number $\kappa$ for each $\beta$. Near its zero the cosine behaves like the distance from it. So $\kappa$ is finite exactly for $t < 1$.
:::

So for $0 < t < 1$

$$\int_0^\pi I_t(\mu_\theta)\,d\theta = \kappa\,I_t(\mu) .$$

The bad directions cannot spoil the average. If $I_t(\mu)$ is finite, then the energy of the shadow is finite in almost every direction. And then the shadow has at least the dimension $t$.

:::atom ana.fractals.projections | Shadows of a plane set
(Marstrand) Let $E$ be a closed and bounded set in the plane that is not empty. For almost every angle $\theta$ the shadow $p_\theta(E)$ has the dimension of $E$, or $1$, if $\dim E > 1$.
:::

*Proof.* A shadow does not increase distances. So it never has a larger dimension than $E$, and on a line there is no dimension larger than $1$. Now let $t$ be positive, smaller than $1$ and smaller than $\dim E$. Choose $s$ with $t < s < \dim E$. Then $H^s(E)$ is infinite, and by the lemma there is a mass on $E$ with $\mu(U) \le c\,|U|^s$. (Shrink $E$ and move it into the unit square first.) Its energy $I_t(\mu)$ is finite. So almost every shadow has at least the dimension $t$. Do this for a sequence of numbers $t$ that tends to the smaller one of $1$ and $\dim E$. The exceptions for all of them together still have the length $0$. If $\dim E = 0$, there is nothing to prove. $\blacksquare$

:::recall guess
In almost every direction the shadow is as large as it can be: the smaller one of $d$ and $1$. Directions like the one from above, where the dust hides behind itself, are rare. This elegant proof with the energy is due to Kaufman.
:::

::drills directions

So the first of our two pictures was the exception. The dust $C \times C$ has a dimension larger than $1$, and in almost every direction its shadow has the dimension $1$. A measurement in a single direction can deceive. A measurement in a direction chosen at random almost surely does not.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Counting pieces of one size gives an upper bound for the dimension. It cannot tell a set from its closure.
- A closed and bounded set with $H^s(E) > 0$ and $s > 0$ carries a mass that is as well spread out as $s$ asks. One finds it by reducing the mass wherever there is too much.
- A condition for all small pieces is hard to average. An energy is a number, and one can integrate it over all directions.
- In almost every direction the shadow of a closed and bounded set in the plane, that is not empty, has the dimension of the set, or $1$, if the set has more.
:::

:::write proof proof | From memory
Let $\mu$ be a finite measure on the plane with $I_t(\mu) < \infty$ and $0 < t < 1$, and let $\mu_\theta$ be its image under the shadow in the direction $\theta$. Show that $I_t(\mu_\theta)$ is finite for almost every $\theta$.
+++ hint
Integrate the energy over $\theta$ and change the order.
+++
As $I_t(\mu)$ is finite, the pairs with $x = y$ have the mass $0$. For the others let $\beta$ be the angle of $x - y$. Then $|p_\theta(x) - p_\theta(y)| = |x - y|\,|\cos(\theta - \beta)|$. All integrands are positive, so the order may be changed: $\int_0^\pi I_t(\mu_\theta)\,d\theta = \iint\frac1{|x - y|^t}\left(\int_0^\pi\frac{d\theta}{|\cos(\theta - \beta)|^t}\right)d\mu(x)\,d\mu(y)$. The inner integral is a number $\kappa$ that does not depend on $\beta$, since the period of $|\cos|$ is $\pi$, and it is finite because $t < 1$. So the whole is $\kappa\,I_t(\mu) < \infty$. A function with values in $[0, \infty]$ and a finite integral is finite at almost every point.
:::

## Problems

:::write sums proof | Sums of dusts
Let $A$ and $B$ be closed and bounded sets of numbers, not empty. For a number $t$ let $A + tB$ be the set of all $a + tb$ with $a$ in $A$ and $b$ in $B$. Show that for almost every $t$ the set $A + tB$ has the dimension of $A \times B$, or $1$, if this is smaller. What does it say for the Cantor set and $C + tC$? Which value of $t$ is an exception?
+++ hint
Compare $a + tb$ with a shadow of $(a, b)$.
+++
Let $t = \tan\theta$ with $-\frac\pi2 < \theta < \frac\pi2$. Then $p_\theta(a, b) = \cos\theta\,(a + tb)$. So $A + tB$ is the shadow of $A \times B$, made larger by the factor $\frac1{\cos\theta}$, and this does not change the dimension. The set $A \times B$ is closed and bounded. So the statement holds for all $\theta$ outside a set of length $0$. (The shadows have the period $\pi$ up to a reflection, so it does not matter that we take another interval of angles.) The tangent has a bounded slope on each smaller closed interval, so it carries sets of length $0$ to sets of length $0$. For the Cantor set $\dim(C \times C) = \frac{\ln4}{\ln3} > 1$. So $C + tC$ has the dimension $1$ for almost every $t$. For $t = 0$ the set is $C$, with the dimension $\frac{\ln2}{\ln3}$.
:::

:::write reciprocal proof | One list of points
Let $E$ be the set of the numbers $0, 1, \frac12, \frac13, \frac14, \dots$ Find its Hausdorff dimension and its box dimension.
+++ hint
Take $\delta = \frac1{n(n + 1)}$. Which points are more than $\delta$ apart, and how do you cover the others?
+++
$E$ is countable, so its Hausdorff dimension is $0$. Let $\delta = \frac1{n(n + 1)}$. The points $1, \frac12, \dots, \frac1n$ are more than $\delta$ apart, so one needs at least $n$ pieces. On the other hand $n + 1$ intervals of the length $\delta$ cover $\left[0, \frac1n\right]$, and $n$ more pieces cover the other points. So $n \le N(\delta) \le 2n + 1$, while $\frac1\delta$ lies between $n^2$ and $(n + 1)^2$. So the quotient of the logarithms tends to $\frac12$. For $\delta$ between two of these values $N(\delta)$ lies between the two numbers, and the limit is the same. So the box dimension is $\frac12$. A single list of points already deceives the counting.
:::
