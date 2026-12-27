---
id: dev.ana.spread.segment.shadow-of-a-circle
title: What does a charge want?
status: draft
commission: the reading "what-charge-want" of the inquiry "heat-wave" in docs/proposals/levels, written in the lane "c5" of issue 1645
checks: dev.ana.spread.segment.shadow-of-a-circle/checks/
mathematics: dev.ana.spread.segment.shadow-of-a-circle/mathematics.yaml
assumes: []
---

Four equal charges sit on a segment and push each other away. They can slide along the segment, but they cannot leave it. After a while they come to rest.

Two of them sit at the ends, of course. If the segment goes from $-1$ to $1$, one might expect the other two at $-\frac13$ and $\frac13$, at equal distances.

:::write guess line
Is this right? Or do the two inner charges sit nearer to the middle, or nearer to the ends?
:::

And how would a hundred charges sit, or a million? There is a simple rule for it, and to see it one must leave the segment and [look at a circle from the side][^shadow].

[^shadow]: ![shadow]
  Twelve points at equal distances on a circle, and their shadows on a diameter.

## Four charges

We live in the plane on this page. There two equal charges at the distance $r$ push each other away with [the force $\frac1r$][^force].

[^force]: Between point charges in space the force is $\frac1{r^2}$. The force $\frac1r$ belongs to long straight parallel wires, of which one sees only the points where they cross the plane. It is the law that fits to harmonic functions in the plane, as we shall see. A metal disc in space behaves differently from what follows.

:::pause
Let the charges sit at $-1$, $-x$, $x$ and $1$. Which forces act on the one at $x$? For which $x$ do they cancel?
+++
The charges at $-1$ and $-x$ push it to the right with $\frac1{1 + x}$ and $\frac1{2x}$, and the one at $1$ pushes it to the left with $\frac1{1 - x}$. So $\frac1{2x} = \frac1{1 - x} - \frac1{1 + x} = \frac{2x}{1 - x^2}$. This gives $4x^2 = 1 - x^2$, and $x = \frac1{\sqrt5}$, about $0.447$.
:::

So the inner charges sit [nearer to the ends][^four] than at $\frac13$. The space in the middle is wider than the two others.

[^four]: ![four]
  Above, equal distances. Below, the four charges at rest.

:::recall guess
They sit at $\pm0.447$, nearer to the ends.
:::

## Energy

A force that is $\frac1r$ comes from an energy. To bring two charges to the distance $r$ costs $\ln\frac1r$, up to a constant, for this function has the slope $-\frac1r$. The charges look for the place where [the sum over all pairs][^pairs] is as small as possible.

[^pairs]: So they look for the places where the *product* of all distances is as large as possible, because the logarithm turns products into sums.

Now let there be so many charges that we no longer count them. We spread a total charge of $1$ over a closed bounded set $K$ in the plane, in some way $\mu$. The [potential][^potential] at a point $x$ and the energy are

$$\begin{gathered} U(x) = \int\ln\frac1{|x - y|}\,d\mu(y), \\ I(\mu) = \int U(x)\,d\mu(x) . \end{gathered}$$

:::aloud
$\mu$ | mu
$d\mu(y)$ | d mu of y
$I(\mu)$ | I of mu
:::

[^potential]: The integral means: add over all places $y$, each with the share of the charge that sits there. So $U(x)$ is the energy that a further unit of charge needs at $x$. The energy may be infinite: if all the charge sits in one point, it is.

If the potential has the same value on all of $K$, no charge gains anything by moving within $K$. So we look for a way to spread the charge that makes the potential constant.

## The circle

For a circle of radius $1$ it is clear by symmetry: spread the charge evenly. The potential is the same at each of its points. But how large is it? And what is it inside?

Let $x$ be a point *outside* of the circle. As a function of $y$, $\ln|x - y|$ is [harmonic][^harmonic] where $y \ne x$, so in the whole disc. Then its average over the circle is its value in the centre:

$$U(x) = -\ln|x| \quad\text{for } |x| > 1 .$$

[^harmonic]: [What does the boundary know about the inside?](/read/dev.ana.spread.settle.four-plates) Harmonic functions are those that have in each centre the average over the circle around it. That $\ln\frac1{|x|}$ is one of them was the key to the needle.

:::pause
Let $x$ be *inside*, $x \ne 0$. For $|y| = 1$ one has $|x - y| = |1 - \bar xy|$, if one takes $x$ and $y$ as complex numbers. Where is $\ln|1 - \bar xy|$ harmonic as a function of $y$? What is $U(x)$?
+++
It is harmonic where $\bar xy \ne 1$. As $|\bar x| < 1$, this holds in the whole disc. So the average over the circle is the value at $y = 0$, which is $\ln1 = 0$. So $U(x) = 0$ everywhere inside.
:::

So the potential is $0$ at every point inside, and it is [$0$ on the circle too][^on]. Inside the circle there is no force at all. If a disc is filled with charge, all of it runs to the rim, and once it is there, nothing in the inside pushes it any more.

[^on]: This needs a word, for on the circle the function has a point where it is infinite. The average of $\ln|1 - e^{i\theta}|$ over all angles is $0$. A short proof with $\sin2\varphi = 2\sin\varphi\cos\varphi$ is [here, in the first step](/atom/ana.spread.segment.proof).

::drills four

## The shadow

Now the segment from $-1$ to $1$. Take the circle with its even charge and let every point fall straight down on the segment. The point $w = e^{i\theta}$ falls on $\cos\theta$. We claim that *the shadow has a constant potential*.

A point of the segment is $\cos\alpha$, and it is the shadow of $z = e^{i\alpha}$. All we need is a little identity.

:::aloud
$e^{i\theta}$ | e to the i theta
$\bar w$ | w bar
:::

:::pause
For the points $z = e^{i\alpha}$ and $w = e^{i\theta}$ one has $|z - w| = 2\left|\sin\frac{\alpha - \theta}2\right|$. What is $|z - w| \cdot |z - \bar w|$?
+++
It is $4\left|\sin\frac{\alpha - \theta}2\sin\frac{\alpha + \theta}2\right| = 2\,|\cos\theta - \cos\alpha|$, by the formula for the difference of two cosines.
:::

So the distance of two shadows is half the product of two distances on the circle. Take logarithms:

$$\begin{aligned} \ln\frac1{|\cos\alpha - \cos\theta|} = {}&\ln2 + \ln\frac1{|z - w|} \\ &+ \ln\frac1{|z - \bar w|} . \end{aligned}$$

Now take the average over all $w$ on the circle. The second term gives the potential of the circle at $z$, which is $0$. The third term gives the same, for $\bar w$ runs through the circle as evenly as $w$. So the potential of the shadow is $\ln2$, at every point of the segment.

How much charge lies between two points of the segment? As much as on the two arcs above and below.

:::pause
Which part of the charge lies between $-\frac12$ and $\frac12$? Which part would it be if the charge were spread evenly over the segment?
+++
$\cos\theta$ is between $-\frac12$ and $\frac12$ for $\theta$ between $60$ and $120$ degrees, and again below. That is $120$ of $360$ degrees, one third. Spread evenly it would be one half.
:::

So the charge [crowds near the ends][^density]. This is the rule for a million charges: put them on the circle at equal distances, and look from the side.

[^density]: ![density]
  How dense the charge is on the segment: $\frac1{\pi\sqrt{1 - x^2}}$. Near the ends it grows without a bound, and yet the total is $1$. Dotted: the charge spread evenly.

::drills shadow

## Why constant means best

We have a way to spread the charge that has a constant potential. Does another way perhaps have less energy? One inequality decides.

:::atom ana.potential.energy | The energy is not less in between
Let $\mu$ and $\nu$ be two ways to spread a charge $1$ over $K$, both with finite energy, and let $I(\mu, \nu) = \int U_\mu\,d\nu$ be the energy between the two. Then

$$2\,I(\mu, \nu) \le I(\mu) + I(\nu),$$

with equality only for $\mu = \nu$.
:::

It says that the difference $\mu - \nu$, which has the total charge $0$, [has a positive energy][^positive]. We use it here without its proof.

[^positive]: [The proof](/atom/ana.potential.energy.proof). On the circle one can see it with waves. There $\ln\frac1{|1 - e^{i\theta}|} = \sum_{n \ge 1}\frac{\cos n\theta}n$, and every wave has the positive factor $\frac1n$. Only the constant wave is missing, and it does not occur in a charge with the total $0$.

:::pause
Let $\mu$ have the constant potential $c$ on $K$. What are $I(\mu)$ and $I(\mu, \nu)$? What follows for $I(\nu)$?
+++
Both are integrals of the constant $c$ over a total charge of $1$, so both are $c$. The inequality says $2c \le c + I(\nu)$. So $I(\nu) \ge c = I(\mu)$, with equality only for $\nu = \mu$.
:::

So a constant potential means the least energy, and there is no second way to reach it. For the segment the least energy is $\ln2$, for the circle it is $0$.

## How large is a set?

The more room a set has, the less energy the charge needs. So the least energy $V$ measures a kind of size. To have a number that grows with the set, one takes $e^{-V}$.

:::atom ana.potential.capacity | Capacity
Let $K$ be closed, bounded and not empty, and let $V$ be the smallest energy of a charge $1$ on $K$, or $\infty$. The number $e^{-V}$ is the *capacity* of $K$.

A larger set has at least the same capacity. If $K$ is enlarged by the factor $r$, its capacity is multiplied by $r$. A countable set has the capacity $0$.
:::

A circle of radius $1$ has the capacity $e^0 = 1$, and [the whole disc][^disc] has the same. The segment from $-1$ to $1$ has the capacity $e^{-\ln2} = \frac12$. By the rule for the factor $r$:

[^disc]: The even charge on the circle is also a charge on the disc, and its potential is $0$ on the whole disc. So it has the least energy there too.

:::atom ana.spread.segment | The capacity of a segment
The capacity of a segment of length $\ell$ is $\frac\ell4$.
:::

A quarter of its length: as much as a circle whose diameter is half the segment. A segment has no area at all, and yet it is not small in this sense. A single point is.

::drills size

## Back to the needle

[A needle that is only one point][^needle] is not noticed by the temperature of a plate. Its capacity is $0$. Now take a thicker one, a small disc of radius $\kappa$ in the middle of a disc of radius $1$. Keep the needle at $1$ degree and the rim at $0$.

[^needle]: The last section of [What does the boundary know about the inside?](/read/dev.ana.spread.settle.four-plates)

:::pause
Find the state of rest from the function $\ln\frac1{|x|}$. How warm is it at $|x| = \frac1{10}$, if the needle has the radius $\kappa = 10^{-6}$?
+++
$u = \frac{\ln(1/|x|)}{\ln(1/\kappa)}$ is harmonic, $0$ on the rim and $1$ on the needle. At $|x| = \frac1{10}$ it is $\frac{\ln10}{6\ln10} = \frac16$.
:::

A sixth of a degree, from a needle of a millionth! The needle has to become unbelievably thin before the plate forgets it. But at capacity $0$ [it is forgotten completely][^zero].

[^zero]: We take it on trust in general: if a closed set of capacity $0$ is taken out of a disc, then a bounded harmonic function on the rest does not notice that something is missing.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Charges that push each other away with the force $\frac1r$ look for the largest product of distances. On a segment they crowd near the ends.
- Spread evenly on a circle, they have the potential $0$ on the whole disc. So no charge stays inside.
- The best charge on a segment is the shadow of the even charge on a circle, because the distance of two shadows is half the product of two distances on the circle.
- A constant potential means the least energy. One inequality shows it.
- The least energy gives a size for sets. A segment has a quarter of its length, and a point has nothing.
:::

:::write proof proof | From memory
Let the charge $\mu$ with the total $1$ on $K$ have a potential that is equal to the constant $c$ at every point of $K$. You may use that $2I(\mu, \nu) \le I(\mu) + I(\nu)$ for each charge $\nu$ on $K$ with the total $1$ and with finite energy, with equality only for $\nu = \mu$. Show that $\mu$ is the only charge with the least energy. Then find the capacity of the segment from $-1$ to $1$, if you know that $c = \ln2$ there.
+++ hint
Integrate the potential of $\mu$ once over $\mu$ and once over $\nu$.
+++
$I(\mu) = \int U_\mu\,d\mu = c$, and $I(\mu, \nu) = \int U_\mu\,d\nu = c$, since both have the total $1$. So $2c \le c + I(\nu)$, and $I(\nu) \ge c$. If $I(\nu) = c$, there is equality in the inequality, and so $\nu = \mu$. Charges with infinite energy have more energy than $c$ anyway. So the least energy is $c$. For the segment it is $\ln2$, and the capacity is $e^{-\ln2} = \frac12$.
:::

## Problems

:::write fields short | Not only for charges in the plane
Four charges on the segment from $-1$ to $1$ push each other away with the force $\frac1{r^2}$, as points in space do. Do the inner ones sit nearer to the ends or nearer to the middle than $\frac1{\sqrt5}$? Set up the equation, and decide it without solving it exactly. What do you expect if the force is $\frac1{r^k}$ with a very large $k$?
+++ hint
Put $x = \frac1{\sqrt5}$ and $x = \frac13$ into the forces and see in which direction the charge is pushed.
+++
On the charge at $x$ the force to the right is $\frac1{(1 + x)^2} + \frac1{4x^2} - \frac1{(1 - x)^2}$. At $x = \frac1{\sqrt5}$ the first is about $0.48$, the second is $1.25$, and the third is about $3.27$. So it is pushed towards the middle. At $x = \frac13$ we get $\frac9{16} + \frac94 - \frac94 > 0$, so there it is pushed to the end. The place of rest lies between $\frac13$ and $\frac1{\sqrt5}$. The faster the force falls with the distance, the more only the nearest neighbour counts. So for large $k$ the charges sit nearly at equal distances, at $\pm\frac13$.
:::

:::write integers short | Whole numbers feel the size
Let $d_n(K)$ be the largest geometric mean of the $\frac{n(n - 1)}2$ distances between $n$ points of $K$. It is a fact that $d_n(K)$ tends to the capacity of $K$. Consider polynomials $x^n + a_{n - 1}x^{n - 1} + \cdots + a_0$ with integer coefficients and $n$ different roots, all of them real. Show: if all roots lie in a fixed segment of length less than $4$, then the degree $n$ is bounded. For this you may use that the product of the squares of all differences of the roots is an integer. Then show with the numbers $2\cos\frac{2\pi k}m$ that this is false for the segment from $-2$ to $2$.
+++ hint
How small can a positive integer be? And of which integers is $2\cos\frac{2\pi k}m$ a sum?
+++
The product $P$ of all distances between the roots is not $0$, and $P^2$ is an integer. So $P \ge 1$, and the geometric mean of the distances is at least $1$. So $d_n(K) \ge 1$. But the capacity of a segment of length $\ell < 4$ is $\frac\ell4 < 1$, so $d_n(K) < 1$ for all large $n$. Such $n$ cannot occur. For the second part let $\zeta = e^{2\pi i/m}$. Then $2\cos\frac{2\pi k}m = \zeta^k + \zeta^{-k}$. There is a polynomial $T$ with integer coefficients, leading coefficient $1$ and degree $m$ such that $T\left(z + \frac1z\right) = z^m + \frac1{z^m}$. So the numbers $2\cos\frac{2\pi k}m$ are roots of $T - 2$. Its different roots are these numbers, about $\frac m2$ of them, all between $-2$ and $2$. The product of the different factors in $\mathbb Q[x]$ has integer coefficients by Gauss's lemma, and its roots are all different. So the degree is not bounded. The number $4$, a length in number theory, is a capacity.
:::
