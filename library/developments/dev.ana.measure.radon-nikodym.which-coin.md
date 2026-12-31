---
id: dev.ana.measure.radon-nikodym.which-coin
title: When has one measure a density for another?
status: draft
commission: the reading "when-has-one-measure-a-density" of the inquiry "averages" in docs/proposals/levels, written in the lane "c2" of issue 1645
mathematics: dev.ana.measure.radon-nikodym.which-coin/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

One of two coins is fair. The other one shows heads with the chance $\frac35$. Somebody has thrown one of them ten times, each throw independent of the others, and shows you the list:

$$H\;H\;T\;H\;H\;H\;T\;H\;T\;H .$$

Seven heads, three tails. Which coin was it?

You cannot know. But you can say how much better one coin explains the list than the other.

:::pause
What is the chance of exactly this list for the fair coin, and what is it for the loaded one? What is the ratio?
+++
For the fair coin the chance is $\frac1{2^{10}}$, as for every list of ten throws. For the loaded one it is $\left(\frac35\right)^7\left(\frac25\right)^3$. The ratio is $\left(\frac65\right)^7\left(\frac45\right)^3 \approx 1.8$. So the loaded coin explains the list almost twice as well.
:::

This ratio is a function on the set of all lists of ten throws. For a list with $k$ heads its value is

$$L_{10} = \left(\frac65\right)^k\left(\frac45\right)^{10 - k} .$$

It [translates one coin into the other][^coins]. If you know the chance of each list for the fair coin, you multiply by $L_{10}$ and have the chances for the loaded coin.

[^coins]: ![coins]
  The chances for $0$ to $10$ heads: light for the fair coin, dark for the loaded one. With six heads or more the loaded coin explains the list better.

Now let the list be endless.

:::pause
Someone shows you an endless list of throws of one of the two coins. Can you tell which one it was?
+++
Yes, [almost surely][^strong]. Look at the part of heads among the first $n$ throws. It tends to $\frac12$ for the fair coin and to $\frac35$ for the loaded one.
:::

[^strong]: By the [strong law of large numbers](/atom/ana.measure.strong-law): for independent throws of one coin the part of heads tends to the chance of heads, outside a set of lists with chance $0$.

There is no "almost twice as well" any more. The set of the lists in which the part of heads tends to $\frac35$ has the chance $1$ for one coin and the chance $0$ for the other. What has become of our ratio?

:::write guess line
$L_n$ is the ratio for $n$ throws, with $\left(\frac65\right)^k\left(\frac45\right)^{n - k}$ for $k$ heads. Suppose that the coin is fair. What happens to $L_n$ when $n$ grows? What happens to its average over all lists?
:::

## A factor at each point

Let $\mu$ and $\nu$ be finite measures on the same measurable sets of a space $X$. We say that $\nu$ has the *density* $h$ for $\mu$ if $h \ge 0$ is a measurable function with

$$\nu(A) = \int_Ah\,d\mu \qquad\text{for each measurable set } A .$$

So $h$ says how many times as much $\nu$ gives as $\mu$, at each place. For the coins with ten throws $L_{10}$ is the density. If $\nu$ is a mass and $\mu$ the volume, $h$ is the density of physics, in grams for each cubic centimetre.

When does a density exist? One condition is clear.

:::pause
Suppose that $\mu(A) = 0$. What does a density say about $\nu(A)$?
+++
$\nu(A) = \int_Ah\,d\mu = 0$, whatever the values of $h$ are. *Where $\mu$ gives nothing, $\nu$ must give nothing.* Zero times any factor is zero.
:::

For endless throws this fails, as we have just seen. So the loaded coin has no density for the fair one there. For the length on the line there is an even simpler example: the measure that gives $1$ to each set that contains the point $0$, and $0$ to the others. All of its mass lies on one point, and this point has the length $0$.

So here is a tempting guess. A measure on the line that gives nothing to each single point should have a density for the length. What else could be wrong?

:::pause
Choose a number in $[0, 1]$ as follows. Throw a fair coin again and again, and write $0$ for heads and $2$ for tails. Read the endless list [as digits in base three][^cantor]. What is the chance of a single number? In a set of which length does the number surely lie?
+++
A single number needs one list, and the first $n$ throws of a given list have only the chance $\frac1{2^n}$. So each number has the chance $0$. But after $n$ throws the number lies in one of $2^n$ intervals of the length $\frac1{3^n}$. So it surely lies in a set of length at most $\left(\frac23\right)^n$, for each $n$. So it lies in a set of length $0$.
:::

[^cantor]: ![runaway]
  The chances after $1$, $2$, $3$ and $4$ throws, drawn as areas. Each picture has the area $1$. The blocks become higher and higher and stand on less and less.

So the guess is wrong. The whole mass is spread out so finely that no point has any, and still it lies on a set of length $0$. It is not enough to look at points. One must look at all sets of size $0$. And then it *is* enough:

:::atom ana.measure.radon-nikodym | Densities
(Radon and Nikodym) Let $\mu$ and $\nu$ be finite measures on the same measurable sets of $X$. Suppose that $\nu(A) = 0$ for every $A$ with $\mu(A) = 0$. Then $\nu$ has a density for $\mu$. Two densities are equal at $\mu$-almost every point.
:::

::drills ratios

## Ask first for something bounded

How can one find $h$? We know only the two numbers $\nu(A)$ and $\mu(A)$ for each set, and at a single point both may be $0$. So one cannot divide.

And there is a second difficulty. We do not know how large $h$ will be. It may be unbounded. It would be easier to look for a function of which we know that it stays between $0$ and $1$.

:::pause
Go back to the two coins. Suppose that somebody has first chosen the coin, each with the chance $\frac12$, and then thrown it ten times. You see seven heads. What is now the chance that it was the loaded coin?
+++
It is the part of the loaded coin in both chances together, $\frac{L_{10}}{1 + L_{10}} \approx \frac{1.8}{2.8} \approx 0.65$. *This number always lies between $0$ and $1$*, however large $L_{10}$ is.
:::

This is the idea of von Neumann. Do not compare $\nu$ with $\mu$. Compare it with the sum $\mu + \nu$. Here $\nu$ is a part of the whole, and so its density $u$ should lie between $0$ and $1$. Afterwards one gets $h$ from $u$ by a small calculation.

:::pause
Which value of $u$ belongs to a point at which only $\nu$ gives something, and $\mu$ gives nothing?
+++
The value $1$. Everything there comes from $\nu$. And at a point where only $\mu$ gives something, $u$ is $0$.
:::

So the function $u$ also shows where the bad set lies on which no density is possible. We need no condition on $\nu$ at all, and we get more than we asked for.

## A vector that represents a measure

Let $\lambda = \mu + \nu$. Where does $u$ come from? Look at the real functions with an integrable square for $\lambda$. They form [a complete space with a scalar product][^l2],

$$\langle f, g\rangle = \int fg\,d\lambda .$$

[^l2]: Functions that are equal at almost every point count as the same. [What fills the gaps between functions?](/read/dev.ana.integrate.in-measure.running-block)

Integration for $\nu$ is a measurement on this space: it sends $g$ to the number $\int g\,d\nu$. It is linear. And it is continuous, because

$$\left|\int g\,d\nu\right| \le \sqrt{\nu(X)}\,\sqrt{\int g^2\,d\nu} \le \sqrt{\nu(X)}\,\|g\| .$$

In a complete space with a scalar product [each continuous linear measurement][^riesz] is the scalar product with one vector. So there is a function $u$ with

$$\int g\,d\nu = \int gu\,d\lambda \qquad\text{for each } g .$$

[^riesz]: The vector stands at a right angle to all $g$ that the measurement sends to $0$. In a plane or in space this is the normal of a plane. [The statement](/atom/ana.measure.riesz)

This is the whole trick. A density is a vector, and it exists because the space has no gaps.

:::pause
Take for $g$ the function that is $1$ on a measurable set $A$ and $0$ elsewhere. What does the formula say? Why is $0 \le u \le 1$ at almost every point?
+++
It says $\nu(A) = \int_Au\,d\lambda$, so $u$ is the density of $\nu$ for $\lambda$. On the set where $u < 0$ the integral of $u$ would be negative if this set had positive size, but $\nu$ is never negative. On the set where $u > 1$ the integral would be larger than $\lambda(A)$, but $\nu(A) \le \lambda(A)$.
:::

Now calculate $h$. We have $\int g\,d\nu = \int gu\,d\mu + \int gu\,d\nu$, so

$$\int g\,(1 - u)\,d\nu = \int gu\,d\mu ,$$

at first for each bounded measurable $g \ge 0$ and then, [by growing limits][^mono], for all measurable $g \ge 0$.

[^mono]: Cut $g$ off at the height $n$ and let $n$ grow. [What if one cuts the values and not the domain?](/read/dev.ana.measure.monotone.sorted-coins)

:::pause
Let $N$ be the set where $u = 1$. Find $\mu(N)$. Then let $A$ be a set outside $N$. Which $g$ makes the left side equal to $\nu(A)$?
+++
Take for $g$ the function that is $1$ on $N$ and $0$ elsewhere. The left side is $0$ and the right side is $\mu(N)$. So $\mu(N) = 0$. For $A$ outside $N$ take $g = \frac1{1 - u}$ on $A$ and $0$ elsewhere. Then $\nu(A) = \int_A\frac u{1 - u}\,d\mu$.
:::

So outside $N$ the density is $h = \frac u{1 - u}$, just as for the coins, where $u = \frac L{1 + L}$. If $\nu$ gives nothing to the sets with $\mu(A) = 0$, then $\nu(N) = 0$, and the theorem is proved. $\blacksquare$

And if $\nu$ does give something to such sets, we have found all of it in one single set $N$.

:::atom ana.density.decomposition | A part with a density and a part on a null set
(Lebesgue) Let $\mu$ and $\nu$ be finite measures on the same measurable sets. There are a measurable set $N$ with $\mu(N) = 0$ and a measurable function $h \ge 0$ such that

$$\nu(A) = \int_Ah\,d\mu + \nu(A \cap N)$$

for each measurable set $A$. The two parts are determined by $\mu$ and $\nu$.
:::

The second part is called the *singular part*. If it is all of $\nu$, the two measures are *singular* to each other: they live on two sets without a common point. This is the case for the two coins and endless lists. Here $N$ is the set of the lists in which the part of heads tends to $\frac35$.

:::recall guess
If $\frac kn$ tends to $\frac12$, then $\frac1n\ln L_n$ tends to $\frac12\ln\frac65 + \frac12\ln\frac45 = \frac12\ln\frac{24}{25}$. This is negative, and so $L_n$ tends to $0$, almost surely for the fair coin. After $1000$ throws with $500$ heads it is about $10^{-9}$. But its average over all lists of length $n$ is always $1$, for it is the sum of all chances of the loaded coin. The whole area sits on rarer and rarer lists. In the limit nothing of it is left, and the density of the part that has one is $0$.
:::

::drills splitting

::live ana-measure/own-throws

## Small balls find the density

The proof says that $h$ exists. It does not say how to see it. In physics one takes a small ball around the point and divides its mass by its volume. Does this work?

Let $\nu$ be a finite measure on the Borel sets of $\mathbb R^n$, and let $\mu$ be the volume. The volume of the whole space is not finite, but [the splitting works all the same][^sigma]. For the part with a density we already know the answer: [small averages find the function][^small], at almost every point. So the singular part remains. All of it lies on a set $N$ of volume $0$. Do small balls around a point *outside* $N$ notice it?

[^sigma]: Replace the volume by a finite measure with a positive density for it, for example $\int_Ae^{-|x|}\,dx$. It has the same sets of size $0$.

[^small]: [What do small averages say?](/read/dev.ana.lebesgue.differentiation.grain-under-the-glass)

:::pause
Remember the theorem on large averages. What does the same proof say about the points around which some ball has more than $t$ times its volume of a finite measure $\sigma$?
+++
Disjoint balls cannot hold more than there is. So a closed and bounded set of such points has a volume of at most $\frac{3^n}t$ times the mass that the balls contain. The function $|h|$ was never needed there, only the mass.
:::

Now put the complement of $N$ into an open set $U$ with $\sigma(U) < \varepsilon$. This is possible, because $\sigma$ gives nothing to the complement of $N$, and [open sets come close from outside][^open]. For points outside $N$ take only balls inside $U$. The points at which the ratio stays larger than $t$ for arbitrarily small balls then form a set of volume at most $\frac{3^n}t\varepsilon$. As $\varepsilon$ is arbitrary, the volume is $0$.

[^open]: For a finite Borel measure on $\mathbb R^n$ and a Borel set $B$ there are open sets that contain $B$ and have hardly more mass. [How few sets decide a measure?](/read/dev.ana.measure.generator.four-boxes)

:::atom ana.density.derivative | A density is found by small balls
Let $\nu$ be a finite measure on the Borel sets of $\mathbb R^n$, and let $h$ be the density of its first part for the volume $\lambda$. At almost every point $x$

$$\lim_{r \to 0}\frac{\nu(B(x, r))}{\lambda(B(x, r))} = h(x) .$$
:::

So a singular measure is invisible for small balls, at almost every point. Try it with the coin that writes digits in base three. All its mass is there, the total is $1$, and at almost every point the ratio is $0$ as soon as the ball is small enough.

## Gains and losses

A measure is never negative. But an account has gains and losses, and a charge can be positive or negative. Let $\sigma$ give a real number to each measurable set, such that the numbers of disjoint sets $A_1, A_2, \dots$ add up to the number of their union. One can always separate the gains from the losses.

:::atom ana.density.signed | A measure with signs is a difference of two measures
(Hahn and Jordan) There is a measurable set $P$ such that $\sigma(A) \ge 0$ for each measurable $A$ inside $P$, and $\sigma(A) \le 0$ for each measurable $A$ outside $P$. So $\sigma$ is the difference of two finite measures, one on $P$ and one on its complement.
:::

:::pause
Suppose that there is a set $P$ with the largest value $\sigma(P)$ of all. Why does it do what the theorem says?
+++
If a part of $P$ had a negative value, $P$ without this part would have a larger one. If a set outside $P$ had a positive value, $P$ together with it would have a larger one. (That a largest value exists needs [a proof of its own](/atom/ana.density.signed.proof).)
:::

If $\sigma$ gives $0$ to each set with $\mu(A) = 0$, then both parts do so too, and $\sigma$ has a density with positive and negative values.

::drills account

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A finite measure has a density for another finite one exactly if it gives nothing to the sets to which the other gives nothing. It is not enough that it gives nothing to single points.
- Compare with the sum of both. There the density lies between $0$ and $1$, and it is a vector in a complete space.
- In general a finite measure splits into a part with a density and a part on a set of size $0$.
- For finite measures on $\mathbb R^n$ and the volume, small balls find the density at almost every point, and there they do not see the singular part.
:::

:::write proof proof | From memory
Let $\mu$ and $\nu$ be finite measures, and let $h \ge 0$ be a density of $\nu$ for $\mu$. Show that $\frac h{1 + h}$ is a density of $\nu$ for $\mu + \nu$. You may use that $\int g\,d\nu = \int gh\,d\mu$ for each measurable $g \ge 0$.
+++ hint
Write the integral for $\mu + \nu$ as a sum of two integrals, and turn both into integrals for $\mu$.
+++
Let $A$ be measurable and $u = \frac h{1 + h}$. Then $\int_Au\,d(\mu + \nu) = \int_Au\,d\mu + \int_Au\,d\nu = \int_Au\,d\mu + \int_Auh\,d\mu = \int_Au(1 + h)\,d\mu = \int_Ah\,d\mu = \nu(A)$.
:::

## Problems

:::write endless proof | Two loaded coins
Two coins show heads with the chances $p$ and $q$, where $0 < p < 1$, $0 < q < 1$ and $p \ne q$. The throws are independent. Find the density of the second coin for the first one, for lists of $n$ throws. Then show that for endless lists the two measures are singular to each other. What happens if $p = 1$ and $0 < q < 1$, already for one throw?
+++ hint
Which sets of endless lists have the chance $1$ for one coin and $0$ for the other?
+++
A list of length $n$ with $k$ heads has the chance $p^k(1 - p)^{n - k}$ for the first coin and $q^k(1 - q)^{n - k}$ for the second. The density is the ratio $\left(\frac qp\right)^k\left(\frac{1 - q}{1 - p}\right)^{n - k}$. Let $N$ be the set of the endless lists in which the part of heads tends to $q$. By the strong law it has the chance $1$ for the second coin. For the first coin the part of heads tends to $p$ almost surely, so $N$ has the chance $0$. If $p = 1$, the first coin never shows tails, but the second one does so with the chance $1 - q > 0$. So the second coin has no density for the first, already for one throw. ([The problem with a fair coin](/atom/x.ana.density.two-coins).)
:::

:::write coarse proof | Fewer questions
A measure $\nu$ on $[0, 1]$ has an integrable density $h \ge 0$ for the length. You may now ask only for sets that are unions of some of the quarters $\left[0, \frac14\right)$, $\left[\frac14, \frac12\right)$, $\left[\frac12, \frac34\right)$, $\left[\frac34, 1\right]$. Find a density $k$ that gives $\nu(A)$ for these sets and is constant on each quarter. Then let $\mathcal G$ be any set of Borel subsets of $[0, 1]$ that contains $[0, 1]$, complements and the unions of sequences. Show that there is a function $k$ with $\nu(A) = \int_Ak(x)\,dx$ for each $A$ in $\mathcal G$, such that all sets $\{k > c\}$ belong to $\mathcal G$.
+++ hint
The theorem does not say that the measurable sets must be the Borel sets.
+++
On each quarter $Q$ the constant must be $\nu(Q)$ divided by $\frac14$, so $k$ is the average of $h$ over the quarter. This works, since both sides are additive. In general use the theorem on the space $[0, 1]$ with $\mathcal G$ as its measurable sets, for the length and $\nu$. If $A$ in $\mathcal G$ has the length $0$, then $\nu(A) = \int_Ah(x)\,dx = 0$. So there is a density $k$ that is measurable for $\mathcal G$. It is the average of $h$ that one can see if one may ask only the questions in $\mathcal G$. In probability it is called the conditional expectation, and it is the best guess with incomplete information.
:::
