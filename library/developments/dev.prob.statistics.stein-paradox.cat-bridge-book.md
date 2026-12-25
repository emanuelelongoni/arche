---
id: dev.prob.statistics.stein-paradox.cat-bridge-book
title: Can three unrelated guesses help each other?
status: draft
commission: the reading "can-three-unrelated-guesses-help" of the inquiry "statistics" in docs/proposals/levels (issue 1645)
checks: dev.prob.statistics.stein-paradox.cat-bridge-book/checks/
mathematics: dev.prob.statistics.stein-paradox.cat-bridge-book/mathematics.yaml
assumes: []
---

Three numbers have nothing to do with each other: the weight of a cat, the length of a bridge, and the price of a book. Each has been measured once. The units are chosen so that [each error is standard normal][^normal], and the errors are independent. The results are $X_1, X_2, X_3$, and the true numbers are $\theta_1, \theta_2, \theta_3$.

[^normal]: A standard normal error has the density $\frac{1}{\sqrt{2\pi}}e^{-x^2/2}$. Its mean is $0$ and its variance is $1$.

What can one say about the cat, except that its weight is about $X_1$? The bridge will not help. So one reports $X_1, X_2, X_3$. The total squared error

$$(X_1 - \theta_1)^2 + (X_2 - \theta_2)^2 + (X_3 - \theta_3)^2$$

has the mean $3$, whatever the true numbers are.

:::write guess line | Is there anything better?
Suppose that a rule is judged by the mean of the total squared error. Can there be a rule that is better than "report the three results" for *all* true numbers at once?
:::

## The results are too long

Put the results into a vector $X = (X_1, \dots, X_d)$, and the true numbers into $\theta$. Here $d = 3$, but let us keep $d$ open.

:::pause
Find the mean of the squared length $\|X\|^2$.
+++
$X_i = \theta_i + \varepsilon_i$ with errors $\varepsilon_i$ of the mean $0$ and the variance $1$. So $X_i^2$ has the mean $\theta_i^2 + 1$, and $\|X\|^2$ has the mean $\|\theta\|^2 + d$.
:::

So the vector of the results is [too long on average][^long]. The errors do not point outwards more often than inwards. But an error to the side makes a vector longer too, and in $d$ dimensions there are $d - 1$ directions to the side.

[^long]: ![long]
  Errors in all directions around $\theta$. Most of the points lie farther from $0$ than $\theta$ does.

This suggests to shorten it. Take a fixed factor $c$ and report $cX$. The mean of the total squared error is

$$c^2d + (1-c)^2\|\theta\|^2 ,$$

the variance plus the square of the bias. It is smallest for

$$c = \frac{\|\theta\|^2}{\|\theta\|^2 + d} = 1 - \frac{d}{\|\theta\|^2 + d} .$$

This is less than $1$. So for each $\theta$ there is a factor that is better than $c = 1$. But we do not know $\theta$, and so we do not know the factor. *And yet the denominator is known on average*: it is the mean of $\|X\|^2$. So try

$$\left(1 - \frac{a}{\|X\|^2}\right)X$$

with a number $a$ near $d$. The data themselves say how much they should be shortened.

## Does it work for every true value?

So far this is only an idea. Let $h(x) = \frac{x}{\|x\|^2}$, so that the new rule is $X - a\,h(X)$. Its error is $(X - \theta) - a\,h(X)$. The mean of the squared length is

$$d \;-\; 2a \cdot \text{mean of } (X - \theta) \cdot h(X) \;+\; a^2 \cdot \text{mean of } \frac{1}{\|X\|^2} .$$

The term in the middle looks bad, since it contains the unknown $\theta$. Here a small trick of Charles Stein helps. It is [an integration by parts][^parts].

[^parts]: The derivative of $e^{-(z-m)^2/2}$ is $-(z-m)$ times this function. So the factor $z - m$ can be exchanged for a derivative of $g$.

:::atom prob.statistics.stein-lemma | Integration by parts for the normal distribution
Let $Z$ be normal with the mean $m$ and the variance $1$. Let $g$ be differentiable with a continuous derivative, and let $|g'(Z)|$ have a finite mean. Then $(Z - m)\,g(Z)$ and $g'(Z)$ have the same mean.
:::

Look at what this does. On the left stands $m$, the unknown number. On the right it stands no longer. We use it for each coordinate, with the others held fixed.

:::pause
Calculate the derivative of $h_i(x) = \frac{x_i}{x_1^2 + \dots + x_d^2}$ for $x_i$, and add over all $i$.
+++
The derivative is $\frac{1}{\|x\|^2} - \frac{2x_i^2}{\|x\|^4}$. The sum over all $i$ is $\frac{d}{\|x\|^2} - \frac{2}{\|x\|^2} = \frac{d-2}{\|x\|^2}$.
:::

So the mean of $(X - \theta) \cdot h(X)$ is $(d-2)$ times the mean $q$ of $\frac{1}{\|X\|^2}$, and the total error has the mean

$$d - \left(2a(d-2) - a^2\right)q .$$

The bracket is positive for $0 < a < 2(d-2)$, and it is largest for $a = d - 2$. The number $q$ depends on $\theta$, but it is always positive. We do not have to know it.

:::atom prob.statistics.stein-paradox | Stein's paradox
Let $d \ge 3$. Let $X_1, \dots, X_d$ be independent and normal with the variance $1$ and the unknown means $\theta_1, \dots, \theta_d$. Then for *every* $\theta$ the rule
$$\delta(X) = \left(1 - \frac{d-2}{\|X\|^2}\right)X$$
has a smaller mean of the total squared error than $X$. The difference is $(d-2)^2$ times the mean of $\frac{1}{\|X\|^2}$.
:::

So the answer to the question of the opening is yes. For $\theta = 0$ the mean falls [from $3$ to $2$][^zero]. If $\theta$ is far from $0$, there is only a little gain. But there is always one.

[^zero]: For $\theta = 0$ the mean of $\frac{1}{\|X\|^2}$ is $\frac{1}{d-2}$, so the new error is $d - (d-2) = 2$, for each $d \ge 3$. With $d = 100$ it falls from $100$ to $2$.

:::pause
Where was $d \ge 3$ used?
+++
For $d = 2$ the sum of the derivatives is $0$, so there is nothing to gain in this way: the error is $2 + a^2q$. For $d = 1$ it is negative. Also, for $d \le 2$ the mean of $\frac{1}{\|X\|^2}$ is infinite. It is known that for $d = 1$ and $d = 2$ no rule at all is better than $X$ for all $\theta$.
:::

::drills shorten

## What the cat has to do with the bridge

Nothing. It is worth saying this slowly, since the theorem is easy to misunderstand.

[The rule is better in total.][^total] It is not better for the cat alone. If $\theta = (3, 0, 0)$, then the first number is estimated *worse* than before: its mean squared error is about $1.2$ in place of $1$. The two others gain more than the first one loses. Who wants to know only the weight of the cat should stay with $X_1$.

[^total]: ![total]
  The mean of the total squared error for $d = 3$, if $\theta$ is at the distance shown from $0$. It always lies below $3$.

The total is a sum of a squared weight, a squared length and a squared price, each in its own units. For a cat and a bridge nobody wants this sum. But often the sum is just what one wants: if a hospital estimates the success of thirty wards, or a town the number of pupils in forty schools, then many small errors count together. There it is good to pull all estimates a little towards a common point.

:::pause yes
In the rule all results are pulled towards $0$. Could one pull them towards another point $p$ in place of $0$, chosen before the data are seen?
+++
Yes. Replace $X$ by $X - p$ and $\theta$ by $\theta - p$, use the rule, and add $p$ again. The theorem holds for every $p$. One gains most if $\theta$ is near $p$. So a good guess is rewarded, and a bad one does not make things worse than before.
:::

This is the strangest side of the theorem. The rule wins for each point $p$. It is not the point $0$ that is special, but the plain vector $X$ that wastes something.

And why three? A random walk on a grid returns to its starting point for certain in one and two dimensions, and in three dimensions it may never return. Lawrence Brown has shown that this is more than a resemblance. We only mention it here.

::drills together

:::write whole-proof proof | How much should one shorten?
Let $d \ge 3$. The means of $X = \theta + \varepsilon$ are unknown, and the errors are independent and standard normal. You may use that $q$, the mean of $\frac{1}{\|X\|^2}$, is finite and positive, and that one may integrate by parts in each coordinate. Prove without looking back:

(a) The mean of $\varepsilon \cdot \frac{X}{\|X\|^2}$ is $(d-2)q$.

(b) Find all real numbers $a$ for which $\left(1 - \frac{a}{\|X\|^2}\right)X$ has a smaller mean of the total squared error than $X$.

(c) What does (b) give for $a = 2(d-2)$? How can one understand this?
+++ hint
Which derivative appears if one integrates by parts for the coordinate $i$? Add over $i$ before you take the mean.
+++
(a) By parts, the mean of $\varepsilon_i\frac{X_i}{\|X\|^2}$ is the mean of the derivative $\frac{1}{\|X\|^2} - \frac{2X_i^2}{\|X\|^4}$. The sum over all $i$ is $\frac{d-2}{\|X\|^2}$, with the mean $(d-2)q$.

(b) The error is $\varepsilon - a\frac{X}{\|X\|^2}$. Its squared length has the mean $d - 2a(d-2)q + a^2q = d - a(2(d-2) - a)q$. As $q > 0$, this is less than $d$ exactly for $0 < a < 2(d-2)$.

(c) The mean is exactly $d$, for every $\theta$. This rule is as good as $X$, but it is another one. The rule with $a = d-2$ lies in the middle between the two. The middle of two equally good answers is better than both, unless they are equal: the squared distance from a point is a strictly convex function.
:::

:::recall guess
This was your guess at the beginning:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- In $d$ dimensions the observed vector is too long: $\|X\|^2$ is too large by $d$ on average.
- For $d \ge 3$ one can shorten it by an amount that the data determine, and gain for every true value at once.
- The gain is in the total. A single coordinate may lose.
- Integration by parts exchanges the unknown $\theta$ for a derivative that one can calculate.
:::

## Problems

:::write towards-their-mean proof | Towards their own average
Let $d \ge 4$, and let $\bar X$ be the average of $X_1, \dots, X_d$. The means $\theta_i$ are unknown, and the errors are independent and standard normal. Let $D$ be the sum of the $(X_i - \bar X)^2$.

(a) Which part of the vector $X$ is $(\bar X, \dots, \bar X)$, and which part is $X - (\bar X, \dots, \bar X)$? How many dimensions does the second one have?

(b) Show that the rule $\bar X + \left(1 - \frac{d-3}{D}\right)(X_i - \bar X)$ for $\theta_i$ is better than $X$ in total, for every $\theta$.

(c) When does one gain most? Why is this a sensible rule for the forty schools of a town?
+++ hint
The perpendicular parts of a vector of independent standard normal errors are independent, and in an orthonormal basis they are standard normal again.
+++
(a) $(\bar X, \dots, \bar X)$ is the orthogonal projection onto the line of the vectors with equal entries. The other part lies in the space $U$ of the vectors with the sum $0$, and $U$ has the dimension $d - 1$.

(b) Choose an orthonormal basis of $U$. In it the second part has $d - 1 \ge 3$ coordinates, each a true number plus a standard normal error, and the errors are independent. Its squared length is $D$. By the theorem with $d - 1$ in place of $d$ the factor $1 - \frac{(d-1)-2}{D}$ makes the mean of the squared error in $U$ smaller. The part on the line is the same for both rules. By Pythagoras the total squared error is the sum of the two parts.

(c) If all $\theta_i$ are nearly equal, whatever their common value is. For schools of one town this is plausible, and nobody has to name the common value beforehand. If the schools are very different, then $D$ is large, and the rule changes little.
:::

:::write harmonic-functions proof | Where do the best corrections come from?
Let $u$ be a positive function with two continuous derivatives on $\mathbb{R}^d$. Consider the rule $\delta(x) = x + \nabla\ln u(x)$. You may integrate by parts and exchange means and sums as needed. $\Delta u$ is the sum of the second derivatives $\frac{\partial^2u}{\partial x_i^2}$.

(a) Show that the mean of the total squared error is $d$ plus the mean of $2\Delta\ln u + \|\nabla\ln u\|^2$ at the point $X$.

(b) Show that $\Delta\ln u = \frac{\Delta u}{u} - \|\nabla\ln u\|^2$.

(c) Conclude: if $\Delta u \le 0$ everywhere and $u$ is not constant, then $\delta$ is better than $X$ for every $\theta$.

(d) Calculate $\nabla\ln u$ for $u(x) = \|x\|^{2-d}$, away from $0$. Which rule is this? What do you find for $\Delta u$?
+++ hint
(a) The error is $\varepsilon + \nabla\ln u(X)$. Use integration by parts for the mixed term. (d) Write $u = (\|x\|^2)^{(2-d)/2}$.
+++
(a) The squared length of $\varepsilon + \nabla\ln u(X)$ is $\|\varepsilon\|^2 + 2\varepsilon \cdot \nabla\ln u(X) + \|\nabla\ln u(X)\|^2$. By parts in each coordinate the mean of $\varepsilon_i\frac{\partial\ln u}{\partial x_i}$ is the mean of $\frac{\partial^2\ln u}{\partial x_i^2}$. Add over $i$.

(b) $\frac{\partial\ln u}{\partial x_i} = \frac{1}{u}\frac{\partial u}{\partial x_i}$, and differentiating once more gives $\frac1u\frac{\partial^2u}{\partial x_i^2} - \left(\frac1u\frac{\partial u}{\partial x_i}\right)^2$. Add over $i$.

(c) Put the two results together. The mean is $d$ plus the mean of $2\frac{\Delta u}{u} - \|\nabla\ln u\|^2$. Both parts are at most $0$, and the second one is negative on a set with positive chance, since $u$ is not constant and $\nabla\ln u$ is continuous.

(d) $\ln u = \frac{2-d}{2}\ln\|x\|^2$, so $\nabla\ln u = -(d-2)\frac{x}{\|x\|^2}$. This is the rule of the page. And $\Delta u = 0$ away from $0$: by (b) $\frac{\Delta u}{u} = \Delta\ln u + \|\nabla\ln u\|^2 = -\frac{(d-2)^2}{\|x\|^2} + \frac{(d-2)^2}{\|x\|^2}$. For $d = 3$ the function $\frac{1}{\|x\|}$ is the potential of a point mass. It has no value at $0$, so (c) does not apply as it stands, and the page has treated this case by hand. *The best corrections come from the same functions as gravity and electric fields.*
:::
