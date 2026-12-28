---
id: dev.prob.families.derivatives.slope-is-the-mean
title: What have the common laws in common?
status: draft
commission: the reading "which-laws-one-family" of the inquiry "chance-as-answer" in docs/proposals/levels (issue 1645)
checks: dev.prob.families.derivatives.slope-is-the-mean/checks/
mathematics: dev.prob.families.derivatives.slope-is-the-mean/mathematics.yaml
assumes: []
raised: 2026-12-27
mathematics-changed: yes
---

Here are three small sets of data. The numbers are invented, and the observations are independent.

A coin shows heads $7$ times in $10$ tosses. The chance $\theta$ of heads is unknown, with $0 < \theta < 1$.

A telephone rings $3$, $0$, $4$ and $1$ times in four hours. In each hour $x$ calls have the chance $e^{-\lambda}\frac{\lambda^x}{x!}$, with an unknown $\lambda > 0$.

Three lamps burn for $5$, $1$ and $6$ months. The density of the burning time $x$ is $\frac1m e^{-x/m}$, with an unknown $m > 0$.

In each case multiply the chances, or the densities, of all the data. Then look for the parameter that makes the product [as large as possible][^ml].

[^ml]: Among these laws the one with this parameter gives the observed data the largest chance, or the largest density. That is not a chance of the parameter. The method is called *maximum likelihood*.

:::write guess line | Three results
Find the best parameter in at least two of the three cases. Do you see something that they have in common?
:::

## Three times the same answer

Take logarithms, since a sum is easier to differentiate than a product. For the coin the logarithm is $7\ln\theta + 3\ln(1-\theta)$, plus a constant if only the number of heads was reported. Its derivative $\frac7\theta - \frac{3}{1-\theta}$ is $0$ at $\theta = 0.7$. For the telephone it is $8\ln\lambda - 4\lambda$ plus a constant, and the best value is $\lambda = 2$. For the lamps it is $-3\ln m - \frac{12}{m}$, and the best value is $m = 4$.

Now $0.7$ is the share of heads, $2$ is the average number of calls, and $4$ is the average burning time. And $\theta$, $\lambda$ and $m$ are the *means* of the three laws. So each time the advice is: *choose the law whose mean is what you have seen.*

This is not true for every law. If a number is spread evenly from $0$ to $\theta$, with the density $\frac1\theta$ on $[0, \theta]$ and $0$ elsewhere, its mean is $\frac\theta2$. But for the observations $1$ and $5$ the product $\frac1\theta \cdot \frac1\theta$ is largest for the smallest possible $\theta$, and this is $5$. The mean of this law is $2.5$, and the average of the data is $3$.

So what have the coin, the telephone and the lamps in common?

## One form for many laws

Write the chance for one toss with $x = 1$ for heads and $x = 0$ for tails:

$$\theta^x(1-\theta)^{1-x} = e^{x\ln\frac{\theta}{1-\theta} + \ln(1-\theta)} .$$

In the exponent the observation $x$ and the parameter $\theta$ meet only in one product. The rest contains only the parameter. For the telephone we get

$$e^{-\lambda}\frac{\lambda^x}{x!} = \frac{1}{x!}\,e^{x\ln\lambda - \lambda} .$$

There is a factor that contains only $x$. The lamps have $\frac1m e^{-x/m} = e^{x \cdot \left(-\frac1m\right) - \ln m}$. So all three have the form

$$w(x)\,e^{\eta x - A(\eta)} ,$$

with a new parameter $\eta$ and a function $A$. A family of laws of this form is called an [*exponential family*][^general], and $\eta$ is its *natural parameter*.

[^general]: In general a function $T(x)$ stands in place of $x$, or several such functions. Then $\eta$ is a vector, and $\eta \cdot T(x)$ is a sum of products.

| law | $\eta$ | $A(\eta)$ |
|---|---|---|
| one toss | $\ln\frac{\theta}{1-\theta}$ | $\ln(1 + e^\eta)$ |
| calls | $\ln\lambda$ | $e^\eta$ |
| burning time | $-\frac1m$ | $-\ln(-\eta)$ |
| normal with the variance $1$ | the mean | $\frac{\eta^2}{2}$ |

The function $A$ is not free. The chances have the sum $1$. So $e^{A(\eta)}$ must be the sum of all $w(x)e^{\eta x}$, or their integral if $w(x)e^{\eta x - A(\eta)}$ is a density. *It is there only to make the total equal to one.*

## The slope is the mean

It looks like a mere bookkeeper. But take the sum

$$Z(\eta) = \sum_x w(x)\,e^{\eta x} = e^{A(\eta)}$$

and differentiate it. Suppose for simplicity that there are finitely many $x$.

:::pause
Calculate $A' = \frac{Z'}{Z}$, and then $A''$. What are they?
+++
$Z' = \sum_x x\,w(x)e^{\eta x}$. Divided by $Z$ this is $\sum_x x \cdot w(x)e^{\eta x - A(\eta)}$, and this is the mean of $x$. In the same way $\frac{Z''}{Z}$ is the mean of $x^2$. So
$$A'' = \frac{Z''}{Z} - \left(\frac{Z'}{Z}\right)^2$$
is the mean of $x^2$ minus the square of the mean. This is the variance.
:::

*The slope of $A$ is the mean, and its second derivative is the variance.* For the telephone $A = e^\eta$ is its own derivative. So the mean and the variance of the calls are the same number $e^\eta = \lambda$. No sum has to be calculated.

:::atom prob.families.derivatives | One function knows all means and variances
Take an exponential family with the density $e^{\eta \cdot T(x) - A(\eta)}$ for a fixed measure, where $T$ has $d$ entries, and let $H$ be the set of all $\eta$ for which such a law exists.

(a) $H$ is convex, and $A$ is a convex function.

(b) In the interior of $H$ all derivatives of $A$ exist. The first ones are the means of the $T_i$, and the second ones are their covariances.

(c) For given observations the logarithm of the product of the densities is a concave function of $\eta$. In the interior it has a maximum at $\eta$ exactly if the mean of $T$ for the law $\eta$ is the average of $T$ over the data.
:::

For infinitely many $x$, or for densities, one has to justify that one may differentiate term by term. In the interior of $H$ this is always allowed.

Part (c) is what we have seen three times. In the three examples $T(x)$ is $x$ itself. The logarithm of the product for $n$ observations with the average $\bar x$ is, up to a number that does not depend on $\eta$,

$$n\left(\eta\bar x - A(\eta)\right) .$$

It is a straight line [minus a convex function][^tangent]. Its derivative is $0$ where $A'(\eta) = \bar x$, and $A'(\eta)$ is the mean of the law.

[^tangent]: ![tangent]
  $A(\eta) = \ln(1 + e^\eta)$ for the coin. The best $\eta$ is where the slope of the tangent is the observed share, here $0.7$.

Two more things can be read off. First, the data enter only through $\bar x$ and $n$. Whoever has kept these two numbers can still compare any two parameters: the quotient of the two products depends on nothing else. Second, the function to be maximised is concave, so it has *one hill at most*. A walker who always goes uphill cannot end at a wrong summit.

::drills form

## A hill without a top

:::pause yes
A coin shows heads ten times in ten tosses. Is there a problem with finding the best $\eta$?
+++
Yes. The equation is $\frac{e^\eta}{1 + e^\eta} = 1$, and this has no solution. The product of the chances is $\theta^{10}$, and it grows as long as $\theta$ grows towards $1$. But $\theta = 1$ does not belong to the family, since $\ln\frac{\theta}{1-\theta}$ would be infinite. The hill rises for ever and has no top.
:::

Here one can still save oneself and say $\theta = 1$. But the lesson is important: *one hill at most does not mean one summit.* The mean of the law can be any number strictly between $0$ and $1$. If the observed average lies on the border, no law of the family fits.

:::pause
For which data from the telephone does the same thing happen?
+++
If it never rings. The average is $0$, but the mean $\lambda = e^\eta$ is always positive.
:::

::live prob-families/own-law

## Who does not belong

In an exponential family the density $w(x)e^{\eta x - A(\eta)}$ is $0$ only where $w(x)$ is, and this does not depend on $\eta$. So *all laws of one family allow the same observations.* The laws that are spread evenly from $0$ to $\theta$ do not, since $\theta$ is the end of what is allowed. So they are not an exponential family, in whatever way one writes them.

What gave another answer at the beginning was the edge. The density $\frac1\theta$ of each observation grows as $\theta$ becomes smaller, and only the largest observation stops this, since $\theta$ must not be less. So here the largest observation decides, and not the average.

::drills equation

:::write whole-proof proof | The likelihood equation for finitely many values
Let $x$ run through finitely many real numbers, not all equal, with weights $w(x) > 0$. For real $\eta$ let $p_\eta(x) = w(x)e^{\eta x - A(\eta)}$ be a law. Prove without looking back:

(a) $A'(\eta)$ is the mean $m(\eta)$, and $m$ is strictly increasing.

(b) Let $u$ be the smallest and $v$ the largest of the values $x$. Then $m(\eta)$ tends to $u$ for $\eta \to -\infty$ and to $v$ for $\eta \to \infty$.

(c) For observations with the average $\bar x$ there is a best $\eta$ exactly if $u < \bar x < v$, and then there is only one.
+++ hint
(b) Divide numerator and denominator by $e^{\eta v}$.
+++
(a) $e^{A} = Z = \sum w(x)e^{\eta x}$, so $A' = \frac{Z'}{Z} = \sum x\,p_\eta(x) = m(\eta)$. Again by differentiating, $m' = \frac{Z''}{Z} - \left(\frac{Z'}{Z}\right)^2$ is the variance of $x$. It is positive, since at least two values have positive chances.

(b) $m(\eta) = \frac{\sum x\,w(x)e^{\eta(x-v)}}{\sum w(x)e^{\eta(x-v)}}$. For $\eta \to \infty$ all terms with $x < v$ tend to $0$, and $\frac{v\,w(v)}{w(v)} = v$ remains. For $\eta \to -\infty$ do the same with $u$.

(c) The function $n(\eta\bar x - A(\eta))$ has the derivative $n(\bar x - m(\eta))$, which is strictly decreasing. So $\eta$ is a maximum exactly if $m(\eta) = \bar x$, and there is at most one. By (a) and (b) and the intermediate value theorem $m$ takes exactly the values strictly between $u$ and $v$.
:::

:::recall guess
This was your observation about the three results:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- In an exponential family observation and parameter meet only in a product in the exponent.
- The logarithm $A$ of the normalising sum or integral knows the means: inside the allowed parameters its first derivatives are the means of the summaries, and the second ones their variances and covariances.
- Inside the allowed parameters a best parameter is one for which the mean of each summary is its average over the data. The hill may also have its top at the edge, or no top at all.
- There is one hill at most. For a coin that showed only heads, or a telephone that never rang, it has no top.
:::

## Problems

:::write burning-lamps proof | Lamps that still burn
The burning times of lamps are independent with the density $\frac1m e^{-x/m}$ for $x > 0$. One lets $n$ lamps burn for the time $c$. Of these, $k$ have failed, at the times $t_1, \dots, t_k < c$. The others still burn.

(a) Somebody estimates $m$ by the average of $t_1, \dots, t_k$. Why can this be very wrong?

(b) A lamp contributes the density if it fails at the time $t < c$, and the chance $e^{-c/m}$ to live longer than $c$ if it still burns. Find the best $m$ for $k \ge 1$.

(c) Ten lamps burn for $100$ hours. Two fail, after $30$ and after $70$ hours. The numbers are invented. Compare (a) and (b). What happens if no lamp fails?
+++ hint
Add up all the hours that all lamps have burned.
+++
(a) If at least one lamp has failed, the average of the failures is less than $c$, whatever $m$ is. If none has failed, there is no average. The lamps that live long have been left out.

(b) Let $W = t_1 + \dots + t_k + (n-k)c$ be the sum of all burning hours. The product is $m^{-k}e^{-W/m}$. Its logarithm $-k\ln m - \frac Wm$ has the derivative $\frac{W - km}{m^2}$. It is positive for $m < \frac Wk$ and negative for $m > \frac Wk$. So the best $m$ is $\frac Wk$.

(c) The first estimate is $50$ hours. The second one is $\frac{30 + 70 + 800}{2} = 450$ hours. If no lamp fails, there is nothing to average in (a). In (b) the product is then $e^{-W/m}$, and it grows with $m$ for ever. The data give no upper bound for $m$. *All hours count, but one divides by the failures only.*
:::

:::write cycles-of-permutations proof | A family of permutations
Give each permutation $g$ of $n$ things the weight $w^{c(g)}$, where $w > 0$ and $c(g)$ is the number of its cycles, with the fixed points counted as cycles. Divide by the sum $Z$ of all weights to get a law.

(a) Show that $Z = w(w+1)(w+2)\cdots(w+n-1)$.

(b) Write the laws as an exponential family. What are $\eta$ and $A(\eta)$?

(c) Find the mean number of cycles for each $w$. What is it for $w = 1$, where all permutations are equally likely?

(d) Find the variance.
+++ hint
(a) How can one insert the thing number $n$ into a permutation of $n - 1$ things? (c) Differentiate for $\eta$, and remember that $w = e^\eta$.
+++
(a) By induction. For $n = 0$ there is only the empty permutation. It has no cycle, so the sum is $1$, and this is the empty product. Let $n \ge 1$. A permutation of $n$ things comes from exactly one permutation of $n - 1$ things in one of two ways. Either $n$ is a new cycle of its own, which gives a factor $w$. Or it is inserted into a cycle directly after one of the $n - 1$ other things, which changes nothing in the number of cycles. So the sum is multiplied by $w + (n-1)$.

(b) $w^{c(g)} = e^{c(g)\ln w}$. So $\eta = \ln w$, the summary is $c(g)$, and $A(\eta) = \sum_{j=0}^{n-1}\ln(e^\eta + j)$.

(c) $A'(\eta) = \sum_{j=0}^{n-1}\frac{e^\eta}{e^\eta + j} = \sum_{j=0}^{n-1}\frac{w}{w+j}$. For $w = 1$ this is $1 + \frac12 + \dots + \frac1n$, and $0$ for $n = 0$.

(d) $A''(\eta) = \sum_{j=0}^{n-1}\frac{jw}{(w+j)^2}$. Each term is the variance of a coin with the chance $\frac{w}{w+j}$. *Indeed the number of cycles has the same law as the number of heads if one tosses $n$ independent coins with these chances.* For let $Z(w)$ be the product in (a). The mean of $z^{c(g)}$ is $\frac{Z(wz)}{Z(w)} = \prod_{j=0}^{n-1}\frac{wz + j}{w + j}$ for each $z > 0$. The factor with $j$ is the mean of $z^x$ for one coin, where $x$ is $1$ with the chance $\frac{w}{w+j}$ and otherwise $0$. For independent coins these means are multiplied. So both laws give the same polynomial in $z$, and its coefficients are the chances.
:::

:::write least-assumption proof | The law that assumes the least
Let $x$ run through finitely many real numbers. The *entropy* of a law $q$ is $-\sum q(x)\ln q(x)$, where $0 \ln 0$ counts as $0$. Let $p(x) = e^{\eta x - A}$ be a law of an exponential family with all weights $w(x) = 1$.

(a) Show that $\sum q(x)\ln\frac{q(x)}{p(x)} \ge 0$ for each law $q$ with positive chances, and that equality holds only for $q = p$.

(b) Let $q$ have positive chances and the same mean as $p$. Conclude that the entropy of $q$ is at most that of $p$.

(c) Show that (b) holds also if some of the chances $q(x)$ are $0$. A die has been thrown very often, and the average was $4.5$. Which law would you suppose, if you know nothing else? What does $\eta = 0$ mean?
+++ hint
(a) $\ln t \le t - 1$, with equality only for $t = 1$. Use it for $t = \frac{p(x)}{q(x)}$. (c) Mix a little of $p$ into $q$.
+++
(a) $\sum q\ln\frac pq \le \sum q\left(\frac pq - 1\right) = \sum p - \sum q = 0$. Equality holds only if $\frac{p(x)}{q(x)} = 1$ for all $x$.

(b) By (a) $-\sum q\ln q \le -\sum q\ln p = -\sum q(x)(\eta x - A) = A - \eta \cdot (\text{mean of } q)$. For $q = p$ there is equality in the first step, so the entropy of $p$ is $A - \eta \cdot (\text{mean of } p)$. Both means are the same.

(c) For $0 < \varepsilon < 1$ the law $(1-\varepsilon)q + \varepsilon p$ has positive chances and the same mean, so by (b) its entropy is at most that of $p$. Let $\varepsilon$ go to $0$. Since $t\ln t$ is continuous, also at $0$, the same holds for $q$.

For the die take the law $e^{\eta x - A}$ on $1, \dots, 6$ with the mean $4.5$. There is exactly one, since the mean is a strictly increasing function of $\eta$ with all values between $1$ and $6$. It has $\eta > 0$. *If one takes the observed $4.5$ as the mean of the law, then this law has the greatest entropy among all laws on the six faces with this mean.* That the mean is $4.5$ is itself a supposition. The average of a fair die can also be $4.5$, but after very many throws this is very unlikely. For $\eta = 0$ all faces are equally likely. This is the law with the greatest entropy for the mean $3.5$, and even among all laws on the six faces. In physics $x$ is the energy of a state, and $-\eta$ is the inverse of the temperature, if the temperature is measured in units of energy.
:::
