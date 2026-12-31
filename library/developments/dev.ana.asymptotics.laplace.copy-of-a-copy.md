---
id: dev.ana.asymptotics.laplace.copy-of-a-copy
title: Which place wins?
status: draft
commission: the reading "which-place-wins" of the inquiry "large-parameter" in docs/proposals/levels
checks: dev.ana.asymptotics.laplace.copy-of-a-copy/checks/
mathematics: dev.ana.asymptotics.laplace.copy-of-a-copy/mathematics.yaml
assumes: []
raised: 2026-12-30
mathematics-changed: yes
---

A copying machine makes grey darker. A place with the brightness $b$, a number between $0$ and $1$, gets the brightness $b^2$ on the copy. White stays white, black stays black, and every grey gets darker.

Now take a long strip of paper under a lamp. At the distance $t$ from the middle its brightness is $\frac1{1 + t^2}$. Copy the strip, copy the copy, and so on, and each time measure the whole light, the area under the curve of brightness:
$$3.142,\ 1.571,\ 0.982,\ 0.658,\ 0.454,\ 0.317,\ 0.223,\ \dots$$

The first copy keeps half of the light, the second $62.5$ per cent. But the last three keep $69.0$, $69.9$, $70.3$ per cent. This seems to come to rest.

:::write guess line
Which number is it, do you think? And would another lamp give another number?
:::

## A needle under the glass

After $k$ copies the brightness is the power $\bigl(\frac1{1 + t^2}\bigr)^n$ with $n = 2^k$. So we ask for the area
$$\int_{-\infty}^\infty\frac{dt}{(1 + t^2)^n}$$
when $n$ is large. At $t = 0$ the brightness is $1$ for ever. At every other place it tends to $0$. In the limit the picture is a single bright point, and a point has no area. [Nothing is left to calculate with][^needle].

[^needle]: ![needle]
  The brightness after $0$, $2$, $4$ and $6$ copies, from the widest curve to the narrowest. Below, the last three once more, each enlarged by its own $\sqrt n$ in width. They hardly differ.

So do not go to the limit yet. Take a magnifying glass, and put it on the place $0$. A place $t$ near $0$ has the brightness
$$\frac1{(1 + t^2)^n} = e^{-n\ln(1 + t^2)} \approx e^{-nt^2} .$$
(The next term in the exponent has the size $nt^4$. At the distances that will count, this is about $\frac1n$.)

:::pause width
At which distance from the middle has the brightness fallen to about $\frac1e$? By which factor must the glass enlarge, so that one sees the same picture for every large $n$?
+++
Where $nt^2 = 1$, that is, at $t = \frac1{\sqrt n}$. So enlarge $\sqrt n$ times: put $t = \frac u{\sqrt n}$. Then for each fixed $u$ the brightness $\bigl(1 + \frac{u^2}n\bigr)^{-n}$ tends to $e^{-u^2}$ as $n$ grows.
:::

In the new unit the picture comes to rest, and one can calculate there. (That the areas come to rest with it needs a reason. We shall give it with the theorem.) The area under $e^{-u^2}$ is $\sqrt\pi$, [the area under the bell][^bell]. In the old unit all widths are $\sqrt n$ times smaller. So
$$\int_{-\infty}^\infty\frac{dt}{(1 + t^2)^n} \approx \sqrt{\frac\pi n} .$$

[^bell]: If you want to see where this comes from: [Which areas can be calculated?](/read/dev.ana.integral.gaussian.under-the-bell)

For $n = 64$, after six copies, this gives $0.2216$. We measured $0.2229$.

:::recall guess
This was your guess about the share that each copy keeps. Compare:
:::

Each copy doubles $n$, and so, when $n$ is large, it divides the light by about $\sqrt2$. The share is $\frac1{\sqrt2} = 0.7071\dots$ Was your number near $0.7$? Then you had seen it. And the lamp? It gave only one thing to this calculation: near the middle its brightness falls like $1 - t^2$. Take any other lamp with finite light. Suppose that its brightness is $1$ in the middle and falls like $1 - at^2$ near it, with some $a > 0$. And for every $\delta > 0$ let it stay below some number smaller than $1$ at all distances larger than $\delta$. Then the light is [about $\sqrt{\frac\pi{an}}$ for large $n$][^lamp], and the share tends to the same number.

[^lamp]: Let $b$ be the brightness. For small $\delta$ we have $\ln b(t) \le -\frac a2t^2$ for $|t| \le \delta$. Put $t = \frac u{\sqrt n}$ there. The $n$th power tends to $e^{-au^2}$ for each $u$ and is at most $e^{-au^2/2}$. So the enlarged area [tends to](/read/dev.ana.measure.dominated.moving-block) $\int e^{-au^2}\,du = \sqrt{\frac\pi a}$. Farther away let $b \le q < 1$. There the enlarged area is at most $\sqrt n\,q^{n - 1}\int b$, and this tends to $0$.

::drills width

## Height beats width

Now light two separate strips, each with one lamp. The first is as before. The second is ten times as wide, but not quite as bright: at the distance $t$ from its middle the brightness is $0.99 \cdot \frac1{1 + (t/10)^2}$. Before any copy is made, it gives nearly ten times as much light. Both strips are copied equally often. Which one gives more light after many copies?

::live ana-large/copies

:::pause winner
After $k$ copies, with $n = 2^k$, the wide lamp gives $10 \cdot 0.99^n$ times as much light as the narrow one. (Why?) When does the narrow one take the lead?
+++
The curve of the wide lamp is the other one, stretched ten times in width, and with the height $0.99^n$. So its light is $10 \cdot 0.99^n$ times the other. For $n = 128$ this is $2.8$, and for $n = 256$ it is $0.76$. So the narrow lamp leads from the eighth copy on.
:::

After enough copies one per cent of height beats any fixed width. The width counts only as a factor. A lack of height counts as a factor *in every step*, and so it becomes a power. This is why only the highest place matters. If the light is finite, one has to know of the places outside a small neighbourhood only that they stay below some number that is smaller than the greatest height.

## The theorem

We take a function $e^{\lambda\varphi(t)}$ and let $\lambda$ grow. Here $\lambda$ may be any positive real number, not only a whole number. Copying is the case $\varphi = \ln b$ and $\lambda = n$, where $b > 0$. Black places give no light at all. Another factor $g(t)$, which does not know of $\lambda$, may stand beside it.

:::pause second
On a closed interval let $\varphi$ and $g$ be continuous, and let $\varphi$ have its largest value only at the inner point $c$. Let $\varphi$ be twice continuously differentiable near $c$, with $\varphi''(c) < 0$, and let $g(c) \ne 0$. What does $\varphi$ look like near $c$, up to second order? What is then the width of the bell, and what should come out?
+++
At a largest value inside the interval the slope is $0$. So $\varphi(t) \approx \varphi(c) - \frac\kappa2(t - c)^2$ with $\kappa = |\varphi''(c)|$. With this approximation the exponential function has fallen to $\frac1e$ of its height at the distance $\sqrt{\frac2{\lambda\kappa}}$ from $c$. If only the neighbourhood of $c$ counts, where $g$ is nearly $g(c)$, the integral should be about
$$g(c)\,e^{\lambda\varphi(c)}\int_{-\infty}^\infty e^{-\lambda\kappa(t - c)^2/2}\,dt = g(c)\,e^{\lambda\varphi(c)}\sqrt{\frac{2\pi}{\lambda\kappa}} .$$
:::

:::atom ana.asymptotics.laplace | Laplace's method
Let $\varphi, g : [a, b] \to \mathbb R$ be continuous, and let $c$ be a point inside the interval with $\varphi(t) < \varphi(c)$ for all $t \ne c$. Let $\varphi$ be twice continuously differentiable near $c$, with $\varphi''(c) < 0$. Then for $\lambda \to \infty$
$$\sqrt\lambda\,e^{-\lambda\varphi(c)}\int_a^b g(t)\,e^{\lambda\varphi(t)}\,dt \to g(c)\sqrt{\frac{2\pi}{|\varphi''(c)|}} .$$
:::

If $g(c) \ne 0$, this says that the quotient of the integral and the formula tends to $1$. One writes $\sim$ for this: $\int \sim g(c)\,e^{\lambda\varphi(c)}\sqrt{\frac{2\pi}{\lambda|\varphi''(c)|}}$. The difference of the two need not tend to $0$. For $n!$ and Stirling's formula, further down, [it even grows beyond all bounds][^grows].

[^grows]: Let $S_n = \sqrt{2\pi n}\,\bigl(\frac ne\bigr)^n$ and $d_n = \ln\frac{n!}{S_n}$. Stirling's formula says $d_n \to 0$. With $s = \frac1{2n + 1}$ the series of the logarithm gives $d_n - d_{n + 1} = \bigl(n + \frac12\bigr)\ln\bigl(1 + \frac1n\bigr) - 1 = \frac{s^2}3 + \frac{s^4}5 + \cdots$. So $d_n$ falls to $0$, and $d_n \ge \frac{s^2}3$. Hence $n! - S_n = S_n(e^{d_n} - 1) \ge S_nd_n \ge \frac{S_n}{3(2n + 1)^2}$, and this tends to infinity.

The proof has two parts. Outside a small neighbourhood of $c$ nothing is there that counts. Inside, the glass shows a bell.

:::write far proof | What lies far away
Fix $\delta > 0$ such that $[c - \delta, c + \delta]$ lies in $[a, b]$. Show that the part of the integral with $|t - c| \ge \delta$, multiplied by $\sqrt\lambda\,e^{-\lambda\varphi(c)}$, tends to $0$. Where do you use that the interval is closed and bounded?
+++ hint
How near can $\varphi(t)$ come to $\varphi(c)$ for these $t$?
+++
The points of $[a, b]$ with $|t - c| \ge \delta$ form a closed and bounded set, and there the continuous function $\varphi$ has a largest value. It is smaller than $\varphi(c)$, say equal to $\varphi(c) - \eta$ with $\eta > 0$. So the size of this part, multiplied by $\sqrt\lambda\,e^{-\lambda\varphi(c)}$, is at most
$$\sqrt\lambda\,e^{-\lambda\varphi(c)}\,(b - a)\max|g|\,e^{\lambda(\varphi(c) - \eta)} = \sqrt\lambda\,e^{-\lambda\eta}(b - a)\max|g| ,$$
and this tends to $0$. On an unbounded interval $\varphi(t)$ could come as near to $\varphi(c)$ as it likes, far away, without reaching it.
:::

:::write near proof | What lies near
Let $\kappa = |\varphi''(c)|$. Choose $\delta$ so small that $\varphi'' \le -\frac\kappa2$ on $[c - \delta, c + \delta]$. Put $t = c + \frac u{\sqrt\lambda}$ in the part with $|t - c| \le \delta$. To which function does the integrand tend for a fixed $u$? Find a bound that does not depend on $\lambda$, and finish the proof.
+++ hint
By Taylor's formula $\varphi(c + h) - \varphi(c) = \frac12\varphi''(\xi)h^2$ with $\xi$ between $c$ and $c + h$, because $\varphi'(c) = 0$.
+++
The part, multiplied by $\sqrt\lambda\,e^{-\lambda\varphi(c)}$, becomes
$$\int_{-\delta\sqrt\lambda}^{\delta\sqrt\lambda} g\Bigl(c + \frac u{\sqrt\lambda}\Bigr)\,e^{\frac12\varphi''(\xi)u^2}\,du .$$
For fixed $u$ and $\lambda \to \infty$ the point $\xi$ tends to $c$. So the integrand tends to $g(c)\,e^{-\kappa u^2/2}$. And its size is always at most $\max|g|\cdot e^{-\kappa u^2/4}$, a function with a finite integral. Let the integrand be $0$ outside $[-\delta\sqrt\lambda, \delta\sqrt\lambda]$. Then by dominated convergence [the limit may go under the integral](/read/dev.ana.measure.dominated.moving-block), and we get $g(c)\int e^{-\kappa u^2/2}\,du = g(c)\sqrt{\frac{2\pi}\kappa}$.
:::

The bound is the point where care is needed. That the integrand tends to a bell for each $u$ would not be enough: a part of the area could walk away to infinity.

The opening strip is not covered word for word, since it has no ends. But there the far part is small for a simple reason: for $|t| \ge \delta$ the brightness is at most $(1 + \delta^2)^{-(n - 1)}\frac1{1 + t^2}$. The rest of the proof stays the same.

::drills compute

## The factorial, once more

The number $n!$ is an integral too: $n! = \int_0^\infty x^ne^{-x}\,dx$. Integrate by parts $n$ times to see it. Here the large number is in the exponent, but the highest point is at $x = n$ and runs away.

:::pause units
Put $x = nt$. What becomes of the integral, and where is the highest point now?
+++
$$n! = n^{n + 1}\int_0^\infty e^{n(\ln t - t)}\,dt .$$
Now $\varphi(t) = \ln t - t$ has the slope $\frac1t - 1$, and its highest point is $t = 1$, for every $n$. There $\varphi = -1$ and $\varphi'' = -1$.
:::

So Laplace's method gives $n! \sim n^{n + 1}e^{-n}\sqrt{\frac{2\pi}n} = \sqrt{2\pi n}\,\bigl(\frac ne\bigr)^n$, which is Stirling's formula. [With a pack of cards][^cards] it takes a whole page to find out which number stands under the root. Here a bell has the area $\sqrt{2\pi}$, and so the number is $2\pi$. One thing is missing: the interval is not bounded, and at its other end $0$ the function $\ln t - t$ is not defined. That is a problem for you, further down.

The change $x = nt$ brought the running top to rest. [It is not always so easy](/read/dev.ana.asymptotics.involutions.who-is-watching): sometimes one has to run beside it.

[^cards]: There a sum of logarithms is compared with an area, and the constant comes from a game of heads and tails. [How is a sum compared with an integral?](/read/dev.ana.series.stirling.pack-of-cards)

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- In a large power, or in $e^{\lambda\varphi}$, the neighbourhood of a single highest point $c$ wins, if everything outside it stays clearly lower. With a factor $g$ this holds if $\varphi$ and $g$ are as in the theorem and $g(c) \ne 0$: then each fixed neighbourhood of $c$ gives, in proportion, nearly the whole integral. Height beats width.
- Let $c$ lie inside the interval, with $\varphi''(c) < 0$. Put $t = c + \frac u{\sqrt\lambda}$ and divide $e^{\lambda\varphi}$ by its height $e^{\lambda\varphi(c)}$. For each fixed $u$ this tends to $e^{-|\varphi''(c)|u^2/2}$. This is a bell, and its area is known.
- If also $g$ is continuous and $g(c) \ne 0$, the integral is asymptotic to value times height times width: $g(c)$ times $e^{\lambda\varphi(c)}$ times $\sqrt{\frac{2\pi}{\lambda|\varphi''(c)|}}$.
- Two things have to be shown: that nothing counts outside, and that inside one bound serves for all $\lambda$.
:::

The way to look, *enlarge until something remains*, serves in many other places. It has [a page of its own](/atom/tech.enlarge-until-something-remains).

## Problems

:::write stirling proof | The factorial, with nothing left out
Show that the parts of $\int_0^\infty e^{n(\ln t - t)}\,dt$ with $t \le \frac12$ and with $t \ge 2$, multiplied by $\sqrt n\,e^n$, tend to $0$. Conclude Stirling's formula.
+++ hint
For $t \ge 2$ write $e^{n\varphi(t)} = e^{(n - 1)\varphi(t)}\cdot te^{-t}$.
+++
The function $\varphi(t) = \ln t - t$ rises up to $1$ and falls after it. For $t \le \frac12$ we have $\varphi(t) \le \varphi(\frac12) = -\ln2 - \frac12 < -1.19$. So this part is at most $\frac12e^{-1.19n}$, and multiplied by $\sqrt n\,e^n$ it tends to $0$.

For $t \ge 2$ we have $\varphi(t) \le \varphi(2) = \ln2 - 2 < -1.3$. So $e^{n\varphi(t)} \le e^{-1.3(n - 1)}\,te^{-t}$, and this part is at most $e^{-1.3(n - 1)}\int_0^\infty te^{-t}\,dt = e^{-1.3(n - 1)}$. Again $\sqrt n\,e^n$ times this tends to $0$.

On $[\frac12, 2]$ the theorem applies, with $c = 1$, $\varphi(1) = -1$ and $\varphi''(1) = -1$. It gives $\sqrt n\,e^n\int \to \sqrt{2\pi}$. Multiply by $n^{n + 1}e^{-n}/\sqrt n$.
:::

:::write flat proof | A flat top
A lamp with the brightness $e^{-t^4}$ is copied again and again. Which share of the light does each copy keep? What is the share for $e^{-|t|^m}$ with $m > 0$?
+++ hint
Which enlargement brings $e^{-nt^4}$ to rest?
+++
Put $t = n^{-1/m}u$. Then $\int e^{-n|t|^m}\,dt = n^{-1/m}\int e^{-|u|^m}\,du$, exactly. The last integral is finite, because $|u|^m \ge 2\ln|u|$ for all large $|u|$, and then $e^{-|u|^m} \le \frac1{u^2}$. It is not $0$ either. So each copy multiplies the light by $2^{-1/m}$. For $m = 4$ this is $0.841$. The flatter the top, the more is kept, because there is more at nearly the full height. A corner such as $e^{-|t|}$ gives $\frac12$. For $m = 2$ the share is exactly $\frac1{\sqrt2}$. For the lamps of the first part, with the height $1$ and the fall $1 - at^2$, it tends to this number. Other tops can give other numbers.
:::

:::write zero proof | Nothing at the top
Let $g(c) = 0$. Then the theorem says only that the limit is $0$. Show for $\varphi(t) = -t^2$ and $g(t) = t^2$ on the interval $[-1, 1]$ that the integral is about $\frac{\sqrt\pi}2\lambda^{-3/2}$. Which place wins now?
+++ hint
Use the same enlargement, and $\int_{-\infty}^\infty u^2e^{-u^2}\,du = \frac{\sqrt\pi}2$.
+++
With $t = \frac u{\sqrt\lambda}$ the integral is $\lambda^{-3/2}\int_{-\sqrt\lambda}^{\sqrt\lambda}u^2e^{-u^2}\,du$, and this integral tends to $\frac{\sqrt\pi}2$. (Integrate $u \cdot ue^{-u^2}$ by parts to see this value.) Now the exact middle gives nothing. Under the glass the integrand $u^2e^{-u^2}$ is highest at $u = \pm1$, and its area is spread over values of $u$ of the size of $1$. So what counts lies at distances of the size $\frac1{\sqrt\lambda}$ from the middle. This is still the neighbourhood of the highest point of the *exponent*.

More generally let $g \ge 0$, and let every neighbourhood of $c$ contain a point with $g > 0$. Then $g$ cannot move the winner to another place. Outside a fixed neighbourhood let $\varphi \le \varphi(c) - \eta$. Inside there is, by continuity, a small interval with $g \ge m > 0$ and $\varphi > \varphi(c) - \frac\eta2$. So the share of the outside is at most a constant times $e^{-\lambda\eta/2}$. (If $g$ changes its sign at $c$, the two sides can cancel.)
:::

:::write norm proof | The highest value as a limit
Let $a < b$, and let $f : [a, b] \to [0, \infty)$ be continuous with the largest value $M$. Show that
$$\Bigl(\int_a^bf(t)^n\,dt\Bigr)^{1/n} \to M .$$
Neither derivatives nor a single highest point are needed.
+++ hint
For $\varepsilon > 0$ there is a whole interval on which $f \ge M - \varepsilon$.
+++
The integral is at most $(b - a)M^n$, and $(b - a)^{1/n}M \to M$. If $M = 0$, everything is $0$. Otherwise let $0 < \varepsilon < M$. As $f$ is continuous, there is an interval of some length $\ell > 0$ in $[a, b]$ on which $f \ge M - \varepsilon$. So the integral is at least $\ell(M - \varepsilon)^n$, and its $n$th root is at least $\ell^{1/n}(M - \varepsilon) \to M - \varepsilon$. As $\varepsilon$ was arbitrary, the limit is $M$. In the $n$th root every fixed width larger than $0$ disappears. Laplace's method is what one gets if one looks more closely.
:::

What happens if the highest point stands at the end of the interval? If the exponent is level there, with a second derivative below $0$, and $g(c) \ne 0$, one gets half of the bell. With a slope more changes: [What if the highest point stands at the edge?](/read/dev.ana.asymptotics.edge.just-past-the-border)
