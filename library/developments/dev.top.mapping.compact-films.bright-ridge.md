---
id: dev.top.mapping.compact-films.bright-ridge
title: What does it mean that a picture changes continuously?
status: draft
commission: the reading "what-mean-for-family-maps" of the inquiry "function-spaces" in docs/proposals/levels
mathematics: dev.top.mapping.compact-films.bright-ridge/mathematics.yaml
raised: 2026-12-30
mathematics-changed: yes
assumes: []
---

A screen is a strip of pixels, one for each number $x$ from $0$ to $1$. A clip is shown on it. At the time $t > 0$ the pixel $x$ has the brightness

$$f_t(x) = \frac{2tx}{t^2 + x^2},$$

and at the time $0$ the whole strip is dark. Run the clip back to $0$ and watch the pixel $\frac1{100}$. At the times $\frac1{100}$, $\frac1{1000}$ and $\frac1{10000}$ its brightness is $1$, about $0.198$ and about $0.020$. *Every pixel goes dark without a jump.*

::live top-mapping/film

But at each time $t$ between $0$ and $1$ the pixel $x = t$ is fully bright. The bright spot runs to the left edge, and it never fades. Let us call this a *flash*. Does the picture go dark?

:::write guess line | A form for each pixel
Somebody else has a clip that is dark at the time $0$. You want to know whether, from some time back to $0$, the *whole* strip is darker than $\frac12$. Each pixel fills in a form, and you may read only finitely many of the forms. What could the form ask?
:::

## Each pixel by itself

The picture at the time $t$ is a map $f_t$, from the places to the brightnesses. The clip gives such a map for each $t$, and we want to say when these maps [change continuously][^map]. So a whole map has to move, and not a point.

[^map]: ![square]
  Places to the right, times upwards. Each horizontal line is one picture, each vertical line is the life of one pixel. In the three shaded wedges, from the outer to the inner one, the brightness is more than $0.35$, $0.6$ and $0.85$. The bright ridge $x = t$ inside them runs into the corner.

The first idea is to ask each pixel for its own life.

:::atom top.family.test | Place by place
Let $X$, $Y$, $Z$ be topological spaces. The set $C(X, Y)$ of all continuous maps from $X$ to $Y$ is a part of the product $Y^X$ of copies of $Y$, one for each place. Give it the topology of this part. A basic neighbourhood of $f$ asks only that the values at finitely many chosen places lie near the values of $f$ there. Then a family $z \mapsto f_z$ is continuous if and only if for each fixed $x$ the function $z \mapsto f_z(x)$ is continuous.
:::

So "each pixel changes continuously" is a respectable meaning, with a [topology of its own](/read/dev.top.built.product-map.all-coordinates). This is *convergence place by place*, or pointwise convergence. By this meaning our clip goes dark. *It does not see the flash*. Each basic neighbourhood looks at finitely many places. At each of them the brightness tends to $0$, and at the place $0$ it is always $0$. So for all small enough times the picture passes the test.

Now let us try to do better with the forms. Ask each pixel: "Up to which time are you darker than $\frac12$?" The pixel $x > 0$ is darker than $\frac12$ if $t^2 - 4tx + x^2 > 0$, that is, if $(t - 2x)^2 > 3x^2$. So it is dark for $t < (2 - \sqrt3) \, x$ and again for $t > (2 + \sqrt3) \, x$. It answers with the first of these, the one that reaches back to the time $0$: for all $t < (2 - \sqrt3) \, x$, which is about $0.27 \, x$. The pixel $0$ answers: for ever. Each answer is a good one. But there is no time that serves for all pixels, for [the answers come as near to $0$ as one likes][^compact].

[^compact]: The strip is a compact space. This alone does not help, because the forms contain nothing to which it could be applied.

## Ask for the neighbours too

We may read only finitely many forms, and there are infinitely many pixels. So a form has to speak for other pixels as well. *Up to which time are you and your neighbours darker than $\frac12$, and how far do these neighbours reach?* The answer of the pixel $x$ is an open set $V$ of places around $x$, and an open set $W$ of times around $0$, such that all of $V$ is darker than $\frac12$ during $W$. If the strip is compact and every pixel has an answer, then finitely many of the sets $V$ cover the strip. The common part of the [finitely many sets $W$ belonging to them][^tube] is open and contains $0$. So it contains all times from $0$ up to some $\delta > 0$, and these serve for all pixels.

[^tube]: ![tube]
  Rectangles along the lower edge. Finitely many of them cover it, and the lowest one gives the height of a strip that goes through.

This is [the tube lemma](/read/dev.top.tube.projection.light-from-above).

::live top-mapping/forms

In our clip the pixel $0$ has no answer. Whatever neighbours and whatever time it writes down, the bright spot will pass through these neighbours during this time.

:::recall guess
One way is to ask for a rectangle: a time *together with* the neighbours for whom it also serves. If these neighbours form an open set around the pixel, compactness finds the finitely many forms. A time for the pixel alone says nothing about any other pixel, so finitely many such forms say nothing about the rest.
:::

What does it mean that each pixel has an answer, for each *positive* brightness in the place of $\frac12$? It means that the brightness $f_t(x)$ is continuous at the points $(x, 0)$ *as a function of both variables together*. This is the condition that we have been looking for.

Let $K$ be the space of places and $Z$ a space of *parameters*, for example of times. We call a map from $K \times Z$ to $Y$ that is continuous a *film*, and $f_z$ with $f_z(x) = f(x, z)$ its *picture* at $z$. One also says that the family is *jointly continuous*, in contrast to *separately continuous*, which means continuous in each of the two variables alone. *From now on we use the word film only in this sense.* The pictures of our clip are a family, but no film.

:::atom top.mapping.compact-films | A film is a continuous family of points
Let $K$ be a nonempty compact space and $Y$ a metric space with the distance $d$. For continuous maps $f$ and $g$ from $K$ to $Y$ let $D(f, g)$ be the greatest of the distances $d(f(x), g(x))$ with $x \in K$. This is a distance on $C(K, Y)$, the *uniform distance*.

Let $Z$ be a topological space, and let $f_z$ be a map in $C(K, Y)$ for each $z \in Z$. Then $z \mapsto f_z$ is continuous for the distance $D$ if and only if $(x, z) \mapsto f_z(x)$ is a film.
:::

*From the film to the distance.* Let $z_0$ be a parameter and $\varepsilon > 0$. The set of all $(x, z)$ with $d(f_z(x), f_{z_0}(x)) < \varepsilon$ is open, because the film is continuous. It contains all $(x, z_0)$. By the tube lemma there is one open set $W$ around $z_0$ that serves for all $x$. So for $z \in W$ even the greatest difference is less than $\varepsilon$.

:::pause
Now the other direction. Let $z \mapsto f_z$ be continuous for the distance $D$. Why is $f_z(x)$ near $f_{z_0}(x_0)$ if $z$ is near $z_0$ and $x$ is near $x_0$? Did you use that $K$ is compact?
+++
Go in two steps, first from picture to picture and then from place to place:
$$d(f_z(x), f_{z_0}(x_0)) \le D(f_z, f_{z_0}) + d(f_{z_0}(x), f_{z_0}(x_0)).$$
The first term is small for $z$ near $z_0$, whatever $x$ is. The second is small for $x$ near $x_0$, since the single picture $f_{z_0}$ is continuous. Compactness is not needed here, except that without it there might be no greatest distance.
:::

So the maps from $K$ to $Y$ have become *points of a space*. A film with times from $0$ to $1$ is a path in this space, and to say that a picture changes continuously means what it means for any other point that moves.

::drills moving-pictures

## How to catch a flash

To show that a family is *not* a film, one need not know the greatest differences. *One moving place is enough.* If $x_n \to x_0$ and $z_n \to z_0$, but the values $f_{z_n}(x_n)$ do not tend to $f_{z_0}(x_0)$, the family is no film. In the first example the place $x_n = \frac1n$ at the time $t_n = \frac1n$ sees the brightness $1$ for ever.

:::pause yes
Now let the pixel $x$ have the brightness $\sqrt x \cdot \frac{2tx}{t^2 + x^2}$ for $t > 0$, and let the strip be dark at the time $0$. Again a spot runs to the left edge. Is this family a film?
+++
Yes. At the place $x = t$ the brightness is now $\sqrt t$, and it fades. (The brightest place need no longer be $x = t$. For a fixed $t > 0$ the derivative with respect to $x > 0$ is $\frac{t \sqrt x \, (3t^2 - x^2)}{(t^2 + x^2)^2}$. Let $p$ be the smaller of $\sqrt3 \, t$ and $1$. On the strip the brightness grows up to $x = p$, and if $p < 1$, it falls after it. So $p$ is the brightest place. For $0 < t < 1$ it lies to the right of $t$, and for $t = 1$ both are the right edge. The brightness there is at most the square root of this number, so it fades too.) The brightness at $(x, t)$ is at most $\sqrt x$, so near $(0, 0)$ it is small because of the first factor. Near a point $(a, 0)$ with $a > 0$ we have $x > \frac a2$, and the second factor is at most $\frac{2t}x \le \frac{4t}a$. So there it is small because of the second. At the points with $t > 0$ the formula is continuous. *A spot that runs is not yet a flash.* It is one if its height does not tend to $0$.
:::

*Parameters need not be times.* Let $Z$ consist of the numbers $1, 2, 3, \dots$ and one new point $\infty$. Let each number be open by itself. Let the open sets around $\infty$ be all sets that contain $\infty$ and all but finitely many of the numbers. A family over $Z$ is a sequence $f_1, f_2, \dots$ with one more map $f_\infty$. It is continuous for $D$ if and only if the greatest difference between $f_n$ and $f_\infty$ tends to $0$. This is [uniform convergence](/read/dev.ana.exchange.limits.syrup-and-water). So uniform convergence of continuous functions on a compact space is not a new idea beside continuity. *It is the continuity of a film at a last picture.*

## A limit without any calculation

Let $f$ be a film of real functions on the strip, and let $I(t) = \int_0^1 f_t(x) \, dx$. The integrals of two pictures differ by at most the greatest difference of the pictures,
$$|I(t) - I(s)| \le D(f_t, f_s).$$
*So the integral over a compact interval depends continuously on the parameter.*

Try it with $\frac1{1 + t^2 x^2}$. The denominator is never $0$, so this is a film for all real $t$. For $t \ne 0$ its integral from $0$ to $1$ is $\frac{\arctan t}t$, and for $t = 0$ the picture is constant and the integral is $1$. Hence
$$\frac{\arctan t}{t} \to 1 \quad \text{for } t \to 0,$$
and we did not have to look at the quotient at all.

:::pause
Pictures on the whole line instead of the strip, with the brightness $\frac{t}{1 + t^2 x^2}$ for $t > 0$ and $0$ for $t = 0$. For $t > 0$ the integral from $-A$ to $B$ is $\arctan(tB) + \arctan(tA)$, and it tends to $\pi$ when $A$ and $B$ grow without bound. So each of these pictures has the integral $\pi$ over the line. Is the family a film? Why is there no contradiction?
+++
It is a film. Its brightness is at most $t$, so near the time $0$ it is small everywhere. Even the greatest difference tends to $0$. But the line is infinitely long, and the integral of a small function over it can be as large as one likes. The estimate above used that the strip has the length $1$.
:::

::drills catch-a-flash

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Each place may change continuously while a bright spot runs through the picture. So one asks more of a film: the value is continuous in the place and the parameter together.
- Let the space of places be compact and not empty, with a distance on the values. Then a family of *continuous* pictures is a film exactly if it moves continuously for the greatest difference.
- The proof asks each place for a time that also serves for its neighbours. Then finitely many answers suffice.
- If places $x_n$ tend to $x_0$ and parameters $z_n$ to $z_0$, but the values there do not tend to the value at $x_0$ and $z_0$, the family is not a film.
- Over a compact interval, the integral of a film depends continuously on the parameter.
:::

## Problems

:::write memory proof | From memory
Let $K$ be a nonempty compact space, $Y$ a metric space, and $f$ a continuous map from $K \times Z$ to $Y$. Let $z_0 \in Z$ and $\varepsilon > 0$. Prove, without using the tube lemma as a known result, that there is an open set $W$ around $z_0$ with $d(f(x, z), f(x, z_0)) < \varepsilon$ for all $x \in K$ and $z \in W$.
+++ hint
What does the point $x$ write in its form? Use $\frac\varepsilon2$.
+++
Let $x \in K$. As $f$ is continuous at $(x, z_0)$, there are open sets $V_x$ around $x$ and $W_x$ around $z_0$ such that $d(f(x', z), f(x, z_0)) < \frac\varepsilon2$ for all $x' \in V_x$ and $z \in W_x$. For these $x'$ and $z$ we may also put $z_0$ in the place of $z$. So
$$\begin{aligned} d(f(x', z), f(x', z_0)) &\le d(f(x', z), f(x, z_0)) \\ &\quad + d(f(x, z_0), f(x', z_0)) < \varepsilon. \end{aligned}$$
The sets $V_x$ cover $K$. Finitely many of them cover $K$, say those for $x_1, \dots, x_m$. Let $W$ be the intersection of $W_{x_1}, \dots, W_{x_m}$. It is open and contains $z_0$. Each $x' \in K$ lies in some $V_{x_i}$, and for $z \in W$ we have $z \in W_{x_i}$. So the inequality holds for all $x' \in K$ and $z \in W$.
:::

:::write shifts proof | Which pictures move continuously?
Let $\varphi$ be a continuous real function on the line, and for real $t$ let $\varphi_t(x) = \varphi(x + t)$.

(a) Look at the functions $\varphi_t$ on $[0, 1]$ only. Show that $t \mapsto \varphi_t$ is continuous for the greatest distance there.

(b) Now let $\varphi$ be bounded, and compare the functions on the whole line, by the least upper bound of all $|\varphi_t(x) - \varphi_s(x)|$. For which $\varphi$ is the family continuous?

(c) Give a function $g$ on the square $[0, 1] \times [0, 1]$ that is continuous in $x$ for each $t$ and in $t$ for each $x$, such that $\int_0^1 g(x, t) \, dx$ is not a continuous function of $t$.
+++ hint
For (b), put $u = x + t$ and $v = x + s$. Which word describes the condition? Try $\sin(x^2)$.
+++ hint
For (c), a spot that runs to the edge and becomes narrower must also become brighter. The integral of $\frac{x}{t^2} e^{-x/t}$ can be calculated.
+++
(a) The map $(x, t) \mapsto \varphi(x + t)$ is continuous, so it is a film over the compact space $[0, 1]$. Use the theorem.

(b) *Exactly for the uniformly continuous ones.* The least upper bound in question is that of all $|\varphi(u) - \varphi(v)|$ with $u - v = t - s$. If $\varphi$ is uniformly continuous, it is small whenever $|t - s|$ is small. Conversely let the family be continuous at $s = 0$. Then for $\varepsilon > 0$ there is $\delta > 0$ with $|\varphi(x + t) - \varphi(x)| < \varepsilon$ for all $x$ and all $|t| < \delta$. This is uniform continuity. The function $\sin(x^2)$ is not of this kind. For large $k$ the numbers $\sqrt{2 \pi k + \frac\pi2}$ and $\sqrt{2 \pi k}$ are as close as one likes, and its values there are $1$ and $0$.

(c) Let $g(x, t) = \frac{x}{t^2} e^{-x/t}$ for $t > 0$ and $g(x, 0) = 0$. For fixed $t$ it is continuous in $x$. For fixed $x > 0$ it tends to $0$ for $t \to 0$, and for $x = 0$ it is always $0$. But for $t > 0$
$$\int_0^1 \frac{x}{t^2} e^{-x/t} \, dx = 1 - \left( 1 + \frac1t \right) e^{-1/t},$$
and this tends to $1$, while the integral for $t = 0$ is $0$.
:::

:::write products proof | Every film is nearly a sum of products
Let $g$ be a continuous real function on the square $[0, 1] \times [0, 1]$, and let $\varepsilon > 0$. Show that there are finitely many continuous functions $a_0, \dots, a_m$ and $b_0, \dots, b_m$ on $[0, 1]$ with
$$\left| g(x, t) - \sum_{i=0}^m a_i(x) \, b_i(t) \right| \le \varepsilon \quad \text{for all } x \text{ and } t.$$
+++ hint
Think of $t \mapsto g_t$ as a path in the space of functions. A path on $[0, 1]$ is uniformly continuous.
+++ hint
Keep the pictures at finitely many times, and go in straight lines from each to the next.
+++
By the theorem $t \mapsto g_t$ is a continuous map from $[0, 1]$ to $C([0, 1], \mathbb R)$ with the distance $D$. The interval is compact, and by [the theorem of Heine and Cantor](/atom/top.compact.heine-cantor) a continuous map from a compact metric space to a metric space is uniformly continuous. Choose $m$ such that $D(g_t, g_s) \le \varepsilon$ whenever $|t - s| \le \frac1m$. Let $t_i = \frac im$ for $i = 0, \dots, m$, and let $a_i = g_{t_i}$.

Let $b_i$ be the function that is $1$ at $t_i$, is $0$ at all times whose distance from $t_i$ is at least $\frac1m$, and is linear between. At each time $t$ the numbers $b_i(t)$ are not negative and have the sum $1$, and only those with $|t - t_i| < \frac1m$ are not $0$. Hence
$$\begin{aligned} \Bigl| g_t(x) - \sum_i b_i(t) \, a_i(x) \Bigr| &= \Bigl| \sum_i b_i(t) \, \bigl( g_t(x) - g_{t_i}(x) \bigr) \Bigr| \\ &\le \sum_i b_i(t) \, \varepsilon = \varepsilon. \end{aligned}$$
The proof has used only a few still pictures, and it lets each fade into the next.
:::
