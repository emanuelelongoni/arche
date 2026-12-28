---
id: dev.ana.transform.poisson.almost-ten
title: What does summing over the integers connect?
status: draft
commission: the reading "what-summing-over-integers-connect" of the inquiry "fourier-transform" in docs/proposals/levels, issue 1634, by the rules of docs/commissions/first-readings/README.md
checks: dev.ana.transform.poisson.almost-ten/checks/
mathematics: dev.ana.transform.poisson.almost-ten/mathematics.yaml
assumes: []
raised: 2026-12-27
mathematics-changed: yes
---

Take the numbers $e^{-\pi n^2/100}$ for all whole numbers $n$, positive and negative, and add them up:

$$1 + 2e^{-\pi/100} + 2e^{-4\pi/100} + 2e^{-9\pi/100} + \dots$$

The terms are $1$, then $1.938$, then $1.764$, then $1.507$, and so on. After about twenty of them the rest is too small to notice. With a computer one finds the sum

$$10.000\,000\,000\,000\,000\dots$$

It is not $10$. But one must go on for a long time to see it. The first $135$ digits after the point are all $0$.

:::write guess line
Numbers with $\pi$ and $e$ in them add up to $10$, up to an error with $135$ zeros. This cannot be an accident. Change the $100$ into $400$. What do you expect for the sum? And where might the $10$ come from?
:::

## From the line to the circle

The terms are the values of a function at the whole numbers. The function is a wide bell, $f(x) = e^{-\pi x^2/100}$. The area below it is $10$. So the sum is [a sum of rectangles of width $1$][^rectangles], and it should be somewhere near the area. But why *so* near?

[^rectangles]: The rectangle over the interval from $n - \frac12$ to $n + \frac12$ has the height $f(n)$. For most functions one expects [an error that one can see](/read/dev.ana.series.stirling.pack-of-cards).

We widen the question. Instead of the whole numbers $n$ take the shifted places $x + n$, for any $x$, and let

$$F(x) = \sum_{n = -\infty}^\infty f(x + n) .$$

:::pause
What does $F$ do if $x$ grows by $1$?
+++
All terms move on by one place, and the sum is the same. So $F(x + 1) = F(x)$, and $F$ is a function on a circle of length $1$. We have wound the line round the circle, and added up all values that came to lie on one another.
:::

For a function on the circle we know what to do: we ask for the share of each wave. Here $f$ may be any function that is smooth and falls fast, together with all its derivatives. We called [the set of these functions][^schwartz] $\mathcal S$.

[^schwartz]: The products $x^kf^{(m)}(x)$ are bounded for all $k$ and $m$. The [Fourier transform](/read/dev.ana.transform.inversion.four-times-back) $\hat f(\xi) = \int f(x)e^{-2\pi i\xi x}\,dx$ is then again such a function. In particular $|f(x)| \le \frac C{1 + x^2}$ with some number $C$.

:::write wrap proof | The shares of the wound function
Let $f$ be in $\mathcal S$ and $F(x) = \sum_nf(x + n)$.

1. Compute the share $\hat F(k) = \int_0^1F(x)e^{-2\pi ikx}\,dx$ for a whole number $k$. Which integral over the whole line appears?
2. The wave series of $F$ is now known. Why does it converge to $F(x)$ at every point?
3. Put $x = 0$.
+++ hint
Integrate each term. In the term with $n$ substitute, so that $x + n$ becomes the variable. What happens to the wave?
+++
1. The series converges uniformly for $0 \le x \le 1$, so we may integrate term by term. The wave has the period $1$, so $e^{-2\pi ikx} = e^{-2\pi ik(x + n)}$. The $n$th term is $\int_n^{n + 1}f(x)e^{-2\pi ikx}\,dx$. All these pieces together are the integral over the line:

  $$\hat F(k) = \int_{-\infty}^\infty f(x)e^{-2\pi ikx}\,dx = \hat f(k) .$$
2. $\hat f$ falls faster than $\frac1{k^2}$, so the shares of $F$ have a finite sum. Then the series $\sum_k\hat f(k)e^{2\pi ikx}$ converges uniformly to a continuous function with the same shares as $F$. And $F$ is continuous. [Two continuous functions with the same shares are equal.](/read/dev.ana.fourier.unique.invisible-to-powers)
3. $\sum_nf(n) = F(0) = \sum_k\hat f(k)$.
:::

:::atom ana.transform.poisson | Poisson's summation formula
For every Schwartz function $f$ and every real $x$

$$\sum_nf(x + n) = \sum_k\hat f(k)e^{2\pi ikx} ,$$

where $n$ and $k$ run over all whole numbers. In particular $\sum_nf(n) = \sum_k\hat f(k)$.
:::

The formula has a remarkable form. On both sides one does the same thing, once with $f$ and once with $\hat f$. The circle, on which we found it, has vanished.

## Where the ten comes from

For our bell $f(x) = e^{-\pi x^2/100}$ we know the transform. The bell is ten times as wide as $e^{-\pi x^2}$. So its transform is ten times as narrow, and ten times as high: $\hat f(\xi) = 10e^{-100\pi\xi^2}$.

:::pause
What does the formula say now? How large is the error exactly?
+++
$$\sum_ne^{-\pi n^2/100} = 10\sum_ke^{-100\pi k^2} .$$

On the right the term with $k = 0$ is $10$. The next two together are $20e^{-100\pi}$, and this is about $7.3 \cdot 10^{-136}$. The others are far smaller still. So the sum is a little larger than $10$.
:::

:::recall guess
With $400$ in place of $100$ the sum is almost exactly $\sqrt{400} = 20$, and the error begins only after more than $500$ zeros. The ten is $\hat f(0)$, the area below the bell. The error consists of the values of $\hat f$ at $1, -1, 2, -2, \dots$ Our wide bell [contains almost nothing of these fast waves][^wrap].
:::

::live ana-transform/widths

[^wrap]: ![wrap]
  A bell that is not even very wide, and its shifts by whole numbers. Their sum (red) is already almost constant.

The same with any width: for $t > 0$ let $\theta(t) = \sum_ne^{-\pi n^2t}$. Then

$$\theta(t) = \frac1{\sqrt t}\,\theta\Bigl(\frac1t\Bigr) . \tag{1}$$

For small $t$ the left series is terribly slow. The right one is then very fast. For $t = 1$ both are equally good, and three or four terms give more digits than one needs. So nobody ever has to add up a slow one. This equation is also the beginning of [a long story about prime numbers][^zeta].

[^zeta]: For $s > 1$ let $\zeta(s) = \sum\frac1{n^s}$. From the symmetry between $t$ and $\frac1t$ Riemann derived in 1859 that $\pi^{-s/2}\,\Gamma(\frac s2)\,\zeta(s)$ can be continued beyond the $s$ for which the sum converges, and that [the continued function does not change](/atom/ana.gamma.zeta-functional) if one replaces $s$ by $1 - s$.

And we learn something about sums of rectangles in general. With the step $h > 0$ the formula says

$$h\sum_nf(hn) = \sum_k\hat f\Bigl(\frac kh\Bigr) = \int f + \text{error} ,$$

where the error consists of the values $\hat f(\frac kh)$ with $k \ne 0$. For $f$ in $\mathcal S$ and $h \to 0$ it falls faster than every power of $h$, because $\hat f$ is in $\mathcal S$, too. On the whole line one cannot do much better than with plain rectangles.

::drills sums

## What the whole numbers do not see

Now we read the formula from the other side. On the left stand only the values of $f$ at the whole numbers. How much do these values know about $f$?

Not much, of course, if $f$ may be anything: between two whole numbers it can do what it likes. But a function that is made of a few pure waves cannot do what it likes. So here is a guess.

:::pause
*A finite sum of waves $e^{2\pi i\xi x}$, with real numbers $\xi$, is determined by its values at the whole numbers.* Is this true?
+++
No. The function $\sin\pi x$ is such a sum, and it is $0$ at every whole number. An even simpler example: $e^{2\pi ix}$ has the value $1$ there, just like the constant $1$.
:::

In general

$$e^{2\pi i(\xi + m)n} = e^{2\pi i\xi n}$$

for whole numbers $m$ and $n$. The frequencies $\xi$ and $\xi + m$ [cannot be told apart][^alias] at the whole numbers. That is why in a film a wheel sometimes seems to stand still or to turn backwards. The camera takes $24$ pictures in a second. If the wheel makes $23$ full turns in a second, then from picture to picture it turns by $\frac{23}{24}$ of a round, and this looks like $-\frac1{24}$.

[^alias]: ![alias]
  Two waves, with $0.2$ and with $1.2$ crests in the unit. At the whole numbers they have the same values. What happens to a function with frequencies outside a band of length $1$: [what sampling does to high frequencies](/atom/ana.wavelets.aliasing).

So the values at the whole numbers see each frequency only up to whole numbers. If they are to determine $f$, we must know more about its frequencies. The simplest way is to prescribe an interval of length $1$ for them. Let $f$ be made of frequencies between $-\frac12$ and $\frac12$:

$$f(x) = \int_{-1/2}^{1/2}g(\xi)e^{2\pi i\xi x}\,d\xi , \tag{2}$$

with a continuous function $g$ on the line that is $0$ outside this interval. Then the missing knowledge is there. Even better, we can say how to rebuild $f$.

:::pause
Continue $g$ from the interval with the period $1$. What do the values $f(n)$ have to do with this new function on the circle?
+++
By (2) $f(n) = \int_{-1/2}^{1/2}g(\xi)e^{2\pi in\xi}\,d\xi$. This is the share of $g$ for the wave with the number $-n$. So the values of $f$ at the whole numbers are the Fourier coefficients of $g$, in the reverse order. And the coefficients determine $g$. And $g$ determines $f$!
:::

:::write rebuild proof | From the values to the function
Let $s(x) = \frac{\sin\pi x}{\pi x}$ and $s(0) = 1$. Let $f$ and $g$ be as in (2), and

$$g_N(\xi) = \sum_{|n| \le N}f(n)e^{-2\pi in\xi} .$$

1. What do you know about $g_N$ and $g$ from the theory on the circle?
2. Put $g_N$ into (2) in place of $g$. Which function do you get?
3. Show that $\bigl|f(x) - \sum_{|n| \le N}f(n)s(x - n)\bigr|$ tends to $0$, uniformly in $x$.
+++ hint
In the first part remember in which sense the partial sums always come back, for every continuous function. For the third part use the inequality between the average and the mean square.
+++
1. $g_N$ is a partial sum of the Fourier series of $g$. For a continuous function these [tend to it in the mean square](/read/dev.ana.fourier.unique.invisible-to-powers): $\int_{-1/2}^{1/2}|g - g_N|^2 \to 0$. At single points they need not converge.
2. $\int_{-1/2}^{1/2}e^{-2\pi in\xi}e^{2\pi i\xi x}\,d\xi = s(x - n)$: for $y \ne 0$ we have $\int_{-1/2}^{1/2}e^{2\pi iy\xi}\,d\xi = \frac{\sin\pi y}{\pi y}$. So we get $\sum_{|n| \le N}f(n)s(x - n)$.
3. The difference is the integral of $(g(\xi) - g_N(\xi))e^{2\pi i\xi x}$ over an interval of length $1$. Its size is at most

  $$\int|g - g_N| \le \Bigl(\int|g - g_N|^2\Bigr)^{1/2} ,$$

  and this tends to $0$. The number $x$ does not occur in the bound.
:::

:::atom ana.transform.sampling | The sampling theorem
Let $g$ be continuous on the line and $0$ outside $[-\frac12, \frac12]$, and let $f(x) = \int_{-1/2}^{1/2}g(\xi)e^{2\pi i\xi x}\,d\xi$. Put $s(x) = \frac{\sin\pi x}{\pi x}$ and $s(0) = 1$. Then

$$f(x) = \sum_nf(n)\,s(x - n) ,$$

and the series converges uniformly.
:::

The function $s$ is $1$ at $0$ and $0$ at all other whole numbers. So at the whole numbers the formula is trivial. Between them [many small waves work together][^sinc].

[^sinc]: ![sinc]
  A function whose frequencies lie between $-\frac12$ and $\frac12$ (red), and the pieces $f(n)s(x - n)$ for five whole numbers $n$. At each whole number at most one piece is not $0$.

This is how music is stored. One first takes away all frequencies above some limit, because nobody hears them. If one then measures what is left more than twice as often per second as this limit, and exactly, nothing more is lost, in theory. The ear hears up to about $20\,000$ vibrations a second. On a compact disc there are $44\,100$ measurements a second for each of the two channels. What does one gain by a margin above $40\,000$?

:::write errors proof | The price of being exact
Every measured value has a small error. Let $\varepsilon > 0$, and let the errors be $\varepsilon_n$ with $|\varepsilon_n| \le \varepsilon$. By how much can they change the rebuilt value at $x = \frac12$, if we use the formula of the theorem? Take only finitely many errors, but as many as you like.
+++ hint
Choose the sign of each error so that all contributions have the same sign.
+++
The change is $\sum\varepsilon_ns(\frac12 - n)$. We have $\bigl|\sin\pi(\frac12 - n)\bigr| = 1$, so $|s(\frac12 - n)| = \frac1{\pi|n - \frac12|}$. If the errors have the size $\varepsilon$ and the right signs, the change is

$$\frac\varepsilon\pi\sum_n\frac1{|n - \frac12|} .$$

This is a harmonic sum. It [passes every bound](/read/dev.ana.series.blocks.over-the-edge) if one takes enough terms. So tiny errors may add up to a large one.
:::

The way out is to measure a little more often than necessary, and to change the formula as well. There is now room between the frequencies that occur and the limit. This room allows [another formula, with pieces that fall like $\frac1{x^2}$][^over]. With it the change that the errors make stays below a fixed multiple of $\varepsilon$, however many there are.

[^over]: The function that is $1$ on $[-\frac12, \frac12]$ and $0$ elsewhere has jumps, and so $s$ falls only like $\frac1x$. With some room one replaces it by a continuous function that is $1$ on the frequencies that occur and comes down to $0$ along two straight lines. If one integrates by parts twice, one sees that [its transform falls like $\frac1{x^2}$](/atom/ana.wavelets.oversampling).

::drills samples

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Add up all shifts of a Schwartz function by whole numbers, and you have a function on the circle. Its shares are the values of the transform at the whole numbers.
- So $\sum f(n) = \sum\hat f(k)$ for such a function. A slow sum can become a fast one.
- For a Schwartz function the sum of rectangles $h\sum f(hn)$ tends to the integral faster than every power of $h$, if $h > 0$ tends to $0$. The error is the sum of the values $\hat f(\frac kh)$ with $k \ne 0$.
- At the whole numbers one cannot tell $\xi$ from $\xi + 1$.
- If $f(x) = \int_{-1/2}^{1/2}g(\xi)e^{2\pi i\xi x}\,d\xi$ with a continuous $g$ that is $0$ outside this interval, the values at the whole numbers determine $f$.
:::

## Problems

:::write cotangent proof | A sum with a corner
Let $a > 0$ and $f(x) = e^{-2\pi a|x|}$.

1. Show that $\hat f(\xi) = \dfrac a{\pi(a^2 + \xi^2)}$.
2. $f$ has a corner, so it is not in $\mathcal S$. Go through the proof of the summation formula, and show that $\sum f(n) = \sum\hat f(k)$ holds all the same.
3. Find $\displaystyle\sum_{k = -\infty}^\infty\frac1{k^2 + a^2}$.
4. What do you get for $\displaystyle\sum_{k \ge 1}\frac1{k^2}$ if $a$ tends to $0$?
+++ hint
In part 3 there is a geometric series on the other side. For part 4 take away the term with $k = 0$. For small $u$ we have $u\,\frac{e^u + e^{-u}}{e^u - e^{-u}} = 1 + \frac{u^2}3 + \dots$
+++
1. The part for $x > 0$ is $\int_0^\infty e^{-2\pi x(a + i\xi)}\,dx = \frac1{2\pi(a + i\xi)}$, and the part for $x < 0$ is its complex conjugate. The sum is $\frac{2a}{2\pi(a^2 + \xi^2)}$.
2. We needed that $\sum f(x + n)$ converges uniformly for $0 \le x \le 1$ and is continuous. This holds, since $f$ is continuous and falls like a geometric series. And we needed that the numbers $\hat f(k)$ have a finite sum. They do, since $\hat f(k)$ is at most $\frac a{\pi k^2}$ for $k \ne 0$. Nothing else was used.
3. With $q = e^{-2\pi a}$ the left side is $1 + 2(q + q^2 + \dots) = \frac{1 + q}{1 - q}$. So

  $$\sum_k\frac1{k^2 + a^2} = \frac\pi a \cdot \frac{e^{\pi a} + e^{-\pi a}}{e^{\pi a} - e^{-\pi a}} .$$
4. Let $u = \pi a$. The right side is $\frac{\pi^2}{u^2}\bigl(1 + \frac{u^2}3 + \dots\bigr) = \frac1{a^2} + \frac{\pi^2}3 + \dots$, where the rest tends to $0$. The term with $k = 0$ is $\frac1{a^2}$. So $2\sum_{k \ge 1}\frac1{k^2 + a^2}$ tends to $\frac{\pi^2}3$. The sum converges uniformly in $a$, so its limit is $\sum\frac1{k^2}$, and this is $\frac{\pi^2}6$.
:::

:::write squares proof | In how many ways, on average?
For a whole number $m \ge 0$ let $r(m)$ be the number of pairs $(a, b)$ of whole numbers, positive, negative or $0$, with $a^2 + b^2 = m$. So $r(1) = 4$, $r(3) = 0$ and $r(25) = 12$. These numbers jump up and down without any visible order.

1. Show that $\sum_{m \ge 0}r(m)e^{-\pi mt} = \theta(t)^2$ for $t > 0$.
2. What does (1) say about this sum for small $t$?
3. The weights decide what "on average" means. Give the number $m$ the weight $e^{-\pi mt}$, and take the average of the numbers $r(m)$ with these weights. For small $t$ very many numbers $m$ count. To which number does the average tend for $t \to 0$?
+++ hint
For the average divide by the sum of all weights. It is a geometric series.
+++
1. $\theta(t)^2 = \sum_{a, b}e^{-\pi a^2t}e^{-\pi b^2t} = \sum_{a, b}e^{-\pi(a^2 + b^2)t}$. All terms are positive, so we may order them as we like. Collect those with $a^2 + b^2 = m$. There are $r(m)$ of them.
2. $\theta(t)^2 = \frac1t\theta(\frac1t)^2$, and $\theta(\frac1t)$ is very near to $1$. So the sum is $\frac1t$ with a tiny error.
3. The sum of the weights is $\frac1{1 - e^{-\pi t}}$. So the average is $(1 - e^{-\pi t})\theta(t)^2$. For $t \to 0$ the first factor divided by $\pi t$ tends to $1$, and $t\,\theta(t)^2$ tends to $1$. So the average tends to $\pi$. On average, in this sense, a number can be written in $\pi$ ways as a sum of two squares.

One can see the $\pi$ also without waves: the pairs $(a, b)$ with $a^2 + b^2 \le M$ are the points of a grid in a disc with the area $\pi M$.
:::
