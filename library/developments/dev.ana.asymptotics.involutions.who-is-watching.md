---
id: dev.ana.asymptotics.involutions.who-is-watching
title: What if the highest point moves away as the number grows?
status: draft
commission: the reading "moving-top" of the inquiry "large-parameter" in docs/proposals/levels
checks: dev.ana.asymptotics.involutions.who-is-watching/checks/
mathematics: dev.ana.asymptotics.involutions.who-is-watching/mathematics.yaml
assumes: []
raised: 2026-12-30
mathematics-changed: yes
---

Twenty guests are at a party, and there is music. Some dance, two and two. The others watch. In how many ways can the evening look, if we only ask who dances with whom?

For two guests there are $2$ ways: they dance, or they do not. For three there are $4$, then $10$, $26$, $76$. For twenty guests there are
$$23\,758\,664\,096 .$$

:::write guess line
In most of these pictures, how many of the twenty are watching? Hardly anybody, half, nearly all?
:::

## Counting

Let $I_n$ be the number of ways for $n$ guests.

:::pause first
Look at the last guest. Either she watches, or she dances with somebody. What does this give for $I_n$?
+++
If she watches, the other $n - 1$ can do as they like. If she dances, there are $n - 1$ partners, and the remaining $n - 2$ can do as they like. So
$$I_n = I_{n - 1} + (n - 1)\,I_{n - 2} .$$
With $I_0 = I_1 = 1$ this gives $2, 4, 10, 26, 76, 232, \dots$
:::

The same numbers count the permutations that undo themselves, those $\pi$ with $\pi\pi = 1$: a pair that dances is a pair that changes places. Such a permutation is called an *involution*. With the recursion one gets each $I_n$, but it does not say how large they are.

:::pause watchers
In how many of the pictures is a given guest watching? Use this to express the average number of watchers.
+++
In $I_{n - 1}$ of them. So the average number of watchers, over all pictures, is $\frac{n\,I_{n - 1}}{I_n}$.
:::

For $n = 20$ this is $4.05$, and for $n = 100$ it is $9.54$. This is close to $\sqrt n$. An average alone does not say what happens in most pictures. For twenty guests one can count: the pictures with $0$, $2$ or $4$ watching are $71.6$ per cent of all. So in most of them at most four are watching. The most frequent number is $4$, with $41.3$ per cent.

:::recall guess
This was your guess about the watchers. Compare:
:::

## The bell knows how to pair

To find the size of $I_n$ we want an integral. Choose the number $2k$ of dancers first, and then the pairs. There are $\binom n{2k}$ ways to choose them. And $2k$ people can be divided into pairs in
$$(2k - 1)(2k - 3)\cdots 3 \cdot 1$$
ways: the first has $2k - 1$ possible partners, the next one who is still free has $2k - 3$, and so on.

[The bell curve knows these numbers][^bell].

:::write moments proof | The bell pairs
Let $m_j = \frac1{\sqrt{2\pi}}\int_{-\infty}^\infty x^je^{-x^2/2}\,dx$. Show that $m_j = (j - 1)\,m_{j - 2}$ for $j \ge 2$, and conclude that $m_{2k} = (2k - 1)(2k - 3)\cdots 1$ and $m_{2k + 1} = 0$. Then show that
$$I_n = \frac1{\sqrt{2\pi}}\int_{-\infty}^\infty(1 + x)^n\,e^{-x^2/2}\,dx .$$
+++ hint
Integrate $x^{j - 1} \cdot xe^{-x^2/2}$ by parts. For the formula expand $(1 + x)^n$.
+++
The function $xe^{-x^2/2}$ has the antiderivative $-e^{-x^2/2}$. So integration by parts gives $m_j = (j - 1)m_{j - 2}$. The ends give nothing, as $x^{j - 1}e^{-x^2/2}$ tends to $0$. With $m_0 = 1$ and $m_1 = 0$ the two statements follow.

By the binomial formula the integral is $\sum_j\binom njm_j = \sum_k\binom n{2k}(2k - 1)(2k - 3)\cdots1$. This is the number of pictures, sorted by the number $2k$ of dancers.
:::

[^bell]: The recursion of the moments, $m_j = (j - 1)m_{j - 2}$, says the same as the story of the first person who looks for a partner.

## Go with the top

Now we have an integral of $e^{h(x)}$ with $h(x) = n\ln(1 + x) - \frac{x^2}2$, for $x > -1$. As $n$ grows, [Laplace's method](/read/dev.ana.asymptotics.laplace.copy-of-a-copy) comes to mind. But the large number stands only before *one* of the two terms, and the highest point is not the same for all $n$.

:::pause top
Where is the highest point $r$ of $h$? And how large is $h''$ there, for large $n$?
+++
$h'(x) = \frac n{1 + x} - x$ is $0$ for $r(1 + r) = n$. So $r$ is a little less than $\sqrt n$: exactly $r = \sqrt{n + \frac14} - \frac12$. And $h''(r) = -\frac n{(1 + r)^2} - 1 = -\frac r{1 + r} - 1$, which tends to $-2$.
:::

The top runs away to the right like $\sqrt n$. But look at the second result. [The hill keeps its width][^hill]. Nothing has to be enlarged. One only has to go with the top.

[^hill]: ![hill]
  The function $e^{h(x)}$, divided by its largest value, for $n = 4$, $25$ and $100$. The hill moves to the right and hardly changes.

:::write follow proof | The hill comes to rest
Put $x = r + u$. Show that $h(r + u) - h(r) \to -u^2$ for each $u$ as $n \to \infty$, and that it is at most $-\frac{u^2}2$ for all $u > -1 - r$. What follows for $e^{-h(r)}\int_{-1}^\infty e^{h(x)}\,dx$?
+++ hint
Taylor's formula with $h''(x) = -\frac n{(1 + x)^2} - 1$ and $n = r(1 + r)$.
+++
We have $h(r + u) - h(r) = \frac12h''(\xi)u^2$ with $\xi$ between $r$ and $r + u$. As $h'' \le -1$ everywhere, this is at most $-\frac{u^2}2$. For fixed $u$ and $n \to \infty$ also $r \to \infty$, and
$$h''(\xi) = -\frac{r(1 + r)}{(1 + \xi)^2} - 1 \to -2 ,$$
because $\xi$ differs from $r$ by at most $|u|$. So the integrand tends to $e^{-u^2}$, and it is at most $e^{-u^2/2}$. By dominated convergence the integral tends to $\int e^{-u^2}\,du = \sqrt\pi$.
:::

The part of the integral with $x < -1$ is much smaller, since there $|1 + x|$ is smaller by $2$ than at the mirror image. (You can check this in the problems.) So
$$I_n \sim \frac1{\sqrt{2\pi}}\cdot\sqrt\pi\,e^{h(r)} = \frac{e^{h(r)}}{\sqrt2} .$$

::drills top

## How exactly must one know the place?

Now we want to see $n$ in this formula, and not $r$. As $r \approx \sqrt n$, it is tempting to put $\sqrt n$ into $h$.

:::pause tempting
Compute $h(\sqrt n) = n\ln(1 + \sqrt n) - \frac n2$ up to an error that tends to $0$. Use $\ln(1 + \sqrt n) = \frac12\ln n + \ln\bigl(1 + \frac1{\sqrt n}\bigr)$ and $\ln(1 + y) = y - \frac{y^2}2 + O(y^3)$, in this case with one term more.
+++
With $y = \frac1{\sqrt n}$ we have $n\ln(1 + y) = \sqrt n - \frac12 + O(n^{-1/2})$. So
$$h(\sqrt n) = \frac n2\ln n - \frac n2 + \sqrt n - \frac12 + O(n^{-1/2}) .$$
No further term was needed after all: the term with $y^3$ gives only $\frac1{3\sqrt n}$.
:::

But $\sqrt n$ is not the top. It lies about $\frac12$ to the right of it, and the top is higher. By how much? Near the top $h$ falls like $u^2$, and with $u = \frac12$ this is $\frac14$. So
$$h(r) = \frac n2\ln n - \frac n2 + \sqrt n - \frac14 + o(1) ,$$
where $o(1)$ is something that tends to $0$.

:::atom ana.asymptotics.involutions | How many ways to pair
For $n \to \infty$
$$I_n \sim \frac1{\sqrt2}\Bigl(\frac ne\Bigr)^{n/2}e^{\sqrt n - \frac14} .$$
:::

An error of $\frac12$ in the place, although the place itself is as large as $\sqrt n$, would give a wrong factor, $e^{-1/4} \approx 0.78$, *for ever*. This is the lesson of the page. The exponent must be known up to an error that tends to $0$. It is not enough that the relative error of the exponent does.

| $n$ | $I_n$ | formula | quotient |
|---|---|---|---|
| $6$ | $76$ | $68.6$ | $1.108$ |
| $20$ | $23\,758\,664\,096$ | $2.241 \cdot 10^{10}$ | $1.060$ |
| $100$ | $2.405 \cdot 10^{82}$ | $2.340 \cdot 10^{82}$ | $1.028$ |
| $1000$ | $2.144 \cdot 10^{1296}$ | $2.125 \cdot 10^{1296}$ | $1.009$ |

::live ana-large/guests

::drills exact

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If the highest point moves with $n$, go with it: put $x = r + u$ with the true top $r = r_n$.
- Look at the second derivative at the top. If it is negative, it suggests the width $\frac1{\sqrt{|h_n''(r)|}}$. Then check that the exponent is nearly a parabola over such a distance.
- The exponent must be right up to an error that tends to $0$. If one misses an inner top by $d$, the exponent is too small by $-\frac12h_n''(\xi)d^2$, with $\xi$ between the two places. One may take the second derivative at the top itself if, on the whole way, it differs from the one at the top by at most some $\varepsilon_n$ with $\varepsilon_nd^2 \to 0$.
- Counting can lead to integrals. The moments of the bell curve count pairings.
:::

## Problems

:::write left proof | What lies to the left of minus one
Show that $\bigl|\int_{-\infty}^{-1}(1 + x)^ne^{-x^2/2}\,dx\bigr| \le e^{-2r}\,\sqrt{2\pi}\,e^{h(r)}$. So this part does not count.
+++ hint
Put $x = -1 - w$ with $w > 0$, and compare $(1 + w)^2$ with $(w - 1)^2$. Then use $h(r + u) \le h(r) - \frac{u^2}2$.
+++
With $x = -1 - w$ the size is at most $\int_0^\infty w^ne^{-(1 + w)^2/2}\,dw$. As $(1 + w)^2 = (w - 1)^2 + 4w$, this is $\int_0^\infty w^ne^{-(w - 1)^2/2}e^{-2w}\,dw$. With $w = 1 + x$ it becomes $\int_{-1}^\infty e^{h(x)}e^{-2(1 + x)}\,dx$. Now $x = r + u$ and $h(r + u) \le h(r) - \frac{u^2}2$ give at most
$$\begin{aligned}
&e^{h(r)}e^{-2(1 + r)}\int_{-\infty}^\infty e^{-u^2/2 - 2u}\,du \\
&\qquad= e^{h(r)}e^{-2(1 + r)}e^2\sqrt{2\pi} = e^{-2r}\sqrt{2\pi}\,e^{h(r)} .
\end{aligned}$$
Here $-\frac{u^2}2 - 2u = -\frac{(u + 2)^2}2 + 2$ was used.
:::

:::write average proof | About root n are watching
Show from the formula for $I_n$ that $\frac{nI_{n - 1}}{I_n}$, divided by $\sqrt n$, tends to $1$.
+++ hint
Write the quotient of the formula for $n - 1$ and for $n$ as three factors. What is the limit of each? Which two constants cancel when you multiply by $\sqrt n$?
+++
The quotient of the formulas for $n - 1$ and $n$ is
$$\frac{\bigl(\frac{n - 1}e\bigr)^{(n - 1)/2}}{\bigl(\frac ne\bigr)^{n/2}}\,e^{\sqrt{n - 1} - \sqrt n} = \Bigl(1 - \frac1n\Bigr)^{(n - 1)/2}\Bigl(\frac en\Bigr)^{1/2}e^{\sqrt{n - 1} - \sqrt n} .$$
The first factor tends to $e^{-1/2}$, and the last one to $1$. The second is $e^{1/2}$ times $\frac1{\sqrt n}$, and $e^{-1/2}$ and $e^{1/2}$ cancel. So the whole is $\frac1{\sqrt n}$ times something that tends to $1$. As $I_{n - 1}$ and $I_n$ are the formulas times factors that tend to $1$, the same holds for $\frac{I_{n - 1}}{I_n}$. Multiply by $n$.
:::

:::write wide proof | A top that runs, and widens
For $n! = \int_0^\infty x^ne^{-x}\,dx$ let $h(x) = n\ln x - x$. Where is the top, and what is $h''$ there? Put $x = n + \sqrt n\,u$ and find the limit of $h(n + \sqrt n\,u) - h(n)$ for fixed $u$. How does this fit with what you know of $n!$?
+++ hint
$\ln\bigl(1 + \frac u{\sqrt n}\bigr) = \frac u{\sqrt n} - \frac{u^2}{2n} + O(n^{-3/2})$.
+++
$h'(x) = \frac nx - 1$, so the top is at $n$, and $h''(n) = -\frac1n$. The hill becomes wider like $\sqrt n$, although in proportion to $n$ it becomes narrower. We get
$$h(n + \sqrt n\,u) - h(n) = n\ln\Bigl(1 + \frac u{\sqrt n}\Bigr) - \sqrt n\,u \to -\frac{u^2}2 .$$
So the integral is about $e^{h(n)}\sqrt n\int e^{-u^2/2}\,du = n^ne^{-n}\sqrt{2\pi n}$, if the parts far away do not count. This is Stirling's formula. The substitution $x = nt$ does the same in two steps: first bring the top to rest, then enlarge.
:::

The numbers $\frac{I_n}{n!}$ are also the coefficients of the power series of $e^{x + x^2/2}$. Coefficients are integrals over circles in the complex plane, and there the search for the right top gets a second dimension: [Which way leads through the pass?](/read/dev.ana.asymptotics.saddle.twenty-steps-home)
