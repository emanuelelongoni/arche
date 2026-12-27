---
id: dev.ana.series.stirling.pack-of-cards
title: How is a sum compared with an integral?
status: draft
commission: the reading "how-sum-compared-with-integral" of the inquiry "riemann-integral" in docs/proposals/levels, written in the lane "analysis" of docs/commissions/first-readings/README.md
checks: dev.ana.series.stirling.pack-of-cards/checks/
mathematics: dev.ana.series.stirling.pack-of-cards/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Shuffle a pack of $52$ cards well, and lay the cards in a row. Almost certainly nobody in the history of the world has ever seen this order. For there are

$$52! = 1 \cdot 2 \cdot 3 \cdots 52$$

orders, and this number is enormous. How enormous? Multiplying takes an evening. But there is a little formula:

$$n! \approx \sqrt{2\pi n}\,\Bigl(\frac ne\Bigr)^n .$$

For $n = 52$ it gives about $8.05 \cdot 10^{67}$. The true number is $8.07 \cdot 10^{67}$, with $68$ digits.

:::write guess line
In the formula stands $\pi$. Cards are not round. Where could a circle hide in the number of orders? Write down any idea, even a wild one.
:::

## A sum with half ends

A product becomes a sum if one takes logarithms: $\ln n! = \ln 1 + \ln 2 + \cdots + \ln n$. And [a sum is close to an area][^before]. How close? Take any function $f$ with a continuous slope and look at one piece, from $0$ to $1$, and at the *half ends* $\frac{f(0) + f(1)}2$. This is the area under [the chord][^chords].

[^before]: There we looked at functions that never rise. [Which areas can be calculated?](/read/dev.ana.integral.gaussian.under-the-bell)

[^chords]: ![chords]
  The logarithm, and its chords from one whole number to the next. The areas under the chords make the sum, with half of the two ends. What is missing are the thin slivers.

:::pause
We want to compare $\int_0^1 f(x)\,dx$ with the half ends. Integrate by parts. As the function with the slope $1$ do not take $x$ but $x - c$. Which $c$ is the right one?
+++
$$\begin{aligned}\int_0^1 1 \cdot f(x)\,dx = {}& (1 - c)\,f(1) + c\,f(0) \\ &- \int_0^1(x - c)\,f'(x)\,dx .\end{aligned}$$

For $c = \frac12$ the half ends appear. This is also the $c$ for which $x - c$ has the average $0$. So, if $f'$ does not change much, the last integral almost cancels itself.
:::

Now put the pieces together. Everywhere the same $x - \frac12$ is used, counted anew from every whole number. This gives [a saw][^saw]: $s(x) = x - k - \frac12$ for $k \le x < k + 1$. The half ends of neighbouring pieces join to whole ones, and

$$\begin{aligned}f(1) + f(2) + \cdots + f(n) = \int_1^n f(x)\,dx &+ \frac{f(1) + f(n)}2 \\ &+ \int_1^n s(x)\,f'(x)\,dx .\end{aligned}$$

[^saw]: ![saw]
  The saw $s$, and below it, drawn larger, functions with the slope $s$ except at the whole numbers: first the one that is $0$ at the whole numbers, called $q$, and then the one with the average $0$, called $b_2$. They have no jumps any more.

:::aloud
$\int_1^n s(x)\,f'(x)\,dx$ | the integral from one to n of s of x times the slope of f at x
:::

This is not an approximation. It is exactly true for every $f$ with a continuous slope.

::drills saw

::live ana-series/half-ends

## Up to one number

Take $f = \ln$. The function $x\ln x - x$ has the slope $\ln x$. So

$$\ln n! = n\ln n - n + 1 + \frac{\ln n}2 + \int_1^n\frac{s(x)}x\,dx .$$

On every piece $s$ is first negative and then positive, so in the last term almost everything cancels. Does the sum of what is left settle down?

:::write settle proof | The rest settles down
Let $q(x) = \frac{(x - k)(x - k - 1)}2$ for $k \le x \le k + 1$.

1. Show that $q$ is continuous, has the slope $s$ except at the whole numbers, and lies between $-\frac18$ and $0$.
2. Integrate $\int_1^n\frac{s(x)}x\,dx$ by parts, with $q$. What do the ends give?
3. Show that the integral has a limit as $n$ grows. How far is it from its limit at most?
+++ hint
$q$ is $0$ at every whole number. So on each piece nothing comes from the ends.
+++
1. On each piece $q$ is $0$ at both ends, so the pieces fit together. Its slope there is $x - k - \frac12$. With $u = x - k$, $q$ itself is $-\frac{u(1 - u)}2$, and $u(1 - u)$ lies between $0$ and $\frac14$.
2. On each piece, and so altogether, the ends give $0$. What remains is $\int_1^n\frac{q(x)}{x^2}\,dx$.
3. The function $\frac{q(x)}{x^2}$ is never positive, and at least $-\frac1{8x^2}$. So the integral falls with $n$, but not below $-\frac18$. It has a limit. What comes after $n$ lies between $-\frac1{8n}$ and $0$.
:::

So there is a number $C$ with

$$\frac{n!}{\sqrt n\,\bigl(\frac ne\bigr)^n} \to C ,$$

and for every $n$ the quotient is larger than $C$, but [at most by the factor $e^{1/(8n)}$][^error]. For the cards the quotient is larger than $C$ by less than three in a thousand. How large factorials are, in proportion, is now known *up to one single number*. It lies between $2.39$ and $2.72$.

[^error]: Let $L \le 0$ be the limit of the integral. Then $\ln C = 1 + L$. The logarithm of the quotient is $1$ plus the integral up to $n$, and so it is larger than $\ln C$ by at most $\frac1{8n}$. With $n = 1$ the quotient is $e$, and this gives the bounds for $C$.

::live ana-series/squeeze

With a large $n$ one can calculate $C$ as exactly as one likes. But the method does not tell us which number this is, or that a circle is hidden in it.

## Equally many heads

To find $C$ we need a question in which factorials stand, and which can be answered in another way. Here is one. Throw a fair coin $2n$ times. How likely is it that heads and tails come [equally often][^throws]? All $4^n$ rows of throws are equally likely, and [as many are good as there are ways to choose $n$ places out of $2n$](/read/dev.comb.tally.multinomial.how-many-choices). So the chance is

$$p_n = \frac{(2n)!}{n!\,n!\,4^n} .$$

[^throws]: ![throws]
  Twenty throws. The height of a column says how likely this number of heads is. In the middle stands $p_{10}$, about $0.176$. (The columns at the two ends are too low to be seen.)

:::pause
Put $n! \approx C\sqrt n\,\bigl(\frac ne\bigr)^n$ into this formula. (Here $\approx$ means that the quotient goes to $1$.) What becomes of the large powers?
+++
They all cancel: $\bigl(\frac{2n}e\bigr)^{2n}$ in the numerator is $4^n\bigl(\frac ne\bigr)^{2n}$. What remains is
$$\frac{C\sqrt{2n}}{C\sqrt n \cdot C\sqrt n} = \frac{\sqrt2}{C\sqrt n} .$$
So $\sqrt n\,p_n \to \frac{\sqrt2}C$.
:::

Now the circle comes in. The same numbers $p_n$ appear as *averages of powers of the sine*.

:::write wallis proof | Powers of the sine
Let $I_m = \int_0^{\pi/2}(\sin x)^m\,dx$ for $m = 0, 1, 2, \dots$

1. Integrate $(\sin x)^{m + 1} \cdot \sin x$ by parts, and find $(m + 2)\,I_{m + 2} = (m + 1)\,I_m$.
2. Conclude that $I_{2n} = \frac\pi2\,p_n$.
3. Show that $(m + 1)\,I_m\,I_{m + 1}$ is the same number for all $m$. Which one?
4. The higher the power, the smaller the integral. Conclude that $m\,I_m^2 \to \frac\pi2$.
+++ hint
In 1, write $(\cos x)^2 = 1 - (\sin x)^2$. In 4, compare $I_m^2$ with $I_mI_{m + 1}$ and with $I_{m - 1}I_m$.
+++
1. With $u = (\sin x)^{m + 1}$ and $v = -\cos x$ the ends give $0$. So $I_{m + 2} = (m + 1)\int_0^{\pi/2}(\sin x)^m(\cos x)^2\,dx = (m + 1)(I_m - I_{m + 2})$.
2. $I_0 = \frac\pi2$ and $p_0 = 1$. From $n - 1$ to $n$ the integral is multiplied by $\frac{2n - 1}{2n}$, and so is $p_n$, for $\frac{(2n)(2n - 1)}{n \cdot n \cdot 4} = \frac{2n - 1}{2n}$. So $p_n$ is the average of $(\sin x)^{2n}$ from $0$ to $\frac\pi2$.
3. By 1, $(m + 2)\,I_{m + 2}\,I_{m + 1} = (m + 1)\,I_m\,I_{m + 1}$. So the number does not change from $m$ to $m + 1$. For $m = 0$ it is $I_0 \cdot I_1 = \frac\pi2 \cdot 1$.
4. Since $0 \le \sin x \le 1$, the integrals never rise with $m$. So for $m \ge 1$ we have $I_mI_{m + 1} \le I_m^2 \le I_{m - 1}I_m$, that is, $\frac\pi{2(m + 1)} \le I_m^2 \le \frac\pi{2m}$. Multiply by $m$.
:::

From 2 and 4, with $m = 2n$: $2n\,\frac{\pi^2}4\,p_n^2 \to \frac\pi2$, so $\sqrt n\,p_n \to \frac1{\sqrt\pi}$. We had $\frac{\sqrt2}C$ for the same limit. Hence $C = \sqrt{2\pi}$.

:::atom ana.series.stirling | Stirling's formula
$$\frac{n!}{\sqrt{2\pi n}\,\bigl(\frac ne\bigr)^n} \to 1 .$$
:::

:::aloud
$\bigl(\frac ne\bigr)^n$ | n over e, to the power n
$\sqrt{2\pi n}$ | the root of two pi n
:::

::proofs cards

The circle was hidden in the coins, and through them in the cards: $\frac\pi2$ is a quarter of a full turn, over which we took the average. The result on coins is worth remembering for itself: $2n$ throws give equally many heads and tails with a chance of about $\frac1{\sqrt{\pi n}}$. This is [the height of the bell][^bell] in the middle.

[^bell]: The columns together have the area $1$. Each has the width $1$, and at the distance $x$ from the middle their height is close to $h\,e^{-x^2/n}$, where $h$ is the height in the middle. The bell $e^{-x^2/n}$ has the area $\sqrt{\pi n}$, so $h$ must be about $\frac1{\sqrt{\pi n}}$. [Under the bell](/read/dev.ana.integral.gaussian.under-the-bell)

:::recall guess
Any idea was a good one. The circle comes in through the powers of the sine: the averages of the even powers over a quarter turn are the chances of equally many heads and tails.
:::

::drills cards

## A smoother and smoother saw

We used parts twice, first with $s$ and then with $q$. Why not go on? We only have to choose the functions well. Each must have the one before as its slope, and we choose each with the average $0$, as we did in the beginning. On the piece from $0$ to $1$ this gives

$$b_1 = x - \tfrac12, \quad b_2 = \tfrac{x^2}2 - \tfrac x2 + \tfrac1{12}, \quad b_3 = \tfrac{x^3}6 - \tfrac{x^2}4 + \tfrac x{12}, \dots$$

:::pause
Why has $b_2$ the same value at $0$ and at $1$? Why has every later one?
+++
The change of $b_2$ from $0$ to $1$ is the integral of its slope $b_1$, and this has the average $0$. In the same way for all later ones. So from $b_2$ on, the pieces fit together without a jump.
:::

So every step gives only a term at the two ends, with the number $b_j(0)$, and a new rest. These numbers are written $\frac{B_j}{j!}$, and the $B_j$ are called the *Bernoulli numbers*: $B_2 = \frac16$, $B_3 = 0$, $B_4 = -\frac1{30}$, and [all later $B_j$ with odd $j$ are $0$](/atom/ana.gamma.bernoulli), too. (One puts $B_1 = -\frac12$.)

:::atom ana.gamma.euler-maclaurin | The formula of Euler and Maclaurin
Let $a < b$ be whole numbers, and let $f$ have $m \ge 1$ continuous derivatives from $a$ to $b$. Write $f^{(0)}$ for $f$ itself. Then

$$\begin{aligned}\sum_{k = a + 1}^b & f(k) = \int_a^b f(x)\,dx \\ &+ \sum_{j = 1}^m\frac{(-1)^jB_j}{j!}\bigl(f^{(j - 1)}(b) - f^{(j - 1)}(a)\bigr) \\ &+ (-1)^{m + 1}\int_a^b b_m(x)\,f^{(m)}(x)\,dx ,\end{aligned}$$

where $b_m$ is repeated on every piece.
:::

With the first few numbers, and both ends in the sum:

$$\begin{aligned}\sum_{k = a}^b f(k) = \int_a^b f(x)\,dx &+ \frac{f(a) + f(b)}2 + \frac{f'(b) - f'(a)}{12} \\ &- \frac{f'''(b) - f'''(a)}{720} + \text{rest}.\end{aligned}$$

:::pause
Take $f(x) = x^3$ from $0$ to $n$. How large is the rest? What do you get for $1^3 + 2^3 + \cdots + n^3$?
+++
$f'''$ is constant, so its two values cancel. The fourth derivative is $0$, so there is no rest. The formula gives $\frac{n^4}4 + \frac{n^3}2 + \frac{3n^2}{12} = \frac{n^2(n + 1)^2}4$. And this is the square of $1 + 2 + \cdots + n$.
:::

For $x, x^2, x^3, \dots$ nothing is left over once one has made enough corrections. So the formula contains [the formulas for all sums of powers][^powers], with one list of numbers for all of them. For other functions it is a tool for calculating, but one with a trap. For functions like $\frac1x$ the corrections get smaller at first, but not for ever: the derivatives grow like factorials, and in the end they win. One stops where the corrections are small, and [bounds the rest][^gamma].

[^powers]: [Bernoulli numbers and sums of powers](/atom/ana.gamma.bernoulli). Jacob Bernoulli [wrote](https://archive.org/details/jacobibernoulli00bern) that with them he had added the tenth powers of the first thousand numbers in less than half of a quarter of an hour.

[^gamma]: With $f(x) = \frac1x$ the first ten terms of $1 + \frac12 + \frac13 + \cdots$ are enough for [five digits of Euler's constant](/atom/ana.gamma.eg-euler-constant), the limit of $1 + \frac12 + \cdots + \frac1n - \ln n$.

::drills corrections

::live ana-series/too-many

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A sum with half ends differs from the integral by $\int s\,f'$, where $s$ is a saw with the average $0$. This is integration by parts on every piece.
- If one smooths the saw again and again, always with the average $0$, one gets corrections at the two ends only, with the Bernoulli numbers, and a rest.
- $n!$ is, in proportion, close to $\sqrt{2\pi n}\,\bigl(\frac ne\bigr)^n$: the quotient goes to $1$. The saw gives everything but the constant. The constant comes from another question, on coins and powers of the sine.
- In $2n$ throws of a fair coin, heads and tails come equally often with a chance of about $\frac1{\sqrt{\pi n}}$.
:::

## Problems

:::write means proof | Two averages
The *arithmetic* average of $1, 2, \dots, n$ is their sum divided by $n$. The *geometric* average is the $n$-th root of their product.

1. Which of the two is smaller, for large $n$? To which number does the geometric average divided by the arithmetic one go?
2. For which real numbers $r$ does the infinite sum of all $\frac{n!\,e^n}{n^{n + r}}$, $n = 1, 2, 3, \dots$, have a value?
+++ hint
What becomes of $\sqrt[n]{\sqrt{2\pi n}}$ as $n$ grows?
+++
1. The arithmetic average is $\frac{n + 1}2$. By Stirling's formula the geometric one is $\frac ne$ times $\sqrt[n]{\sqrt{2\pi n}}$ times the $n$-th root of a number close to $1$, and both roots go to $1$. So the quotient of the geometric and the arithmetic average goes to $\frac2e$, about $0.74$. The geometric average is smaller.
2. The terms divided by $\sqrt{2\pi}\,n^{\frac12 - r}$ go to $1$. So the sum has a value exactly if $\sum n^{\frac12 - r}$ has one, that is, for $r > \frac32$.
:::

:::write basel proof | Ten terms are enough
The sum $1 + \frac14 + \frac19 + \frac1{16} + \cdots$ of all $\frac1{k^2}$ converges slowly. After ten terms one has $1.549767\dots$, and what is missing is almost $\frac1{10}$. Find the first five digits after the point of the whole sum from these ten terms.

Use the formula for $f(x) = \frac1{x^2}$ from $10$ to $N$, with $m = 4$, and let $N$ grow. You may use that $b_4(x) = \frac{x^2(1 - x)^2}{24} - \frac1{720}$.
+++ hint
$f'(x) = -\frac2{x^3}$ and $f'''(x) = -\frac{24}{x^5}$. Take the number $-\frac1{720}$ in $b_4$ together with the correction with $f'''$.
+++
All terms with $k > 10$ together are
$$\frac1{10} - \frac1{200} + \frac1{6000} + (\text{the correction with } f''' \text{ and the rest}).$$
The correction with $f'''$ is $-\frac1{720} \cdot \frac{24}{10^5}$. In the rest $-\int b_4f''''$ the number $-\frac1{720}$ gives $+\frac1{720}\int_{10}^\infty f'''' = \frac1{720} \cdot \frac{24}{10^5}$. The two cancel. What remains is $-\int\frac{u^2(1 - u)^2}{24}f''''(x)\,dx$, where $u$ is the part of $x$ after the point. Since $f'''' > 0$ and $0 \le u(1 - u) \le \frac14$, this lies between $-\frac1{384} \cdot \frac{24}{10^5}$ and $0$, and this is less than one millionth. So the sum lies between $1.549767 + 0.095166 - 0.000001 = 1.644932$ and $1.549768 + 0.095167 = 1.644935$. The digits are $1.64493$. (The sum is $\frac{\pi^2}6$. That is another story.)
:::
