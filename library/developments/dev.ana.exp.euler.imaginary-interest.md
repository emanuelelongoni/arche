---
id: dev.ana.exp.euler.imaginary-interest
title: Why is an imaginary power a turn?
status: draft
commission: the reading "why-imaginary-power-turn" of the inquiry "growing" in docs/proposals/levels
mathematics: dev.ana.exp.euler.imaginary-interest/mathematics.yaml
assumes: [dev.ana.exp.powers.lilies-at-noon, dev.ana.exp.circle.no-circle-inside, dev.set.complex.turn.three-squares]
raised: 2027-01-01
mathematics-changed: yes
---

A bank that pays a hundred per cent a year adds one more coin to each coin. A strange bank adds $i$ instead, the number with $i^2=-1$.

If this interest is paid once, at the end of the year, the coin $1$ becomes $1+i$. If it is paid in two halves, one gets interest on the interest:
$$\left(1+\frac i2\right)^2=1+i-\frac14=\frac34+i .$$

:::write guess line
[The ordinary bank](/read/dev.ana.series.e.the-generous-bank) makes $e$ coins out of one, if it pays at every moment. What does one own in the imaginary bank after a year? Does one get rich? Guess.
:::

## Interest from the side

What does one payment do? A real bank pays in the direction of the capital, and the arrow becomes longer. This bank pays $i$ times the capital, and [multiplying by $i$ is a quarter turn][^turn]. The interest is laid on at a right angle to the capital.

[^turn]: [Why do angles add when numbers are multiplied?](/read/dev.set.complex.turn.three-squares)

Whoever is pulled only from the side does not get farther from the centre, at least not at once. A stone on a string is pulled at a right angle to its motion, and its speed does not change. Here the *motion* is at a right angle to the *place*. So one expects that the coin runs round a circle.

But with one payment a year the coin has become longer, ${|1+i|}=\sqrt2$. With two payments its length is $\left|\frac34+i\right|=\frac54$. Let us pay more often.

From here on an angle is measured by its arc on the circle with the radius $1$. A whole turn is $2\pi$, and the angle $1$ is about $57.3°$.

::live ana-exp/payments

Each payment multiplies by $1+\frac in$. In the picture this is a small triangle with a right angle, and the next one stands on its long side. So one can follow the length and the angle, each by itself. Take any real time $t$ instead of one year. Each of the $n$ payments multiplies by $1+\frac{it}n$.

:::write length proof | The length
Find the length of $\left(1+\frac{it}n\right)^n$, and show that it tends to $1$ for $n\to\infty$.
+++ hint
Lengths are multiplied. And $1+u\le e^u$, for [the curve of $e^u$ lies above its tangent at $0$](/atom/ana.ineq.exponential-tangent).
+++
One factor has the length $\sqrt{1+\frac{t^2}{n^2}}$. So the product has the length $\left(1+\frac{t^2}{n^2}\right)^{n/2}$. This is at least $1$. By $1+u\le e^u$ with $u=\frac{t^2}{n^2}$ it is at most
$$e^{\frac{t^2}{n^2}\cdot\frac n2}=e^{\frac{t^2}{2n}} ,$$
and this tends to $1$. *What is too long dies out.* Each payment makes the arrow longer only by the order of $\frac1{n^2}$, and there are only $n$ of them.
:::

:::write angle proof | The angle
Find the angle of $\left(1+\frac{it}n\right)^n$ if $n$ is large.
+++ hint
In the small triangle the side next to the angle is $1$ and the side opposite has the length $\frac{|t|}n$. For $t<0$ one turns to the right, and the angle is negative. For small angles the sine and the angle are nearly equal.
+++
Let $\theta_n$ be the small angle of one factor, with the sign of $t$. The angles are added, so $n\theta_n$ is an angle of the product. In the triangle $\frac{\sin\theta_n}{\cos\theta_n}=\frac tn$. So
$$n\theta_n=t\cdot\frac{\theta_n}{\sin\theta_n}\cdot\cos\theta_n$$
for $t\ne0$. Now $\theta_n\to0$. So $\cos\theta_n\to1$, and $\frac{\theta_n}{\sin\theta_n}\to1$, [since the slope of the sine at $0$ is $1$](/read/dev.ana.exp.circle.no-circle-inside). Hence $n\theta_n\to t$.
:::

The length tends to $1$ and the angle tends to $t$. So whoever is paid at every moment owns after the time $t$ the point of the circle with the angle $t$:
$$\left(1+\frac{it}n\right)^n\longrightarrow\cos t+i\sin t .$$

:::recall guess
After a year one owns $\cos1+i\sin1=0.54\ldots+0.84\ldots i$. One is not richer than before: the length is $1$. The coin has only turned, by an arc of the length $1$.
:::

## The same with the sum

For the ordinary bank [the limit of $\left(1+\frac xn\right)^n$ is the sum of all heaps](/atom/ana.exchange.eg-exponential), $1+x+\frac{x^2}{2!}+\cdots$ The proof multiplies out and bounds each heap by $\frac{|x|^k}{k!}$. It never asks if $x$ is real. So we may put in $x=it$ and look at the heaps themselves.

:::pause
The powers of $i$ are $1,\ i,\ -1,\ -i$, and then they repeat. Sort the sum $1+it+\frac{(it)^2}{2!}+\frac{(it)^3}{3!}+\cdots$ into its real and its imaginary part.
+++
$$\begin{aligned}&\left(1-\frac{t^2}{2!}+\frac{t^4}{4!}-\cdots\right)\\&+i\left(t-\frac{t^3}{3!}+\frac{t^5}{5!}-\cdots\right).\end{aligned}$$
These are [the sums of the cosine and the sine](/read/dev.ana.exp.circle.no-circle-inside).
:::

Now the minus signs have an explanation. They are the half turns among the powers of $i$. For $t>0$ the coin points to the right, its interest upwards, the interest on the interest to the left, the next one downwards. (For $t<0$ up and down are exchanged.) [Each heap stands at a right angle to the one before.][^heaps]

[^heaps]: ![heaps]
  The heaps for $t=1$, laid end to end. The way closes in on the point of the circle with the angle $1$.

We have now two reasons for one formula, and they lean on different things.

::proofs two-ways

:::atom ana.exp.euler | An imaginary power is a turn
(a) For real $x$ and $y$ we have $e^{iy}=\cos y+i\sin y$ and
$$e^{x+iy}=e^x(\cos y+i\sin y) .$$

(b) $e^z=1$ holds exactly for $z=2\pi ik$ with a whole number $k$.

(c) Every complex number $w\ne0$ is a value of the exponential function. If $w$ has the angle $\varphi$, the solutions of $e^z=w$ are $\log|w|+i(\varphi+2\pi k)$ with whole numbers $k$.

(d) $\left(1+\frac{it}n\right)^n$ tends to $\cos t+i\sin t$ for real $t$ and $n\to\infty$.
:::

The first formula is called after *Euler*. For $y=\pi$ it says $e^{i\pi}=-1$. People have called this mysterious. But we have seen what happens: the coin runs with the speed $1$ on the circle, and after the time $\pi$ it has made half a round. *Then it is at $-1$. Where else should it be?*

::drills turn

## One rule for everything

Now see how much this puts in order. Every number other than $0$ can be written as $w=re^{i\varphi}$ with $r=|w|$ and an angle $\varphi$. Then
$$re^{i\varphi}\cdot se^{i\psi}=rs\,e^{i(\varphi+\psi)} .$$
That lengths are multiplied and angles are added is now one law, $e^ze^w=e^{z+w}$. The real part of the exponent makes longer or shorter, and the imaginary part turns.

:::pause
How do the formulas for $\cos2t$ and $\sin2t$ follow? And how can one write $\cos t$ with $e^{it}$ and $e^{-it}$ alone?
+++
$e^{2it}=(e^{it})^2=(\cos t+i\sin t)^2$. The real part gives $\cos2t=\cos^2t-\sin^2t$, the imaginary part $\sin2t=2\sin t\cos t$.

$e^{-it}=\cos t-i\sin t$ is the mirror image. Add the two: $\cos t=\frac{e^{it}+e^{-it}}2$. In the same way $\sin t=\frac{e^{it}-e^{-it}}{2i}$.
:::

So everybody who has forgotten the formulas of trigonometry can write down exponentials, calculate with powers, and translate back. For instance $\cos^3t$ becomes a sum of plain waves:
$$\left(\frac{e^{it}+e^{-it}}2\right)^3=\frac{e^{3it}+3e^{it}+3e^{-it}+e^{-3it}}8 ,$$
and this is $\frac{\cos3t+3\cos t}4$. [This is how one takes a sound apart into its tones](/read/dev.ana.fourier.bessel.the-constant-stays).

::drills waves

## What gets lost

The main thing has been found. What remains is its price: many logarithms for one number, and a rule for powers that fails.

On the line $e^x$ takes no value twice. In the plane it repeats: $e^{z+2\pi i}=e^z$. Who walks upwards in the plane of the exponents sees the values run round and round.

::live ana-exp/storeys

So a complex number other than $0$ has not one logarithm but infinitely many, one above the other at distances of $2\pi$, like the storeys of a tower. The logarithms of $1$ are $0$, $2\pi i$, $-2\pi i$, $4\pi i$ and so on. The logarithms of $-1$ are $\pi i$, $-\pi i$, $3\pi i$ and so on. That a negative number has "no logarithm" was only true as long as one stayed on the line.

:::pause
Where is the mistake? $e^{2\pi i}=1$. Raise both sides to the power $i$. On the left stands $(e^{2\pi i})^i=e^{2\pi i\cdot i}=e^{-2\pi}=0.0018\ldots$, and on the right $1^i=1$.
+++
The rule $(e^a)^b=e^{ab}$ is used for complex numbers. But the number $e^a$ does not know from which $a$ it was made: $e^0$ and $e^{2\pi i}$ are the same number $1$. If the rule held, $1^i$ would have to be $e^{0\cdot i}=1$ and $e^{2\pi i\cdot i}=e^{-2\pi}$ at the same time.
:::

:::atom ana.exp.false-power-of-power | Not true
One cannot define powers $c^b$ for all complex $c\ne0$ and $b$ in such a way that $(e^a)^b=e^{ab}$ always holds.
:::

If $b$ is a whole number, there is no danger, because then $e^{ab}$ is a product of factors $e^a$, or its inverse. For other exponents one has to say which logarithm of $c$ is meant. One may choose one for each number, but not without a jump somewhere: [who follows the angle once round $0$ and comes back](/read/dev.top.loops.degree-homotopy.four-bearings) stands one storey higher.

:::pause
What can $i^i$ mean? Write $i=e^a$ with each possible $a$, and take $e^{a\cdot i}$. Is anything imaginary left?
+++
The logarithms of $i$ are $a=i\left(\frac\pi2+2\pi k\right)$ with whole numbers $k$. So $a\cdot i=-\frac\pi2-2\pi k$, and this is real. The possible values are $e^{-\pi/2}=0.2078\ldots$ for $k=0$, $e^{3\pi/2}=111.3\ldots$ for $k=-1$, and so on. *There are infinitely many, and all of them are real and positive.* An imaginary power turns what grows, and it makes grow or shrink what turns.
:::

::drills storeys

One question has the same answer all the time. What does a quantity do whose change is always the same multiple of itself? [It is $f(0)e^{ct}$, if $c$ is the multiple.][^only] Let it not be $0$ at the beginning, and let $c=a+ib$ with real $a$ and $b$. For $a\ne0$ it grows or shrinks, and for $b\ne0$ it turns. If it does both, it runs on a spiral. If it does neither, it stays where it is. [With several quantities that change together](/read/dev.ana.ode.exponential.ball-on-the-ice) only one more thing can happen.

[^only]: Let $f'=cf$. Then $e^{-ct}f(t)$ has the slope $e^{-ct}\left(f'(t)-cf(t)\right)=0$. So it keeps the value $f(0)$ that it has at the time $0$.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Imaginary interest is laid on at a right angle to the capital. If it is paid at every moment, the length stays $1$ and the angle grows with the time: $e^{it}=\cos t+i\sin t$.
- In the sum the minus signs of cosine and sine come from the powers of $i$.
- $e^{x+iy}$ has the length $e^x$ and the angle $y$.
- The exponential function repeats itself after $2\pi i$. So every number other than $0$ has infinitely many logarithms, and $(e^a)^b=e^{ab}$ is not a rule in the plane.
- $\cos t$ is half the sum of $e^{it}$ and $e^{-it}$. Calculations with angles become calculations with powers.
:::

## Problems

::problem x.ana.exp.many-waves

:::write spiral proof | A snail on a spiral
A snail sits at $1$. At each moment its velocity is $c$ times its place, with $c=a+ib$ and real numbers $a$ and $b$. So at the time $t$ it is at $e^{ct}$.
1. How far is it from $0$ at the time $t$? For which $c$ does it come closer to $0$ all the time?
2. Let $c\ne0$. Show that its way always makes the same angle with the arrow from $0$ to the snail. What does the snail do for $c=0$?
3. Let $a<0$ and $b\ne0$. How often does the snail go round $0$? How long is its whole way?
+++ hint
The velocity divided by the place is $c$. For the length of the way add up the speed $|c|\,e^{at}$ over all times $t\ge0$.
+++
1. $|e^{ct}|=e^{at}$. It comes closer all the time exactly if $a<0$.

2. The velocity is $c\,e^{ct}$. Its direction differs from the direction of the place $e^{ct}$ by the angle of $c$, at every time. For $c=0$ the snail does not move, and its way has no direction.

3. The angle $bt$ grows without bound, or falls without bound. So it goes round $0$ infinitely often. But its way has the length
$$\int_0^\infty|c|\,e^{at}\,dt=\frac{|c|}{|a|}=\sqrt{1+\frac{b^2}{a^2}} .$$
*Infinitely many rounds, and a finite way.* Each round is smaller than the one before by the fixed factor $e^{2\pi a/|b|}$.
:::
