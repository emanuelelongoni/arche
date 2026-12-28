---
id: dev.ana.transform.inversion.four-times-back
title: How is a function recovered from its transform?
status: draft
commission: the reading "how-function-recovered-from-transform" of the inquiry "fourier-transform" in docs/proposals/levels, issue 1634, by the rules of docs/commissions/first-readings/README.md
checks: dev.ana.transform.inversion.four-times-back/checks/
mathematics: dev.ana.transform.inversion.four-times-back/mathematics.yaml
assumes: []
raised: 2026-12-27
mathematics-changed: yes
---

There is an operation on functions with a curious property. Take a smooth function on the line that falls fast on both sides. Apply the operation. You get another function, and as a rule it does not resemble the first one at all. A narrow peak may become a broad hill. A hill far away from $0$ may become a spiral of complex numbers. Apply the operation to the result, and again, and once more.

After the fourth time your function is back. This happens with *every* function of this kind.

And the operation is not some trick with symmetries. It is one integral over the whole line.

:::write guess line
You know other operations that are the identity after four times, but not after two. Name one. What could it have to do with this?
:::

## A share for every pitch

On a circle of length $1$ the pure waves are $e^{2\pi inx}$ with whole numbers $n$. Only these fit on the circle. [The share of such a wave][^share] in a function $f$ is an integral over one round.

[^share]: The share of $e^{2\pi inx}$ is $\hat f(n) = \int_0^1f(x)e^{-2\pi inx}\,dx$. It says [how much of this wave is in $f$](/read/dev.ana.fourier.bessel.the-constant-stays).

On the line nothing must fit. The wave $e^{2\pi i\xi x}$ is as good for $\xi = \sqrt2$ as for $\xi = 1$. So every real number $\xi$ is a frequency, and there is a share for each of them:

$$\hat f(\xi) = \int_{-\infty}^\infty f(x)e^{-2\pi i\xi x}\,dx .$$

The shares are no longer a list. They are themselves a function on the line, the *Fourier transform* of $f$. This is the operation from the beginning. We write $Tf$ for $\hat f$ when we apply it several times.

The wave has the size $1$ everywhere. So the integral exists for every $\xi$ if $\int|f|$ is finite. We take [functions that fall fast, and all their derivatives with them][^schwartz]. Let $\mathcal S$ be the set of them.

[^schwartz]: They are the *Schwartz functions*: $f$ has derivatives of all orders, and $x^kf^{(m)}(x)$ is bounded for all $k, m \ge 0$. So $f$ and all its derivatives fall faster than every power of $\frac1x$. Each $x^kf^{(m)}(x)$ has an integral, also of its absolute value, because it is bounded even after multiplying by $1 + x^2$. Whether one may exchange two integrals has to be asked each time.

Before we compute a single transform, let us see what the operation does with our changes of $f$.

:::pause
What is the transform of the shifted function $f(x - a)$? And that of the squeezed function $f(\lambda x)$ with $\lambda > 0$?
+++
Substitute $x + a$ for $x$. The wave gives off a factor: $e^{-2\pi i\xi(x + a)} = e^{-2\pi i\xi a}e^{-2\pi i\xi x}$. So a shift becomes a factor, and the new transform is $e^{-2\pi ia\xi}\hat f(\xi)$. The sizes of the shares do not change.

Substitute $\frac x\lambda$ for $x$ in the second case. The result is $\frac1\lambda\hat f\bigl(\frac\xi\lambda\bigr)$. If $f$ is squeezed, $\hat f$ is stretched by the same factor, and becomes lower.
:::

:::pause
What is the transform of the derivative $f'$? And what is the derivative of $\hat f$?
+++
Integrate by parts. As $f$ tends to $0$ on both sides, no term is left at the ends, and the derivative goes over to the wave. This gives $2\pi i\xi\hat f(\xi)$.

For the second question differentiate under the integral. The wave gives the factor $-2\pi ix$. So $\hat f'$ is the transform of $-2\pi ixf(x)$.
:::

And if one multiplies $f(x)$ by a wave $e^{2\pi iax}$, the exponents add up, and $\xi$ is replaced by $\xi - a$. Here is all of it in one table.

| what one does with $f$ | what happens to $\hat f$ |
|---|---|
| shift by $a$ | multiply by $e^{-2\pi ia\xi}$ |
| multiply by $e^{2\pi iax}$ | shift by $a$: $\hat f(\xi - a)$ |
| replace $f(x)$ by $f(\lambda x)$, with $\lambda > 0$ | $\frac1\lambda\hat f\bigl(\frac\xi\lambda\bigr)$ |
| differentiate | multiply by $2\pi i\xi$ |
| multiply by $-2\pi ix$ | differentiate |

The last two lines are almost the same, with the two sides exchanged. It looks as if $f$ and $\hat f$ were partners with equal rights. This also shows that [$\hat f$ is again in $\mathcal S$][^again].

[^again]: Up to a constant $\xi^k\hat f^{(m)}(\xi)$ is the transform of the $k$th derivative of $x^mf(x)$. This derivative is a function $g$ in $\mathcal S$, and $|\hat g(\xi)| \le \int|g|$ for all $\xi$.

## The function that stays

Our first example is the bell $\gamma(x) = e^{-\pi x^2}$. [The area below it is exactly $1$.](/read/dev.ana.integral.gaussian.under-the-bell) Its transform is an integral that one could compute with much skill. The table makes it easy.

:::write bell proof | The transform of the bell
1. Which equation connects $\gamma'$ with $\gamma$?
2. Apply the transform to both sides of it. Which equation do you get for $\hat\gamma$?
3. Conclude that $\hat\gamma = \gamma$.
+++ hint
For part 3 differentiate $\hat\gamma(\xi)e^{\pi\xi^2}$.
+++
1. $\gamma'(x) = -2\pi x\gamma(x)$.
2. On the left we get $2\pi i\xi\hat\gamma(\xi)$. On the right stands $-2\pi x\gamma = \frac1i(-2\pi ix\gamma)$, and its transform is $\frac1i\hat\gamma'$. So $\hat\gamma' = i \cdot 2\pi i\xi\hat\gamma = -2\pi\xi\hat\gamma$. It is the same equation.
3. The derivative of $\hat\gamma(\xi)e^{\pi\xi^2}$ is $(-2\pi\xi + 2\pi\xi)\hat\gamma(\xi)e^{\pi\xi^2} = 0$. So this function is constant. At $\xi = 0$ it is $\hat\gamma(0) = \int\gamma = 1$. Hence $\hat\gamma(\xi) = e^{-\pi\xi^2}$.
:::

So the bell is its own transform. And with the rule for squeezing we have [all the bells][^bells]: the transform of $e^{-\pi\lambda^2x^2}$ is $\frac1\lambda e^{-\pi\xi^2/\lambda^2}$.

[^bells]: ![bells]
  Three bells on the left, and their transforms on the right (red). The wide one becomes narrow and high. The one in the middle stays as it is.

::drills rules

## The way back

On the circle one can add up the waves with their shares and get the function back, if it is smooth. On the line one must integrate instead. So we expect

$$f(x) = \int_{-\infty}^\infty\hat f(\xi)e^{2\pi i\xi x}\,d\xi . \tag{1}$$

This is nearly the same operation once more. Only the sign in the exponent has changed.

To prove it, put in the definition of $\hat f(\xi)$, with $y$ for the variable, and exchange the integrals:

$$\begin{aligned}&\int\hat f(\xi)e^{2\pi i\xi x}\,d\xi\\&\qquad = \int f(y)\Bigl(\int e^{2\pi i\xi(x - y)}\,d\xi\Bigr)dy .\end{aligned}$$

:::pause
What is the value of the inner integral, for $x \ne y$?
+++
It has none. Let $s = x - y$. From $-R$ to $R$ the integral is $\frac{\sin2\pi Rs}{\pi s}$. If $R$ grows, [this goes up and down for ever][^nolimit]. It does not tend to $0$, and it does not tend to infinity either. For $s = 0$ the integral is $2R$, and grows without bound.
:::

[^nolimit]: ![nolimit]
  The integral of $e^{2\pi i\xi s}$ from $-R$ to $R$, for a fixed $s \ne 0$ and growing $R$. With a damping factor (red) it comes to rest.

So the exchange was not allowed, and the line above means nothing. In physics one writes $\delta(x - y)$ for the inner integral, and calculates with it as if it were a function that is $0$ except at one point, and still has the integral $1$. No function is like that. But the results are right. Something must be true in it.

Let us make the integral behave. Multiply by a very wide bell, $e^{-\pi\varepsilon^2\xi^2}$ with a small $\varepsilon > 0$. Near $0$ it is almost $1$ and changes hardly anything. Far out it presses everything down. In the end we let $\varepsilon$ tend to $0$.

:::write damping proof | The damped integral
Let $f$ be in $\mathcal S$, and

$$I_\varepsilon(x) = \int\hat f(\xi)e^{2\pi i\xi x}e^{-\pi\varepsilon^2\xi^2}\,d\xi .$$

1. Put in the definition of $\hat f$ and exchange the integrals. Now this is allowed. What is the inner integral?
2. Show that $I_\varepsilon(x)$ is an average of values of $f$, with a positive weight. Where does nearly all of the weight lie?
3. Let $\varepsilon \to 0$ on both sides.
+++ hint
The inner integral is the transform of the bell $e^{-\pi\varepsilon^2\xi^2}$, taken at the point $y - x$.
+++
1. $I_\varepsilon(x) = \int f(y)\Bigl(\int e^{-\pi\varepsilon^2\xi^2}e^{-2\pi i\xi(y - x)}\,d\xi\Bigr)dy$. The inner integral is $\frac1\varepsilon e^{-\pi(y - x)^2/\varepsilon^2}$, a narrow bell. The exchange is allowed because the integral of $|f(y)|e^{-\pi\varepsilon^2\xi^2}$ over the plane is finite.
2. The weight $\frac1\varepsilon e^{-\pi(y - x)^2/\varepsilon^2}$ is positive, and its integral over all $y$ is $1$. Nearly all of it lies where $|y - x|$ is at most a few times $\varepsilon$: from $x - C\varepsilon$ to $x + C\varepsilon$ the area is $\int_{-C}^Ce^{-\pi t^2}\,dt$, for every $\varepsilon$, and this is as close to $1$ as one likes, if $C$ is large. With $y = x + \varepsilon t$ we get

  $$I_\varepsilon(x) = \int f(x + \varepsilon t)e^{-\pi t^2}\,dt .$$
3. On the right $f(x + \varepsilon t) \to f(x)$ for each $t$. As $f$ is bounded, the values for large $|t|$ add little, for all $\varepsilon$ at once. So the right side tends to $f(x)\int e^{-\pi t^2}dt = f(x)$. On the left the factor tends to $1$, and $|\hat f|$ has a finite integral, so again the parts far out do not matter. The left side tends to $\int\hat f(\xi)e^{2\pi i\xi x}\,d\xi$.
:::

So in the place of the "function that is $0$ except at one point" stands a narrow bell that becomes narrower and narrower and keeps the area $1$. It is not the bell that has a limit, but its integral against $f$, and this limit is the value $f(x)$. We met the same thought on the circle: [a positive weight with total $1$ that crowds at one point](/read/dev.ana.fourier.unique.invisible-to-powers) gives the function back.

:::atom ana.transform.inversion | The way back
Let $f$ be a Schwartz function. Then for all real $x$

$$f(x) = \int_{-\infty}^\infty\hat f(\xi)e^{2\pi i\xi x}\,d\xi .$$

So $f \mapsto \hat f$ is a bijection from $\mathcal S$ to itself, and applied four times it gives $f$ again.
:::

:::pause
Why is $f$ back after *four* times? What does one have after two?
+++
The second transform is $\int\hat f(\xi)e^{-2\pi i\xi x}\,d\xi$. This is formula (1) at the place $-x$. So twice gives $f(-x)$, the mirror image. Twice more, and the mirror image is turned back.
:::

::live ana-transform/own-bell

:::pause
Which properties of $f$ did the proof really need?
+++
That $f$ is continuous and bounded, and that $|f|$ and $|\hat f|$ have finite integrals. So (1) holds for some functions with corners, too. We shall use this at the end.
:::

::drills twice

## The same without a limit

The first proof is a computation with a happy end. There is another one, in which nothing is computed. It asks what the way there and back could possibly be.

Let $S$ be the operation "transform, and then take the integral (1)". So $(Sf)(x) = \int\hat f(\xi)e^{2\pi i\xi x}\,d\xi$. We want to show that $S$ does nothing.

By the table a derivative becomes a multiplication on the way there. On the way back it becomes a derivative again. The same holds for the multiplication by $x$. Hence

$$\begin{aligned}S(f') &= (Sf)' ,\\S(xf) &= x\,S(f) .\end{aligned}$$

So $S$ is a complex-linear map that commutes with $\frac d{dx}$ and with the multiplication by $x$. How many such maps are there?

:::write commuting proof | What commutes with both
Let $S$ be a complex-linear map from $\mathcal S$ to itself, so that $S(cf) = c\,S(f)$ for complex numbers $c$, too. Suppose that it satisfies with $S(f') = (Sf)'$ and $S(xf) = x\,S(f)$ for all $f$.

1. Let $f(a) = 0$. Show that $(Sf)(a) = 0$. You may use that $f(x) = (x - a)g(x)$ with [a function $g$ in $\mathcal S$][^divide].
2. Conclude that there is a function $c$ with $(Sf)(a) = c(a)f(a)$ for all $f$ and all $a$. In other words, the value of $Sf$ at $a$ depends only on the value of $f$ at $a$.
3. Use the derivative to show that $c$ is constant.
4. For our $S$ find the constant with a single function.
+++ hint
For part 2 compare $f$ with a multiple of the bell $\gamma$ that has the same value at $a$. The bell is nowhere $0$.
+++
1. $Sf = S(xg - ag) = x\,S(g) - a\,S(g) = (x - a)S(g)$. At $x = a$ this is $0$.
2. The function $f - \frac{f(a)}{\gamma(a)}\gamma$ is $0$ at $a$. So $(Sf)(a) = \frac{f(a)}{\gamma(a)}(S\gamma)(a)$. Let $c(a) = \frac{(S\gamma)(a)}{\gamma(a)}$.
3. The function $c = \frac{S\gamma}\gamma$ has a derivative. We have $S(f') = cf'$ and $(Sf)' = c'f + cf'$. So $c'f = 0$ for all $f$ in $\mathcal S$, for example for $f = \gamma$. Hence $c' = 0$.
4. Take the bell. $\hat\gamma = \gamma$, and since $\gamma$ is even, the integral (1) gives $\gamma$ again. So $S\gamma = \gamma$, and $c = 1$.
:::

[^divide]: Near $a$ one has $g(x) = \int_0^1f'(a + t(x - a))\,dt$, and this has derivatives of all orders. Away from $a$ one divides by $x - a$, and $g$ falls as fast as $f$.

So the way back is right because *nothing else is possible*. Every complex-linear map from $\mathcal S$ to itself that respects both multiplying and differentiating multiplies by a number, and one test function tells us which.

::proofs two-proofs

Which of the two proofs is better? The first one works for more functions, also for some that are not smooth. The second shows where the theorem comes from. In quantum mechanics the multiplication by $x$ stands for the position of a particle, and the derivative, up to a factor, for its momentum. Then the exercise says: a complex-linear map that commutes with position and momentum only multiplies by a number.

## Lengths stay

On the circle the mean square of a function is the sum of the squares of the sizes of its shares. What is it on the line?

Begin with a formula that has nothing to do with the way back. For $f$ and $g$ in $\mathcal S$

$$\int\hat f(x)g(x)\,dx = \int f(x)\hat g(x)\,dx , \tag{2}$$

since both sides are the integral of $f(y)g(x)e^{-2\pi ixy}$ over the plane. (The integral of $|f(y)||g(x)|$ is finite, so the order does not matter.) One may throw the hat over from one function to the other.

:::pause
Choose $g$ in (2) in such a way that $\int|\hat f|^2$ appears on the left. What is on the right?
+++
Let $g$ be the complex conjugate of $\hat f$. Its transform at $x$ is

$$\begin{aligned}\int\overline{\hat f(\xi)}e^{-2\pi i\xi x}\,d\xi &= \overline{\int\hat f(\xi)e^{2\pi i\xi x}\,d\xi}\\&= \overline{f(x)}\end{aligned}$$

by (1). So the right side is $\int|f|^2$.
:::

:::atom ana.transform.plancherel | Plancherel's theorem, for Schwartz functions
For $f$ and $g$ in $\mathcal S$ we have

$$\int f(x)\overline{g(x)}\,dx = \int\hat f(\xi)\overline{\hat g(\xi)}\,d\xi .$$

In particular $\int|f|^2 = \int|\hat f|^2$.
:::

The integral of $f\bar g$ behaves like an [inner product](/read/dev.lin.nearest.shadow.stick-and-table), and $\int|f|^2$ is the square of a length. The transform changes neither lengths nor angles. In a space with infinitely many dimensions it is something like a rotation. And after four times one is back: it is something like a *quarter turn*.

## Which functions keep their form?

A [quarter turn of the plane](/read/dev.lin.invariant.field.quarter-turn) keeps no real line. With complex numbers it has two lines of eigenvectors, with the eigenvalues $i$ and $-i$. And $T$?

:::pause
Let $Tf = \lambda f$ with $f \ne 0$. Which numbers can $\lambda$ be?
+++
$f = T^4f = \lambda^4f$. So $\lambda$ is $1$, $-1$, $i$ or $-i$.
:::

The bell has the eigenvalue $1$. Are there functions for the other three? We look for something that leads from one eigenvector to the next. The table has two operations that $T$ nearly exchanges, namely multiplying by $x$ and differentiating. So let

$$a^+f = 2\pi xf - f' .$$

:::write ladder proof | A ladder of functions
1. Show that $T(a^+f) = -i\,a^+(Tf)$ for all $f$ in $\mathcal S$.
2. Let $h_0 = \gamma$ and $h_{n + 1} = a^+h_n$. Show that $\hat h_n = (-i)^nh_n$.
3. Compute $h_1$ and $h_2$.
+++ hint
By the table the transform of $2\pi xf$ is $i\hat f'$.
+++
1. The transform of $2\pi xf$ is $i\hat f'$, and that of $f'$ is $2\pi i\xi\hat f$. So $T(a^+f) = i\hat f' - 2\pi i\xi\hat f = -i(2\pi\xi\hat f - \hat f') = -i\,a^+\hat f$.
2. For $n = 0$ this is $\hat\gamma = \gamma$. If it holds for $n$, then $T(h_{n + 1}) = -i\,a^+(Th_n) = -i(-i)^na^+h_n = (-i)^{n + 1}h_{n + 1}$.
3. As $\gamma' = -2\pi x\gamma$, we have $h_1 = 4\pi x\gamma$. Then $h_1' = (4\pi - 8\pi^2x^2)\gamma$, and $h_2 = 8\pi^2x^2\gamma - h_1' = (16\pi^2x^2 - 4\pi)\gamma$.
:::

So all four eigenvalues occur, one after another, [round and round][^hermite].

[^hermite]: ![hermite]
  The functions $h_0$, $h_1$, $h_2$ and $h_3$, each scaled to the length $1$. $T$ multiplies them by $1$, $-i$, $-1$ and $i$.

:::atom ana.transform.hermite | Hermite functions
Let $a^+f = 2\pi xf - f'$, and let $h_0 = e^{-\pi x^2}$ and $h_{n + 1} = a^+h_n$.

(a) $h_n = p_nh_0$ with a real polynomial $p_n$ of degree $n$, and $\hat h_n = (-i)^nh_n$.

(b) $\int h_nh_m = 0$ for $n \ne m$.
:::

More is true. Together the functions $h_n$ span so much that every function $f$ with $\int|f|^2 < \infty$ is a sum of multiples of them, in the sense of the mean square. This needs a proof of its own. (For such $f$ the integral for $\hat f(\xi)$ need not exist. There $T$ is [extended by limits in the mean square](/atom/ana.transform.plancherel).) Then one knows the operation completely: in the right coordinates it only multiplies by $1, -i, -1, i, 1, \dots$

:::recall guess
The quarter turn of the plane is such an operation, or the multiplication by $i$. This was no accident. The Fourier transform turns the "$x$" side of a function into its "$\xi$" side, and the "$\xi$" side into the mirror image of its "$x$" side.
:::

::drills quarter

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- On the line every real number is a frequency, and the shares form a function $\hat f$.
- Shifting becomes a factor, differentiating becomes multiplying, narrow becomes wide.
- The way back is the same integral with the other sign. Twice gives the mirror image, four times the function.
- If the inner integral has no value, damp the outer formula. Then narrow bells with the area $1$ give $f(x)$ in the limit, and for the other side one must show that the damping may be taken away.
- A complex-linear map on Schwartz functions that commutes with multiplying by $x$ and with differentiating only multiplies by a number.
- Lengths and angles stay the same. The bell stays what it is.
:::

## Problems

:::write corner proof | An integral as a length
Let $f(x) = e^{-2\pi|x|}$. This function has a corner at $0$, so it is not in $\mathcal S$.

1. Compute $\hat f$.
2. Does formula (1) hold for $f$? What does it say?
3. Find $\displaystyle\int_{-\infty}^\infty\frac{d\xi}{(1 + \xi^2)^2}$ without looking for an antiderivative.
+++ hint
Look again at what the first proof needed. For part 3 the formula (2) holds whenever $|f|$ and $|g|$ have finite integrals.
+++
1. The part for $x > 0$ is $\int_0^\infty e^{-2\pi x(1 + i\xi)}\,dx = \frac1{2\pi(1 + i\xi)}$. The part for $x < 0$ is the complex conjugate of it. The sum is

  $$\hat f(\xi) = \frac1{\pi(1 + \xi^2)} .$$
2. Yes: $f$ is continuous and bounded, and $f$ and $\hat f$ have finite integrals. Since $\hat f$ is even, (1) says

  $$\int_{-\infty}^\infty\frac{\cos2\pi\xi x}{1 + \xi^2}\,d\xi = \pi e^{-2\pi|x|} .$$
3. In (2) let $g$ be $\hat f$, which is real. Its transform is $f$, by (1) and because $f$ is even. So $\int|\hat f|^2 = \int|f|^2 = 2\int_0^\infty e^{-4\pi x}\,dx = \frac1{2\pi}$. The left side is $\frac1{\pi^2}\int\frac{d\xi}{(1 + \xi^2)^2}$. So the integral is $\frac\pi2$.
:::

:::write clock proof | The same on a clock, with matrices
Let $N \ge 2$ and $\omega = e^{2\pi i/N}$. For a list $f(0), \dots, f(N - 1)$ of complex numbers let $\hat f(k) = \sum_jf(j)\omega^{-jk}$. We look for the way back, as in the second proof. Let

$$(Sf)(j) = \sum_k\hat f(k)\omega^{jk} .$$

1. Which two operations on lists take the place of multiplying by $x$ and of differentiating? Show that $S$ commutes with them.
2. Show that every $N \times N$ matrix that commutes with both is a multiple of the unit matrix.
3. Find the factor, with one list.
+++ hint
Multiplying by $\omega^j$, and shifting by one hour. What does it mean for a matrix to commute with a diagonal matrix whose entries are all different?
+++
1. Let $(Mf)(j) = \omega^jf(j)$ and $(Vf)(j) = f(j - 1)$, with the places counted modulo $N$. On the way there $M$ becomes a shift: the transform of $Mf$ is $\hat f(k - 1)$. On the way back $\sum_k\hat f(k - 1)\omega^{jk} = \omega^j\sum_k\hat f(k)\omega^{jk}$, so it becomes $M$ again. And $V$ becomes the factor $\omega^{-k}$, and on the way back a shift.
2. Let $A$ commute with $M$. Then $\omega^jA_{jk} = A_{jk}\omega^k$. For $j \ne k$ the numbers $\omega^j$ and $\omega^k$ are different, so $A_{jk} = 0$. Hence $A$ is a diagonal matrix. If it commutes with $V$, too, neighbouring entries on the diagonal are equal, so all are.
3. For the list $1, 0, \dots, 0$ all $\hat f(k)$ are $1$, and $(Sf)(0) = N$. So $S$ is $N$ times the identity, and $f(j) = \frac1N\sum_k\hat f(k)\omega^{jk}$. Nothing had to converge here. The first two steps are the first two steps on the line, in the same order.
:::
