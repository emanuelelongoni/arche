---
id: dev.ana.steps.stiff.hasty-thermometer
title: Why must some steps be tiny although nothing happens?
status: draft
commission: the reading "when-steps-must-be-tiny" of the inquiry "small-steps" in docs/proposals/levels (issue 1645, lane c4)
checks: dev.ana.steps.stiff.hasty-thermometer/checks/
mathematics: dev.ana.steps.stiff.hasty-thermometer/mathematics.yaml
assumes: []
raised: 2026-12-27
mathematics-changed: yes
---

A thermometer is so small that it takes the temperature of the air at once, or nearly. The air itself becomes warmer and colder slowly, as $\cos t$. If $y$ is what the thermometer shows, then

$$y' = -1000\,(y - \cos t) .$$

The greater the difference, the faster $y$ moves towards the air. Begin with $y(0) = 0$. After a hundredth of a unit of time $y$ is [as good as $\cos t$][^exact], and from then on it only follows this slow curve.

[^exact]: The solution is $a\cos t + b\sin t - ae^{-1000t}$ with $a = \frac{10^6}{10^6 + 1}$ and $b = \frac{1000}{10^6 + 1}$. For $t \ge 0.01$ the last term is less than $0.0001$.

We want $y(1)$, which is about $0.54$. A few dozen steps should do for such a gentle curve. Euler's method $z_{k+1} = z_k + hf(t_k, z_k)$ thinks otherwise.

| steps | error at the time $1$ |
|---|---|
| $100$ | about $3 \cdot 10^{95}$ |
| $499$ | $7$ |
| $501$ | $0.1$ |
| $1000$ | $0.0000003$ |

:::write guess line
Something happens between $499$ and $501$ steps. The curve is smooth there and everywhere. What can the method feel that we do not see?
:::

## Too eager

Follow two calculations with the same steps, which differ by $d$ at some time. The air $\cos t$ drops out of the difference, and after one step they differ by

$$d - 1000h\,d = (1 - 1000h)\,d .$$

The true solutions come together quickly: their difference is multiplied by $e^{-1000h}$. If the step is long compared with $\frac{1}{1000}$, this is almost $0$. The method wants to do the same. It sees how fast the difference shrinks *now*, and goes on at this speed for the whole step. So if $h > \frac{1}{1000}$, it runs through the goal and [comes out on the other side][^overshoot].

[^overshoot]: ![overshoot]
  The curve that all solutions run into, and a calculation whose steps are a little too long. The short marks show the direction in which the law sends each point. Each step keeps the direction at its beginning, and it leads beyond the curve.

:::pause
For which $h$ does the difference not grow? How many steps up to the time $1$ are these at least?
+++
$|1 - 1000h| \le 1$ means $h \le \frac{2}{1000}$. So one needs at least $500$ steps.
:::

With $499$ steps the factor is about $-1.004$, and with $100$ steps it is $-9$. Already the first step can miss the curve badly, and this error grows. Beginning later, when the fast part of the solution has died out, makes the first error much smaller, but it does not change the factor. On the slow curve, too, the method makes a small new error in each step, and such an error can start another growing zigzag.

::live ana-steps/thermometer

Such a law is called *stiff*: it contains motions that die out very fast, and one is interested in the slow ones. Chemical reactions are of this kind, and electrical circuits, and [heat on a fine grid][^heat].

[^heat]: Heat flows from each point of the grid to its neighbours. The finer the grid, the faster the smallest unevenness disappears, and the smaller the steps in time must be.

You may have met this in another dress. To walk down a valley one goes against the slope: $x \mapsto x - h\,\nabla U(x)$. This is Euler's method for the motion $x' = -\nabla U(x)$ of something that slides downhill without swing. If [the valley is narrow](/read/dev.lin.numeric.descent.narrow-valley), its steep walls force short steps, although the way along the bottom is long and gentle. A narrow valley is a stiff law.

::drills overshoot

## Can a cleverer method help?

Euler's method asks once in each step. There are methods that ask four times and are far more exact. Let us try them on the pure fast motion $y' = \lambda y$ with $\lambda < 0$. In the usual ones each place where one asks, and also the new value, is the old value plus $h$ times a fixed combination of the answers before. They are called *explicit Runge–Kutta methods*. One step then multiplies by [a polynomial][^poly] $R(h\lambda)$, where Euler has $1 + h\lambda$.

[^poly]: This was the reason why four questions allow the order $4$ at most, in [Do many small errors stay small?](/read/dev.ana.steps.order.two-and-a-half)

:::pause
We want $|R(z)| \le 1$ for every $z \le 0$, so that no step is too long. Which real polynomials can do this?
+++
Only the constants from $-1$ to $1$. A polynomial that is not constant tends to $\infty$ or $-\infty$ for $z \to -\infty$.
:::

And a constant is of no use, as $R(z)$ should begin with $1 + z$ in order to be near $e^z$.

:::atom ana.steps.no-explicit | No such method is safe
Take an explicit Runge–Kutta method of order at least $1$. There is a number $r$ such that for every $\lambda < 0$ and every $h > \frac{r}{|\lambda|}$ the calculated values for $y' = \lambda y$, $y(0) = 1$ grow beyond all bounds, while the solution tends to $0$.
:::

For Euler's method $r = 2$. For the famous method with four questions, which has the order $4$, $r$ is about $2.8$. It asks four times as often and gains less than half.

## Ask at the other end

The trouble was that the method looks at the beginning of the step, where the difference is large. What if one takes the direction at the *end* of the step?

$$x = z + h\,f(t + h, x)$$

This is the *implicit method* of Euler. The new value $x$ stands on both sides, so in each step one has [an equation to solve][^solve]. That is the price. For the thermometer it is easy: from $x = z - 1000h\,(x - c)$ with $c = \cos(t + h)$ we get

$$x = \frac{z + 1000h\,c}{1 + 1000h} .$$

[^solve]: For many unknowns and $f(t, x) = Ax + c(t)$ it is the system $(1 - hA)x = z + hc(t + h)$. So every step solves a system of linear equations, often a very large one.

A difference $d$ becomes $\frac{d}{1 + 1000h}$. If $d \ne 0$, this is nearer to $0$ than $d$, for every $h > 0$. And the experiment? With only $10$ steps the implicit method is wrong by $0.00003$.

Is this luck, or a theorem? Look at what the law does with two true solutions. For numbers, let $f$ be decreasing in $y$: the higher one is, the more one is pulled down. Then two solutions never move apart. For several unknowns the same is said with the inner product:

$$\langle f(t, x) - f(t, w),\ x - w\rangle \le 0$$

for all $t$, $x$ and $w$.

The difference of the two speeds [never points away][^apart].

[^apart]: For two solutions $x$ and $w$ the derivative of $\|x - w\|^2$ is twice this inner product. So the distance does not grow.

:::atom ana.steps.implicit | The implicit method keeps what comes together together
Let $f$ on $[0, T] \times \mathbb{R}^n$ satisfy this condition.

- If a step of the implicit method leads from $z$ to $x$, and one with the same times from $z'$ to $x'$, then $\|x - x'\| \le \|z - z'\|$, however large $h > 0$ is.
- Let $y$ be a solution with $\|y''\| \le M$ on $[0, T]$. If a calculation begins on it and goes on in implicit steps of length $h$, its error after $k$ steps, at the time $t = kh \le T$, is at most
$$\frac{tM}{2}\,h .$$
:::

:::pause
Subtract $x' = z' + hf(t + h, x')$ from $x = z + hf(t + h, x)$, and take the inner product with $x - x'$. What follows?
+++
$\|x - x'\|^2 = \langle z - z', x - x'\rangle + h\,\langle f(t+h, x) - f(t+h, x'),\ x - x'\rangle$. The last term is not positive. So $\|x - x'\|^2 \le \|z - z'\|\,\|x - x'\|$. If $x \ne x'$, divide.
:::

That is the first part. It does not say that the equation for $x$ [has a solution][^jump]. For the second one, a true step misses the equation by at most $\frac M2h^2$, by Taylor's formula taken from the end of the step. Old errors do not grow at all, so the errors of the steps just add up: there are $\frac th$ of them.

Compare this bound with the usual one for Euler's method. There the factor $e^{Lt}$ appears, and here $L$ would be $1000$. Now neither $L$ nor any exponential is in the bound. The [size of $f$ does not matter][^second], only how much the solution bends.

[^second]: At the very start our solution bends strongly, since it rushes from $0$ to $1$. From the time $0.02$ on this no longer counts, and there $M$ can be taken near $1$. An error that the calculation has at that time cannot grow, as the theorem says, and here each step even divides it by $1 + 1000h$, before the step adds its own small error.

[^jump]: If $f$ jumps, there may be none. Let $f(x) = 1$ for $x < 0$ and $f(x) = -1$ for $x \ge 0$. This function decreases, but with $z = 0$ and $h = 1$ no $x$ satisfies $x = f(x)$.

::drills implicit

## Halfway

The implicit method has only the order $1$. Can one have more, and still be safe? Take the average of the two directions, at the beginning and at the end:

$$x = z + \frac h2\bigl(f(t, z) + f(t + h, x)\bigr) .$$

This is the *trapezium rule*. For $y' = \lambda y$ it multiplies by $\frac{1 + h\lambda/2}{1 - h\lambda/2}$. Here $\lambda$ may be a complex number, which covers motions that swing.

:::atom ana.steps.trapezium | The trapezium rule dies out exactly when it should
For each $h > 0$ and each complex $\lambda$ with $h\lambda \ne 2$ the values calculated for $y' = \lambda y$ tend to $0$ from every start if and only if all solutions tend to $0$, that is, if and only if $\operatorname{Re}\lambda < 0$.
:::

The proof is a picture. Let $z = h\lambda$. The factor has the absolute value $\frac{|2 + z|}{|2 - z|}$, which compares two distances: [is $z$ nearer to $-2$ or to $2$?][^halfplane]

[^halfplane]: ![halfplane]
  Where one step does not enlarge: for Euler's method in the disc on the left, for the trapezium rule in the whole left half of the plane.

So all is well? Try the thermometer with $10$ steps. The trapezium rule is wrong by $0.67$.

:::pause
Here $h\lambda = -100$. By which factor is an error multiplied in each step? What remains after ten steps?
+++
By $\frac{1 - 50}{1 + 50} = -\frac{49}{51} \approx -0.96$. After ten steps about $0.67$ of it is left.
:::

It does die out, but very slowly, and with changing sign. For $z \to -\infty$ the factor tends to $-1$, and that of the implicit method, $\frac{1}{1 - z}$, tends to $0$. So the less exact method is better at forgetting. With $100$ steps the trapezium rule has forgotten too, and then it is far more exact than the other: its error is less than $10^{-8}$.

::live ana-steps/thermometer show=three

::drills compare

:::recall guess
And what was it that the method felt?
:::

:::write whole-proof proof | Never apart, and so near the truth
Let $f(t, \cdot)$ be a decreasing function of a real number for each $t$ in $[0, T]$, not necessarily strictly. Let $y' = f(t, y)$ with $|y''| \le M$, $h = \frac TN$, $z_0 = y(0)$, and let $z_1, \dots, z_N$ be numbers with $z_{k+1} = z_k + hf(t_{k+1}, z_{k+1})$, where $t_k = kh$. Prove that $|y(t_k) - z_k| \le \frac{M}{2}t_k h$.
+++ hint
Write $y(t_{k+1}) = y(t_k) + hf(t_{k+1}, y(t_{k+1})) + r$. How large is $r$?
+++ hint
Multiply the difference of the two equations by $e_{k+1} = y(t_{k+1}) - z_{k+1}$.
+++
Taylor's formula from the point $t_{k+1}$ back to $t_k$ gives $y(t_k) = y(t_{k+1}) - hy'(t_{k+1}) - r$ with $|r| \le \frac M2h^2$. So $y(t_{k+1}) = y(t_k) + hf(t_{k+1}, y(t_{k+1})) + r$. Let $e_k = y(t_k) - z_k$. Subtract the equation of the method and multiply by $e_{k+1}$:
$$\begin{gathered} e_{k+1}^2 = (e_k + r)\,e_{k+1} + h\,\Delta\,e_{k+1} , \\ \Delta = f(t_{k+1}, y(t_{k+1})) - f(t_{k+1}, z_{k+1}) . \end{gathered}$$
As $f$ decreases, $\Delta\,e_{k+1} \le 0$. So $e_{k+1}^2 \le |e_k + r|\,|e_{k+1}|$, and hence $|e_{k+1}| \le |e_k| + \frac M2h^2$. With $e_0 = 0$ we get $|e_k| \le k\,\frac M2h^2 = \frac M2t_kh$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- What limits a method may be a motion that the solution does not show. Ask what happens to a small deviation.
- A correction that is right for a moment becomes wrong if it is kept up for too long.
- If two true motions never move apart, look for a method with the same property. Then errors only add up.
- An equation to be solved in each step can be cheaper than a thousand easy steps.
:::

## Problems

:::write valley proof | A step that asks where it will arrive
Let $U : \mathbb{R}^n \to \mathbb{R}$ be differentiable and convex, and $f = -\nabla U$.

(a) Show that $\langle f(x) - f(w), x - w\rangle \le 0$ for all $x, w$.

(b) Let $x$ be a point at which $U(x) + \frac{1}{2h}\|x - z\|^2$ is smallest. Show that $x$ is an implicit step from $z$ for the law $y' = f(y)$. Conclude that $U(x) \le U(z)$ for every $h > 0$.
+++ hint
For a convex $U$ one has $U(w) \ge U(x) + \langle\nabla U(x), w - x\rangle$. Write this twice.
+++
(a) Add $U(w) \ge U(x) + \langle\nabla U(x), w - x\rangle$ and $U(x) \ge U(w) + \langle\nabla U(w), x - w\rangle$. This gives $0 \ge \langle\nabla U(w) - \nabla U(x), x - w\rangle$, which is the claim, since $f = -\nabla U$.

(b) At a smallest value the gradient is $0$: $\nabla U(x) + \frac1h(x - z) = 0$. So $x = z - h\nabla U(x) = z + hf(x)$, an implicit step. And as $x$ gives at most the value of $z$ itself, $U(x) + \frac{1}{2h}\|x - z\|^2 \le U(z)$. The same holds for every implicit step $x = z + hf(x)$, however it was found: then $z - x = h\nabla U(x)$, and the hint with $w = z$ gives $U(z) \ge U(x) + h\,\|\nabla U(x)\|^2$. So an implicit step never leads uphill, while a step of Euler's method can do so if it is too long.
:::
