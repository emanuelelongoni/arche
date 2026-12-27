---
id: dev.ana.spread.recover.two-rods
title: How does heat spread?
status: draft
commission: the reading "how-heat-spread" of the inquiry "heat-wave" in docs/proposals/levels, written in the lane "c5" of issue 1645
checks: dev.ana.spread.recover.two-rods/checks/
mathematics: dev.ana.spread.recover.two-rods/mathematics.yaml
assumes: []
---

A long iron rod is heated for a moment at one point. One centimetre away from this point the rod is warmest [after about two seconds][^iron].

[^iron]: This and all other times on the page are calculated and not measured. Iron conducts $80$ watts per metre and degree, a cubic centimetre of it weighs $7.9$ grams, and a gram needs $0.45$ joules for one degree. Together this gives a *diffusivity* of about $0.23$ square centimetres in a second.

:::write guess line
When is it warmest ten centimetres away?
:::

Now take two such rods. The first one gets its heat at one point. The second one gets the same amount, but half of it a centimetre to the left of this point and half a centimetre to the right. Two different beginnings. In less than two minutes no ordinary thermometer can tell the rods apart. Where has the difference gone? Is it still there?

## Heat flows downhill

Let $u(x, t)$ be the temperature at the place $x$ at the time $t$. Heat flows from warm to cold, and the more so the steeper the temperature falls: the flow to the right is a multiple of $-u_x$. A short piece of the rod becomes warmer if more flows in than out. So $u_t$ is a multiple of $u_{xx}$. We choose [the unit of time][^unit] such that the factor is $1$:

$$u_t = u_{xx} .$$

[^unit]: For iron, with a centimetre as the unit of length, the unit of time is $\frac1{0.23}$ seconds, about $4.3$ seconds.

Where the temperature has a hump it falls, and where it has a hollow it rises. It looks almost like the equation of [the string](/read/dev.ana.spread.string.finger-in-the-middle), with one dot less. We shall see what this dot changes.

Let $u$ be a solution. Look at it through a lens: take $v(x, t) = u(\lambda x, \mu t)$.

:::aloud
$\lambda$ | lambda
$\mu$ | mu
:::

:::pause
For which $\mu$ is $v$ a solution too?
+++
$v_t = \mu\,u_t$ and $v_{xx} = \lambda^2u_{xx}$. So we need $\mu = \lambda^2$. If lengths are ten times as large, times must be a hundred times as large.
:::

This answers the question about the rod before we know any solution. Heat at one point looks the same through every lens. So ten centimetres away it is warmest not after ten times two seconds, but after *a hundred times* as long. That is more than three and a half minutes. For a metre it is six hours.

:::recall guess
Ten times as far takes a hundred times as long.
:::

## The shape that stays the same

Which temperature belongs to heat that starts at one point? The lens tells us how it must look. Its width should grow like $\sqrt t$. The total amount of heat stays the same, so its height should fall like $\frac1{\sqrt t}$. Let us try

$$u(x, t) = \frac1{\sqrt t}\,\varphi\!\left(\frac x{\sqrt t}\right) .$$

:::pause
Put this into the equation, and write $s = \frac x{\sqrt t}$. Which equation do you get for $\varphi$? Can you see a slope of a product in it?
+++
$u_{xx} = t^{-3/2}\varphi''(s)$, and $u_t = -\frac12t^{-3/2}\left(\varphi(s) + s\,\varphi'(s)\right)$. So $\varphi'' = -\frac12(\varphi + s\varphi') = -\frac12(s\varphi)'$. Therefore $\varphi' + \frac12s\varphi$ is constant.
:::

For a shape that is the same on both sides, $\varphi'(0) = 0$, and the constant is $0$. Then $\varphi' = -\frac s2\varphi$, and so $\varphi = C\,e^{-s^2/4}$. With [the area under the bell][^bell] we choose $C$ such that the total is $1$:

$$K_t(x) = \frac1{\sqrt{4\pi t}}\,e^{-x^2/(4t)} .$$

:::aloud
$\varphi(s)$ | phi of s
$K_t(x)$ | K t of x
$e^{-x^2/(4t)}$ | e to the minus x squared over four t
:::

[^bell]: $\int_{-\infty}^\infty e^{-s^2/4}\,ds = \sqrt{4\pi}$. [Which areas can be calculated?](/read/dev.ana.integral.gaussian.under-the-bell)

So heat from one point [has the shape of a bell][^bells]. It becomes flatter and wider, and it never has another shape.

[^bells]: ![bells]
  The bell at the times $\frac14$, $1$ and $4$. Each time it is twice as wide and half as high.

:::pause
When is it warmest at the distance $x$? Take the logarithm of $K_t(x)$ first.
+++
$\ln K_t = -\frac12\ln(4\pi t) - \frac{x^2}{4t}$ has the slope $-\frac1{2t} + \frac{x^2}{4t^2}$ in $t$. It is $0$ for $t = \frac{x^2}2$, positive before and negative after. For $x = 1$ this is half a unit of time, about $2.2$ seconds for iron. For $x = 10$ it is $50$ units.
:::

::drills scale

## Every start is made of points

Let the rod start with any temperature $f(x)$. Think of it as heat $f(y)\,dy$ at each point $y$. Each of them sends out its own bell. The equation is linear, so we add them up.

:::atom ana.pde.heat-kernel | The bell answers every start
Let $f$ be continuous and bounded. Then

$$u(x, t) = \int_{-\infty}^\infty K_t(x - y)\,f(y)\,dy$$

has derivatives of all orders for $t > 0$, it satisfies $u_t = u_{xx}$, and for $t \to 0$ it tends to $f(x)$.
:::

The temperature is an average of the start, with weights that depend on the distance. [One may differentiate under the integral][^under], since the bell falls so fast. So however many corners the start has, a moment later all of them are gone. The string kept its corners for ever.

[^under]: [What are the three theorems?](/read/dev.ana.measure.dominated.moving-block) is about this. That $u$ is the only *bounded* solution with the start $f$ can be [proved with a comparison](/atom/x.ana.pde.heat-unique).

And another thing is different. The weights are positive at every distance. So heat is felt [everywhere at once][^once].

[^once]: This is a fault of the model, but nobody will ever notice it. Ten centimetres away, a tenth of a second after the start, the factor $e^{-x^2/(4t)}$ is smaller than $e^{-1000}$.

Now the two rods. The first has the temperature $K_t(x)$, the second $\frac12K_t(x - 1) + \frac12K_t(x + 1)$.

:::pause
Compare the two in the middle, at $x = 0$. What is the quotient? When does it come within one part in a hundred of $1$?
+++
The quotient of the second to the first is $\frac{K_t(1)}{K_t(0)} = e^{-1/(4t)}$. For $t = 25$ this is $e^{-0.01} \approx 0.990$. For iron, $25$ units are less than two minutes.
:::

[In the beginning][^rods] there are two hot places, and then there is one. The rest is a small difference in height, and it becomes smaller and smaller.

[^rods]: ![rods]
  The first rod (dotted) and the second one, at the times $0.1$, $0.5$ and $3$. The heights are not to the same scale.

## How fast heat forgets

Is it like this for every start? Let the total amount $M = \int f$ be known, and nothing else. We guess that after a long time $u$ is about $M\,K_t$, as if all heat had started at the point $0$. How large is the error?

$$\begin{aligned} &u(x, t) - M\,K_t(x) \\ &\quad= \int\left(K_t(x - y) - K_t(x)\right)f(y)\,dy . \end{aligned}$$

So we ask how much a bell changes if one shifts it by $y$. This is at most $|y|$ times its steepest slope.

:::pause
Where is the bell $K_t$ steepest, and how steep is it there?
+++
$K_t' = -\frac x{2t}K_t$. The size of $x\,e^{-x^2/(4t)}$ is largest where $1 = \frac{x^2}{2t}$, at $x = \sqrt{2t}$. There $|K_t'| = \frac{\sqrt{2t}}{2t}\cdot\frac{e^{-1/2}}{\sqrt{4\pi t}} = \frac1{t\sqrt{8\pi e}}$.
:::

The height of the bell falls like $\frac1{\sqrt t}$, but its steepest slope falls like $\frac1t$. This is all we need.

:::atom ana.spread.forget | How fast heat forgets
Let $f$ be continuous and bounded, let $\int|f|$ and $\int|y|\,|f(y)|\,dy$ be finite, and let $M = \int f$. Then for all $x$ and $t > 0$

$$\begin{aligned} &\left|u(x, t) - M\,K_t(x)\right| \\ &\quad\le \frac1{t\sqrt{8\pi e}}\int|y|\,|f(y)|\,dy . \end{aligned}$$
:::

Compare this with the peak of $M\,K_t$, whose size is $\frac{|M|}{\sqrt{4\pi t}}$. For $M \ne 0$ the error is smaller than this peak by a factor like $\frac1{\sqrt t}$, or better. After a long time the rod remembers one number, the total amount of heat. If you want to know more about the start, for instance [where its centre was][^centre], you have to measure more and more exactly.

[^centre]: The next term is $\frac{x}{2t}K_t(x)\int y\,f(y)\,dy$. It contains the centre of the heat. The one after it contains the width of the start. Each new number costs a further factor like $\sqrt t$ in exactness.

::drills forget

## Can one go back?

So heat forgets. But "it forgets" can mean two things. Perhaps two different starts can lead to *exactly* the same temperatures. Or they never do, and it is only that we cannot see the difference.

:::write back line
What do you think? Can two rods with different starts have exactly the same temperature at every point, one hour later?
:::

Let $f$ and $g$ be bounded starts with the same temperatures at the time $t_0$. Then $h = f - g$ is a start whose temperature is $0$ everywhere at the time $t_0$. After that it stays $0$. But was it $0$ before?

Stand at one place $x$, and look at the temperature there as a function of time:

$$\int\frac1{\sqrt{4\pi t}}\,e^{-(x - y)^2/(4t)}\,h(y)\,dy .$$

It is $0$ for all $t \ge t_0$. Now comes a strange step. *Let the time be a complex number.*

:::pause
For which complex numbers $t$ does the integral still make sense, for every bounded $h$? What is the size of $e^{-r^2/(4t)}$ for a real $r$?
+++
The size is $e^{-\frac{r^2}4\operatorname{Re}\frac1t}$. So it falls fast exactly if $\operatorname{Re}\frac1t > 0$, and this is the same as $\operatorname{Re}t > 0$. The integral makes sense in the whole right half plane.
:::

There [it can be differentiated as a function of the complex number $t$][^holo]. And such functions are rigid. If one of them is $0$ on a piece of a line, however short, [it is $0$ everywhere][^rigid] in the region. Ours is $0$ for all real $t \ge t_0$. So it is $0$ for all $t > 0$, back to the very beginning. Let $t \to 0$, and the temperature tends to $h(x)$. So $h = 0$.

[^holo]: Because this is true for each $y$, and near each $t$ the integral converges uniformly. [What does complex differentiability say?](/read/dev.ana.complex.cauchy-riemann.square-every-point) The two theorems that carry this over to the integral are quoted in [the full proof](/atom/ana.spread.recover.proof).

[^rigid]: This is [the identity theorem](/atom/ana.complex.identity). We use it here without a proof. It is why a power series that is $0$ on a small interval has only the coefficients $0$.

:::atom ana.spread.recover | Forgotten, but not lost
Let $f$ and $g$ be bounded and continuous, and let their temperatures at one time $t_0 > 0$ be the same everywhere. Then $f = g$.

But for every $\varepsilon > 0$ there is a start $f$ with $\sup|f| = 1$ whose temperatures at the time $t_0$ are all smaller than $\varepsilon$.
:::

The second half is easy. The start $\sin kx$ [fades by the factor][^sine] $e^{-k^2t}$.

[^sine]: $u = e^{-k^2t}\sin kx$ satisfies $u_t = -k^2u = u_{xx}$, and it is bounded.

:::pause
A rod starts with the temperature $\sin10x$, another one with $0$. How large is the difference after one unit of time?
+++
At most $e^{-100}$, a number with $43$ zeros after the point.
:::

:::recall back
If the starts are bounded, they cannot. But the difference may be so small that nobody can ever measure it.
:::

So two bounded starts never lead to exactly the same temperatures, and yet the difference can be far too small for any thermometer. Exact temperatures would tell everything about the start, and temperatures with an error, however small, leave [fine patterns of any height][^ill] open. So a film of heat can be calculated forwards, but not backwards. The string can be run in both directions.

[^ill]: To go back, one has to multiply the share of $\sin kx$ by $e^{k^2t}$. The error in this share is multiplied too. Of a problem like this one says that it is *ill-posed*.

::drills back

## When the far away wins

We always said "bounded". Is it only for convenience?

:::atom ana.spread.false-forever | Not true
*For every continuous start $f$ the integral $\int K_t(x - y)\,f(y)\,dy$ is finite for all $x$ and all $t > 0$.*
:::

The weights fall like $e^{-y^2/(4t)}$, very fast. But there are starts that grow as fast. Take $f(y) = e^{y^2/4}$ and stand at $x = 0$. Then the integral is $\frac1{\sqrt{4\pi t}}\int e^{-\frac{y^2}4\left(\frac1t - 1\right)}\,dy$.

:::pause
Calculate it for $t < 1$. What happens at $t = 1$?
+++
With $s = y\sqrt{\frac{1 - t}t}$ it becomes $\frac1{\sqrt{4\pi t}}\sqrt{\frac t{1 - t}}\,\sqrt{4\pi} = \frac1{\sqrt{1 - t}}$. For $t \to 1$ it grows without a bound. At $t = 1$ the function under the integral is $1$ everywhere, and the integral is infinite.
:::

Here [the heat from far away][^far] arrives in such amounts that everything becomes infinitely hot at one moment. A moment before, every temperature is still finite.

[^far]: For a start that is smaller than $C\,e^{ay^2}$ all is well up to the time $\frac1{4a}$.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- For heat, ten times the distance means a hundred times the time. This follows from the equation alone.
- Heat from one point is a bell of width like $\sqrt t$. Every bounded start is a sum of points, so its temperature is a sum of bells.
- After a long time almost only the total amount of heat counts. The reason: the slope of the bell falls faster than its height.
- Two bounded starts never lead to exactly the same temperatures. But fine patterns fade so fast that one cannot go back in practice.
:::

:::write proof proof | From memory
Let $\int|f|$ and $\int|y|\,|f(y)|\,dy$ be finite, $f$ continuous and bounded, and let $M = \int f$. Show that $\left|\int K_t(x - y)f(y)\,dy - M\,K_t(x)\right|$ is at most $\frac1{t\sqrt{8\pi e}}\int|y|\,|f(y)|\,dy$.
+++ hint
Write both terms as one integral. By how much can $K_t(x - y)$ and $K_t(x)$ differ?
+++
The difference is $\int\left(K_t(x - y) - K_t(x)\right)f(y)\,dy$. By the mean value theorem the bracket is at most $|y|$ times the largest value of $|K_t'|$. As $K_t'(x) = -\frac x{2t}K_t(x)$, we have to find the largest value of $x\,e^{-x^2/(4t)}$ for $x \ge 0$. Its slope is $\left(1 - \frac{x^2}{2t}\right)e^{-x^2/(4t)}$, so it is at $x = \sqrt{2t}$. There $|K_t'| = \frac{\sqrt{2t}}{2t\sqrt{4\pi t}}\,e^{-1/2} = \frac1{t\sqrt{8\pi e}}$. Put this in.
:::

## Problems

::problem x.ana.spread.two-lumps

:::write walker short | A walker who measures the temperature
A walker starts at $x$. In each step they toss a fair coin and go by $h$ to the right or to the left. After $n$ steps they read the temperature $f$ of the start at the place where they stand. Let $v_n(x)$ be the mean of what they read. Let one step take the time $\frac{h^2}2$, so that $t = \frac{nh^2}2$. Calculate $v_n(x)$ for $f(x) = x^2$ and for $f(x) = \cos x$. Compare with the solutions of $u_t = u_{xx}$ that have these starts. Then explain in general why the walker gets nearly the temperature $u(x, t)$ if $h$ is small.
+++ hint
$v_{n + 1}(x) = \frac12\left(v_n(x + h) + v_n(x - h)\right)$. What does one step do to $x^2$ and to $\cos x$?
+++
One step turns $x^2$ into $x^2 + h^2$. So $v_n = x^2 + nh^2 = x^2 + 2t$, and this is exactly the solution. One step turns $\cos x$ into $\cos h\cos x$. So $v_n = (\cos h)^n\cos x$ with $n = \frac{2t}{h^2}$. As $\cos h = 1 - \frac{h^2}2 + \cdots$, this tends to $e^{-t}\cos x$ for $h \to 0$, and this is the solution again. In general $v_{n + 1} - v_n = \frac12\left(v_n(x + h) - 2v_n(x) + v_n(x - h)\right)$ is about $\frac{h^2}2v_n''$. The step takes the time $\frac{h^2}2$, so the change per time is about $v_n''$. This is the heat equation. Heat spreads as walkers spread, and $\sqrt t$ is the distance that a walker gets in the time $t$, up to a factor.
:::
