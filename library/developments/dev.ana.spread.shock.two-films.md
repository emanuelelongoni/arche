---
id: dev.ana.spread.shock.two-films
title: When does a smooth solution stop being smooth?
status: draft
commission: the reading "when-smooth-solution-stop-being" of the inquiry "heat-wave" in docs/proposals/levels, written in the lane "c5" of issue 1645
checks: dev.ana.spread.shock.two-films/checks/
mathematics: dev.ana.spread.shock.two-films/mathematics.yaml
assumes: []
---

Here are [two films][^films]. Each of them shows a quantity $u$ between $0$ and $1$ on a line, and both follow the same law: every value moves to the right, with a speed equal to itself. What has the value $1$ moves one unit in a second, and what has the value $\frac12$ moves half a unit.

[^films]: ![films]
  Four pictures from each film, at the seconds $0$, $\frac12$, $1$ and $\frac32$. The last two are the same in both.

The first film begins with a jump, from $1$ on the left to $0$ on the right. In the second film the value falls gently from $1$ to $0$. And from the first second on, the two films show exactly the same pictures, for ever.

Heat forgets nearly everything, but [never like this][^heat]. Two different bounded starts never lead to exactly the same temperatures.

[^heat]: [How does heat spread?](/read/dev.ana.spread.recover.two-rods)

:::write guess line
The law only moves the values. It does not change them. So how can a difference disappear completely?
:::

## Every value has its own speed

Stand still at one place and watch the values pass. If larger values lie to your left, $u$ rises in front of you, and the faster they come, the faster it rises. So the law is

$$u_t + u\,u_x = 0 .$$

:::aloud
$u_t + u\,u_x = 0$ | u t plus u times u x is zero
:::

:::pause
Let $u$ be a smooth solution. Go along the line with $x' = u(x, t)$, as a point that swims with the values. How does $u$ change along your way? What does your way look like?
+++
The change is $u_t + x'\,u_x = u_t + u\,u_x = 0$. So $u$ is constant on the way. But then the speed $x' = u$ is constant too, and the way is a straight line.
:::

So the value $f(y)$, which is at $y$ at the start, is at $y + t\,f(y)$ at the time $t$:

$$u\left(y + t\,f(y),\ t\right) = f(y) .$$

Try it with the second film. It starts with $1$ for $x \le 0$, with $1 - x$ between $0$ and $1$, and with $0$ for $x \ge 1$.

:::pause
What is $u$ at the time $t < 1$, between $x = t$ and $x = 1$?
+++
The value $1 - y$ is at $x = y + t(1 - y)$. So $1 - x = (1 - y)(1 - t)$, and $u = 1 - y = \frac{1 - x}{1 - t}$. The slope $-\frac1{1 - t}$ becomes steeper and steeper.
:::

At $t = 1$ all these values [arrive at the same place][^lines]. Fast parts have run into slow ones. What had been a gentle slope is now a jump.

[^lines]: ![lines]
  The ways of the values in the second film. Time goes upwards. At the time $1$ many of them meet, and from there the jump goes on (thick).

It is like this for every start that falls somewhere.

:::atom ana.pde.burgers | Waves that break
Let $f$ have a continuous derivative that is bounded from below, and let $m$ be its infimum.

If $m \ge 0$, there is exactly one smooth solution of $u_t + u\,u_x = 0$ with the start $f$, for all times $t \ge 0$. If $m < 0$, there is one up to the time $-\frac1m$, and no longer.
:::

:::pause
Where does the number $-\frac1m$ come from? Take the slope in $y$ of $u(y + t\,f(y), t) = f(y)$.
+++
$u_x \cdot (1 + t\,f'(y)) = f'(y)$, so $u_x = \frac{f'(y)}{1 + t\,f'(y)}$. If $f'(y) < 0$, this grows without a bound as $t$ tends to $-\frac1{f'(y)}$. The place with the steepest fall breaks first.
:::

::drills break

## What is really kept

After the first second the rule about the moving values is no use any more. Some places would have to take several values at once. We need to know more about what $u$ is.

Say that $u$ is the density of something that is never made and never lost. Then the amount between $a$ and $b$ changes only by what flows in at $a$ and out at $b$. In our films [the flow is $\frac{u^2}2$][^flux]:

$$\frac d{dt}\int_a^bu\,dx = \frac{u(a, t)^2}2 - \frac{u(b, t)^2}2 .$$

[^flux]: For a smooth $u$ this is the same law. Integrate $u_t = -u\,u_x = -\left(\frac{u^2}2\right)_x$ from $a$ to $b$.

There is no slope of $u$ in this balance. So it makes sense for functions that jump.

:::pause
Let $u$ jump from $1$ on the left to $0$ on the right. The jump moves with the speed $s$. Put the balance around it and find $s$.
+++
In a unit of time the region with the value $1$ becomes longer by $s$, so the amount grows by $s$. What flows in is $\frac12$, and nothing flows out. So $s = \frac12$.
:::

:::atom ana.conservation.jump | How fast a jump moves
(Rankine, Hugoniot) If $u$ jumps from $u_-$ to $u_+$ and the balance holds, the jump moves with the speed

$$s = \frac{\frac12u_+^2 - \frac12u_-^2}{u_+ - u_-} = \frac{u_- + u_+}2 .$$
:::

Now we can finish both films. In the first one the jump starts at $\frac12$ and is at $\frac12 + \frac t2$ at the time $t$. In the second one the jump is born at the time $1$ at the place $1$, and at the time $t$ it is at $1 + \frac{t - 1}2$. And this is [the same number][^same].

[^same]: The first film starts its jump exactly in the middle of the slope of the second. Then both have the same amount of $u$ to the right of each far point on the left. If it started elsewhere, the two jumps would run beside each other for ever.

Where did the difference go? At every moment values from the left run into the jump, for they are faster than it. And it runs into the values on its right, for they are slower. [No line comes out of it][^out]. In the second film the jump has swallowed all values between $0$ and $1$ at one moment. So the law that never changes a value can still destroy it.

[^out]: This is why one cannot run the film backwards. At the jump the past would have to be invented.

:::recall guess
The values are not changed. They run into the jump, and there they end.
:::

## A balance of something else

Multiply the law by $u$. For smooth functions $u\,u_t + u^2u_x = 0$ is the same as

$$\left(\frac{u^2}2\right)_t + \left(\frac{u^3}3\right)_x = 0 .$$

It looks like another balance, for the density $\frac{u^2}2$, which we call [the energy][^energy].

[^energy]: The name is taken from the energy of motion, $\frac12$ mass times speed squared.

:::pause
Use this balance to find the speed of the jump from $1$ to $0$. What do you get?
+++
The energy in the region grows by $\frac s2$ in a unit of time, and $\frac13$ flows in. So $s = \frac23$.
:::

But it was $\frac12$. So for functions with jumps the two balances contradict each other, although for smooth functions they say the same. The equation $u_t + u\,u_x = 0$ does not tell which one is right. *One must know which quantity is kept.* In our films it is $u$. Then the energy is not kept. With the speed $\frac12$ it grows by $\frac14$ in a unit of time, but $\frac13$ flows in. The jump destroys the rest, $\frac1{12}$.

::drills jumps

## Too many futures

So the balance tells how jumps move. Does it tell everything?

:::atom ana.conservation.false-unique | Not true
*For each bounded start there is only one function that keeps the balance of $u$ at every place and for all times.*
:::

Let the third film begin the other way round, with $0$ on the left of $0$ and $1$ on the right. Now the fast values run away from the slow ones. By the balance a jump with the speed $\frac12$ is possible. But there is [a second future][^fan].

[^fan]: ![fan]
  Two futures of the same start, with the ways of the values. On the left lines come out of the jump. On the right a fan fills the gap.

:::pause
Let $u = \frac xt$ between $x = 0$ and $x = t$, with $0$ on the left and $1$ on the right. Check the law. Are there jumps?
+++
$u_t + u\,u_x = -\frac x{t^2} + \frac xt\cdot\frac1t = 0$. At $x = 0$ the value is $0$ and at $x = t$ it is $1$. So $u$ is continuous for $t > 0$, and there are no jumps.
:::

Which one is right? Look at the lines in the first picture. They *come out of* the jump. The values next to it have not travelled there from the start. The jump has made them up. In the fan nothing is made up: each value comes from the point $0$, where at the start all values between $0$ and $1$ sat in one place.

So we allow a jump only if the lines run into it from both sides, $u_- > s > u_+$. That is, *a jump may only go down*. With [this condition][^entropy] the future is decided:

:::aloud
$u_- > s > u_+$ | u minus is greater than s, and s is greater than u plus
:::

:::atom ana.conservation.kruzhkov | One future
(Kruzhkov) For every bounded start there is exactly one function that keeps the balance and satisfies the condition on jumps. If two starts are $f$ and $g$, then the integral of $|u - v|$ over the whole line never grows.
:::

[^entropy]: For functions that are not just smooth pieces with jumps between them one needs a condition that speaks of no jumps. It is called the *entropy condition*, and [this is how it reads](/atom/ana.conservation.entropy). We take the theorem on trust here.

"Never grows" is all one can ask. In our two films the integral of $|u - v|$ is $\frac14$ in the beginning, and from the first second on it is $0$.

::drills allowed

## A little friction

Is the condition on jumps an invention of ours? Nature has another reason. Nothing moves entirely without friction, or without a little spreading, as heat spreads. Put it in, with a small $\varepsilon > 0$:

$$u_t + u\,u_x = \varepsilon\,u_{xx} .$$

Let us look for a shape that moves without change, $u = w(x - st)$, and that connects a value on the far left with one on the far right.

:::pause
Put it in and integrate once. Which equation do you get if $w$ tends to $1$ on the left and to $0$ on the right? What is $s$?
+++
$-s\,w' + w\,w' = \varepsilon\,w''$. Integrated: $-s\,w + \frac{w^2}2 = \varepsilon\,w' + C$. Far on the right $w = 0$ and $w' = 0$, so $C = 0$. Far on the left $w = 1$, so $s = \frac12$. There remains $w' = -\frac1{2\varepsilon}\,w\,(1 - w)$.
:::

The speed is the speed of the jump. And [the solution][^step] is a smooth step:

$$w(y) = \frac1{1 + e^{y/(2\varepsilon)}} .$$

[^step]: ![step]
  The step for $\varepsilon = 0.2$ and for $\varepsilon = 0.04$.

The smaller the friction, the steeper is the step. For $\varepsilon \to 0$ it becomes our jump. And from $0$ on the left up to $1$ on the right? The calculation gives the same equation, and it says that $w' < 0$ as long as $w$ is between $0$ and $1$. Such a step can only go down. *Friction, however small, allows exactly the jumps that swallow.*

What does the friction cost? The energy that it takes away in a unit of time is [$\varepsilon\int u_x^2\,dx$][^loss]. One would think that it disappears when $\varepsilon$ tends to $0$.

[^loss]: Multiply the equation by $u$ and integrate over the line. The last term gives $\varepsilon\int u\,u_{xx} = -\varepsilon\int u_x^2$, if $u_x$ tends to $0$ on both sides.

:::pause
Calculate $\varepsilon\int w'^2\,dy$. You do not need the formula for $w$, only that for $w'$.
+++
Put in $w' = -\frac1{2\varepsilon}w(1 - w)$ for one of the two factors: $-\frac12\int w(1 - w)\,w'\,dy$. Now take $w$ as the new variable. It runs from $1$ down to $0$, so this is $\frac12\int_0^1w(1 - w)\,dw = \frac1{12}$.
:::

It is $\frac1{12}$ for every $\varepsilon$, and it is exactly what the jump destroys, without any friction left in the equation. The step becomes steeper as the friction becomes smaller, and the two effects cancel. So the lost energy is not a flaw of the calculation. It is what friction leaves behind when it goes to $0$.

::drills friction

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If each value moves with its own speed, a falling start becomes steeper, and it breaks at the time $-\frac1m$, where $m$ is the steepest slope.
- After that one needs a balance. It fixes the speed of a jump, and one has to know which quantity is kept.
- The balance alone allows too many futures. The right jumps are those into which the values run from both sides.
- A jump swallows what runs into it. So different starts can become exactly the same, and energy is lost.
- A little friction chooses the same jumps, and it costs the same energy however little it is.
:::

:::write proof proof | From memory
Let $u$ have continuous first derivatives for all $x$ and $0 \le t < T$, let $u_t + u\,u_x = 0$, and let $u(x, 0) = f(x)$ with a differentiable $f$. Show that $u(y + t\,f(y), t) = f(y)$. Then show that $1 + t\,f'(y) > 0$ for all $y$ and all $t < T$.
+++ hint
Look at $u$ along the solution of $x' = u(x, t)$ that starts at $y$. For the second part, take the slope in $y$.
+++
Let $x(t)$ be the solution of $x' = u(x, t)$ with $x(0) = y$. Along it $u$ has the slope $u_t + u_xx' = 0$, so $u(x(t), t) = f(y)$. So $x' = f(y)$ is constant, $x(t) = y + t\,f(y)$, and this stays finite, so the solution exists up to $T$. Now the slope in $y$ gives $u_x\cdot(1 + t\,f'(y)) = f'(y)$. If $1 + t\,f'(y) = 0$ for some $t$, then $f'(y) = 0$, and so $1 = 0$, which is impossible. So $1 + t\,f'(y)$ is never $0$. It is $1$ at $t = 0$ and continuous in $t$, so it stays positive.
:::

## Problems

:::write jam short | The end of a traffic jam
On a long road let $\varrho(x, t)$ be the density of cars, between $0$ and $1$, where $1$ means bumper to bumper. Suppose that at the density $\varrho$ all cars drive with the speed $1 - \varrho$. Find the balance of the cars. Which quantity satisfies $u_t + u\,u_x = 0$? On the left cars arrive with the density $\frac12$, and in front of them all cars stand still. With which speed does the end of the jam move, and in which direction? And what happens at the head of the jam, when the road in front of it is empty?
+++ hint
The flow is density times speed. For the last question compare with the third film.
+++
The flow is $\varrho(1 - \varrho)$, so $\varrho_t + (1 - 2\varrho)\varrho_x = 0$, and $u = 1 - 2\varrho$ satisfies $u_t + u\,u_x = 0$. At the end of the jam the density jumps from $\frac12$ to $1$ and the flow from $\frac14$ to $0$. The balance gives $s\left(1 - \frac12\right) = 0 - \frac14$, so $s = -\frac12$: the end of the jam runs backwards, against the direction in which everybody drives. Here $u$ jumps from $0$ down to $-1$, as it must. At the head $\varrho$ goes from $1$ to $0$, and $u$ from $-1$ up to $1$. This is no jump but a fan: $u = \frac xt$, so $\varrho = \frac12\left(1 - \frac xt\right)$. The cars leave the jam one after the other, and the news that one may drive runs backwards through the jam with the speed $1$. We assumed that the drivers look only at the density where they are.
:::

:::write friction-remembers short | With friction nothing is forgotten completely
(Cole, Hopf) Let $\varphi > 0$ satisfy $\varphi_t = \varepsilon\,\varphi_{xx}$. Then $u = -2\varepsilon\,\frac{\varphi_x}\varphi$ satisfies $u_t + u\,u_x = \varepsilon\,u_{xx}$ ([the calculation](/atom/ana.spread.cole-hopf)). Let $f$ be continuous with $\int|f| < \infty$. Find a bounded $\varphi$ with a start that belongs to the start $f$. Suppose now that for two such starts $f$ and $g$ the solutions that one gets in this way are equal at one time $t_0 > 0$. Show that $f = g$.
+++ hint
$u$ is a multiple of the slope of $\ln\varphi$. And what do we know about two bounded starts with the same temperatures?
+++
From $f = -2\varepsilon(\ln\varphi)'$ we get $\varphi(x, 0) = e^{-F(x)/(2\varepsilon)}$ with $F(x) = \int_0^xf$. As $|F| \le \int|f|$, this start lies between two positive numbers, and so does its temperature $\varphi$ at all times. Let $\varphi$ and $\psi$ belong to $f$ and $g$. If the solutions agree at $t_0$, then $\ln\varphi$ and $\ln\psi$ have the same slope there, so $\varphi = C\psi$ at this time with a number $C > 0$. Now $\varphi$ and $C\psi$ are temperatures with bounded starts that agree at one time. So their starts are equal, and $f = g$. The friction may be as small as one likes, and yet it keeps everything. Only for $\varepsilon = 0$ something is lost completely.
:::
