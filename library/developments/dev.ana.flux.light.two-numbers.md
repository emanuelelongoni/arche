---
id: dev.ana.flux.light.two-numbers
title: How do four laws about edges give a wave?
status: draft
commission: the reading "what-light-is-made-of" of the inquiry "flux" in docs/proposals/levels
checks: dev.ana.flux.light.two-numbers/checks/
mathematics: dev.ana.flux.light.two-numbers/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

In the 1850s Wilhelm Weber and Rudolf Kohlrausch charged a glass jar. They measured how strongly its charge pushes another charge. Then they let the charge flow off through a wire and measured how strongly this current turns a magnet. From the two results they found a number, and this number was a speed.

There was no lamp in this experiment. In 1862 James Clerk Maxwell wrote the number down in a paper on electric and magnetic forces. It was $193\,088$ miles per second. Then he compared it with another speed, which Fizeau had measured with a beam of light and a toothed wheel. In a footnote he gave this as $193\,118$ miles per second.

:::write guess line
How can charges on a table know anything about light?
:::

The answer needs only what we know about edges. It is a calculation of two lines, once the laws are there.

## Four laws

An electric field $E$ pushes charges. A magnetic field $B$ turns the needle of a compass. Both are fields in space that change with time. What is known about them from experiments fits into four sentences, and each of them speaks about an edge.

*Two are about closed surfaces.*

1. The flux of $E$ out through a closed surface is the charge inside, times $\frac1{\varepsilon_0}$.
2. The flux of $B$ out through a closed surface is $0$. There is no magnetic charge.

*Two are about closed loops.* Let a surface be stretched over the loop like the skin over a drum, and fix a direction through it. One walks round the loop such that, seen from the side to which the direction points, it goes counterclockwise.

3. The work of $E$ round the loop is minus the rate at which the flux of $B$ through the surface changes. This is how a dynamo works.
4. The work of $B$ round the loop is $\mu_0$ times the current through the surface, plus $\varepsilon_0\mu_0$ times the rate at which the flux of $E$ through the surface changes.

Here $\varepsilon_0$ and $\mu_0$ are two numbers. The first belongs to the forces between charges, the second to the forces of currents. Loops and surfaces stay where they are. (If a loop moves, the third law needs a further term.)

These laws are measured. Nobody can prove them. What one can do is to calculate with them.

:::pause
The first law is the law that we had for [the pull of the Earth](/read/dev.ana.flux.shell.far-stones), with charges in place of masses. What is the electric field around an even ball with the charge $q$? Which difference to gravity do you see?
+++
Around the ball, if the field looks the same from all sides, $4\pi r^2h(r) = \frac q{\varepsilon_0}$. So it points outwards for $q > 0$ and has the strength $\frac q{4\pi\varepsilon_0r^2}$. This is how one measures $\varepsilon_0$: with two charged balls and a balance.

Masses are never negative, but charges are. So one can shield an electric field, and not gravity.
:::

::drills laws

## From edges to points

A law about all loops and all surfaces is a law about each point. We only have to make the loops small.

In the plane we saw that the work round a small rectangle is about [the curl times the area](/read/dev.ana.flux.region.wheel-that-knows). In space a small loop can be tilted in all directions. If the vector $\nu$ of length $1$ stands upright on the loop, the work of $F$ round it, divided by its area, tends to $\langle\operatorname{curl}F, \nu\rangle$, with [one vector][^curl] for all directions:

$$\operatorname{curl}F = \left(\frac{\partial F_3}{\partial y} - \frac{\partial F_2}{\partial z},\ \frac{\partial F_1}{\partial z} - \frac{\partial F_3}{\partial x},\ \frac{\partial F_2}{\partial x} - \frac{\partial F_1}{\partial y}\right) .$$

[^curl]: ![curl]
  The third component belongs to a loop that lies flat, the other two to upright loops.

:::pause
Write the third law for a small disc with the centre $x$ and the upright vector $\nu$, and divide by the area. What follows for $\operatorname{curl}E$ at $x$?
+++
On the left one gets $\langle\operatorname{curl}E, \nu\rangle$ in the limit. On the right the flux of $B$ through the disc is about $\langle B(x), \nu\rangle$ times the area, so one gets $-\langle\frac{\partial B}{\partial t}, \nu\rangle$. This holds for every direction $\nu$. So the two vectors are equal, $\operatorname{curl}E = -\frac{\partial B}{\partial t}$.
:::

Conversely one adds up small loops to large ones, since neighbours cancel. So nothing is lost.

:::atom ana.flux.four-laws | The same four laws at each point
For smooth fields the four laws hold for all closed balls and all surface patches in a region if and only if at each point and each time
$$\begin{aligned}\operatorname{div}E &= \frac\varrho{\varepsilon_0} , & \operatorname{curl}E &= -\frac{\partial B}{\partial t} ,\\[4pt] \operatorname{div}B &= 0 , & \operatorname{curl}B &= \mu_0\,j + \varepsilon_0\mu_0\frac{\partial E}{\partial t} .\end{aligned}$$
Here $\varrho$ is the density of the charge and $j$ that of the current.
:::

## The term that was missing

Before Maxwell the fourth law had only its first half: the work of $B$ round a loop is $\mu_0$ times the current through it. Let us test this with [two metal plates][^plates] that are being charged through a wire. Between the plates there is nothing, and no current flows there.

[^plates]: ![plates]
  One loop and two surfaces over it. The current pierces the flat one. The other one bulges through the space between the plates.

:::pause
Take a loop around the wire, and stretch two surfaces over it: a flat one that the wire pierces, and one that bulges out and passes between the plates. What does the old law say for each of them? What changes between the plates?
+++
For the flat surface the work is $\mu_0$ times the current. For the other one it is $0$, since no current passes. But it is the same loop, so the work is the same number. The old law contradicts itself.

Between the plates the electric field grows, since the charge on the plates grows. If the plates have the charges $q$ and $-q$, the flux of $E$ through the bulging surface is $\frac q{\varepsilon_0}$, as long as there is no field outside of the plates. Its rate of change is $\frac1{\varepsilon_0}\frac{dq}{dt}$, and $\frac{dq}{dt}$ is the current. So $\varepsilon_0\mu_0$ times this rate is exactly what is missing.
:::

In general the repair is forced. A curl never has a divergence: $\operatorname{div}\operatorname{curl}F = 0$, since the second derivatives cancel in pairs. So the old law would give $\operatorname{div}j = 0$, and charge could never pile up anywhere. With the new term one gets instead

$$0 = \mu_0\operatorname{div}j + \varepsilon_0\mu_0\frac\partial{\partial t}\operatorname{div}E = \mu_0\left(\operatorname{div}j + \frac{\partial\varrho}{\partial t}\right) .$$

This says that no charge is lost. What flows out of a region is missing inside.

Around ordinary wires with currents that change slowly the missing term is tiny. But it changes everything. Now a changing electric field makes a magnetic one, as a changing magnetic field makes an electric one. The two can keep each other going, with no charge anywhere.

::drills missing

## Neither charges nor currents

Let us go to a region where there is nothing: $\varrho = 0$ and $j = 0$. The laws become

$$\begin{aligned}\operatorname{div}E &= 0 , & \operatorname{curl}E &= -\frac{\partial B}{\partial t} ,\\[4pt] \operatorname{div}B &= 0 , & \operatorname{curl}B &= \varepsilon_0\mu_0\frac{\partial E}{\partial t} .\end{aligned}$$

The curl of the one is the change of the other. So one takes the curl twice.

:::pause
Calculate the first component of $\operatorname{curl}\operatorname{curl}E$, and use $\operatorname{div}E = 0$. Write $\Delta$ for $\frac{\partial^2}{\partial x^2} + \frac{\partial^2}{\partial y^2} + \frac{\partial^2}{\partial z^2}$.
+++
It is
$$\begin{aligned}&\frac\partial{\partial y}\left(\frac{\partial E_2}{\partial x} - \frac{\partial E_1}{\partial y}\right) - \frac\partial{\partial z}\left(\frac{\partial E_1}{\partial z} - \frac{\partial E_3}{\partial x}\right) \\[2pt] &\quad = \frac\partial{\partial x}\left(\frac{\partial E_2}{\partial y} + \frac{\partial E_3}{\partial z}\right) - \frac{\partial^2E_1}{\partial y^2} - \frac{\partial^2E_1}{\partial z^2} .\end{aligned}$$
Since $\operatorname{div}E = 0$, the bracket on the right is $-\frac{\partial E_1}{\partial x}$. So the result is $-\Delta E_1$. The other components are alike.
:::

And on the other hand

$$\operatorname{curl}\operatorname{curl}E = -\frac\partial{\partial t}\operatorname{curl}B = -\varepsilon_0\mu_0\frac{\partial^2E}{\partial t^2} .$$

So each component $u$ of $E$ satisfies $\Delta u = \varepsilon_0\mu_0\frac{\partial^2u}{\partial t^2}$. This is [the equation of a string](/atom/ana.pde.wave) and of sound, of waves that all travel with one speed, whatever their shape. The number in it is $\frac1{c^2}$, where $c$ is the speed.

:::atom ana.flux.light | Waves of the two fields
Where there are neither charges nor currents, each component $u$ of $E$ and of $B$ satisfies
$$\frac{\partial^2u}{\partial t^2} = c^2\,\Delta u , \qquad c = \frac1{\sqrt{\varepsilon_0\mu_0}} ,$$
if the fields have continuous second derivatives. For every function $f$ with a continuous second derivative
$$E = (0,\ f(x - ct),\ 0) , \qquad B = \left(0,\ 0,\ \tfrac1cf(x - ct)\right)$$
is a solution of the four laws.
:::

## Two numbers

Now put in the numbers, as one knows them today, in volts, amperes, metres and seconds:

$$\varepsilon_0 \approx 8.854 \cdot 10^{-12} , \qquad \mu_0 \approx 1.2566 \cdot 10^{-6} .$$

:::pause
Calculate $\frac1{\sqrt{\varepsilon_0\mu_0}}$.
+++
The product is about $1.1126 \cdot 10^{-17}$, and its root about $3.3356 \cdot 10^{-9}$. So $c$ is about $2.998 \cdot 10^8$ metres per second. This is the speed of light.
:::

Maxwell wrote that [we can scarcely avoid the inference][^maxwell] that light consists of waves of the same medium that is the cause of electric and magnetic phenomena. The two numbers from the beginning are both about $3.7$ percent too large, so it was partly luck that they agree so well. The conclusion was right. Heinrich Hertz made such waves with sparks some 25 years later. And the medium has turned out not to be needed.

[^maxwell]: J. C. Maxwell, [*On Physical Lines of Force*](https://en.wikisource.org/wiki/On_Physical_Lines_of_Force), part III, 1862. The text itself gives $195\,647$ miles for Fizeau’s speed, and a footnote corrects it to $193\,118$.

::drills numbers

## A pulse that goes by

Look at the solution from above. The electric field points in the direction $y$ and the magnetic one in the direction $z$, and the whole picture moves in the direction $x$. Lay a flat loop into its way.

::live ana-flux/pulse

:::pause
The loop is the rectangle $a \le x \le b$, $0 \le y \le 1$ in the plane $z = 0$. Calculate the work of $E$ round it, and the flux of $B$ through it. Check the third law. Where did you use that the pulse moves with exactly the speed $c$?
+++
$E$ has only the component $E_2 = f(x - ct)$. So only the two sides in the direction $y$ count, and the work is $f(b - ct) - f(a - ct)$.

The flux of $B$ is $\int_a^b\frac1cf(x - ct)\,dx$. If one differentiates it for $t$, one gets $-\int_a^bf'(x - ct)\,dx = -(f(b - ct) - f(a - ct))$. This is minus the work.

A pulse of this shape with another speed $v$ would also satisfy the third law, if $B_3 = \frac1vf(x - vt)$. The fourth law, with a loop in the plane $y = 0$, needs $B_3 = \varepsilon_0\mu_0v\,f(x - vt)$. Both together say $v^2 = \frac1{\varepsilon_0\mu_0}$.
:::

So one law gives a magnetic field to each electric pulse, the other gives an electric field to each magnetic pulse, and they agree only at one speed. The shape is free. A short pulse, a long swing, a colour: all of them go equally fast.

There is something strange in this result. A speed is measured against something, a train against the ground, sound against the air. The four laws contain the speed $c$, and they do not say against what.

:::recall guess
This was your guess about the table.
:::

:::write whole-proof proof | From four laws to a wave, with nothing in front of you
Let $E$ and $B$ have continuous second partial derivatives, and suppose that in a region
$$\begin{aligned}\operatorname{div}E &= 0 , & \operatorname{curl}E &= -\frac{\partial B}{\partial t} ,\\[4pt] \operatorname{div}B &= 0 , & \operatorname{curl}B &= \varepsilon_0\mu_0\frac{\partial E}{\partial t} .\end{aligned}$$
Show that each component of $B$ satisfies the wave equation. Say where you use each of the laws that you need. Which one do you not need?
+++ hint
Take the curl of $\operatorname{curl}B$.
+++
The first component of $\operatorname{curl}\operatorname{curl}B$ is
$$\frac\partial{\partial y}\left(\frac{\partial B_2}{\partial x} - \frac{\partial B_1}{\partial y}\right) - \frac\partial{\partial z}\left(\frac{\partial B_1}{\partial z} - \frac{\partial B_3}{\partial x}\right) .$$
Continuous second derivatives can be exchanged, so this is $\frac\partial{\partial x}\left(\frac{\partial B_2}{\partial y} + \frac{\partial B_3}{\partial z}\right) - \frac{\partial^2B_1}{\partial y^2} - \frac{\partial^2B_1}{\partial z^2}$. By $\operatorname{div}B = 0$ the bracket is $-\frac{\partial B_1}{\partial x}$, and the result is $-\Delta B_1$. The other components follow by exchanging the names of the axes in a circle. So $\operatorname{curl}\operatorname{curl}B = -\Delta B$.

By the fourth law and then the third
$$\operatorname{curl}\operatorname{curl}B = \varepsilon_0\mu_0\operatorname{curl}\frac{\partial E}{\partial t} = \varepsilon_0\mu_0\frac\partial{\partial t}\operatorname{curl}E = -\varepsilon_0\mu_0\frac{\partial^2B}{\partial t^2} .$$
So $\frac{\partial^2B}{\partial t^2} = \frac1{\varepsilon_0\mu_0}\Delta B$. The law $\operatorname{div}E = 0$ was not needed for $B$. It is needed for $E$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Each of the four laws compares an edge with what it surrounds: two for closed surfaces, two for loops.
- For small balls and loops they become equations at each point, with the divergence and the curl.
- Without the change of the electric field the fourth law contradicts itself as soon as charge piles up.
- Without charges and currents the curl of each field is the change of the other. Taking the curl twice gives a wave.
- Its speed is $\frac1{\sqrt{\varepsilon_0\mu_0}}$, two numbers from experiments with charges and currents.
:::

## Problems

:::write once proof | Once is enough
Suppose that the third and the fourth law hold at each point of space at all times, and that no charge is lost, $\operatorname{div}j + \frac{\partial\varrho}{\partial t} = 0$. All fields are smooth. Show: if the first two laws hold at the time $0$, then they hold at all times. Can one say that the first two laws are superfluous?
+++ hint
How do $\operatorname{div}B$ and $\operatorname{div}E - \frac\varrho{\varepsilon_0}$ change with time?
+++
Since $\operatorname{div}\operatorname{curl}E = 0$, the third law gives $\frac\partial{\partial t}\operatorname{div}B = 0$. So $\operatorname{div}B$ does not change at any point. If it is $0$ at one time, it is always $0$.

The fourth law gives $0 = \mu_0\operatorname{div}j + \varepsilon_0\mu_0\frac\partial{\partial t}\operatorname{div}E = \varepsilon_0\mu_0\frac\partial{\partial t}\left(\operatorname{div}E - \frac\varrho{\varepsilon_0}\right)$. So this difference does not change either.

They are not superfluous. They restrict the state at the beginning. For instance $E = 0$ and $B = (x, 0, 0)$ for all times, without charges and currents, satisfies the third and the fourth law, and not the second.
:::

:::write standing proof | A wave that stands
Let $k > 0$, $\omega = ck$, and $E = (0,\ \sin kx\cos\omega t,\ 0)$. Find a field $B$ such that all four laws hold without charges and currents. Where is $E$ always $0$, and what does $B$ do there? How long is a wave of light with $\omega = 3 \cdot 10^{15}$ per second?
+++ hint
The third law gives $\frac{\partial B}{\partial t}$.
+++
We have $\operatorname{curl}E = (0, 0, k\cos kx\cos\omega t)$. So $B = \left(0, 0, -\frac k\omega\cos kx\sin\omega t\right)$ satisfies the third law, and $\frac k\omega = \frac1c$. Both divergences are $0$. For the fourth law, $\operatorname{curl}B = \left(0, -\frac{\partial B_3}{\partial x}, 0\right) = \left(0, -\frac{k^2}\omega\sin kx\sin\omega t, 0\right)$. And $\frac1{c^2}\frac{\partial E}{\partial t} = \left(0, -\frac\omega{c^2}\sin kx\sin\omega t, 0\right)$. These are equal, since $\omega^2 = c^2k^2$.

$E$ is always $0$ where $\sin kx = 0$, at distances of half a wave. There $\cos kx = \pm1$, and $B$ swings most strongly. Such waves stand between two mirrors.

The length of a wave is $\frac{2\pi}k = \frac{2\pi c}\omega$, about $6.3 \cdot 10^{-7}$ metres. This is red light.
:::

:::write energy proof | What the wave carries
Let $E$ and $B$ satisfy the four laws in a region without charges and currents. Let
$$e = \frac12\left(\varepsilon_0|E|^2 + \frac1{\mu_0}|B|^2\right) , \qquad S = \frac1{\mu_0}E \times B .$$
Show that $\frac{\partial e}{\partial t} = -\operatorname{div}S$. What does this say about the integral of $e$ over a ball that does not move? What are $e$ and $S$ for the pulse?
+++ hint
$\operatorname{div}(E \times B) = \langle\operatorname{curl}E, B\rangle - \langle E, \operatorname{curl}B\rangle$. Check this for one term.
+++
The rule for the divergence follows from the product rule: each of the terms in $\operatorname{div}(E \times B)$ has a derivative of a component of $E$ or of $B$. For instance $\frac\partial{\partial x}(E_2B_3 - E_3B_2)$ gives $\frac{\partial E_2}{\partial x}B_3 - \frac{\partial E_3}{\partial x}B_2 + E_2\frac{\partial B_3}{\partial x} - E_3\frac{\partial B_2}{\partial x}$. The first two terms belong to the third and the second component of $\operatorname{curl}E$, and the last two to the second and the third component of $-\operatorname{curl}B$. The other axes give the rest.

Hence
$$\operatorname{div}S = \frac1{\mu_0}\left(-\left\langle\frac{\partial B}{\partial t}, B\right\rangle - \varepsilon_0\mu_0\left\langle E, \frac{\partial E}{\partial t}\right\rangle\right) = -\frac{\partial e}{\partial t} .$$

So the integral of $e$ over the ball changes at the rate of minus the flux of $S$ out through the sphere. $e$ is a density of energy, and $S$ says how it flows.

For the pulse $|B| = \frac1c|E|$, and $\frac1{\mu_0c^2} = \varepsilon_0$. So $e = \varepsilon_0f(x - ct)^2$, half of it in each field, and $S = \left(\frac1{\mu_0c}f^2, 0, 0\right) = (c\,e, 0, 0)$. The energy moves with the speed $c$ in the direction of the pulse.
:::
