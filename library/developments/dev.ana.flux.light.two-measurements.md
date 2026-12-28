---
id: dev.ana.flux.light.two-measurements
title: How do four laws about edges give a wave?
status: draft
commission: the reading "what-light-is-made-of" of the inquiry "flux" in docs/proposals/levels, written on issue 1636
mathematics: dev.ana.flux.light.two-measurements/mathematics.yaml
assumes: []
raised: 2026-12-28
mathematics-changed: yes
---

In 1857 Wilhelm Weber and Rudolf Kohlrausch published a number. They had charged a glass jar, measured the charge by the force with which charges push each other, and then let it run off through a coil beside a magnet. So they knew the same charge in two measures, one from resting charges and one from a current. [The ratio of the two units][^ratio] is a speed: $310\,740$ kilometres in a second.

Nothing in their room had to shine. But eight years earlier Hippolyte Fizeau had sent light through the gaps of a turning cogwheel to a distant mirror and back, and he had found about $315\,000$ kilometres in a second.

[^ratio]: The numbers are given as they stand in the third part of James Clerk Maxwell's *On Physical Lines of Force* of 1862. There he writes that the two agree so exactly "that we can scarcely avoid the inference that *light consists in the transverse undulations of the same medium which is the cause of electric and magnetic phenomena*". The medium was given up later. The equations stayed.

:::write guess line
How could a jar and a coil know how fast light is? Write down what comes to your mind.
:::

## Four laws about edges

At each place and at each time there are two arrows, the electric field $E$ and the magnetic field $B$. They are known by what they do: $E$ pushes charges, and $B$ turns compass needles and deflects charges that move. Four laws say how they hang together. They were found by measuring, and here they are assumed.

Two of them [count what passes outwards through a closed surface][^charges]. It is the same counting as [for the pull of the Earth](/read/dev.ana.flux.shell.apple-and-earth).

1. The flux of $E$ through a closed surface is the charge inside, divided by a constant $\varepsilon_0$.
2. The flux of $B$ through a closed surface is $0$. There are no magnetic charges.

The two others [go round a loop](/read/dev.ana.flux.green.the-wheel-knows) that does not move.

3. The work of $E$ round a loop is the rate at which the flux of $B$ through it decreases.
4. The work of $B$ round a loop is $\mu_0$ times the current through it, plus $\varepsilon_0\mu_0$ times the rate at which the flux of $E$ through it increases.

What passes through a loop is counted towards the side from which the walk round it looks counterclockwise.

[^charges]: The first of them is again a law with the square of the distance. The difference is that charges can have either sign.

The third law is at work in most power stations: a magnet that turns beside a coil drives a current. The fourth says that a current has a magnetic field round it, and then it says something more.

:::atom ana.flux.edges | At each place, or round each edge
For fields with continuous first derivatives and continuous densities of charge and current, the four laws for all balls and all flat discs at rest say the same as four equations that hold at each place and at each time:
$$\operatorname{div}E = \frac\varrho{\varepsilon_0}, \qquad \operatorname{div}B = 0, \qquad \operatorname{curl}E = -\frac{\partial B}{\partial t}, \qquad \operatorname{curl}B = \mu_0\,j + \varepsilon_0\mu_0\,\frac{\partial E}{\partial t} .$$
:::

## The term that was missing

Leave out the last term. Then the work of $B$ round a loop counts the current through it, and nothing else. But the current through *what*? A loop is the edge of many surfaces. For the law to say anything, all of them must give the same.

A current charges [two metal plates][^plates]. Take a loop round the wire. The flat disc in it is cut by the wire, and the current $I$ goes through. Now blow the disc up to a bag, until it passes between the plates. It has the same edge, and there is no current through it. One loop would have two different answers.

[^plates]: ![plates]
  One loop, and two surfaces with this edge. The wire cuts the disc. The bag passes between the plates, where no charge flows.

:::pause
What does pass through the bag? Calculate it with the first law. The charge on the plate inside the bag is $q$, and $q' = I$.
+++
The disc and the bag together enclose the plate. Suppose that the field at the disc can be neglected. Then the flux of $E$ through the bag is $\frac q{\varepsilon_0}$, and it grows at the rate $\frac I{\varepsilon_0}$. Multiplied by $\varepsilon_0$ this is exactly the current that is missing. If the field at the disc is not neglected, the sum of the two terms is still the same for the two surfaces.
:::

So the added term is what makes the law one law. And it does something new. The third law says that a changing $B$ has an $E$ round it. Now a changing $E$ has a $B$ round it, too, and for this no charge and no wire is needed.

::drills edges

## Two thin loops

Go to a region without charges and without currents. Look for fields that are as simple as possible: everything depends only on the time and on one direction, $x$. Let the arrow $E$ point in the direction of $y$, with the size $e(x, t)$, and $B$ in the direction of $z$, with the size $b(x, t)$. As much enters every closed surface as leaves it, so [the first two laws hold][^two]. The other two are about loops.

[^two]: $e$ does not change in the direction of $y$, in which $E$ points, and $b$ not in the direction of $z$. So both have the divergence $0$.

Take [a thin loop][^loops] in the plane of $x$ and $y$, one unit high and $dx$ wide. On its two short sides $E$ does no work. On the right side it does $e(x + dx, t)$, on the left side $-e(x, t)$. Through the loop goes the flux $b\,dx$. So by the third law

$$\frac{\partial e}{\partial x} = -\frac{\partial b}{\partial t} .$$

Take the same loop in the plane of $x$ and $z$. There $B$ does the work, and the flux is that of $E$. Watch the direction in which one goes round, and the fourth law gives

$$-\frac{\partial b}{\partial x} = \varepsilon_0\mu_0\,\frac{\partial e}{\partial t} .$$

[^loops]: ![loops]
  The two loops. Where $E$ is stronger on one side than on the other, $B$ must change, and where $B$ is, $E$ must.

So where one field is uneven in space, the other changes in time. A bump in $e$ cannot stay as it is.

:::pause
Suppose that a shape travels to the right without changing: $e = h(x - vt)$ and $b = k(x - vt)$ with a speed $v > 0$. The shape is a single bump, so $h$ and $k$ are $0$ far away. What does each of the two laws say?
+++
The third: $h' = v\,k'$, so $k = \frac hv$. The fourth: $-k' = -\varepsilon_0\mu_0\,v\,h'$, so $k = \varepsilon_0\mu_0\,v\,h$. If the bump is not $0$ everywhere, both hold only if $\frac1v = \varepsilon_0\mu_0\,v$.
:::

One law wants a weaker $B$ the faster the bump runs, and the other one a stronger one. They agree at one speed only:

$$v = \frac1{\sqrt{\varepsilon_0\mu_0}} .$$

::live ana-flux/own-speed

:::pause
Without the added term in the fourth law, which shapes could travel?
+++
None. The fourth law would say $k' = 0$, so $k = 0$, and then $h' = 0$ by the third. In a region without charges and currents no bump could run.
:::

:::pause
Tables give $\varepsilon_0 = 8.854\cdot10^{-12}$ and $\mu_0 = 1.2566\cdot10^{-6}$ in the units of metre, kilogram, second and ampere. Calculate the speed.
+++
The product is about $1.1126\cdot10^{-17}$, its root $3.3355\cdot10^{-9}$, and one over it is $2.998\cdot10^8$ metres in a second. Today's tables calculate $\varepsilon_0$ from the speed of light, so this only checks the arithmetic. The real test was the measurement of 1857.
:::

This was one direction and one kind of arrow. The same follows for every solution without charges and currents. Take the curl of the third equation, and put the fourth one in.

:::atom ana.flux.wave | A wave where there is nothing
Let $c = \frac1{\sqrt{\varepsilon_0\mu_0}}$, and let $E$ and $B$ have continuous second derivatives and satisfy the four equations in a region without charges and without currents. Then each component $f$ of $E$ and of $B$ satisfies
$$\frac{\partial^2f}{\partial t^2} = c^2\left(\frac{\partial^2f}{\partial x^2} + \frac{\partial^2f}{\partial y^2} + \frac{\partial^2f}{\partial z^2}\right) .$$
For every function $h$ with a continuous second derivative the fields $E = (0,\ h(x - ct),\ 0)$ and $B = \left(0,\ 0,\ \frac1c\,h(x - ct)\right)$ are a solution.
:::

:::recall guess
This was your guess about the jar and the coil.
:::

The jar and the coil know $\varepsilon_0\mu_0$, since it stands between the two ways to measure a charge. The laws turn it into the speed of a wave. That light *is* such a wave does not follow from the agreement of two numbers. It is a bold conclusion, and it had to be tested. In 1888 Heinrich Hertz reported on waves that he had made with electric sparks, and that he could reflect and refract like light.

:::note
*Try it.* A microwave oven works with such waves, and the frequency is often written on the back, for example $2450$ megahertz. The length of the wave is then $\frac{299\,792\,000}{2\,450\,000\,000}$ metres, about $12.2$ centimetres. Between the walls the wave runs to and fro, and for a single wave that is thrown straight back the places where nothing happens are $6.1$ centimetres apart. Take the turntable out, and warm a flat plate with chocolate only until the first spots melt. The spots do not lie in one neat row, for the waves come from many directions. So this gives a rough idea and no measurement.
:::

::drills speed

:::write whole-proof proof | The speed in the laws, with nothing in front of you
Let $e(x, t)$ and $b(x, t)$ have continuous second derivatives, and let
$$\frac{\partial e}{\partial x} = -\frac{\partial b}{\partial t}, \qquad \frac{\partial b}{\partial x} = -\frac1{c^2}\frac{\partial e}{\partial t}$$
with $c > 0$. Show that both satisfy the equation of a wave with the speed $c$. Then show that a bump $e = h(x - vt)$, $b = k(x - vt)$ with $v > 0$, where $h$ and $k$ are $0$ far away and $h$ is not $0$ everywhere, runs with the speed $c$.
+++ hint
Differentiate one equation for $x$ and the other one for $t$.
+++
The order of the derivatives does not matter. So
$$\frac{\partial^2e}{\partial t^2} = -c^2\,\frac{\partial^2b}{\partial t\,\partial x} = -c^2\,\frac\partial{\partial x}\frac{\partial b}{\partial t} = c^2\,\frac{\partial^2e}{\partial x^2} ,$$
and in the same way $\frac{\partial^2b}{\partial t^2} = -\frac{\partial^2e}{\partial t\,\partial x} = c^2\frac{\partial^2b}{\partial x^2}$.

For the bump the first equation says $h' = v\,k'$ and the second $k' = \frac v{c^2}\,h'$. So $h - vk$ and $k - \frac v{c^2}h$ are constant, and because both are $0$ far away, the constants are $0$. Hence $h = vk = \frac{v^2}{c^2}h$. At a place with $h \ne 0$ this gives $v^2 = c^2$, so $v = c$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Two of the laws count through closed surfaces, two go round loops at rest.
- All surfaces with the same edge must give the same. This is why a changing electric field has to count like a current.
- Where there are neither charges nor currents, an uneven $E$ makes $B$ change, and an uneven $B$ makes $E$ change.
- For a bump that travels along the one direction in which the fields change, one law asks for $B = \frac Ev$ and the other for $B = \frac{vE}{c^2}$. They agree only at the speed $c$.
- The speed $c = \frac1{\sqrt{\varepsilon_0\mu_0}}$ can be found without light. That light is such a wave had to be tested.
:::

## Problems

:::write standing short | To and fro
A wave $e = \sin(k(x - ct))$ with $k > 0$ runs to the right, and an equal one, $\sin(k(x + ct))$, to the left. Where is their sum always $0$? How far apart are these places? What does $B$ do there?
+++ hint
For the wave to the left the sign of $B$ is the opposite one.
+++
The sum is $2\sin(kx)\cos(kct)$. It is always $0$ where $\sin(kx) = 0$, and these places are $\frac\pi k$ apart, half the length $\frac{2\pi}k$ of the wave. The magnetic parts are $\frac1c\sin(k(x - ct))$ and $-\frac1c\sin(k(x + ct))$, and their sum is $-\frac2c\cos(kx)\sin(kct)$. So just where $E$ is always at rest, $B$ swings most.
:::

:::write charge proof | No charge gets lost
Let $B$ and $E$ have continuous second derivatives, and let the first and the fourth law hold with a density of charge $\varrho$ and a density of current $j$. Show that $\frac{\partial\varrho}{\partial t} + \operatorname{div}j = 0$. What does this say? What would follow without the added term?
+++ hint
The divergence of a curl is $0$.
+++
Take the divergence of the fourth law: $0 = \mu_0\operatorname{div}j + \varepsilon_0\mu_0\frac\partial{\partial t}\operatorname{div}E = \mu_0\left(\operatorname{div}j + \frac{\partial\varrho}{\partial t}\right)$. If more current flows out of a small region than into it, the charge there decreases by just as much. Without the added term we would get $\operatorname{div}j = 0$, so, if no charge gets lost, charge could never be heaped up anywhere, not even on a plate.
:::

:::write water short | Water
In water the constant $\varepsilon_0$ is replaced by a larger one. Measured between two charged plates at room temperature it is about $80$ times as large, and $\mu_0$ hardly changes. What speed does this give for the wave? Visible light runs through water at about $\frac34\,c$. What do you conclude?
+++ hint
What happens to the molecules of the water while the plates are being charged, and what while light passes?
+++
$\frac c{\sqrt{80}}$, about $\frac c9$. This is far from $\frac34\,c$. The number $80$ was found with fields that hardly change. In water the molecules turn into the direction of the field. In visible light the field changes its direction several hundred million million times in a second, and the molecules cannot follow by turning. So the number to be used depends on how quickly the field changes, and the one from the plates may be used for slow changes only.
:::
