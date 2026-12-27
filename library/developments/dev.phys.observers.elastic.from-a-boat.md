---
id: dev.phys.observers.elastic.from-a-boat
title: What does a collision keep?
status: draft
commission: the reading "collisions" of the inquiry "before-forces" in docs/proposals/levels, written on issue 1636
checks: dev.phys.observers.elastic.from-a-boat/checks/
mathematics: dev.phys.observers.elastic.from-a-boat/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

Hold a basketball at the height of your knee, outdoors, and lay a tennis ball on top of it. Keep your face out of the way, and let go of both at the same moment. If you have done it well, you will have to look for the tennis ball. It shoots up, [far above the place from which it fell][^balls], and the basketball bounces much less than it does alone.

[^balls]: ![balls]
  Before the fall and after it. The heights are to scale for balls that lose nothing.

No ball that is dropped alone comes back higher than it was. Where does the tennis ball get it from? And is there a limit?

:::write guess line
Suppose that nothing is lost when balls bounce, and that the lower ball is as heavy as you like. How many times as high as it fell could the small ball fly: twice, four times, nine times, or as high as you like?
:::

We need no forces to answer this. We do not have to know what rubber does when it is pressed. It is enough to look at one collision from many boats.

## One collision, seen from a boat

Take two equal balls that roll towards each other, both with the speed $3$. Everything is the same on the left and on the right. So after the collision they must [fly apart with equal speeds][^mirror]. If nothing has been lost, it is the speed $3$ again: each ball turns back.

[^mirror]: The reason is a symmetry. If a mirror stands between the balls, one sees the same collision in it. If the two speeds afterwards were different, the mirror would show another result for the same beginning.

This is a very special collision. But now let a boat go past while it happens, to the left with the speed $3$, and let somebody describe the same collision from the boat. All velocities become greater by $3$. [Velocities to the right count as positive][^signs]:

| | first ball | second ball |
|---|---|---|
| **on the bank** | $3$ | $-3$ |
| afterwards | $-3$ | $3$ |
| **from the boat** | $6$ | $0$ |
| afterwards | $0$ | $6$ |

[^signs]: On a line one number is enough for a velocity. Its sign says in which direction the body moves, and the number without the sign is the speed.

From the boat a moving ball has met a ball at rest. The moving one stops, and the other goes on with its whole speed. You can see it with two equal coins on a smooth table. Nobody had to calculate this second collision. It *is* the first one.

:::pause
Two equal balls have the velocities $7$ and $1$. What are they after the collision? Which boat do you take?
+++
Take the boat from which both have the same speed. It has the velocity $4$, the mean of the two. From there one sees $3$ and $-3$, and afterwards $-3$ and $3$. Back on the bank these are $1$ and $7$. The balls have exchanged their velocities.
:::

::live phys-observers/mirror

So for equal balls that lose nothing the collisions with equal and opposite speeds, together with the [principle of the ship](/read/dev.phys.observers.free-fall.below-decks), decide all others on a line: the balls exchange their velocities. This boat is not our invention. Huygens imagined a man in a boat who holds two balls on threads, and another man on the bank of the river who [takes hold of the same threads][^huygens].

[^huygens]: *Read in the original.* [*De motu corporum ex percussione*](https://dbnl.org/tekst/huyg003oeuv16_01/huyg003oeuv16_01_0002.php), printed in 1703 after his death. The third hypothesis is the principle of the ship. Proposition I is the collision with a ball at rest.

## When the balls are not equal

If one ball is heavier, the mirror does not help any more. We need something else to hold on to. In a collision much changes in a very short time. Is there something that is the same before and after?

Descartes had proposed the *amount of motion*: the size of a body, we would say its mass, times its speed, added up over all bodies.

:::atom phys.observers.false-amount | Is the amount of motion kept?
If two bodies with the masses $m_1$ and $m_2$ collide on a line and nothing is lost, then $m_1|v_1| + m_2|v_2|$ is the same before and after.
:::

For the two equal balls on the bank it is true. Try it from the boat before you open the answer. There is a quicker test for such proposals than an experiment.

:::pause no
One body has the mass $3$ and the velocity $1$, the other the mass $1$ and the velocity $-1$. After the collision the first one stands still and the second one has the velocity $2$. What happens to the amount of motion? What do you see from a boat with the velocity $-1$?
+++
Before it is $3 + 1 = 4$, afterwards $0 + 2 = 2$. Half of it is gone, and so the claim in the box is false. From the boat the velocities are $2$ and $0$ before, $1$ and $3$ afterwards. The amount of motion is $6$ before and $3 + 3 = 6$ afterwards. *There* it is kept! So it is not a property of the collision at all. It depends on who is looking.
:::

This is the test. What *every* collision keeps, as a law, it must keep for every steady observer. Otherwise a sailor could find out whether the ship moves, by letting balls collide.

A better proposal comes from the fall. A ball with the speed $w$ can climb [to a height that is proportional to $w^2$][^climb]. So let us count for each body

$$\tfrac12\,m\,v^2 ,$$

its *kinetic energy*. The $\frac12$ is a custom. In the example the sum is $\tfrac32 + \tfrac12 = 2$ before and $\tfrac12 \cdot 4 = 2$ afterwards.

[^climb]: The way of a fall is $c\,t^2$ and its velocity is $2ct$. So a fall of the height $h$ gives the velocity $w$ with $w^2 = 4ch = 2gh$. A ball that is thrown upwards runs through its fall backwards, if there is no air.

That something is not lost in a collision is a statement about nature, and for real balls it is only roughly true. Let us see how much follows if we assume it, and even less than that.

## What the boats force upon us

Let any number of bodies meet. Before, they have the masses $m_i$ and the velocities $v_i$. Afterwards there may be other bodies, with the masses $m'_j$ and the velocities $v'_j$: they may have stuck together or broken. The kinetic energy that is lost has gone into warmth and noise. We assume only that all steady observers *find the same loss*. A cup of tea gets warmer by the same number of degrees, whoever is sailing past.

:::aloud
$m'_j$ | m prime j
$\sum_im_iv_i$ | the sum over i of m i times v i
:::

Someone in another boat adds the same velocity $u$ to all velocities. This gives the energy

$$\begin{aligned}\sum_i \tfrac12 m_i(v_i + u)^2 ={}& \sum_i\tfrac12m_iv_i^2\\ &+ u\sum_im_iv_i + \tfrac12u^2\sum_im_i .\end{aligned}$$

:::pause
Write the same for the bodies afterwards, and subtract. The difference must be the same for *all* $u$. What follows?
+++
The difference is a constant plus $u\,(P - P')$ plus $\frac12u^2(M - M')$. Here $M$ and $M'$ are the total masses, and $P = \sum m_iv_i$ and $P' = \sum m'_jv'_j$. A polynomial in $u$ that takes the same value for all $u$ has no term with $u$ and none with $u^2$. So $M = M'$ and $P = P'$.
:::

We asked for one thing and got two. The mass is kept. And the sum $P$ is kept, in which [each velocity counts with its direction][^vector]. It is called the *momentum*. We did not have to know anything about the collision, not even whether something was lost in it.

[^vector]: In the plane or in space $u$ and $v$ are shifts, and $u\cdot v$ is a scalar product. The calculation is the same. The result is an equation for each direction.

:::atom phys.observers.energy-momentum | Energy for everyone gives momentum
Bodies meet, and afterwards there may be others. The loss of kinetic energy is the same number for all steady observers if and only if the total mass and the total momentum $\sum m_iv_i$ are the same before and after.
:::

This is a way of thinking that carries through the whole of physics: *what is the same for all observers forces something else to be kept.* Here it was a square that one had to multiply out.

::drills kept

::live phys-observers/own-end

## Everything turns round in the right boat

Back to two bodies on a line, and from now on nothing shall be lost. Which boat is the best? The one from which the total momentum is $0$. Its velocity is the [common velocity][^common]

$$c = \frac{m_1v_1 + m_2v_2}{m_1 + m_2} .$$

[^common]: The bodies would both have this velocity if they stuck together. It is also the velocity of their centre of mass, and a collision does not change it.

From there the two momenta are opposite, $p$ and $-p$. Afterwards they are opposite too, $p'$ and $-p'$. The energy is $\frac{p^2}{2m_1} + \frac{p^2}{2m_2}$, and since nothing is lost, $p'^2 = p^2$. So $p' = p$, and then nothing has happened, or $p' = -p$. In a collision *both bodies turn back with the speed that they had*. It is the same picture as with equal balls, though the speeds are different now.

:::pause
Let a body have the velocity $v$ on the bank. What is it, seen from the boat with the velocity $c$? What is it after turning back? And what is this again on the bank?
+++
From the boat it is $v - c$, afterwards $c - v$, and on the bank $c + (c - v) = 2c - v$.
:::

:::atom phys.observers.elastic | A collision without loss is a reflection
Two bodies on a line with the velocities $v_1$ and $v_2$ collide, and momentum and kinetic energy are kept. Then either both velocities are the same as before, or they are $2c - v_1$ and $2c - v_2$. In the second case the relative velocity is reversed. If the bodies come back with the opposite velocities, they leave with the opposites of those with which they first came. Equal masses exchange their velocities.
:::

Take the mean of the velocity before and the velocity after: it is $c$, for [both bodies][^reflect]. That is the whole law. You can calculate each collision in your head: first $c$, then twice $c$ minus what was there.

[^reflect]: ![reflect]
  The velocities of the masses $3$ and $1$ on a line of numbers, before (above) and after (below). Both are reflected in $c$. To do this twice changes nothing: it is [an involution](/atom/lin.involution.split).

Try it on the bench. Move the boat, and watch which sums change with the boat and which are changed by the collision.

::live boat

::drills turn

## The tennis ball

Now we can say what the two balls do. We take them as very small compared with the height, and assume that nothing is lost.

They arrive at the ground with the same speed $v$. The basketball meets the floor first and turns back. For an instant it moves upwards with $v$, while the tennis ball still comes down with $v$. [Now they collide][^moment].

[^moment]: ![moment]
  The moment between the two collisions, and the moment after. The masses are as $10$ to $1$.

:::pause
Let the basketball be so much heavier that the common velocity is practically its own. With what velocity does the tennis ball leave? How high does it fly?
+++
Upwards is positive. We have $c \approx v$, and the tennis ball has $-v$. It leaves with $2c - (-v) \approx 3v$. Seen from the basketball it came with $2v$ and leaves with $2v$, and the basketball itself moves with $v$. The height goes with the square of the velocity. So it flies nine times as high.
:::

:::recall guess
This was your guess about the limit.
:::

It is never quite nine, because $c$ is always a little less than $v$. A tennis ball has about $58$ grams and a basketball about $600$. For these masses the factor is $7$. The energy comes from the basketball, which now [rises to less than half its height][^three].

[^three]: The big ball would stop altogether if it had three times the mass of the small one. Then the small one has all the energy, and flies four times as high. The last of the problems proves all this.

*Try it.* Real balls lose something. A basketball dropped alone comes back to a bit more than half of its height, and so does a tennis ball. Take this into account, and [about three or four times the height remains][^loss]. Drop the balls from knee height, outdoors, and keep your face out of the way. Film it against a wall. How far has the tennis ball fallen, and how far does it rise? Measure both from the place where it is when the basketball stands on the ground. Then change the order, with the tennis ball below. What do you expect?

[^loss]: *Estimated.* If the speed after the bounce on the floor is $0.75$ of the speed before, and the relative velocity between the balls is multiplied by $0.8$, the factor comes out as about $3.5$. The two numbers vary from ball to ball. You can measure the first: drop the basketball alone, and take the square root of the ratio of the heights. The second you can then find from the flight of the tennis ball.

::drills towers

::live phys-observers/tower

## Where this ends

:::write whole-proof proof | Momentum, with nothing in front of you
Bodies with the masses $m_1, \dots, m_n$ and the velocities $v_1, \dots, v_n$ on a line collide. Afterwards the same bodies have the velocities $v'_1, \dots, v'_n$. For every real number $u$ let
$$\sum_i\tfrac12m_i(v_i + u)^2 = \sum_i\tfrac12m_i(v'_i + u)^2 .$$
Prove that $\sum_im_iv_i = \sum_im_iv'_i$. How many values of $u$ did you need? Say what $u$ means.
+++ hint
Multiply out. Which terms are the same on both sides?
+++
Multiplying out, the terms $\frac12m_iu^2$ are the same on both sides. The equation for $u = 0$ says $\sum\frac12m_iv_i^2 = \sum\frac12m_iv_i'^2$. Subtracting it from the equation for $u$ leaves $u\sum m_iv_i = u\sum m_iv'_i$. For one $u \ne 0$, for instance $u = 1$, this is the claim.

So two values are enough: two observers who move relative to each other, and who both find that no energy was lost. The number $u$ is the velocity that the second observer adds to all velocities.
:::

The masses are kept as well, says the box. This is an excellent rule for balls, and it is not quite true. When the nucleus of a uranium atom breaks, the parts together have [about a thousandth less mass][^mass] than what was there before. What we assumed is wrong there: velocities do not simply add, and $\frac12mv^2$ is only the beginning of a longer formula. But the thought survives. If one uses the [right way to change observers](/atom/geo.spacetime.lorentz) and asks again for an energy that everyone finds kept, momentum comes out again, and the sum of the masses is no longer kept by itself. Mass counts as a part of the energy.

[^mass]: *Reported.* About $200$ million electron volts are set free, and the nucleus with the neutron that hits it has a mass that corresponds to about $220$ thousand million.

## What this rests on

| | |
|---|---|
| **Assumed** | Steady observers find the same laws, and velocities add. The loss of $\frac12mv^2$ is the same for all of them. Nothing from outside interferes during the collision. |
| **Follows** | Mass and momentum are kept. If nothing is lost, both velocities are reflected in the common one. |
| **Measured** | What a mass is, on a balance. That steel balls lose little and wet clay loses much. |
| **Ends where** | the speeds come near to that of light, or something outside pushes, like the floor. |

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Look for the observer for whom the problem is simple, solve it there, and go back.
- What is said to be kept must be kept for everybody. Test proposals with a moving boat.
- If an expression is the same for all $u$, compare the terms with $u$ and with $u^2$.
- Two bodies that lose nothing turn round their common velocity: $2c - v$.
- A thing that meets a heavy wall coming towards it, and loses nothing, leaves with its own speed plus twice that of the wall.
:::

## Problems

:::write car short | Who paid for the fuel?
A car of $1000$ kilograms goes from $20$ to $40$ metres per second. Calculate how much its kinetic energy has grown. Now calculate the same for somebody who drives beside it at a steady $20$ metres per second. Both see the same fuel burnt. How can the two numbers be so different?
+++ hint
What does the car push against?
+++
From the road it is $\frac12\cdot1000\,(1600 - 400) = 600\,000$ joules. For the other driver the car goes from $0$ to $20$ metres per second, and gains $200\,000$ joules.

The car is not alone. It pushes the Earth backwards. If the car gains the momentum $1000\cdot20$, the Earth loses as much. From the road the Earth is practically at rest, and its energy hardly changes. For the other driver the Earth, with the huge mass $M$, moves with the velocity $-20$. If its velocity changes by the tiny $-\frac{20\,000}M$, its energy grows by about $M\cdot20\cdot\frac{20\,000}M = 400\,000$ joules. So both find $600\,000$ joules altogether, as the theorem says. The kinetic energy of one body is not a property of this body. It depends on who is looking.
:::

:::write digits proof | Counting clicks
A small body of mass $m$ rests between a wall and a large body of mass $M$, which slides towards it. All collisions are without loss, also those with the wall, where the small one turns back with the same speed. Let $V$ and $v$ be the velocities, away from the wall counted as positive. Draw the point $\bigl(\sqrt M\,V, \sqrt m\,v\bigr)$ in the plane, and [follow it from collision to collision][^clicks]. Show that each collision is a reflection in one of two lines, and that the angle $\theta$ between the lines satisfies $\tan\theta = \sqrt{m/M}$. Show that the $n$-th collision takes place exactly if $n\theta < 180°$. How many collisions are there for $M = m$, and for $M = 100\,m$?
+++ hint
The energy says that the point stays on a circle. For which points do the two bodies have the same velocity?
+++ hint
Start at $180°$. After the first two collisions the angle is $180° - 2\theta$.
+++
The energy is half the square of the distance of the point from the origin, so the point stays on a circle. At the wall $v$ becomes $-v$: this is the reflection in the first axis. In a collision of the two bodies the velocities are reflected in $c$. The points with $V = v = c$ lie on the line $\ell$ through the origin and $(\sqrt M, \sqrt m)$, which has the angle $\theta$ with $\tan\theta = \sqrt{m/M}$. The momentum $MV + mv$ is the scalar product of the point with $(\sqrt M, \sqrt m)$. It is kept, so the part of the point along $\ell$ stays. The part perpendicular to $\ell$ can then only keep or change its sign, and in a collision it changes. This is the reflection in $\ell$.

At the beginning $V < 0$ and $v = 0$, so the angle is $180°$. The reflection in $\ell$ takes an angle $\varphi$ to $2\theta - \varphi$, and that in the axis takes it to $-\varphi$. Both together take $\varphi$ to $\varphi - 2\theta$. So after $2j$ collisions the angle is $180° - 2j\theta$, and after $2j + 1$ it is $(2j + 2)\theta - 180°$.

The bodies meet again as long as $v > V$. For a point above the axis, or on it at $180°$, this means that its angle is greater than $\theta$, so $180° - 2j\theta > \theta$, that is, $(2j + 1)\theta < 180°$. The small one meets the wall again as long as $v < 0$, so $(2j + 2)\theta < 180°$. Together: the $n$-th collision takes place exactly if $n\theta < 180°$.

For $M = m$ we have $\theta = 45°$, and there are $3$ collisions. For $M = 100\,m$ we have $\tan\theta = \frac1{10}$, so $\theta$ is about $5.711°$. Since $31\cdot5.711 < 180 < 32\cdot5.711$, there are $31$.

Three, thirty-one: go on with $M = 10\,000\,m$, and you get $314$. For small angles $\theta$ is nearly $\sqrt{m/M}$, measured by the arc, and $180°$ is $\pi$. Two reflections make a rotation, and the bodies [count how often a small angle fits into a half turn][^pi]. (If it fits exactly, the last time does not count.)
:::

[^clicks]: ![clicks]
  The case $M = 9m$. The path of the point on the circle, beginning on the left. Upright steps are collisions with the wall, the slanted ones collisions of the two bodies.

[^pi]: *Reported.* This was found by Grigory Galperin, [*Playing pool with π*](https://doi.org/10.1070/RD2003v008n04ABEH000252), 2003. What we have shown here is the count for a given $M$. That the digits of $\pi$ come out right for *every* power $M = 100^k\,m$ is not proved, as far as we know. It would fail only after an extremely long row of nines.

::problem x.phys.observers.stacked
