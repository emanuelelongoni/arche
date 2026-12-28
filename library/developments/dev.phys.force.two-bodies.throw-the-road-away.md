---
id: dev.phys.force.two-bodies.throw-the-road-away
title: What do two bodies do that only have each other?
status: draft
commission: the reading "how-bodies-push-back" of the inquiry "law-of-force" in docs/proposals/levels, written on issue 1636
mathematics: dev.phys.force.two-bodies.throw-the-road-away/mathematics.yaml
assumes: []
raised: 2026-12-28
mathematics-changed: yes
---

A car changes its velocity by pushing against the road. A swimmer pushes against the water. In space there is no road and no water. How does a rocket change its velocity?

It takes its road along. It throws something away backwards, and gets faster by it. That is all, and it has a price: what is to be thrown away tomorrow has to be carried today, and must be made faster together with everything else.

:::write guess line
A rocket throws its gas backwards with three kilometres per second, as seen from the rocket. Can the rocket itself become faster than three kilometres per second? How large a part of it must be fuel, if its velocity is to change by nine?
:::

## Nobody pulls alone

Before the rocket, two skaters. They stand on ice, hold a rope between them, and one of them pulls. Both start to move. It does not matter which one has pulled: the rope pulls at both, equally strongly and in opposite directions. That this is so for the forces between two bodies is Newton's third law. It is found by measurement, and here we assume it.

Let the skaters have the masses $m_1$ and $m_2$ and the places $x_1$ and $x_2$, and let no other force act on them. If $F$ is the force on the first, then

$$m_1x_1'' = F , \qquad m_2x_2'' = -F .$$

:::pause
You do not know the force. It may change in the most complicated way. What can you still say with certainty about the two motions?
+++
Add the two equations. The force disappears: $m_1x_1'' + m_2x_2'' = 0$.
:::

So the [centre of mass][^centre]

$$c = \frac{m_1x_1 + m_2x_2}{m_1 + m_2}$$

has $c'' = 0$. It rests, or it goes on uniformly, whatever the two do to each other. They can pull, let go, collide or embrace. If they were at rest at the beginning, they meet at the point where the centre of mass has been all the time. The heavier one has the shorter way.

[^centre]: ![centre]
  Two skaters, one with twice the mass of the other. The centre divides the rope in the ratio of the masses, nearer to the heavier one.

Half of the problem has been solved, before anything is known about the force. What is left is the shift from the second to the first, $r = x_1 - x_2$. Divide each equation by its mass and subtract:

$$r'' = \left(\frac1{m_1} + \frac1{m_2}\right)F .$$

If the force depends on nothing but this shift, $F = F(r)$, then this is the law of *one* body. It has the place $r$, and its mass is the number $\mu$ with $\frac1\mu = \frac1{m_1} + \frac1{m_2}$.

:::atom phys.force.two-bodies | Two bodies are one
Let the only forces on two bodies of the masses $m_1, m_2 > 0$ be opposite forces between them, $F(r)$ on the first and $-F(r)$ on the second, which depend only on the shift $r = x_1 - x_2$. Then the two laws of motion say the same as
$$c'' = 0 \qquad\text{and}\qquad \mu\,r'' = F(r) , \qquad \mu = \frac{m_1m_2}{m_1 + m_2} .$$
:::

:::pause
What is $\mu$ if both masses are equal? And if the second one is enormous compared with the first?
+++
For equal masses $\mu$ is half of one of them. If $m_2$ is enormous, then $\mu = \frac{m_1}{1 + m_1/m_2}$ is nearly $m_1$. Then the heavy one hardly moves, and the light one runs as if around a fixed point. That is how the Earth and a falling stone are usually treated.
:::

::drills centre

## The Sun moves too

A planet and its star pull at each other. So there is no fixed centre round which the planet runs. Both run round the point $c$, on opposite sides of it, and their distances from $c$ are in the inverse ratio of the masses. If the planet runs on a circle, so does the star, [a small one in the same time][^wobble].

[^wobble]: ![wobble]
  A star and its planet, far too close and the planet far too heavy, so that one can see both circles. They are always on opposite sides of the cross.

Jupiter has about a thousandth of the mass of the Sun, more exactly the part $\frac1{1047}$, and is $778$ million kilometres away. So it makes the Sun run round a point that is $742\,000$ kilometres from the Sun's centre, a little more than the Sun's own radius. This takes nearly twelve years, with $12$ metres per second, about as fast as the fastest sprinters run.

This is how the first planet of another star like the Sun was found. In 1995 Mayor and Queloz [reported][^peg] that the velocity of the star 51 Pegasi along our line of sight swings to and fro about its mean, by up to $59$ metres per second to either side, once in $4.23$ days. Nothing could be seen beside it.

[^peg]: *Reported.* M. Mayor and D. Queloz, [IAU Circular 6251](https://tamkin3.eps.harvard.edu/iauc/06200/06251.html), October 1995: the period is $4.2293 \pm 0.0011$ days, the speed $0.059 \pm 0.003$ kilometres per second, the orbit is taken as a circle, and the mass of the companion is at least $0.47 \pm 0.02$ of the mass of Jupiter.

:::pause
How large is the circle of the star, if we look at it exactly from the side? From $59$ metres per second and $4.23$ days one can calculate it.
+++
$4.2293$ days are about $365\,400$ seconds, so the circumference is $59\cdot365\,400$ metres, and the radius about $3400$ kilometres. That is about the radius of Mars. From many light years away one has noticed that a star runs round a circle no larger than a small planet.
:::

And the planet? If the star is as heavy as the Sun, Kepler's third law gives the distance of $7.7$ million kilometres for this period, and so a speed of the planet of about $132$ kilometres per second. The speeds are in the inverse ratio of the masses, and $132\,000$ divided by $59$ is about $2200$. So the planet has at least $\frac1{2200}$ of the mass of the Sun, nearly half a Jupiter. "At least", because we do not know from which side we look. If we see the circle obliquely, the star is faster than it seems, and the planet is heavier.

::live phys-force/own-pair

There is a small correction in this, which Kepler's data did not show. For the attraction $\gamma\,\frac{m_1m_2}{|r|^2}$ the law for the shift becomes

$$r'' = -\gamma\,(m_1 + m_2)\,\frac r{|r|^3} .$$

The two masses stand there added. So the time of the orbit is a little shorter than for a planet without mass at the same distance. For Jupiter the square of the time changes by a thousandth, the time by a two-thousandth. This is about two days in twelve years.

## The rocket

Now let one body fall apart into two. The rocket has the mass $m$ and the velocity $v$. It throws out a small mass $q$ backwards. As seen from the rocket afterwards this gas moves away with the speed $u$. No force acts from outside, so [the momentum is the same before and after][^push]:

$$m\,v = (m - q)\,(v + \Delta v) + q\,(v + \Delta v - u) .$$

[^push]: ![push]
  Before and after. It is [a collision in which two bodies stick together](/read/dev.phys.observers.elastic.from-a-boat), with the film running backwards.

Multiply out, and almost everything cancels:

$$\Delta v = u\,\frac qm .$$

The gain is the speed of the gas times *the part* of the mass that has been thrown out. Not the amount counts, but the part. As the rocket gets lighter, the same kilogram brings more and more.

:::pause
Half of the rocket is fuel. What is the gain if all of it is thrown out in one piece? What if it is thrown out in two pieces of the same size, one after the other?
+++
In one piece $\frac12u$. In two pieces the first brings $\frac14u$. Then the rocket has $\frac34$ of its mass left, and the second piece is $\frac13$ of this, so it brings $\frac13u$. Together $\frac7{12}u$, which is more.
:::

The more pieces, the better, for each piece then has to carry less of the others along. For a stream of gas the sum becomes an area. If the mass falls from $m_0$ to $m_1$, it is the area under $\frac um$, and one knows this area.

:::atom phys.force.rocket | How fast a rocket gets
A rocket on a line throws gas backwards, always with the speed $u$ as seen from it, and no force acts from outside. If its mass falls from $m_0$ to $m_1$, its velocity grows by
$$u\,\log\frac{m_0}{m_1} ,$$
no matter how much gas is thrown out in each second.
:::

::live phys-force/own-rocket

So the rocket *can* become faster than its own gas, as soon as $\frac{m_0}{m_1}$ is larger than $e$. But the logarithm is a hard master. For three times the speed of the gas the quotient must be $e^3$, about $20$. So only a twentieth of the mass at the start may be left at the end. Everything else is fuel. This twentieth is not all payload: tanks, engines and walls belong to it too.

:::recall guess
This was your guess.
:::

:::note
*Compared with a real one.* When Apollo 11 left the ground on 16 July 1969, it had $2\,899\,000$ kilograms, and when the first stage was switched off after $162$ seconds, $827\,300$. The engines gave about $2600$ newton seconds for each kilogram of gas, which means $u = 2600$ metres per second. The formula gives $2600\cdot\log3.50$, about $3260$ metres per second. The rocket then moved with $2764$ metres per second for an observer who does not turn with the Earth, and for this observer it had about $400$ before it started. What is missing was the price, mostly for gravity and air. *Reported* in NASA's [flight evaluation](https://www.ibiblio.org/apollo/Documents/lvfea-AS506-Apollo11.pdf), tables 20-1 and 10-2.
:::

## Why one throws rockets away

Empty tanks have mass, and one drags them along although they are of no use any more. What if they are thrown away on the way?

Take a rocket of $100$ tons. $88$ tons are fuel, $11$ are tanks and engines, and one ton is what we want to send. If everything stays together, the quotient is $\frac{100}{12}$, and the gain is $u\log\frac{100}{12}$, about $2.1\,u$.

Now build the same masses as two rockets, one on the other. The lower one has $80$ tons of fuel and $10$ tons of tanks and engines. The upper one has $8$ tons of fuel, $1$ ton of tanks and engines, and our ton.

:::pause
Calculate the gain, if the empty lower rocket is let go before the upper one starts.
+++
While the lower one burns, the mass falls from $100$ to $20$ tons, the quotient is $5$. Then $10$ tons are let go, without any push, and this changes no velocity. The upper one begins with $10$ tons and ends with $2$, the quotient is $5$ again. Together the gain is $u\,(\log5 + \log5) = u\log25$, about $3.2\,u$.
:::

It is the same fuel and the same metal, and yet the gain is half as large again. The logarithms add up, so [the quotients are multiplied][^stages]. With one stage more they would be multiplied once more. This is why the rocket that flew to the Moon arrived there as a small part of itself.

[^stages]: ![stages]
  The mass that is left, on the left for one rocket, on the right for two. The fuel is dark, the metal light. To let go of an empty stage makes the next quotient better.

::live phys-force/own-rocket show=stages

::drills rocket

:::write whole-proof proof | The rocket, with nothing in front of you
A rocket on a line has the mass $m(t) > 0$, which decreases, and the velocity $v(t)$. The gas leaves it with the velocity $v - u$, where $u > 0$ is constant, and there is no force from outside. Derive a law for $v'$ from the momentum, and find how much the velocity grows while the mass falls from $m_0$ to $m_1$.
+++ hint
How much momentum does the gas take away in each second?
+++ hint
$(m\,v)' = m'\,(v - u)$. Write out the left side.
+++
In each unit of time gas of the mass $-m'$ leaves, with the velocity $v - u$. The whole momentum stays the same, so the momentum $m\,v$ of the rocket changes at the rate $m'\,(v - u)$. By the product rule $m'v + m\,v' = m'v - m'u$, so $m\,v' = -u\,m'$ and
$$v' = -u\,\frac{m'}m = -u\,(\log m)' .$$
So $v + u\log m$ is constant. From the beginning to the end $v$ grows by $u\log m_0 - u\log m_1 = u\log\frac{m_0}{m_1}$.
:::

## What is assumed, and what follows

| | |
|---|---|
| **Assumed** | The forces between two bodies are opposite. No other force acts. The gas leaves a rocket always with the same speed, as seen from the rocket. |
| **Follows** | The centre of mass moves uniformly. If the force depends only on the shift, the shift moves like one body. A rocket on a line gains $u\log\frac{m_0}{m_1}$. |
| **Measured** | The speed of 51 Pegasi and its period, and the masses of the rocket. |
| **Ends where** | moving charges push each other. There the field between them carries momentum as well, and the forces on the two bodies alone need not be opposite. |

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If two bodies have only each other, add their laws, and the force is gone. The centre of mass knows nothing of it.
- Two bodies are one: the shift moves under the same force, with a mass smaller than either of the two.
- A thing that one cannot see is known by what it does to another one.
- What counts for a rocket is the part of its mass that is thrown out. Parts are multiplied, so gains are logarithms.
- Do not carry along what has done its work.
:::

## Problems

:::write rope short | Who gets the apple?
Two skaters of $50$ and $70$ kilograms stand $6$ metres apart on smooth ice, both at rest, with a rope between them. Exactly in the middle lies an apple. Both reach only as far as their own feet. The lighter one pulls the rope as hard as possible, the other just holds it. Who gets to the apple first? What if the heavy one pulls and the light one holds?
+++ hint
Where is the centre of mass, and where are both when they meet?
+++
Where they meet, there is the centre of mass. It is $6\cdot\frac{70}{120} = 3.5$ metres away from the lighter one. At each moment the ways that both have gone are in the ratio $70 : 50$. So the lighter one has gone $3$ metres when the heavier one has gone only about $2.1$, and gets the apple. Who pulls does not matter: the rope pulls at both.
:::

:::write braking short | There and back
A rocket is to reach the speed $2u$ in free space and then to stop again. Which part of the mass at the start may be left at the end? What would it be for the speed $2u$ alone?
+++
For $2u$ the quotient must be $e^2$, so the part $e^{-2}$ is left, about $\frac17$. To stop again takes the same quotient once more, for the velocity has to change by $2u$ again. So $e^{-4}$ is left, about $\frac1{55}$. To brake takes the same quotient as to accelerate, and the fuel for it has to be made faster first.
:::

:::write springs short | Two balls and a spring
Two balls of the masses $m_1$ and $m_2$ are joined by a spring that pulls with $k$ times its stretch and pushes in the same way if it is pressed. They float in space and swing towards each other and away from each other along one line. How long does one swing take? What happens to this time if one of the balls is held fast?
+++ hint
Which law holds for the stretch of the spring?
+++
The stretch $s$ satisfies $\mu\,s'' = -k\,s$. So one swing takes $2\pi\sqrt{\frac\mu k}$. If the second ball is held fast, it is $2\pi\sqrt{\frac{m_1}k}$. This is longer, for $\mu$ is smaller than $m_1$. Two free balls of equal mass swing $\sqrt2$ times as quickly as one of them with the other held fast.
:::
