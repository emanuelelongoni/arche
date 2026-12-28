---
id: dev.phys.force.two-pictures.ball-in-the-air
title: What does one picture of a motion not tell?
status: draft
commission: the reading "what-one-picture-lacks" of the inquiry "law-of-force" in docs/proposals/levels, written on issue 1636
mathematics: dev.phys.force.two-pictures.ball-in-the-air/mathematics.yaml
assumes: []
raised: 2026-12-28
mathematics-changed: yes
---

A photograph shows a ball in the air, two metres above the ground, beside a wall with a scale. The picture is sharp, and the place can be read to a millimetre. Is the ball going up or coming down?

Nothing in the picture tells. The ball may be on its way up, or falling, or just at its highest point. So how many pictures does one need to know what the ball will do next?

:::write guess line
How many sharp pictures, taken at known times, would you ask for? One, two, three, or a whole film?
:::

## What the law leaves open

Suppose that we know the law of the force. For a ball on which the air hardly acts it is as simple as can be. If $x$ is the height, then

$$x'' = -g ,$$

with $g$ about $9.8$ metres per second in each second. The law does not say where the ball is. It does not say how fast it is either. It says only how the velocity *changes*. So [two things stay open][^free], the place and the velocity at one time, and for every choice there is a motion that obeys the law:

$$x(t) = x_0 + v_0t - \tfrac g2t^2 .$$

[^free]: ![throws]
  Four balls in the same place at the same moment. All obey the same law. They differ in their velocity.

:::pause
Could nature have been made in another way, so that one picture is enough? What would a law of motion have to say then?
+++
It would have to give the velocity itself for each place, $x' = f(x)$. A thing under such a law could not be thrown. Wherever you let it go, it would at once have the velocity that belongs to the place. Something like this is true for a leaf in a brook, or for a very light body in thick honey.
:::

That forces answer to the change of the velocity, and not to the velocity, is not a theorem. It is found by measuring. But one can see that it fits well together with something else. [Two observers who move uniformly against each other](/read/dev.phys.observers.free-fall.below-decks) do not agree about velocities. A ball that rests for one of them moves for the other. About changes of velocity they agree. So a law that is the same for both can speak of $x''$. A law of the form $x' = f(x)$ could never be the same for both, because at the moment when they share a place $x$ they would have to agree about the velocity there.

:::pause
If velocities need a beginning, why not changes of velocity as well? Must one not also know $x''$ at the beginning?
+++
No. At each moment the law gives $x''$ as soon as the place, and perhaps the velocity, is known. What the law gives need not be asked for.
:::

## A point in a plane

So let us call *state* what one has to know at one moment: a place $x$ together with a velocity $v$. Two numbers are a point in a plane. The law of the force then becomes a rule that tells each point where to go:

$$x' = v , \qquad v' = \tfrac1m\,F(x) .$$

This is a small trick with a large effect. The law had two dashes, and now it has one. It is a rule for the rate of the state, given by the state. And such rules [have exactly one future for each beginning, if they are nowhere too steep](/read/dev.ana.contract.picard.one-future). The motion of the ball in the air becomes [a path in the plane of states][^plane].

[^plane]: ![plane]
  States of a ball. To the right is the height, upwards the velocity. Each throw is a curve that is run through from above to below. The photograph shows only the vertical line at two metres.

:::pause
In which half of the plane do the paths run to the right, and in which to the left? In which direction does a path cross the line $v = 0$?
+++
Above the line $v = 0$ the velocity is positive, so $x$ grows and the path runs to the right. Below it runs to the left. On the line itself $x' = 0$. So wherever the force is not $0$, the path crosses this line vertically: for a moment the place does not change, but the velocity does.
:::

:::atom ana.contract.picard | A state has one future
Let the force $F$ be a function of the place that is nowhere too steep: near each place the forces at two places differ by at most a fixed multiple of their distance. Then through each state $(x_0, v_0)$ at a time $t_0$ there is exactly one motion with $m\,x'' = F(x)$, for a while before and after $t_0$. Two motions that have the same state at one time agree as long as both last.
:::

There is a consequence that one can see. Let two paths in the plane go through the same point, perhaps one of them today and the other tomorrow. The law does not ask for the date. So the one motion, begun a day later, is the other. The two paths are pieces of *one* path. [Different paths never cross][^cross].

[^cross]: Two things are used here. The law must not change with the time. And it must not be too steep. For $x'' = t$ different paths do go through one point: from the state $(0, 0)$ one motion goes to the right if it begins at the time $1$, and another one to the left if it begins at the time $-1$. There the time belongs to the state.

::live phys-force/own-state

So the plane is filled with paths, one through each point, and no two of them meet. For the spring they are ellipses. For the ball they are parabolas. To know a law of force on a line that depends on the place alone means to know this picture.

::drills states

## Are two pictures enough?

We cannot photograph a velocity. But one can take two pictures, one shortly after the other, and divide the way by the time. The shorter the interval, the nearer the quotient is to the velocity. Then why not take two pictures at any two times? Two places are two numbers, as many as a place and a velocity.

For the ball this works. If it is at $x_1$ at the time $0$ and at $x_2$ at the time $T > 0$, then $x_2 = x_1 + v_0T - \frac g2T^2$, and this gives $v_0$. There is one such throw and only one.

Now take a body on a spring, without friction, with $x'' = -\omega^2x$. [It moves like the shadow of a wheel](/read/dev.ana.rates.swing.the-shadow-of-a-wheel), and half a period later the wheel has made half a turn. So the body is at the opposite place, $-x_1$. This is true *whatever its velocity was*.

:::atom phys.force.false-two-pictures | Do two pictures fix the motion?
Let the force be a smooth function of the place. If two motions under this force are at the same place at the time $t_1$ and at the same place at a later time $t_2$, then they are the same motion.
:::

This is wrong. Two bodies that leave the middle of the same spring together, [one slowly and the other twice as fast][^meet], are back in the middle together after half a period, and again after a whole one. They have the same place in both pictures, and in between one was twice as far out as the other.

[^meet]: ![meet]
  Five swings of one body on one spring, from the same place with five velocities. After half a period all are at the same place again.

:::pause
Somebody has taken the two pictures exactly half a period apart, and in the first the body is at $3$ and in the second at $2$. The spring is as described, without friction. What do you say?
+++
There is no such motion. After half a period the body must be at $-3$. So something else has happened: the pictures were not taken half a period apart, or somebody has touched the body, or the law is another one.
:::

So for some pairs of times two places give infinitely many motions or none, and [for the others][^others] exactly one. To give data at two ends is another kind of question than to give a beginning. Its answer depends on the interval, and it can fail.

[^others]: For the spring the place at the time $T$ is $x_1\cos\omega T + \frac{v_0}\omega\sin\omega T$. If $\sin\omega T \ne 0$, exactly one $v_0$ gives the wanted place.

::live phys-force/own-two-pictures

::drills pictures

:::recall guess
This was your number of pictures.
:::

A good answer is: one picture and one velocity. If you have only a camera, take two pictures so close together that the thing cannot do anything unexpected in between. If you know the law, you can say how close: for the spring less than half a period is enough.

## What if the law is too steep?

There is one condition left that one gladly overlooks. Here is a force that is $0$ in the middle and pushes to the right everywhere else,

$$x'' = 12\,\sqrt{|x|} .$$

A body rests at $x = 0$. It may rest there for ever, for the force there is $0$. But $x = t^4$ obeys the law too: $x'' = 12t^2 = 12\sqrt{t^4}$, and it begins at the place $0$ with the velocity $0$. The same state has two futures. The body may also rest until noon and then go, and nothing at noon has happened that would be the reason.

:::pause
Where does the theorem on the one future fail to apply?
+++
Near $x = 0$ the root is infinitely steep. The forces at $0$ and at $h > 0$ differ by $12\sqrt h$, and this is not at most a fixed multiple of $h$ when $h$ gets small.
:::

Do such forces exist? The laws that one meets in practice have mostly been smooth where they hold at all. But that a state has only one future is something the law must earn by not being too steep. It does not follow from the word *law*.

:::write whole-proof proof | One state, one path, with nothing in front of you
Let $x$ and $y$ be two motions on the whole line of time with $x'' = -x$ and $y'' = -y$. Suppose that $x(3) = y(5)$ and $x'(3) = y'(5)$. Show that $y(t) = x(t - 2)$ for all $t$.
+++ hint
Which law does $z(t) = x(t - 2)$ obey? Which state has it at the time $5$?
+++ hint
For the difference of two motions of a spring look for a sum of two squares that does not change.
+++
Let $z(t) = x(t - 2)$. Then $z''(t) = x''(t - 2) = -x(t - 2) = -z(t)$, because the law does not speak of the time. And $z(5) = x(3) = y(5)$, $z'(5) = x'(3) = y'(5)$.

Let $d = y - z$. Then $d'' = -d$ and $d(5) = d'(5) = 0$. The number $d^2 + (d')^2$ has the slope $2d'(d + d'') = 0$, so it does not change. At the time $5$ it is $0$, so always. A sum of two squares is $0$ only if both are. So $d = 0$ and $y = z$.
:::

## What is assumed, and what follows

| | |
|---|---|
| **Measured** | A force changes velocities. It does not fix a velocity itself. |
| **Assumed** | The force on the body is known, depends on the place alone, and is nowhere too steep. |
| **Follows** | A place and a velocity at one time fix the motion for as long as it lasts. One place never does. Two places at two times do so for a ball that falls freely, and need not do so for a spring. |
| **Ends where** | the force jumps or is too steep, or where bodies are so small that place and velocity cannot both be sharp. |

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A law of force speaks of the change of the velocity. So a beginning is a place *and* a velocity.
- Take both together as one point, and a law with two dashes becomes a rule with one.
- If the law does not change with the time and is not too steep, two paths in the plane of states never cross.
- Data at two ends are not a beginning. They may fit one motion, none or infinitely many.
:::

## Problems

:::write reverse proof | The film runs backwards
Let the force depend on the place alone. A film of a motion is shown backwards. Show that what one sees obeys the same law. How does the point in the plane of states move in the film that runs backwards? What changes if there is a friction in proportion to the velocity?
+++ hint
Differentiate $y(t) = x(-t)$ twice.
+++
For $y(t) = x(-t)$ we have $y'(t) = -x'(-t)$ and $y''(t) = x''(-t) = \frac1mF(x(-t)) = \frac1mF(y(t))$. So the law is the same. The state $(x, v)$ becomes $(x, -v)$: the picture of the paths is reflected in the line $v = 0$, and the path is run through in the other direction.

With friction, $m\,x'' = F(x) - k\,x'$ with $k > 0$, one gets $m\,y'' = F(y) + k\,y'$. In the film the friction pushes. So one can tell which way the film runs, as soon as something moves.
:::

:::write how-many short | How much must one know?
How many numbers make up the state of a ball in space, if only the place of its centre matters? Of the Sun, the Earth and the Moon together? Of a marble that is held in a groove?
+++
The ball has three numbers for the place and three for the velocity, so six. Three bodies have eighteen. For the marble in the groove one number tells the place along the groove and one the velocity, so two.
:::

:::write two-balls short | Two throws, one meeting
At the time $0$ two balls are thrown up from the ground, with $15$ and with $25$ metres per second, one directly above the other in the same line, so that we may think of them as passing through each other. Without air, when are they at the same height again? Compare with the spring.
+++ hint
Subtract the two heights.
+++
The difference of the heights is $25t - 15t = 10t$. It is $0$ only at the time $0$. So as long as both are in the air they never have the same height again. Two pictures at different times always tell two throws apart. On the spring the difference of two motions is itself a swing, and it comes back to $0$ after each half period.
:::
