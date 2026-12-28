---
id: dev.phys.force.turning.just-enough
title: How does a body know that it must turn back?
status: draft
commission: the reading "how-high-the-hill" of the inquiry "law-of-force" in docs/proposals/levels, written on issue 1636
mathematics: dev.phys.force.turning.just-enough/mathematics.yaml
assumes: []
raised: 2026-12-28
mathematics-changed: yes
---

A smooth hill rises all the way and is level only at its summit. You send a marble up. If it is too slow, it comes to a stop somewhere on the slope and rolls back. If it is quick enough, it goes over the top and down on the other side.

Between too slow and quick enough there must be a speed that is just right: so much that the marble can reach the summit, and nothing to spare. Take exactly this speed. When does the marble arrive?

:::write guess line
What do you think? After how long does it arrive, compared with one that is a little faster? What does it do when it is there?
:::

## A number that stays the same

On the slope the marble does not know what is still to come. The force on it depends on the place where it is, and on nothing else. So let us describe any body on a line for which this is true,

$$m\,x'' = F(x) ,$$

and look for something that tells its future without calculating the whole motion. On a line [every continuous force is the slope of a hill, downwards][^hill]: $F = -V'$. Where the hill is steep, the force is strong, and it always points downhill.

[^hill]: One can write the hill down, $V(x) = -\int_{x_0}^x F(s)\,ds$. It is determined up to its height as a whole. The hill is a drawing of the energy and need not look like a landscape. For a spring it is a parabola, though nothing there goes up or down.

Now multiply the law by the velocity. It seems an arbitrary thing to do, but both sides become slopes:

$$m\,x'\,x'' = -V'(x)\,x' \qquad\text{says}\qquad \left(\tfrac m2\,x'^2\right)' = -\big(V(x)\big)' .$$

What the one loses, the other gains. So the sum does not change.

:::atom phys.force.energy | The energy
Let $m > 0$, let $V$ be differentiable, and let $m\,x'' = -V'(x)$ on an interval of times. Then
$$E = \tfrac m2\,x'^2 + V(x)$$
is the same number at all times. So $V(x(t))$ is never larger than $E$, and it is equal to $E$ exactly when the body is at rest for a moment.
:::

That answers the question of the title. The body does not know anything. But a square is not negative, and so it can never be at a place that is higher than $E$. The number $E$ was fixed at the beginning, by the place and the speed there. It is the greatest height that the body can afford.

:::pause
A body of mass $1$ moves on the hill $V(x) = x^2$. At the time $0$ it is at $x = 1$ with the velocity $-4$. How far out does it get to either side? Does it matter that it first goes to the left?
+++
$E = \frac12\cdot16 + 1 = 9$. So $x^2$ is at most $9$, and it cannot go further than $3$ or $-3$. The direction at the beginning decides only to which side it goes first.
:::

## Draw the line

So for the first questions one needs no calculation at all, only [a drawing][^line]. Draw the hill, and a horizontal line at the height $E$. The body can only be where the hill does not rise above the line. The gap between line and hill is $\frac m2x'^2$, so where the gap is large, the body is fast. Where the hill meets the line, it stops.

[^line]: ![line]
  One hill, one line, two valleys. A body with this energy is in one of the two and never gets into the other. The gap tells how fast it is.

There may be several valleys below the same line. The energy does not tell in which one the body is. That is part of the beginning, and so is the direction in which it starts.

::live phys-force/own-hill

What happens at the place where the hill meets the line? If the hill is not level there, the force pushes the body back. It is at rest for a moment only, and then runs downhill the way it came. It must be [the same way with the same speeds][^film], since the energy gives one speed for each place. If this happens on both sides, the body runs to and fro for ever.

[^film]: One can also say it with a film. If the force depends on the place alone, a film shown backwards [obeys the same law](/read/dev.phys.force.two-pictures.ball-in-the-air). At a place of rest the film forwards and the film backwards have the same state. On a smooth hill a state has only one future, so they are the same film.

::drills line

## How long does it take?

The energy knows more. At each place it gives the speed,

$$|x'| = \sqrt{\tfrac2m\,\big(E - V(x)\big)} ,$$

and as long as the body does not turn, this is [a rate that depends on the state alone](/read/dev.ana.rates.travel-time.the-last-friday). So one can ask *when* instead of *where*, and the time from one place to another is an area:

$$t = \int \sqrt{\frac m{2\,(E - V(s))}}\;ds .$$

Near the turning point something seems to go wrong. There $E - V$ goes to $0$, and the height of the area grows beyond every bound. Does it take for ever to get there?

:::pause
Let $V(s) = E - k\,(b - s)$ with $k > 0$ near the turning point $b$, a straight slope. Calculate the time from $b - h$ to $b$. What happens to it when $h$ gets small?
+++
$\int_{b - h}^b \sqrt{\frac m{2k\,(b - s)}}\,ds = \sqrt{\frac m{2k}}\cdot2\sqrt h$. This is finite, though the function under the integral is not bounded. For small $h$ it goes to $0$ like $\sqrt h$. It is the time of a throw, seen from its highest point.
:::

So an area can be infinitely high and still finite, if it is [narrow enough][^narrow]. A slope that is not level at the turning point is there nearly a straight one, and the time is finite.

[^narrow]: ![narrow]
  The time for each short piece of the way. On the left up to a steep wall, on the right up to a level summit. The first area is finite. The second one is not.

:::atom phys.force.turning | Back and forth
Let $m > 0$, let $V$ have a continuous second derivative, let $V(a) = V(b) = E$, and let $V < E$ between $a$ and $b$. If the hill is not level at $a$ and not level at $b$, a body with the energy $E$ that is once between $a$ and $b$ runs to and fro between them for ever. One full turn takes the finite time
$$T = 2\int_a^b \sqrt{\frac m{2\,(E - V(s))}}\;ds .$$
:::

## Exactly right

Now back to the summit. There the hill *is* level, $V'(b) = 0$. The energy is $E = V(b)$ and not a bit more. What does the area say?

A smooth hill lies near its summit below a level line by [at most a multiple of the square of the distance][^square]:

$$V(b) - V(s) \le \tfrac K2\,(b - s)^2 .$$

[^square]: $K$ is a bound for $|V''|$ near $b$. This is [Taylor's theorem](/read/dev.ana.deriv.taylor.wandering-centre) with the first derivative $0$. The hill may be flatter still, and then the marble takes even longer.

So the speed at the distance $u$ from the summit is at most $\sqrt{\frac Km}\,u$, in proportion to the distance that is left. The time from the distance $u_0$ to the distance $u_1$ is at least

$$\int_{u_1}^{u_0} \sqrt{\tfrac mK}\;\frac{du}u = \sqrt{\tfrac mK}\;\log\frac{u_0}{u_1} ,$$

and this grows beyond every bound as $u_1$ goes to $0$. Each halving of the distance takes at least the same time again, and there are infinitely many halvings to do. The marble never arrives.

There is another way to see it, without any integral. Suppose the marble did arrive. At that moment it would be on the summit, and because the energy is just enough, it would be at rest. But [a marble that has always lain on the summit][^rest] has the same place and the same velocity. A place and a velocity have only one past. So our marble would always have lain on the summit, and it has not.

[^rest]: To lie on the summit is a motion that obeys the law: the hill is level there, so the force is $0$. It is not a stable rest. The slightest push ends it.

::proofs summit

:::atom phys.force.summit | The summit is never reached
Let $m > 0$, let $V$ have a continuous second derivative, let $V'(b) = 0$ and $E = V(b)$. A body with the energy $E$ starts at $x_0 < b$ towards $b$, and between $x_0$ and $b$, and at $x_0$ itself, the hill is lower than $E$. Then it moves towards $b$ at all later times, comes as near as you like, and never arrives.
:::

:::recall guess
This was your guess about the marble that is just right.
:::

The hill must be lower than $E$ all the way before the summit, and it must be smooth on the summit. If there is a level place of the height $E$ earlier on, the body does not even get near the summit. And on a roof with a sharp edge, $V = -|x|$, it arrives after a finite time, as on a straight slope.

## A little more than enough

Nobody can roll a marble with exactly the right speed. But one can see the infinite time come. Let the hill near the summit be $V(x) = -\frac{k^2}2x^2$ with $k > 0$, let the mass be $1$ and the energy $\varepsilon > 0$, a little above the summit at the height $0$. The time from $-L$ over the summit to $L$ is

$$\int_{-L}^L \frac{ds}{\sqrt{2\varepsilon + k^2s^2}} = \frac2k\,\log\frac{kL + \sqrt{k^2L^2 + 2\varepsilon}}{\sqrt{2\varepsilon}} .$$

:::pause
What happens to this time when $\varepsilon$ is made a hundred times smaller, if it was small already?
+++
In the denominator the root gets ten times smaller, and above it hardly anything changes. So the time grows by nearly $\frac2k\log10$. This is the same amount each time. To make the marble linger ten times as long on the summit one would have to hit the right speed [incredibly exactly][^exact].
:::

[^exact]: For $k = 1$ each factor of a hundred in the spare energy buys $4.6$ units of time. Twenty such steps ask for forty decimals, and give $92$ units.

So the infinite time is there, but it hides behind a logarithm. If the marble has a hundredth of the energy to spare, or a millionth, it hesitates a moment longer, and then it is over.

::drills summit

:::write whole-proof proof | Not at the summit, with nothing in front of you
A body follows $x'' = -V'(x)$, where $V$ has a continuous second derivative on the whole line. Let $V'(b) = 0$. At one time the body has the energy $V(b)$ and is not at $b$. Show that it is never at $b$. You may use that a place and a velocity at one time fix such a motion, for later and for earlier times.
+++ hint
What is the velocity of the body if it is at $b$?
+++
The energy is the same at all times, so it is always $V(b)$. Suppose that $x(t_1) = b$ for some time $t_1$. Then $\frac12x'(t_1)^2 = V(b) - V(b) = 0$, so $x'(t_1) = 0$.

The constant function $b$ obeys the law too, because $V'(b) = 0$. At the time $t_1$ it has the place $b$ and the velocity $0$, as our body does. Place and velocity fix the motion for all times at which it is defined. So our body is always at $b$, against the assumption that it is once somewhere else.
:::

## What is assumed, and what follows

| | |
|---|---|
| **Assumed** | The force depends on the place alone. Nothing is lost by friction. The hill is smooth. |
| **Follows** | The energy is constant. The body turns where the hill reaches the energy and is not level, after a finite time. A level summit of exactly this height is approached for ever. |
| **Only a picture** | The marble on a real hill. If $x$ is the length of the way along the track, a body that slides without friction obeys the law with $V = mg$ times the height. A marble also turns while it rolls, and that takes a part of the energy, but a fixed part, if it does not slip. |
| **Ends where** | there is friction, which takes energy away all the time, or where the hill moves. |

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If the force on a line depends on the place alone, multiply the law by the velocity, and the energy falls out.
- Draw the hill and a horizontal line. Where the hill is above the line, the body never is.
- An area can be infinitely high and still finite. At a steep wall it is, at the level summit of a smooth hill it is not.
- To rest is a motion as well. On a smooth hill, what is at rest at a level place has always been there.
:::

## Problems

:::write escape short | A hill that never ends
A stone at the distance $r$ from the centre of the Earth, outside of it, is pulled towards the centre with the force $\frac{m\,gR^2}{r^2}$, where $R = 6371$ kilometres and $g = 9.8$ metres per second in each second. Let it be thrown straight up from the surface, without air, and forget that the Earth turns. Draw the hill. With which speeds does the stone come back? With which does it not? What happens to its speed far away if the speed at the beginning is just right?
+++ hint
$V(r) = -\frac{m\,gR^2}r$. How high does this hill get?
+++
The hill rises all the way and comes as near to $0$ as you like, without reaching it. At the surface it has the height $-m\,gR$. If $E < 0$, the line meets the hill at a finite distance. There the hill is steep, so the stone turns after a finite time. If $E \ge 0$, the line lies above the whole hill, and the stone never turns. The border is $\frac m2v^2 = m\,gR$, so $v = \sqrt{2gR}$, about $11.2$ kilometres per second.

With exactly this speed $\frac m2x'^2 = \frac{m\,gR^2}r$, so the speed goes to $0$ as the distance grows, and the stone still gets beyond every distance. For if the distance stayed bounded, the speed would stay above a positive number.
:::

:::write widths proof | Two hills with the same times
Let $V(x) = \frac12x^2$ and $m = 1$. Calculate the time of a full turn for the energy $E > 0$ from the area. Then do the same for the hill that is $\frac12\left(\frac x2\right)^2$ for $x \ge 0$ and $\frac12\left(\frac{2x}3\right)^2$ for $x < 0$. Can one hear the shape of a hill in the times of its swings?
+++ hint
With $s = \sqrt{2E}\,\sin u$ the root goes away. The second hill consists of two halves of springs.
+++
For the first hill the walls are at $\pm\sqrt{2E}$, and $T = 2\int\frac{ds}{\sqrt{2E - s^2}} = 2\pi$, for every $E$.

A half of the spring $\frac{\omega^2}2x^2$ takes the time $\frac\pi\omega$ to the wall and back. Here $\omega = \frac12$ on the right and $\frac23$ on the left. So the time is $2\pi + \frac{3\pi}2 = \frac{7\pi}2$ for every energy. The spring with $\omega = \frac47$ has the same time $\frac{2\pi}\omega = \frac{7\pi}2$ for every energy, and it is another hill. So the times of the swings do not determine the shape.
:::

::problem x.geo.mechanics.separatrix

::problem x.phys.force.tunnel
