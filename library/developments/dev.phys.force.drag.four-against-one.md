---
id: dev.phys.force.drag.four-against-one
title: What does the air do to a falling body?
status: draft
commission: the reading "what-air-takes" of the inquiry "law-of-force" in docs/proposals/levels, written on issue 1636
checks: dev.phys.force.drag.four-against-one/checks/
mathematics: dev.phys.force.drag.four-against-one/mathematics.yaml
assumes: []
raised: 2026-12-27
mathematics-changed: no
---

Take five paper cases, the kind in which small cakes are baked. Put four of them into one another, so that they look like one, and hold the fifth beside them. Drop them together. The four win easily.

Now hold the four at two metres, and the single one only half as high, at one metre. Drop them at the same moment. Which arrives first?

:::write guess line
What do you expect: the four, the single one, or both at once? How sure are you?
:::

[Without air](/read/dev.phys.observers.free-fall.below-decks) the question would be easy. All bodies fall alike, so the one that starts lower arrives first. With air it depends on what the air does, and the paper cases are a perfect instrument to find out. When you put four into one another, [the air meets nearly the same shape][^nested]. So we count on four times the mass and the same push of the air at the same speed. That is an assumption, but a good one if the cases come from one packet.

[^nested]: ![nested]
  One case and four. For the air there is hardly any difference.

## A fall that comes to an end

Watch a single case. It gets faster for a moment, and then it sinks steadily. The air pushes against it, and the faster it moves, the more. At some speed the push of the air is as strong as the pull of the Earth, and then nothing is left that could make it faster.

So how strong is the push? Let us make a guess and then test it. A body of the width $d$ that moves with the speed $v$ has to push air out of the way. What could matter? The width $d$, the speed $v$, and the density $\varrho$ of the air. From these one can make a force in [only one way](/read/dev.phys.observers.one-constant.keys-on-a-string):

$$\text{push} = C\,\varrho\,d^2v^2$$

with a number $C$ that depends on the shape. The list is an assumption. It leaves out that air is sticky. For a paper case this seems harmless, and for a speck of dust it is quite wrong.

Let us write $k$ for $C\varrho d^2$. For one falling shape in one kind of air it is a constant. So the push is $kv^2$, and it equals the weight $mg$ at the speed

$$W = \sqrt{\frac{mg}k} .$$

:::pause
How do the final speeds of four cases and of one compare? What would it be if the push grew in proportion to $v$, and not to $v^2$?
+++
Four times the mass gives twice the final speed, because of the root. If the push were $kv$, the final speed would be $\frac{mg}k$, and the four would sink four times as fast.
:::

So this is what the strange heights are for. If the push goes with the square, the four sink twice as fast and have twice as far to go. Both should arrive together, or nearly so. If the push were in proportion to the speed, the four would sink four times as fast in the end. From great heights they would win by far. In a short fall the beginning counts as well, and we come to it below.

::live phys-force/own-race

::drills final

:::note
*Try it.* Hold the cases with the flat side down, and let go without a push. Two people do it better than one, and a phone that films the floor does it best. Still air matters: close the window, and don't walk about. Then try nine cases at three metres, on a staircase.
:::

## What happens at the beginning

Calculated with the square, the single case arrives a little earlier than the four. You may have seen the same on your floor. Has the law failed? Before we say so, we have to take the beginning into account. In the first moment all cases fall alike, and the four take longer to come near their final speed. How much does that matter?

The weight $mg$ pulls down, the air pushes up with $kv^2$, and together they change the velocity:

$$m\,v' = mg - k\,v^2 .$$

The rate of $v$ depends on $v$ alone. So we can [draw the line of states](/read/dev.ana.rates.travel-time.the-last-friday) before we calculate. The rate is $0$ at the speed $W$. Below $W$ it is positive, above it negative.

:::pause
What does this say about a case that is let go? About one that is thrown down faster than $W$? When do they reach the speed $W$?
+++
The first gets faster all the time and approaches $W$. The second gets slower all the time and approaches $W$ as well. Neither ever has exactly the speed $W$. So their speeds can hardly be told apart after a while. The air makes a body forget its first speed. It does not take away the head start: the thrown one stays in front, and the distance between the two keeps growing towards a fixed length.
:::

And how long does it take? Back to the case that is let go. Its speed goes from $0$ up towards $W$. Ask when, not where. With $\tau = \frac Wg$ the equation says $v' = \frac1\tau\cdot\frac{W^2 - v^2}W$, and for $0 \le v < W$ the time until the speed $v$ is an area:

$$t = \tau\int_0^v\frac{W\,ds}{W^2 - s^2} = \frac\tau2\,\log\frac{W + v}{W - v} .$$

Solve for $v$, and out comes a function that has [a name of its own][^tanh]:

$$v = W\,\frac{e^{2t/\tau} - 1}{e^{2t/\tau} + 1} = W\tanh\frac t\tau .$$

[^tanh]: ![tanh]
  The speed as time goes on, for one case and for four. At the beginning both rise like $gt$, the dashed line.
  The function $\tanh u = \frac{\sinh u}{\cosh u}$ is the *hyperbolic tangent*, with $\cosh u = \frac{e^u + e^{-u}}2$ and $\sinh u = \frac{e^u - e^{-u}}2$.

The area under this curve is the way.

:::atom phys.force.drag | A fall through air
Let a body of the mass $m$ fall from rest, pulled by $mg$ and held back by $kv^2$. Put $W = \sqrt{\frac{mg}k}$ and $\tau = \frac Wg$. Then
$$v(t) = W\tanh\frac t\tau , \quad s(t) = \frac mk\,\log\cosh\frac t\tau .$$
The speed is always less than $W$ and approaches it. For large $t$ the way comes as near as you like to $Wt - \frac mk\log2$. A body that has fallen the way $s$ has the speed $W\sqrt{1 - e^{-2ks/m}}$.
:::

## One length decides

Look at $\frac mk$. It is a length. I call it $\ell$. The whole law has only one length in it, and all the rest is made from $\ell$ and $g$: the final speed is $\sqrt{g\ell}$, and the time $\tau$ is $\sqrt{\ell/g}$.

After a way of the length $\ell$ the body has the speed $W\sqrt{1 - e^{-2}}$, that is $93$ percent of its final speed. So $\ell$ tells you how far a body must fall until it notices the air. For a paper case it is [about twenty centimetres][^lengths], for a tennis ball about fifty metres, for a steel ball as thick as a finger nearly two hundred.

[^lengths]: *Estimated*, from mass, width and usual values of the constant for the shape: $0.4$ grams and seven centimetres for the case, $58$ grams and $6.7$ centimetres for the ball, one centimetre for the steel.

:::pause
Galileo's bodies fell a few metres at most when one could still time them. Why did he find the odd numbers, and not this law?
+++
His ball rolled down a groove, slowly, so the air mattered even less. But for a free fall it is the same: if the way $s$ is short compared with $\ell$, one sees only the beginning of the curve. There $\log\cosh u$ is about $\frac{u^2}2 - \frac{u^4}{12}$. So the way is about $\frac g2t^2\left(1 - \frac{gt^2}{6\,\ell}\right)$, and the part that is missing is roughly $\frac s{3\ell}$. For a steel ball that falls two metres this is less than half a percent.
:::

So the question "may I neglect the air?" has a clear answer. Compare the height with $\ell$.

::live phys-force/own-fall

Now back to the race. Let the single case have the length $\ell$, the final speed $W$ and the time $\tau$. The four have $4\ell$, $2W$ and $2\tau$. After the first moments the ways are nearly $Wt - \ell\log2$ and $2Wt - 4\ell\log2$.

:::pause
The single case falls from the height $h$, the four from $2h$, and $h$ is large compared with $\ell$. Who arrives first, and by about how much?
+++
The single one arrives when $Wt$ is nearly $h + \ell\log2$. The four arrive when $2Wt$ is nearly $2h + 4\ell\log2$, so $Wt$ is nearly $h + 2\ell\log2$. The four are later by nearly $\frac{\ell\log2}W = \tau\log2$. In this limit the height drops out. The larger $h$ is, the closer the delay comes to $\tau\log2$.
:::

With $\ell = 20$ centimetres $\tau$ is a seventh of a second, and from a height of $1$ metre or more the four come in *a tenth of a second late*. From $20$ centimetres it would be $0.07$ seconds. This is the head start that the single case gets because it needs less time to reach the same part of its final speed, for example $93$ percent. If you want both to arrive nearly together, and $h$ is large compared with $\ell$, lower the four by about $2\ell\log2$, here by about $28$ centimetres.

:::note
*An honest test.* The delay should be nearly the same from all heights that are large compared with $\ell$. So make the race from $1$ and $2$ metres, and again in a stairwell from $3$ and $6$. By the square the four come in a tenth of a second late both times. If the push were in proportion to $v$, and the single case sank as fast as ours in the end, the four would come in first, by less than a tenth of a second in the low race and by about two thirds of a second in the high one. So the high race decides much better than the low one.
:::

:::recall guess
This was your guess about the four and the one.
:::

::drills early-late

## Where the square comes to an end

The push $kv^2$ is no law of nature like the momentum in a collision. It is a good description within certain bounds. Air does two things to a moving body. It has to be pushed aside, and the scale for this force is $\varrho d^2v^2$. And it sticks to the body and is dragged along. The scale for this is $\eta\,d\,v$, where $\eta$ measures how sticky the air is. These are only scales. The push itself is not simply a sum of two such terms. But if the first is much smaller than the second, as for the droplets of a fog, the push is nearly in proportion to the speed. If it is some thousand times as large, as here, the square is a useful approximation.

The quotient of the two scales is a pure number, and [it says which case one is in][^reynolds]. For our paper cases it is several thousand.

[^reynolds]: It is called the *Reynolds number*, $\frac{\varrho\,d\,v}\eta$. For $d = 0.07$ metres, $v = 1.4$ metres per second and air at room temperature it is about $6500$. The constant $C$ depends on it, slowly in this range, and there are ranges in which it jumps.

:::write whole-proof proof | The speed after a certain way, with nothing in front of you
A body falls from rest with $m\,v' = mg - k\,v^2$. Do not calculate $v(t)$. Show that after the way $s$ its speed satisfies
$$v^2 = \frac{mg}k\left(1 - e^{-2ks/m}\right).$$
+++ hint
Let $u = v^2$, and ask for the slope of $u$ along the *way*, not along the time.
+++ hint
$\frac{du}{dt} = 2vv'$ and $\frac{ds}{dt} = v$. Then look at $u - \frac{mg}k$.
+++
For $t > 0$ the speed is positive. So the way grows with the time, and we may regard $u = v^2$ as a function of $s$. Its slope is $\frac{du}{ds} = \frac{2vv'}v = 2v' = 2g - \frac{2k}m\,u$. Put $w = u - \frac{mg}k$. Then $\frac{dw}{ds} = -\frac{2k}m\,w$, so $w\,e^{2ks/m}$ has the slope $0$ and is constant for $s > 0$. When $s$ goes to $0$, $u$ goes to $0$. So the constant is $-\frac{mg}k$, and $u = \frac{mg}k\left(1 - e^{-2ks/m}\right)$.

Why is the speed positive for $t > 0$? At the beginning $v' = g > 0$. If $v$ were $0$ again at some first later time, its slope there could not be positive, but it would be $g$.
:::

## What this rests on

| | |
|---|---|
| **Assumed** | The air stands still. Its push depends on the speed alone and goes with the square. The case does not tilt or wobble, and four in one another have the shape of one. |
| **Follows** | There is a final speed $\sqrt{g\ell}$, which is approached and not reached. Four cases sink in the end twice as fast as one, and lose the race from twice the height by nearly $\tau\log2$, if the heights are large compared with $\ell$. |
| **To be measured** | Who wins, and by how much. Our numbers for the cases are estimates, and we have not made the race. |
| **Ends where** | a body is so small or so slow that the stickiness of the air counts, or so fast that the air is squeezed together. |

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A final speed is a balance. One can find it without solving anything.
- To test a power, change one quantity by a known factor and look for the factor by which another must change.
- Find the length that is hidden in the law. Much shorter, and the air does not matter. Much longer, and only the final speed is left.
- If a law seems to fail a little, first ask what happens at the beginning.
- The air makes a body forget its first speed, but not its head start.
:::

## Problems

:::write rain short | Why rain does not kill
A drop of rain two millimetres thick has a mass of about $4.2$ milligrams. With the usual constant for a ball $k$ is about $1.04\cdot10^{-6}$ kilograms per metre. How fast does it arrive on the ground, if it falls from a cloud at $1000$ metres? How fast would it be without air? Would it make a difference, with air and without, if the cloud were twice as high?
+++ hint
Calculate $\ell$ first.
+++
$\ell = \frac mk$ is about $4$ metres, much less than $1000$. So the speed of the drop is as near to its final speed $\sqrt{g\ell}$ as one can measure, about $6.3$ metres per second. From $2000$ metres it would arrive with the same speed, as far as one could measure. Without air it would be $\sqrt{2gs} = \sqrt{2\cdot9.8\cdot1000} = 140$ metres per second, and from twice the height $\sqrt2$ times as much, about $198$.
:::

:::write up-and-down proof | Longer up or longer down?
A ball is thrown straight up and caught at the height from which it was thrown. The air pushes against the motion, on the way up and on the way down. Show that the ball comes back slower than it left. Does it take longer for the way up or for the way down?
+++ hint
Compare the speeds at one and the same height, going up and coming down.
+++ hint
The air always takes energy away while the ball moves.
+++
The number $\frac m2v^2 + mgx$ has the slope $v\,(mv' + mg)$. Here $mv' + mg$ is the push of the air, which is directed against $v$. So the slope is negative while the ball moves, and the number goes down.

At each height below the highest point the ball is therefore slower on the way down than it was on the way up. This holds for the place at which it is caught, too. As every short piece of the way takes longer when it is covered more slowly, the way down takes longer. We have not used how the push depends on the speed.
:::

:::write sticky short | If the air were only sticky
Suppose that the push is $b\,v$ with a constant $b$. Find the final speed, and $v(t)$ for a body that is let go. Compare the four and the one in the race from the heights $2h$ and $h$. Who wins by this law if $h$ is large, and does the lead grow with $h$?
+++ hint
Look at the difference of $v$ and the final speed.
+++
The final speed is $W = \frac{mg}b$. The difference $w = v - W$ satisfies $w' = -\frac bm\,w$, so $w = -W\,e^{-bt/m}$ and $v = W\left(1 - e^{-bt/m}\right)$.

The way is $W\left(t - \tau\left(1 - e^{-t/\tau}\right)\right)$ with $\tau = \frac mb = \frac Wg$, so nearly $W(t - \tau)$ after some time. The four have $4W$ and $4\tau$. The single one arrives at about $\frac hW + \tau$, the four at about $\frac{2h}{4W} + 4\tau$. So for large $h$ the four are earlier by about $\frac h{2W} - 3\tau$. They win, and their lead grows beyond every bound, by about $\frac1{2W}$ for each unit of $h$. By the law with the square the delay approaches the fixed value $\tau\log2$ instead. So a race from low heights decides little. Compare two races from very different heights, and take the second so high that the two laws predict times which differ by more than your errors.
:::
