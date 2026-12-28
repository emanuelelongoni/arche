---
id: dev.phys.observers.free-fall.below-decks
title: Can one tell below decks whether the ship is moving?
status: draft
commission: the reading "ship" of the inquiry "before-forces" in docs/proposals/levels, written on issue 1636
checks: dev.phys.observers.free-fall.below-decks/checks/
mathematics: dev.phys.observers.free-fall.below-decks/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Shut yourself up with a friend in the largest room below the decks of a big ship, wrote [Galileo in 1632][^ship]. Take flies with you, butterflies, and a bowl of water with small fish in it. Hang up a bucket from which drop after drop falls into a vessel with a narrow neck, standing below. While the ship lies still, watch carefully. The butterflies fly equally fast to all sides, the fish swim wherever they like, all the drops fall into the vessel. Then let the ship move, as fast as you please, if only the motion is steady and does not sway to and fro. *You will not find the smallest change.*

[^ship]: *Read in the original.* The second day of the [*Dialogue on the two chief world systems*](https://it.wikisource.org/wiki/Dialogo_sopra_i_due_massimi_sistemi_del_mondo_tolemaico_e_copernicano/Giornata_seconda), in Italian. The words here are a shortened translation of our own.

Let us take a train instead, at $50$ metres a second. You hold a ball at the height of your shoulder and let go. It needs about half a second to the floor. In this time the train moves $25$ metres. Where does the ball land?

:::write guess line
Where does the ball land, seen from the place on the floor below your hand? And how does its path look to somebody who stands beside the track?
:::

It lands at your feet. Anyone who has dropped a key in a train knows this, and still it is strange. Somebody beside the track sees the ball travel $25$ metres while it falls. Both have seen [the same ball][^two].

[^two]: ![two]
  One ball, photographed at equal intervals of time. On the left from inside the train, on the right from the side of the track. The train is drawn much too slow.

## Two descriptions

What happens at one place at one moment we call an *event*. You describe it by a time $t$ and a place $x$, which is a shift from your seat. Somebody beside the track gives the same event the same time, and another place. If the train moves with the constant velocity $w$, and you passed the other person at the time $0$, the place is $x + tw$.

They may also begin to count the time earlier, and measure from another point. So altogether

$$(t, x) \quad\text{becomes}\quad (t + a,\; x + tw + b)$$

with a number $a$ and two shifts $w$ and $b$. We call this a *steady change of observer*. Doing two of them one after the other is another one, and each can be undone. So they form a group, and we can ask the question that one always asks of a group: [what does it leave alone][^klein]?

[^klein]: This is how one finds out [what may be said about points when none of them is zero](/read/dev.grp.actions.torsor.points-without-origin). There the observers disagreed about the origin. Now they disagree about the motion too.

:::pause
Two lightnings strike at the same moment, one at the front and one at the back of the train. You ate a sandwich at noon and another at one o'clock, both in your seat. About which distance will the person beside the track agree with you, the one between the lightnings or the one between the sandwiches?
+++
The lightnings strike *at the same time*. So both of you find the same distance between them, because $tw$ is the same for both and cancels. The sandwiches were eaten at the same place for you. For the other person there were $180$ kilometres between them. So whether two events *at different times* happened at the same place is not a question about the events. It has no answer until you say who is asking.
:::

Draw the events of a line, [the time upwards and the place to the side][^slant]. A body is a curve in this picture. If it moves uniformly, the curve is a straight line. For the drawing let $a = 0$ and $b = 0$. Then a change of observer slides the horizontal line of the time $t$ sideways by $tw$, the higher the farther, like a pack of cards that is pushed. Straight lines stay straight, but if $w$ is not $0$, upright ones become slanted. Which line stands upright, is a matter of who draws.

[^slant]: ![slant]
  The same three bodies for two observers. Time runs upwards. One body rests for the first observer, another one for the second. The velocity of the third changes: its curve is bent for both.

:::atom phys.observers.galilei | What all steady observers agree on
All observers who are connected by steady changes find the same time between two events, and the same shift between two events that happen at the same time. For two events at different times any shift is right for some observer. A uniform motion with the velocity $v$ becomes one with the velocity $v + w$. So the difference of two velocities is the same for all, and for each uniform motion there is an observer for whom the body rests. The acceleration of a body at an event is the same for all.
:::

A velocity is like [a moment, a place or a temperature on a scale without a zero][^velocities]: two of them have a difference, and none of them is zero in itself. That a velocity *changes*, on the other hand, all steady observers see alike. This is why you spill your coffee when the train brakes, and not when it is fast.

[^velocities]: The velocities form [a torsor](/atom/grp.actions.torsor): one can go from any velocity to any other by adding exactly one $w$, and no velocity is marked as rest.

::live decks

::drills agree

## Something that mathematics cannot know

So far nothing has been said about nature. We have only translated one description into another. What Galileo says is more than that. He says that *things happen according to the same laws* for the person in the train and for the one outside. The same drop, the same fish, the same butterfly. No experiment below decks tells you whether you move.

Mathematics cannot prove this. It could be false. It would be false if the laws were different for one who moves, so that even below decks some experiment came out differently. (That one can move against something, like [the air on the open deck][^deck], is not enough for this.) We take it as an assumption, and we call it the *principle of the ship*. For which observers does it hold? Not for one who turns round in circles, or in a train that brakes. We ask it of the *steady* ones: those for whom [a body that is left alone moves uniformly][^free].

[^deck]: Galileo notes this himself. On the open deck the smoke stays behind, because it goes with the air. That is why he locks you up below, where the air travels with you.

[^free]: Is there such an observer at all? A room on the Earth is nearly one, if we count the pull downwards as something that does not leave bodies alone. The Earth turns, and very careful experiments notice it.

What can one do with such a principle? One might think that it says only what *cannot* be found out. But let us use it for a stone.

## The fall begins again

We let a stone fall. Let $s(t)$ be the way it has fallen after the time $t$, and $v(t)$ its velocity at that moment. A [film without a clock](/read/dev.phys.observers.scale-free.film-without-a-clock) has told us that $s(t)$ should be a power of $t$, but not which one. Now stop the time in thought, at the moment $t$.

Just then a lift goes down past the stone. It does not get faster. It goes at a constant speed all the time, and this speed is exactly $v(t)$. What does a passenger in the lift see? For one moment the stone hangs still in front of the window. And then it begins to fall.

[*It is let go once more*][^lift]. If the principle holds, and the pull is the same here as above, then after the further time $h$ the passenger sees that the stone has fallen by $s(h)$. It is the same fall, from the beginning.

[^lift]: ![lift]
  The stone at equal intervals of time. Beside it a lift with a constant speed, which has the velocity of the stone at the picture marked $2$. From there on the stone moves away from the lift as it moved away from the hand at first.

Meanwhile the lift has gone down by $h\,v(t)$. So from outside the stone has fallen

$$s(t + h) = s(t) + h\,v(t) + s(h) .$$

:::pause
Look at this equation for a while. What happens if one exchanges $t$ and $h$?
+++
On the left nothing changes, and $s(t) + s(h)$ does not change either. So what is left must not change: $h\,v(t) = t\,v(h)$, for all $t$ and $h$. Put $h = 1$: then $v(t) = t\,v(1)$. The velocity is always the same multiple of the time.
:::

The velocity grows in proportion to the time. No measurement has told us so. If the assumption is right, no other fall is possible, because it does not matter whether we first wait $t$ and then $h$ or the other way round. Write $v(t) = 2ct$. Then

$$s(t + h) = s(t) + 2c\,th + s(h),$$

and $c\,t^2$ solves this, because $(t + h)^2 = t^2 + 2th + h^2$. Is there anything else? Let $r(t) = s(t) - c\,t^2$ be what is left over. For it the middle term is gone: $r(t + h) = r(t) + r(h)$. So $r(0) = 0$, and for $t > 0$ and each whole number $n \ge 1$ the number $r(t)$ is $n$ times $r\bigl(\tfrac tn\bigr)$. For a stone that is let go from rest, the way in a very short time, [divided by this time, is very small][^rest], and so $n$ times $r\bigl(\tfrac tn\bigr)$ is as small as we like if $n$ is large. Nothing is left over.

[^rest]: This is what "from rest" means: $\frac{s(h)}h$ tends to $0$ as $h$ does. The same holds for $\frac{r(h)}h$. So $n\,r\bigl(\tfrac tn\bigr) = t \cdot \frac{r(t/n)}{t/n}$ tends to $0$.

:::atom phys.observers.free-fall | A fall that begins again at every moment
Let $s(t)$ and $v(t)$ be defined for $t \ge 0$, with $\frac{s(h)}h \to 0$ for $h \to 0$, and let
$$s(t + h) = s(t) + h\,v(t) + s(h)$$
for all $t, h \ge 0$. Then there is exactly one $c$ with $s(t) = c\,t^2$ and $v(t) = 2ct$ for all $t \ge 0$. Here $s$, $v$ and $c$ may be numbers, or shifts in space.
:::

So this is where the $2$ comes from, and with it the odd numbers $1, 3, 5, 7$. The film had left all powers open. Now only one is left. We did not even need the film: the square came out of the ship, together with the assumption that the pull is the same for the lift as for the hand.

What one still has to measure is the number $c$. The stone gets faster by $g$, about $9.8$ metres per second in every second, and $c$ is half of this, about $4.9$.

::drills again

::live phys-observers/lift

:::recall guess
This was your guess about the ball in the train.
:::

And the path as seen from beside the track? In the train the ball falls by $c\,t^2$. To this the observer outside adds the uniform motion $tw$ to the side. So it goes $tw$ sideways and $c\,t^2$ down. This is a parabola, unless $w$ is $0$. Every throw is a fall, seen by somebody who moves.

::live phys-observers/throw

## What we have asked of nature

The proof was short because we asked for a lot. Let us look at the sentence "it is the same fall" once more. For the passenger in the lift not everything is as it was for the hand that let the stone go. The stone is now nearer to the ground. The ground comes *towards* the passenger, with the speed $v(t)$. And there is a wind from below.

So we have assumed that the pull does not depend on the height, nor on the time, nor on the speed relative to the Earth, and that the air does not matter. That is more than the principle of the ship. The principle speaks of a ship that carries everything along, and the lift does not carry the Earth.

:::pause
A leaf falls in still air, and after a short while its speed is practically constant. Where does the argument with the lift break?
+++
A passenger who goes down with the leaf sees it almost at rest. But for this passenger there is a wind from below that holds the leaf up. At the beginning there was no wind. So what follows is not the first fall over again: the leaf almost stays where it is, in front of the window. The equation is false for it.
:::

For a stone that falls some metres all these assumptions are [very nearly true][^nearly], and that is something one can only find out by looking.

[^nearly]: *Reported.* At the height of $400$ kilometres the pull is about a ninth weaker than on the ground, and over a tower one needs very good instruments to see the difference. At speeds that come near to that of light even the change of observer needs [another formula](/atom/geo.spacetime.velocities).

*Try it.* Put a mark on the ground. Walk over it evenly, at your usual pace, and carry a ball in a hand that you hold still beside you. When the hand is above the mark, open it without a push, and keep on walking. Most people expect the ball to stay behind. Ask a friend to film you from the side with a phone. At $1.2$ metres a second, from the height of $1.2$ metres, the ball falls for about half a second and lands about $60$ centimetres *beyond* the mark, at your side. In the film put one finger on your hand and one on the ball: they stay nearly one above the other.

:::write whole-proof proof | The square, with nothing in front of you
Let $s$ and $v$ be real functions for $t \ge 0$ with $s(t + h) = s(t) + h\,v(t) + s(h)$ for all $t, h \ge 0$, and let $\frac{s(h)}h \to 0$ for $h \to 0$. Prove that $s(t) = s(1)\,t^2$ for all $t \ge 0$. Say in a sentence what the equation means for a falling stone.
+++ hint
Exchange $t$ and $h$.
+++ hint
Subtract the solution that you expect, and show that nothing is left.
+++
Exchanging $t$ and $h$ gives $h\,v(t) = t\,v(h)$. With $h = 1$ we get $v(t) = 2ct$, where $c = \tfrac12v(1)$. Let $r(t) = s(t) - ct^2$. Then $r(t + h) = s(t) + 2cth + s(h) - c(t + h)^2 = r(t) + r(h)$. So $r(0) = 0$, and for $t > 0$ and every whole number $n \ge 1$
$$r(t) = n\,r\bigl(\tfrac tn\bigr) = t \cdot \frac{r(t/n)}{t/n} .$$
Since $\frac{r(h)}h = \frac{s(h)}h - ch$ tends to $0$, the right side tends to $0$ for growing $n$. So $r(t) = 0$ and $s(t) = ct^2$. For $t = 1$ this is $c = s(1)$.

The equation says: for an observer who goes on steadily with the velocity that the stone has at the time $t$, the stone falls from there on as it fell at the beginning.
:::

## What this rests on

| | |
|---|---|
| **Assumed** | All steady observers find the same laws. The pull on the stone is the same at every height, at every time and at every speed. The air does not matter. Time is the same for all. |
| **Follows** | $s(t) = c\,t^2$, and the ways in equal times are as $1, 3, 5, 7$. A throw that does not go straight up or down is a parabola. |
| **Measured** | $c$ is about $4.9$ metres per second, per second. The ball at your feet. |
| **Ends where** | there is air, the fall is very long, or the speeds come near to that of light. |

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Ask of every quantity who measures it, and whether another observer would get the same.
- "At the same place" needs an observer. "How much did the velocity change" does not.
- Go along with the thing you study. What moves for others may rest for you.
- A symmetry is not only a statement about what cannot be seen. It can fix a law.
- If something can be done in two orders with the same result, write down both and compare.
- Keep apart what follows from a change of description and what nature had to agree to.
:::

## Problems

:::write hat short | The hat in the river
A river flows evenly. Someone rows upstream, with a constant speed relative to the water. Under a bridge their hat falls into the water and drifts with it, and they notice it only after ten minutes. They turn at once, row downstream with the same speed relative to the water, and catch the hat one kilometre below the bridge. How fast is the river?
+++ hint
Describe everything from a raft that drifts with the water.
+++
Seen from a raft that drifts with the river, the hat lies still. The rower goes away from it for ten minutes, turns, and comes back with the same speed relative to the water. So the way back takes ten minutes too. In these twenty minutes the river has carried the hat one kilometre. So it flows at three kilometres an hour. How fast the rower is, we do not learn, and we need not know.
:::

:::write two-stones proof | Two stones
From a tower you let one stone fall, and one second later another. Air does not matter. Show that, seen from the first stone, the second one moves uniformly, and find the velocity. Then stand on the ground and throw a ball exactly towards an apple in a tree, and at the same moment the apple falls. Show that ball and apple meet, if the ball is fast enough to get there before the apple reaches the ground.
+++ hint
Subtract the ways, and see what is left of the squares.
+++ hint
How does the ball move, as seen from the apple?
+++
Let $t \ge 1$ be the time in seconds since the first stone was let go. The stones have fallen $ct^2$ and $c(t - 1)^2$. The difference is $c(2t - 1)$, which grows by $2c$ in every second. So the distance grows uniformly. Seen from the first stone, the second one moves upwards at $2c$, about $9.8$ metres per second, as long as both are falling.

Let the ball start at $P$ with the velocity $u$, and the apple at $A$ from rest. After the time $t$ the ball is at $P + tu + t^2c$ and the apple at $A + t^2c$, where $c$ is the same shift downwards for both. Seen from the apple, the ball is at $P - A + tu$. It moves uniformly, on a straight line. As $u$ points from $P$ to $A$, we have $A - P = Tu$ for some $T > 0$, and at the time $T$ they meet.

To one who falls, other falling things look as if nothing pulled at them. Einstein made this remark [the beginning of a new theory of gravity][^einstein].
:::

[^einstein]: *Reported.* In [his long article of 1907](https://einsteinpapers.press.princeton.edu/vol2-trans/) he puts a uniform gravitational field and an accelerated observer on the same footing. This is usually called the principle of equivalence.

:::write braking proof | Below decks in a train that brakes
A train brakes evenly on a straight and level track. A passenger lets a ball fall, and the time $t$ after this the train has the velocity $w + tq$, until the ball lands. Here $q$ is a constant shift against the direction of travel, and not $0$. Show that the passenger too finds the way $s(t) = t^2c'$, with a constant shift $c'$, and that this shift does not point straight down. Does the law $s = t^2c'$ show that the train moves steadily? What would show the difference?
+++ hint
The window beside the passenger has moved by $\tfrac12t^2q$ more than it would have without braking.
+++
From outside the ball is at $tw + t^2c$ after the time $t$, measured from the point where it was let go, and the passenger's hand, which stays fixed in the train, is at $tw + \tfrac12t^2q$. The difference is $t^2(c - \tfrac12q) = t^2c'$ with $c' = c - \tfrac12q$. As $q$ points against the direction of travel, $c'$ points down and a little forwards. If the train loses one metre per second in each second, the ball falls along a line that is tilted by about $6$ degrees.

So the square law holds here too, and for this passenger every fall begins again. It cannot tell a steady train from one that brakes evenly. The direction can, if one knows where straight down is. But a thread with a weight on it that has come to rest for the passenger hangs in the direction of $c'$ as well! Below decks, without a look outside, an even braking and [a slightly tilted and slightly stronger pull][^tilt] are the same.
:::

[^tilt]: ![tilt]
  The pull $c$, what the braking adds, and the sum $c'$. The ball falls along $c'$, and the thread hangs along $c'$. The tilt is drawn about three times too large.
