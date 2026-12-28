---
id: dev.ana.rates.push.breath-and-hammer
title: How can a breath move a hammer?
status: draft
commission: the reading "what-push-in-time" of the inquiry "first-equations" in docs/proposals/levels, written on issue 1636
mathematics: dev.ana.rates.push.breath-and-hammer/mathematics.yaml
assumes: []
raised: 2026-12-28
mathematics-changed: yes
---

Hang a heavy hammer on a long string and blow at it. It hardly moves. Now go on blowing, always when it swings away from you, and wait when it comes back. After a while it swings so far that you have to step aside. You have not blown any harder.

Galileo describes [this game with a pendulum][^galileo], and tells of a bell that one man alone had rung, a pull at a time. When four or six men then seized the rope to stop it, it lifted them off the ground.

[^galileo]: *Dialogues Concerning Two New Sciences*, 1638, translated by H. Crew and A. de Salvio, 1914, pages 97 and 98. Salviati speaks of the pendulum, and Sagredo of the bell that he saw as a boy.

:::write guess line
Suppose that one puff alone makes the hammer swing a millimetre to each side. How far could it swing after a minute, if one swing to and fro takes two seconds? What would you have to do for that?
:::

## Puffs are arrows

For small swings the hammer is pulled back nearly in proportion to its distance $x$ from the middle,

$$x'' = -\omega_0^2\,x ,$$

and then [it moves like the shadow of a turning arrow](/read/dev.ana.rates.swing.the-shadow-of-a-wheel). The first part of the arrow is the place, the second one the velocity divided by $\omega_0$. One turn takes the time $T = \frac{2\pi}{\omega_0}$, and the length of the arrow is the width of the swing.

What does a short puff do? In the instant of the puff the hammer hardly changes its place, but its velocity gets larger by some amount $u$. So [the arrow gets a small addition][^puff], always of the same length $r = \frac u{\omega_0}$ and always in the same direction, that of the velocity. How much the width grows depends on where the arrow points at that moment.

[^puff]: ![puff]
  The same small addition three times. It makes the arrow longer, leaves its length nearly as it was, or makes it shorter.

:::pause
When does a puff help most? When does it do harm? Where is the hammer then?
+++
It helps most when the arrow already points in the direction of the addition. Then the place is $0$ and the velocity is greatest: the hammer goes through the middle, away from you. It does most harm half a turn later, when the hammer goes through the middle towards you. At the turning points the arrow stands at a right angle to the addition, and a small puff changes the width hardly at all.
:::

So let the first puff hit the hammer at rest, and let each further one come exactly one full turn later. All the additions lie in one line, and after $n$ puffs the width is $n\,r$. In a minute there are thirty puffs, and from one millimetre come thirty.

And if one blows in another rhythm? To see this, turn your head with the arrow. Then the old arrows stand still, and each new addition is turned against the one before it [by the same angle][^polygon]. The additions form a chain. If the angle is a full turn, or $0$, the chain is straight. For every other angle it bends round, and the ends of all its links lie on one circle, however long one goes on blowing.

[^polygon]: ![polygon]
  Twelve puffs, each a tenth of a turn too late. After ten of them the chain is closed, and the hammer is at rest again.

::live ana-rates/own-puffs

:::pause
Somebody blows twice in each full turn, at equal intervals, always equally hard and always in the same direction. What happens?
+++
The second puff finds the hammer half a turn later, coming back through the middle with the same speed. It stops it. After each pair of puffs the hammer is at rest again. To blow twice as often does not help. It undoes everything.
:::

::drills taps

## A push that never stops

Many pushes in nature do not come in puffs. They go up and down in one wave: an engine that shakes, a tide, a tone that meets a glass. So let the push for each unit of mass be $\cos\omega t$, in suitable units, and let the thing be at rest at the beginning:

$$x'' + \omega_0^2\,x = \cos\omega t, \qquad x(0) = x'(0) = 0 .$$

Now there are two rhythms, $\omega_0$ of the thing and $\omega$ of the push. Which one wins?

Try whether the thing can simply go along with the push, $x = C\cos\omega t$. Inserted, this gives $C\,(\omega_0^2 - \omega^2) = 1$. So it can, if the two rhythms are different. But this motion does not begin at rest. A free swing must be taken away, and what is left is

$$x = \frac{\cos\omega t - \cos\omega_0t}{\omega_0^2 - \omega^2} .$$

Neither rhythm wins. Both stay in the motion, and if they are nearly equal, [the thing swells and fades in turn][^beats]. For a while the push helps, then the two are out of step, and it hinders.

[^beats]: ![beats]
  $\omega$ is a tenth larger than $\omega_0$. The dashed line is the limit between which the swing goes to and fro.

:::pause
Write the difference of the two cosines as a product. How long does it take from rest through the first swelling back to rest, or nearly so?
+++
$\cos\omega t - \cos\omega_0t = 2\,\sin\frac{(\omega_0 - \omega)\,t}2\,\sin\frac{(\omega_0 + \omega)\,t}2$. The first sine is slow. It is $0$ again when $\frac{|\omega_0 - \omega|\,t}2 = \pi$, so after the time $\frac{2\pi}{|\omega_0 - \omega|}$. The nearer the rhythms, the longer the swelling lasts, and the higher it gets.
:::

What if they are equal? Then the formula says $\frac00$. Hold the time $t$ fast and let $\omega$ go to $\omega_0$. The slow sine divided by $\omega_0 - \omega$ tends to $\frac t2$, and one gets

$$x = \frac{t\,\sin\omega_0t}{2\,\omega_0} .$$

The first swelling never ends.

:::atom ana.rates.push | A push in time
Let $\omega_0, \omega > 0$, and let $x'' + \omega_0^2\,x = \cos\omega t$ with $x(0) = x'(0) = 0$. If $\omega \ne \omega_0$, then $|x(t)|$ is never larger than $\frac2{|\omega_0^2 - \omega^2|}$. If $\omega = \omega_0$, then $x(t) = \frac{t\sin\omega_0t}{2\omega_0}$, and the swings grow beyond every bound, in proportion to the time.
:::

[That a limit of motions is again a motion][^insert] is a guess here, until one inserts it.

[^insert]: Here $x'' = \cos\omega_0t - \frac{\omega_0t}2\sin\omega_0t = \cos\omega_0t - \omega_0^2x$, and place and velocity are $0$ at the beginning. There is only one such motion, because [place and velocity fix it](/atom/ana.rates.swing).

## What friction leaves

No hammer swings beyond every bound. The string may break, or the swings get so wide that the pull is no longer in proportion. But mostly something else comes first: some of the motion is lost in each swing.

Let the loss be a force in proportion to the velocity. Then

$$x'' + 2c\,x' + \omega_0^2\,x = \cos\omega t$$

with a constant $c > 0$. If the push is taken away and $c < \omega_0$, the swings die out like $e^{-ct}$. So the thing [forgets its beginning](/read/dev.ana.rates.memory.cellar-in-october), and after some time only that motion is left which the push keeps up. It has the rhythm of the push. How wide is it, and how late?

Two unknown numbers, and one trick to find both. Replace the shadow by the arrow itself. The push is the shadow of $e^{i\omega t}$, which turns, and we look for an answer that turns with it, $z = A\,e^{i\omega t}$ with a complex number $A$. To differentiate means to multiply by $i\omega$. So

$$\left(-\omega^2 + 2ic\,\omega + \omega_0^2\right)A = 1 .$$

The equation for motions has become a division. The length $R$ of $A$ is the width. Its angle is $-\delta$, the delay with a minus sign.

:::atom ana.rates.push-damped | What friction leaves of a push
Let $c, \omega_0, \omega > 0$, and let
$$R\,e^{-i\delta} = \frac1{\omega_0^2 - \omega^2 + 2ic\,\omega}, \qquad R > 0, \quad 0 < \delta < \pi .$$
Every solution of $x'' + 2c\,x' + \omega_0^2\,x = \cos\omega t$ approaches $R\cos(\omega t - \delta)$. If $2c^2 < \omega_0^2$, then $R$ is largest for $\omega = \sqrt{\omega_0^2 - 2c^2}$. If $2c^2 \ge \omega_0^2$, there is no peak, and $R$ gets smaller as $\omega > 0$ grows.
:::

::live ana-rates/own-push

:::pause
Let the push have exactly the rhythm of the thing, $\omega = \omega_0$. How wide is the swing that remains, and how late is it? What does the delay mean for the push and the velocity?
+++
$R\,e^{-i\delta} = \frac1{2ic\,\omega_0}$, so $R = \frac1{2c\,\omega_0}$, and $\delta$ is a right angle. The thing is late by a quarter of a period: $x = R\sin\omega_0t$. Its velocity is $\omega_0R\cos\omega_0t$, exactly in step with the push $\cos\omega_0t$. So the push always acts in the direction of the motion and never against it. That is your breath, always blown when the hammer goes away.
:::

With little friction the swing in the rhythm of the thing is large. In the quotient $\frac1{2c\,\omega_0}$ the friction stands below. So one can turn the question round, and [find the friction from the width][^friction].

[^friction]: If the push for each unit of mass is $f\cos\omega_0t$, everything is multiplied by $f$, and $c = \frac f{2R\,\omega_0}$. One has to know the strength $f$ and the rhythm as well.

::drills friction

## Back to the hammer

:::recall guess
This was your guess.
:::

With puffs and friction the sum is a geometric series. Let the free swing lose a fixed part in each full turn, so that the factor $q < 1$ is left. If each puff comes [a full turn after the last one][^turn], the additions still lie in one line, but the older ones have shrunk. After $n$ puffs of the length $r$ the width, counted from the last puff, is

$$r\,(1 + q + \cdots + q^{n-1}) = r\,\frac{1 - q^n}{1 - q} .$$

[^turn]: With friction a full turn takes a little longer than without, $\frac{2\pi}{\sqrt{\omega_0^2 - c^2}}$ with $c < \omega_0$. The widths are here the lengths of the arrow just after the last puff, whose second part is now the velocity at $x = 0$ divided by $\sqrt{\omega_0^2 - c^2}$.

Suppose that the hammer, left alone, loses half of its width in two minutes. With two seconds for a full turn that is sixty turns, so $q = 2^{-1/60}$. After a minute, with thirty puffs, the sum is about $25.5$ instead of $30$. In the long run it approaches $\frac r{1 - q}$, about $87$ times one puff. Then each puff only brings back what has been lost since the one before.

:::note
*Try it.* First blow once at the hammer at rest, and measure how far it goes. Then blow thirty times, each time as it passes the middle away from you, and measure again. Count how many swings it takes, left alone, until it goes half as far. From these numbers you can calculate your thirty puffs. No two puffs are alike, so expect only a rough agreement. This has not been tried here, and no width is promised.
:::

:::write whole-proof proof | In step, with nothing in front of you
Let $\omega_0 > 0$. Find a motion with $x'' + \omega_0^2\,x = \cos\omega_0t$ and $x(0) = x'(0) = 0$. Show that there is no other, and that it is not bounded.
+++ hint
Try $x = B\,t\sin\omega_0t$.
+++ hint
For two motions with the same beginning, which sum of squares stays the same for the difference?
+++
For $x = B\,t\sin\omega_0t$ we have $x' = B\sin\omega_0t + B\,\omega_0t\cos\omega_0t$ and $x'' = 2B\,\omega_0\cos\omega_0t - \omega_0^2x$. So $x'' + \omega_0^2x = 2B\,\omega_0\cos\omega_0t$, and $B = \frac1{2\omega_0}$ is right. Place and velocity are $0$ at the time $0$.

If $y$ is another one, then $d = y - x$ satisfies $d'' = -\omega_0^2d$ and $d(0) = d'(0) = 0$. The number $(d')^2 + \omega_0^2d^2$ has the slope $2d'(d'' + \omega_0^2d) = 0$. It is $0$ at the beginning, so always, and $d = 0$.

At the times $t$ with $\omega_0t = \frac\pi2 + 2\pi k$, $k = 0, 1, 2, \dots$, the sine is $1$ and $x = \frac t{2\omega_0}$. This is larger than any bound for large $k$.
:::

## What is assumed, and what follows

| | |
|---|---|
| **Assumed** | The pull back is in proportion to the distance, and the friction, if there is any, in proportion to the velocity. A puff is so short that the place does not change during it. |
| **Follows** | Equal puffs, one in each full turn, add up without friction in proportion to their number. A push in one wave keeps the swing from rest bounded without friction, except in the thing's own rhythm. With friction a swing in the rhythm of the push remains, and its width and delay are one complex number. |
| **To be measured** | How far your hammer swings after thirty puffs, and how many swings it needs to lose half its width. |
| **Ends where** | the swings get wide, or the friction is dry. A thing that rubs on a dry ground can stop in many places, and a weak push does not move it at all. |

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Small pushes add up if each one meets the motion in the same phase.
- Think of each push as an arrow. In the wrong rhythm the arrows run round in a circle.
- Near its own rhythm a thing swells and fades. The nearer, the longer and the higher.
- For a push in one wave replace the shadow by the arrow. To differentiate is then to multiply, and a law of motion is a division.
- In its own rhythm only friction limits the swing, so the width tells the friction, if one knows the strength of the push and the rhythm.
:::

## Problems

:::write swell short | Listen to two rhythms
A swing without friction is pushed from rest by a wave whose rhythm is a little slower than its own. It swells, fades, and is nearly at rest again after $40$ seconds, for the first time. Its own full turn takes $2$ seconds. How long does a full turn of the push take?
+++ hint
$\frac{2\pi}{|\omega_0 - \omega|} = 40$.
+++
Divide by $2\pi$: the numbers of full turns in one second differ by $\frac1{40}$. The thing makes $\frac12$ turn in a second, the push $\frac12 - \frac1{40} = \frac{19}{40}$. So its full turn takes $\frac{40}{19}$ seconds, about $2.1$. In $40$ seconds the swing makes $20$ turns and the push $19$. They have come into step again.
:::

:::write glass proof | No peak at all
Let $c, \omega_0 > 0$. Show that for a constant push, $x'' + 2c\,x' + \omega_0^2\,x = 1$, every motion approaches $\frac1{\omega_0^2}$. Then show that if $2c^2 \ge \omega_0^2$, a push $\cos\omega t$ with $\omega > 0$ always leaves a narrower swing than this.
+++ hint
You may use that every solution with the right side $0$ dies out.
+++ hint
$\frac1{R^2} = (\omega_0^2 - \omega^2)^2 + 4c^2\omega^2$. Multiply out.
+++
The constant $\frac1{\omega_0^2}$ is a solution. The difference of another one to it solves the equation with the right side $0$ and dies out.

$\frac1{R^2} = \omega_0^4 + \omega^4 + (4c^2 - 2\omega_0^2)\,\omega^2$. If $2c^2 \ge \omega_0^2$, the bracket is not negative, so $\frac1{R^2} > \omega_0^4$ for $\omega > 0$, and $R < \frac1{\omega_0^2}$.
:::

::problem x.ana.rates.taps
