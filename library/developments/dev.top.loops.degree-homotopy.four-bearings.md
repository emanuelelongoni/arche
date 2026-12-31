---
id: dev.top.loops.degree-homotopy.four-bearings
title: How does one measure the angle along a path?
status: draft
commission: the reading "how-one-measure-angle-along" of the inquiry "loops-first" in docs/proposals/levels
mathematics: dev.top.loops.degree-homotopy.four-bearings/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes: []
---

A boat goes about on the sea and comes home. Four times its direction was noted in the lighthouse, as an angle: $10^\circ$, $130^\circ$, $250^\circ$, $10^\circ$.

"Once around," says one keeper, "$120^\circ$ each time." "Twice around, the other way," says another, "$-240^\circ$ each time." Both agree with the notes. Who is right? The boat never comes to the lighthouse itself.

:::write guess line | More notes?
Would more notes have helped? Is there a number of notes that is enough for every voyage?
:::

## Directions are numbers

Put the lighthouse at $0$, and take the sea as the complex numbers. A direction is a point $z$ of [the circle][^circle] $|z| = 1$. We count angles in full turns, so a quarter of a turn is $\frac14$. The direction with the angle $t$ is
$$e(t) = \cos 2 \pi t + i \sin 2 \pi t.$$
Two rules are all that we need. *Directions multiply as angles add:* $e(s) \, e(t) = e(s + t)$. And $e(t) = 1$ exactly if $t$ is a whole number.

[^circle]: Angles grow counterclockwise here, as usual in mathematics. A compass and the hands of a clock turn the other way.

If the boat is at $z$ at some moment, its direction is $\frac z{|z|}$. The boat does not jump, so $z$ changes continuously with the time. It is never at $0$, so its direction changes continuously too. So a voyage that takes the time from $0$ to $1$ gives a continuous map $\alpha$ from $[0, 1]$ to the circle.

## What is the angle along the way?

:::note
If you have read [why a certain integral takes only whole numbers as values](/read/dev.ana.complex.winding.never-a-half), you have already followed an angle along a wire. New here is the question *how many notes* are enough.
:::

"From each note to the next the boat took the shorter way round." With this rule the first keeper is right. *But what if the boat is fast?* Between two notes the angle may have changed by $-240^\circ$, or by $480^\circ$. The rule does not follow from the notes. It is a guess about the boat.

The question who is right has a meaning only if we say what the angle *along the way* is. It should be a continuous function $\tilde\alpha$ of the time with real values, such that at each time $e(\tilde\alpha(s)) = \alpha(s)$. At the end of the voyage we then read off how much it has grown.

*There is at most one such function, if its first value is given.* For the difference of two of them has only whole numbers as values. It is continuous, so [it is constant](/read/dev.top.connected.intervals.nobody-at-a-border), and at the beginning it is $0$.

*And there is one.* This has to be proved. One cannot choose the angle for all *places* of the sea at once in a continuous way. For suppose that $A(z)$ is such a choice. Then $A(e(s))$ and $A(1) + s$ are both continuous angles along one round, with the same first value. So they are equal, and at the time $1$, when the boat is at $1$ again, this gives $A(1) = A(1) + 1$. But we can choose the angle for all *times*.

If $z \ne -1$ is a direction, there is exactly one angle strictly between $-\frac12$ and $\frac12$ for it. Call it [the short angle][^half] $\ell(z)$. It depends continuously on $z$, as long as $z$ stays away from $-1$.

[^half]: ![short]
  The short angle. For $z = u + iv$ it is $\frac1\pi \arctan \frac v{1 + u}$, because the angle at $-1$ is half of the angle at $0$. At $-1$ itself there is none between $-\frac12$ and $\frac12$, and if one allowed the ends, there would be two.

Now $\alpha$ is [uniformly continuous](/read/dev.top.finite.induction.one-margin-for-all). So there is a number $N$ such that during each stretch of time of the length $\frac1N$ the direction moves by less than $2$, the diameter of the circle. *In so short a time it cannot reach the opposite direction.* Cut the time into $N$ such stretches. During the first one let
$$\tilde\alpha(s) = \tilde\alpha(0) + \ell \Bigl( \frac{\alpha(s)}{\alpha(0)} \Bigr).$$
The quotient is the direction as it is seen from the old one, and it is never $-1$. During the next stretch go on in the same way from the angle that has been reached, and so on. The pieces fit together, and after $N$ steps we are at the end.

:::atom top.loops.path-lifting | The angle along a path
Let $\alpha$ be a continuous map from $[0, 1]$ to the circle, and let $x$ be a number with $e(x) = \alpha(0)$. There is exactly one continuous real function $\tilde\alpha$ on $[0, 1]$ with $\tilde\alpha(0) = x$ and $e(\tilde\alpha(s)) = \alpha(s)$ for all $s$.
:::

The function $\tilde\alpha$ is called a *lift* of $\alpha$.

:::note
![staircase]
The line winds over the circle like a spiral staircase. The voyage takes place below, and its angle climbs above. When the boat is home, the angle may be some floors higher.
:::

For a round trip $\alpha(1) = \alpha(0)$. So $\tilde\alpha(1) - \tilde\alpha(0)$ is a *whole number*. It does not depend on the first value, since another first value moves the whole function by a constant.

:::atom top.loops.degree | The number of turns
This whole number is called the *degree* of the loop $\alpha$. For a continuous map $f$ of the circle to itself, $\deg f$ is the degree of the loop $s \mapsto f(e(s))$. For $f(z) = z^n$ it is $n$. The degree of a product $f(z) g(z)$ is $\deg f + \deg g$.
:::

For a closed way around a point one also says *winding number*: it is the degree of the direction in which one sees the walker from this point.

::drills count-turns

## Back to the lighthouse

Now we can say when the notes are enough. From one note up to the next, with this one included, let the direction never be opposite to the one that was noted first. Then the angle, counted from the last note, begins at $0$ and is never $\frac12$ or $-\frac12$. So it stays between these two, and at the next note [it is the short angle][^sum].

:::atom top.turns.notes | Enough notes
Note a direction $\alpha(s)$ at the times $0 = s_0 < s_1 < \dots < s_N = 1$. If from $s_{k - 1}$ up to and including $s_k$ the direction is never opposite to $\alpha(s_{k - 1})$, for each $k$, then the angle grows in all by the sum of the short angles from note to note.

Without such an assumption, no number of notes is enough: for every round trip there is another one that agrees with it at all the noted times and makes one turn more.
:::

[^sum]: At the end add up all the short angles. This is the calculation of the first keeper, and now it has a reason.

The second part is easy to see. Between the first two notes let the boat hurry once around the lighthouse in addition.

::live top-loops/bearings

:::pause
A boat is never faster than $v$ and never nearer to the lighthouse than $r$, with $v > 0$ and $r > 0$. Give a bound for the time between two notes that makes sure that the short angles are the true ones. Why is it not enough to know $v$?
+++
Push every place of the way [straight in to the circle of radius][^push] $r$. This makes no way longer. To come from a direction to the opposite one, the pushed boat must go at least half of this circle, $\pi r$. This takes at least the time $\frac{\pi r}v$. So notes at intervals shorter than $\frac{\pi r}v$ are enough. (A boat with $v = 0$ rests, and any notes will do.) If only $v > 0$ is known, the boat might be very near to the lighthouse, and there a slow boat goes round quickly.
:::

[^push]: Each point outside a disc is moved to the nearest point of the disc. This does not make the distance of any two points greater. For let $u$ and $w$ be their directions and $a, b \ge r$ their distances from the lighthouse. Then $|au - bw|^2 = (a - b)^2 + ab \, |u - w|^2 \ge r^2 |u - w|^2 = |ru - rw|^2$. The length of a way is measured by polygons with corners on it, so it does not grow either.

So no finite list of notes is enough for *all* voyages. But for each *single* voyage there is a length such that notes at all shorter intervals give the true number of turns. The number of notes alone promises nothing. Take a voyage of an hour on which the direction from the lighthouse to the boat turns counterclockwise at a constant rate, one turn in the hour. All notes except the last may be taken in the first minute, in which the direction makes at most $\frac1{60}$ of a turn. The last note shows the first direction again, so the last short angle cancels all the others, and the sum is $0$ and not $1$.

:::recall guess
This was your guess about more notes. Which of the two sentences did you have in mind?
:::

## A loop that is deformed

Now [bend the whole voyage a little](/read/dev.top.mapping.never-opposite.cord-over-a-pond), and then a little more. For each $t$ from $0$ to $1$ let there be a round trip, with the direction $H(s, t)$ at the time $s$, and let $H$ be continuous on the whole square. We call this [a *homotopy*][^free] from the first round trip to the last. Can the number of turns change on the way?

[^free]: The beginning of the round trip may move during the deformation. Only at each single $t$ the beginning and the end must agree.

Follow the angle on the square as we did on the interval. From one corner walk straight to each point $(s, t)$, always in the same number $N$ of steps. If $N$ is large enough, no step reaches the opposite direction, for all points of the square at once. The angle at the point is an angle at the corner plus $N$ short angles, and each of these depends continuously on the point. So there is *one continuous angle $\tilde H$ on the whole square*.

:::pause
What is $\tilde H(1, t) - \tilde H(0, t)$, and why does it not depend on $t$?
+++
It is the number of turns of the round trip with the number $t$. So it is a whole number. It is also continuous in $t$. A continuous function with only whole numbers as values is constant on an interval.
:::

*A whole number cannot change little by little.* So round trips that can be deformed into each other have the same number of turns. And this number is the only obstacle: if two round trips turn equally often, one can be deformed into the other.

:::atom top.loops.degree-homotopy | What the number of turns decides
Two continuous maps of the circle to itself can be deformed into each other if and only if they have the same degree.
:::

For let $\tilde f$ and $\tilde g$ be the angles along $f$ and $g$, and let both grow by the same number $n$. Take the averages [$(1 - t) \tilde f + t \tilde g$][^ends]. They too grow by $n$. So for each $t$ the map with this angle has the same direction at the beginning and at the end. It is a map of the circle, and it changes continuously from $f$ to $g$.

[^ends]: A continuous function on $[0, 1]$ with equal values at both ends [is a continuous function on the circle](/read/dev.top.built.quotient-map.the-superfluous-point). The same holds here for each $t$ and for all together.

::drills deform-or-not

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- The angle along a path is a continuous function of time. One finds it in steps so short that the direction has no time to reach the opposite one.
- After a round trip the angle has grown by a whole number, the number of turns.
- Notes are enough if from each note up to and including the next one the direction is never opposite to that note. For each single voyage this holds as soon as the notes are close enough together. No finite list of times is enough for all voyages.
- During a deformation the number of turns does not change, because it is a whole number and continuous.
- Two maps of the circle can be deformed into each other exactly if they turn equally often.
:::

## Problems

:::write clock proof | The hands of a clock
At 0 o'clock the hour hand and the minute hand both point to the 12. In 12 hours the hour hand goes round once, and the minute hand 12 times, each with a constant speed.

(a) How often do both point in the same direction from 0 o'clock to 12 o'clock, if the end is not counted?

(b) Now two children move the hands for 12 hours, forwards and backwards, but continuously. At the beginning and at the end both hands point to the 12. In all, the hour hand has made one round forwards and the minute hand twelve. Show that the hands have pointed in the same direction at 11 different times at least, the end not counted.

(c) To the clock of (a) add a second hand, which also points to the 12 at 0 o'clock and makes 720 rounds in 12 hours with a constant speed, in the usual sense. When do all three hands point in the same direction?
+++ hint
Look at the difference of the two angles. At which values do the hands meet?
+++
Let the time run from $0$ to $1$ in the 12 hours, and count angles in the sense of the hands.

(a) The angles are $s$ and $12 s$. The directions agree if $11 s$ is a whole number, so at $s = 0, \frac1{11}, \dots, \frac{10}{11}$. These are 11 times.

(b) Let $h$ and $m$ be the angles along the way, both $0$ at the beginning. Then $h(1) = 1$ and $m(1) = 12$. The function $m - h$ is continuous, $0$ at the beginning and $11$ at the end. So it takes each of the values $0, 1, \dots, 10$ at some time, and these eleven times are different and before the end. At each of them the difference of the angles is a whole number, and the hands agree.

(c) By (a) we need $s = \frac k{11}$ with a whole number $k$ from $0$ to $11$. The second hand has the angle $720 s$. It agrees with the hour hand if $719 s = \frac{719 k}{11}$ is a whole number. As $719 = 65 \cdot 11 + 4$ and $11$ is prime, $11$ must divide $k$. So the three hands meet only at 0 o'clock and at 12 o'clock.
:::

The idea of (b) works for any two maps of the circle.

:::atom top.turns.coincidences | Meetings
If $f$ and $g$ are continuous maps of the circle to itself, there are at least $|\deg f - \deg g|$ points $z$ with $f(z) = g(z)$.
:::

For exchange the maps if necessary, so that $d = \deg f - \deg g \ge 0$. Follow the angles of $f(e(s))$ and of $g(e(s))$. Their difference is continuous and goes from some number $a$ to $a + d$. There are $d$ integers $k$ with $a \le k < a + d$, and the difference takes each of them at a time before $1$. These times are different, so the points $e(s)$ are different, and at each of them the two maps agree.

:::write memory proof | From memory
Let $\alpha$ be a continuous map from $[0, 1]$ to the circle, and $e(x) = \alpha(0)$. Prove that there is exactly one continuous real function $\tilde\alpha$ with $\tilde\alpha(0) = x$ and $e(\tilde\alpha(s)) = \alpha(s)$ for all $s$. You may use uniform continuity, and the function $\ell$ that gives each $z \ne -1$ of the circle its angle between $-\frac12$ and $\frac12$ continuously.
+++ hint
Choose $N$ such that within the time $\frac1N$ the direction never becomes opposite.
+++
*At most one.* The difference of two such functions is continuous, and $e$ of it is $1$. So its values are whole numbers. On an interval it is constant, and at $0$ it is $0$.

*At least one.* As $\alpha$ is uniformly continuous, there is $N$ with $|\alpha(s) - \alpha(s')| < 2$ whenever $|s - s'| \le \frac1N$. Then $\alpha(s) \ne -\alpha(s')$, so the quotient is not $-1$. Let $\tilde\alpha(0) = x$. If $\tilde\alpha$ is defined up to $s_0 = \frac{k - 1}N$, let $\tilde\alpha(s) = \tilde\alpha(s_0) + \ell \bigl( \frac{\alpha(s)}{\alpha(s_0)} \bigr)$ for $s_0 \le s \le \frac kN$. At $s_0$ this agrees with the old value, since $\ell(1) = 0$. It is continuous, and $e(\tilde\alpha(s)) = \alpha(s_0) \cdot \frac{\alpha(s)}{\alpha(s_0)} = \alpha(s)$. After $N$ steps $\tilde\alpha$ is defined on $[0, 1]$.
:::

:::write composition proof | One map after another
Let $f$ and $g$ be continuous maps of the circle to itself.

(a) Show that $\deg(f \circ g) = \deg f \cdot \deg g$. First deform both maps into powers.

(b) Show that a homeomorphism of the circle to itself has degree $1$ or $-1$.

(c) Suppose that $f(z) \ne z$ for all $z$. Show that $\deg f = 1$. Does every map of degree $1$ have no fixed point?
+++ hint
For (c) look at the quotient $\frac{f(z)}z$. It never has the value $1$.
+++
(a) Let $m = \deg f$ and $n = \deg g$. There are homotopies $F$ from $f$ to $z \mapsto z^m$ and $G$ from $g$ to $z \mapsto z^n$. Then $(z, t) \mapsto F(G(z, t), t)$ is a homotopy from $f \circ g$ to $z \mapsto (z^n)^m = z^{mn}$. The degree does not change, so it is $mn$.

(b) If $g$ is the inverse of $f$, then $\deg f \cdot \deg g = \deg(f \circ g) = 1$. A product of two whole numbers is $1$ only if both are $1$ or both are $-1$.

(c) Let $q(z) = \frac{f(z)}z$. An angle along $q$ is never a whole number. So it stays between two neighbouring whole numbers, and it cannot grow by $1$ or more. So $\deg q = 0$. As $f(z) = z \, q(z)$, we have $\deg f = 1 + 0$. The converse is false: the identity has degree $1$, and all its points are fixed.
:::
