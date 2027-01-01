---
id: dev.ana.exp.circle.no-circle-inside
title: How are sine and cosine found without drawing?
status: draft
commission: the reading "how-sine-without-drawing" of the inquiry "growing" in docs/proposals/levels
mathematics: dev.ana.exp.circle.no-circle-inside/mathematics.yaml
assumes: [dev.set.complex.turn.three-squares, dev.ana.deriv.sign.under-your-feet]
raised: 2027-01-01
mathematics-changed: yes
---

Type $\sin20°$ into a calculator. It answers at once: $0.3420201\ldots$

At school the sine was a length in a drawing. One draws a circle with the radius $1$, measures an angle of twenty degrees, and looks how high the point lies. But there is no small circle in the calculator, no ruler and nobody who looks.

:::write guess line
What does it do? And how much work do you think it is to find six digits of $\sin20°$ by hand, without a drawing? Guess.
:::

## A point that runs

A drawing stands still. Let us set it in motion. A point runs round the circle with the radius $1$, to the left (against the clock), always with the speed $1$. At the time $0$ it is at $(1,0)$. At the time $t$ it has covered an arc of the length $t$.

So the time is an angle, if one measures angles by the length of the arc. A whole turn is not $360$ then but $2\pi$, the length of the circle, and a right angle is $\frac\pi2$. At the time $t$ the point is at the place $(\cos t,\sin t)$.

In which direction does it run? [At a right angle to its radius.][^velocity] And its speed is $1$. So its velocity is its own place, turned by a quarter to the left.

[^velocity]: ![velocity]
  The place and the velocity. The velocity is the place after a quarter turn.

:::pause
The quarter turn takes $(x,y)$ to $(-y,x)$. What does this say about the slopes of $\cos$ and $\sin$? (We write $f'$ for the slope of a function $f$.)
+++
The place is $(\cos t,\sin t)$. So the velocity is $(-\sin t,\cos t)$. But the coordinates of the velocity are the slopes of the coordinates of the place. So
$$\cos'=-\sin,\qquad\sin'=\cos .$$
:::

This is why mathematicians measure angles in this way. With degrees the point would need $360$ units of time for the circle, its speed would be $\frac{2\pi}{360}$, and this factor would stand in every slope.

## Two sums

Now we know at every moment how the cosine and the sine change, and we know that they begin with $1$ and $0$. That is enough to calculate them. We need [only one fact on slopes](/read/dev.ana.deriv.sign.under-your-feet): if a function begins at $0$ with the value $0$ and its slope is not negative for $t\ge0$, then it does not become negative there.

Begin with something harmless: $\cos t\le1$. So the function $t-\sin t$ has the slope $1-\cos t\ge0$. Hence
$$\sin t\le t\quad\text{for }t\ge0 .$$

:::pause
Now look at $\cos t-1+\frac{t^2}2$. What is its slope? What do you get? And what comes after that?
+++
Its slope is $-\sin t+t\ge0$, and at $0$ it is $0$. So $\cos t\ge1-\frac{t^2}2$.

Next, $\sin t-t+\frac{t^3}6$ has the slope $\cos t-1+\frac{t^2}2\ge0$. So $\sin t\ge t-\frac{t^3}6$.

In the same way one goes on: $\cos t\le1-\frac{t^2}2+\frac{t^4}{24}$, then $\sin t\le t-\frac{t^3}6+\frac{t^5}{120}$, and so on for ever.
:::

Each bound gives the next one. The sine is caught between two sums, once from above and once from below. Two neighbouring bounds differ by one term, $\frac{t^n}{n!}$ with $n!=1\cdot2\cdots n$, and [this term tends to $0$][^small], however large $t$ is. So the sums lead to the sine itself.

[^small]: From some $n$ on, each new factor $\frac tn$ is less than $\frac12$. The [polynomials of Taylor](/read/dev.ana.deriv.taylor.wandering-centre) follow many functions in this way, but not all.

$$\begin{aligned}\cos t&=1-\frac{t^2}{2!}+\frac{t^4}{4!}-\cdots\\\sin t&=t-\frac{t^3}{3!}+\frac{t^5}{5!}-\cdots\end{aligned}$$

For negative $t$ both formulas hold as well, because the cosine stays the same and the sine changes its sign, on both sides.

::live ana-exp/path

## Twenty degrees

Twenty degrees are a ninth of two right angles. So $t=\frac\pi9=0.34906585\ldots$

:::pause
Calculate $t-\frac{t^3}6+\frac{t^5}{120}$ with $\frac{t^3}6\approx0.00708877$ and $\frac{t^5}{120}\approx0.00004319$. Between which two numbers does $\sin20°$ lie? Use the next term $\frac{t^7}{5040}<0.00000013$.
+++
$0.34906585-0.00708877+0.00004319=0.34202027$. Three numbers were rounded, each by at most half a unit of the eighth digit. So the exact sum of the three terms differs from this by at most $0.000000015$. The exact sum is an upper bound for $\sin20°$, and the next bound is lower by less than $0.00000013$. So $\sin20°$ lies between $0.3420201$ and $0.3420203$.
:::

*Three terms, and six digits are right.* That is what the calculator does, or [something like it][^cordic]. Nowhere does it need a circle.

[^cordic]: Modern machines use polynomials with slightly other coefficients, which spread the error evenly over an interval. Simple pocket calculators often put the angle together from fixed small turns.

:::atom ana.exp.eg-twenty-degrees | The sine of twenty degrees
With $t=\frac\pi9$ the sum of the first three terms is $0.34202027$, rounded. The exact sum is too large by less than the size of the fourth term, and so $0.3420201<\sin20°<0.3420203$.
:::

:::recall guess
Three terms are enough. One needs a dozen multiplications and divisions, and the number $\pi$. Where that comes from is still open.
:::

::drills digits

## Throw the drawing away

All this rests on the picture of a running point. The picture uses the length of an arc, and a point that has such a length at every time. What *is* the length of an arc? And where does one get $\pi$ from?

There is a way out that at first looks like a trick. Forget the circle. *Define* two functions by the sums,
$$\begin{aligned}C(t)&=1-\frac{t^2}{2!}+\frac{t^4}{4!}-\cdots\\S(t)&=t-\frac{t^3}{3!}+\frac{t^5}{5!}-\cdots\end{aligned}$$
Now we know nothing of triangles and angles. We have only the sums.

:::pause
Take the slopes term by term, [which is allowed here][^term]. What do you get for $C'$ and $S'$? And what is the slope of $C^2+S^2$?
+++
$C'=0-t+\frac{t^3}{3!}-\cdots=-S$, and $S'=1-\frac{t^2}{2!}+\cdots=C$. So
$$(C^2+S^2)'=2C\cdot(-S)+2S\cdot C=0 .$$
So $C^2+S^2$ is constant. At $0$ it is $1$.
:::

[^term]: $C(t)$ and $S(t)$ are the real and the imaginary part of the [exponential series](/read/dev.ana.exp.powers.lilies-at-noon) at $it$, and for this series the slope was found there.

*The circle is back.* For all $t$ the point $(C(t),S(t))$ lies on the circle with the radius $1$, although we have spoken of no circle. And its velocity $(-S,C)$ has the length $1$. So it runs with the speed $1$, and it can never stop.

:::write addition proof | The formulas for a sum, without angles
Let $s$ be fixed. Show that $C(s+t)=C(s)C(t)-S(s)S(t)$ and $S(s+t)=S(s)C(t)+C(s)S(t)$ for all $t$. Use only $C'=-S$, $S'=C$, $C(0)=1$ and $S(0)=0$.
+++ hint
Call the differences of the left and the right sides $f(t)$ and $g(t)$. What are $f'$ and $g'$? What is the slope of $f^2+g^2$?
+++
Put $f(t)=C(s+t)-C(s)C(t)+S(s)S(t)$ and $g(t)=S(s+t)-S(s)C(t)-C(s)S(t)$. Then
$$\begin{aligned}f'(t)&=-S(s+t)+C(s)S(t)+S(s)C(t)\\&=-g(t),\\g'(t)&=C(s+t)+S(s)S(t)-C(s)C(t)\\&=f(t) .\end{aligned}$$
So $(f^2+g^2)'=-2fg+2gf=0$, and $f^2+g^2$ is constant. At $t=0$ we have $f(0)=C(s)-C(s)=0$ and $g(0)=S(s)-S(s)=0$. So $f^2+g^2=0$ for all $t$, and both functions are $0$.
:::

This proof shows more than it says: *there is only one pair of functions that begins with $1$ and $0$ and obeys the two laws for the slopes.* If somebody has made a cosine and a sine in some other way and knows their slopes, they are these.

## What is π?

Does the point run round the circle, or does it turn back somewhere? For small $t>0$ the sum $S(t)$ is positive. So $C$ falls, because $C'=-S$. When does it reach $0$?

:::pause
Show that $C(2)<0$ and that $S(t)>0$ for $0<t\le2$. What follows?
+++
$C(2)=1-2+\frac{16}{24}-\frac{64}{720}+\cdots$. The first three terms give $-\frac13$. After that put the terms in pairs: $-\frac{2^6}{6!}+\frac{2^8}{8!}$ is negative, because the second one is smaller, and so on with the next pairs. So $C(2)<-\frac13$.

$S(t)=\left(t-\frac{t^3}6\right)+\left(\frac{t^5}{120}-\frac{t^7}{5040}\right)+\cdots$, and for $0<t\le2$ every bracket is positive, for example $t\left(1-\frac{t^2}6\right)$ with $t^2\le4$.

So $C$ falls all the way from $1$ at the time $0$ to a negative value at the time $2$. [It is $0$ exactly once on the way](/read/dev.ana.cont.universal-chord.kilometre-nobody-ran).
:::

This time is called $\frac\pi2$. *This is a definition of $\pi$ without any drawing.* At this moment $C=0$, so $S^2=1$, and since $S$ is positive, the point stands at $(0,1)$. It has made a quarter of the round, with the speed $1$. So a quarter of the circle has the length $\frac\pi2$, and the whole circle has the length $2\pi$, as it should be.

And then? The formulas for a sum give $C\!\left(t+\frac\pi2\right)=-S(t)$ and $S\!\left(t+\frac\pi2\right)=C(t)$. The next quarter of the way is the first one, turned by a right angle. After four of them the point is at $(1,0)$, and everything repeats.

But how large *is* this number $\pi$? The zero lies near $1.5$, for there the sum gives $C(1.5)=0.0707372\ldots$ Near the top of the circle the point runs almost straight to the left, with the speed $1$, and $C$ says how far it still is from the upright axis. This is nearly the length of the arc that is left. So add what is missing: $1.5+0.0707372=1.5707372$.

:::pause
Let $\delta=\frac\pi2-t$ be the error of a number $t$ a little below $\frac\pi2$. Show that the better number $t+C(t)$ is still too small, but by at most $\frac{\delta^3}6$. What do you get if you do the step once more?
+++
By the formulas for a sum, $C\!\left(\frac\pi2-\delta\right)=S(\delta)$. So the new error is $\delta-S(\delta)$, and by the bounds for the sine it is at most $\frac{\delta^3}6$ and at least $\frac{\delta^3}6-\frac{\delta^5}{120}$. For small $\delta>0$ this is positive, so the new number is still too small.

How large is $\delta$ at the beginning? The sum gives $C(1.571)<0$, so $0<\delta<0.071$. After one step the error is less than $0.00006$, and after two less than $0.00000000000004$. The second step gives $1.570796326794862\ldots$ So $\pi$ lies between $3.141592653589724$ and $3.141592653589798$, and we know thirteen digits after the point:
$$\pi=3.1415926535897\ldots$$
:::

*Two steps, and thirteen digits after the point are right.* No polygon was drawn, and no circle was measured.

:::atom ana.exp.circle | Cosine and sine from two sums
Let $C$ and $S$ be the two sums.

(a) They converge for all $t$, and $C'=-S$, $S'=C$, $C^2+S^2=1$. The formulas for $C(s+t)$ and $S(s+t)$ hold.

(b) $C$ has a smallest positive zero. It lies between $1$ and $2$ and is called $\frac\pi2$.

(c) From $t=0$ to $t=2\pi$ the point $(C(t),S(t))$ runs exactly once round the circle with the radius $1$, always with the speed $1$. Then it begins again.

So $C(t)$ and $S(t)$ are the cosine and the sine of the angle $t$, if angles are measured by the length of the arc.
:::

Nobody sees in $1-\frac{t^2}2+\frac{t^4}{24}-\cdots$ that the function never leaves the space between $-1$ and $1$. For $t=100$ there are terms with more than forty digits before the point. And yet they cancel down to $0.8623\ldots$ Nobody has to calculate this, because now we have the circle. Take away sixteen whole rounds: $100-32\pi=-0.53096\ldots$ The point is at the same place, and there three terms give $0.8623$. *There is a circle inside the calculator after all. It saves the work.*

::drills laws

Two sums, one with the even powers and one with the odd ones, and in each every second sign is a minus. If one takes away the signs and adds the two, one has the sum for $e^t$. That cannot be an accident. [What has growing to do with turning?](/read/dev.ana.exp.euler.imaginary-interest)

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A point starts at $(1,0)$ and runs round the circle with the radius $1$ at the speed $1$, against the clock. Its velocity is its own place, turned by a quarter to the left. So $\cos'=-\sin$ and $\sin'=\cos$. For this one measures angles by arcs.
- From these slopes and the beginning $1,0$ all the terms of the two sums follow, one after the other, and each partial sum is a bound for $t\ge0$.
- The sums can be taken as the definition. Then $C^2+S^2=1$ and the formulas for a sum follow from the slopes, because a function with the slope $0$ is constant.
- $\frac\pi2$ is the first positive zero of the cosine. If $t$ is near it, $t+\cos t$ is much nearer.
:::

## Problems

:::write small proof | Small angles
1. Show that $\frac{\sin t}t\to1$ and $\frac{1-\cos t}{t^2}\to\frac12$ for $t\to0$.
2. How far do you see from a tower of the height $h$ on a round earth with the radius $r$? The arc from the foot of the tower to the horizon belongs to an angle $t$ at the centre with $\cos t=\frac r{r+h}$. Find a simple formula for the arc if $h$ is small in comparison with $r$. For $r=6370$ km, how far does one see from $20$ m?
+++ hint
The bounds from "Two sums" are enough: $t-\frac{t^3}6\le\sin t\le t$ and $1-\frac{t^2}2\le\cos t\le1-\frac{t^2}2+\frac{t^4}{24}$ for $t\ge0$.
+++
1. For $t>0$ divide: $1-\frac{t^2}6\le\frac{\sin t}t\le1$ and $\frac12-\frac{t^2}{24}\le\frac{1-\cos t}{t^2}\le\frac12$. For negative $t$ the quotients have the same values as for $-t$.

2. $1-\cos t=\frac h{r+h}$ is small, so $t$ is small, and $\frac{t^2}2$ is nearly $\frac h{r+h}$, which is nearly $\frac hr$. So $t$ is nearly $\sqrt{\frac{2h}r}$, and the arc $rt$ is nearly $\sqrt{2hr}$. The quotient of the arc and this value tends to $1$ if $\frac hr$ tends to $0$. For $h=0.02$ km it is $\sqrt{2\cdot0.02\cdot6370}=\sqrt{254.8}$, that is about $16$ km. (The air bends the light, and one really sees a little farther.)
:::

:::write spring proof | A weight on a spring
A weight hangs on a spring. Let $f(t)$ say how far it is below the place of rest, with a minus sign if it is above. For an ideal spring $f$ obeys $f''=-c^2f$ with a number $c>0$. Here $f''$ is the slope of the slope $f'$.
1. Find a solution with $f(0)=a$ and $f'(0)=b$.
2. Show that there is only one.
3. How long does one swing take? Does it take longer if one pulls the weight farther down at the beginning?
+++ hint
For the second part look at $c^2f^2+(f')^2$ for the difference of two solutions.
+++
1. $f(t)=a\cos ct+\frac bc\sin ct$. Every slope brings a factor $c$, and after two of them there is the factor $-c^2$.

2. Let $d$ be the difference of two solutions. Then $d''=-c^2d$ and $d(0)=d'(0)=0$. The slope of $c^2d^2+(d')^2$ is $2c^2dd'+2d'd''=0$. So this sum is constant and $0$ at the beginning. Hence $d=0$.

3. It takes the time $\frac{2\pi}c$, if $a$ and $b$ are not both $0$. For the point $\left(f(t),\frac{f'(t)}c\right)$ is the point $\left(a,\frac bc\right)$, turned with the clock by the angle $ct$. It is back for the first time when $ct=2\pi$. This does not depend on $a$ and $b$. *Every swing takes the same time, large or small.* This is why springs and pendulums were used in clocks, though a pendulum obeys the law only nearly.
:::
