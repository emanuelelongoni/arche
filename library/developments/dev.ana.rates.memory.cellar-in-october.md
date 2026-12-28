---
id: dev.ana.rates.memory.cellar-in-october
title: How much of the past does a thing remember?
status: draft
commission: the reading "what-past-weighs" of the inquiry "first-equations" in docs/proposals/levels, written on issue 1636
mathematics: dev.ana.rates.memory.cellar-in-october/mathematics.yaml
assumes: []
raised: 2026-12-28
mathematics-changed: yes
---

Go down into an old cellar in July, and it is cold. Go down again in October. Outside the summer is long over, and yet the cellar is warmer than it was in July.

So the cellar does not simply have the temperature of the day, only somewhat milder. It still knows something of the summer. How much does it know, and of which days?

:::write guess line
On which day of the year would you expect such a cellar to be warmest, if the hottest day outside is in the middle of July? Could it be Christmas?
:::

## Only the gap counts

Begin with something smaller that you can carry about. A glass of water with a thermometer in it has stood in a warm room, and you take it out into the cold. At first the thermometer falls quickly, then more and more slowly. What drives it is the gap between the water and the air: no gap, no change. The simplest law that says so is

$$x' = a\,(b - x) .$$

Here $x$ is the temperature of the water, $b$ the temperature outside, and $a > 0$ a constant that belongs to the glass. A thin glass has a large $a$, a thick clay pot a small one.

As long as $b$ stays the same, the gap $u = x - b$ satisfies $u' = -a\,u$. So it shrinks like $e^{-at}$, and it [halves in equal times][^halving], again and again. The time for a halving is

$$h = \frac{\log 2}a .$$

[^halving]: ![halving]
  The gap after one, two, three and four halvings. A gap that is not $0$ at the start never becomes $0$, but after ten halvings less than a thousandth is left.

:::pause
The water has $20$ degrees when you carry it out into the frost at $0$ degrees. After six minutes it has $10$. When has it $5$ degrees? And if you had carried it into a room of $4$ degrees instead, what would it have had after six minutes?
+++
The gap halves every six minutes, so there are $5$ degrees after twelve minutes. In the room of $4$ degrees the gap begins with $16$, and after six minutes it is $8$. So the water has $12$ degrees.
:::

:::note
*Try it.* Write down the temperature of the glass and of the air every two minutes, and look for the times at which the gap has halved. Stir gently before you read. If the second halving takes about as long as the first, the law is good for your glass. This has been calculated here, and not tried.
:::

## If the surroundings change

Outside a cellar it is never the same temperature for long. Now $b$ is a function of the time, and the gap changes for two reasons, because the cellar follows and because the world runs away. What can one still do?

Try to undo the forgetting. If nothing came in from outside, $x$ would shrink like $e^{-at}$, so $e^{at}x$ would stay the same. Watch this number instead of $x$:

$$\left(e^{at}x\right)' = e^{at}\,(x' + a\,x) = a\,e^{at}\,b(t) .$$

The unknown $x$ has gone from the right side. The whole equation has become one slope, and [a slope that is known at each time can be added up](/read/dev.ana.integral.fundamental-one.broken-milometer). From the time $0$, at which the state is $x_0$, up to the time $t$ this gives

$$x(t) = e^{-at}\,x_0 + \int_0^t a\,e^{-a(t - s)}\,b(s)\,ds .$$

Read this sentence slowly, for it answers the question of what is remembered. The beginning $x_0$ counts with the weight $e^{-at}$. A short stretch of the past, of the length $ds$ at the time $s$, counts with the weight $a\,e^{-a(t - s)}\,ds$, and this depends only on [how long ago it was][^weights]. For each halving time that something lies back, its weight is half as large.

[^weights]: ![weights]
  How much each past hour weighs now. The hatched block on the left is the beginning, with everything that it stands for. All the area together is $1$.

:::pause
How large are all these weights together, the one of the beginning included? You can calculate it. You can also see it without calculating.
+++
The integral of $a\,e^{-a(t - s)}$ over $s$ from $0$ to $t$ is $1 - e^{-at}$, and with $e^{-at}$ this makes $1$.

Without calculating: suppose that it has always been exactly $1$ degree outside, and that the cellar began with $1$ degree. Then nothing ever happens, and $x = 1$. The formula says that $1$ is the sum of all the weights.
:::

Weights that are not negative and add up to $1$ make an average. So the temperature of the cellar is an average of its beginning and of all that has been outside since, in which recent times count more.

:::atom ana.rates.memory | What a linear rate remembers
Let $a > 0$, and let $b$ be continuous. The one solution of $x' = a\,(b(t) - x)$ with $x(0) = x_0$ is
$$x(t) = e^{-at}\,x_0 + \int_0^t a\,e^{-a(t - s)}\,b(s)\,ds .$$
For $t \ge 0$ the weights $e^{-at}$ and $a\,e^{-a(t - s)}$ add up to $1$. So if $x_0$ and all the values of $b$ since the beginning lie between two numbers, then $x(t)$ lies between them as well.
:::

The last sentence is worth more than it seems. It gives bounds without any integral. A cellar that began with $8$ degrees, below a world that was never warmer than $30$, is never warmer than $30$, whatever the days in between were like.

::live ana-rates/own-weather

::drills weights

The same trick works if $a$ is not constant. One then multiplies by $e^{A(t)}$, where $A$ is a function with the slope $a(t)$. Two different beginnings under the same sky differ by a multiple of $e^{-A(t)}$, and for a constant $a > 0$ this difference dies out. Two cellars of the same kind, one heated last spring and one not, can hardly be told apart after some years.

## A year that comes and goes

Let the year outside be one wave, warm in summer and cold in winter,

$$b(t) = \cos\omega t ,$$

measured from the mean of the year, in units of the greatest deviation from it. At $t = 0$ it is the hottest day. The full turn $\omega T = 2\pi$ belongs to $T = 365$ days.

Since the beginning is forgotten, all cellars of the same kind end up following the same motion. Which one? One could put the cosine into the integral. But there is a picture that spares the work. A wave is [the shadow of a wheel](/read/dev.ana.rates.swing.the-shadow-of-a-wheel), that is, of an arrow that turns. Suppose the cellar follows with a wave of its own, smaller and later:

$$x = C\cos(\omega t - \delta) .$$

Then $a\,x$ is the shadow of an arrow of the length $a\,C$. And $x' = -\omega C\sin(\omega t - \delta)$ is the shadow of an arrow of the length $\omega C$ that is [ahead of it by a right angle][^triangle]. The law says $x' + a\,x = a\cos\omega t$. So the two arrows, one put to the end of the other, must make the arrow of the length $a$ that turns with the year.

[^triangle]: ![triangle]
  Three arrows that turn together. The two legs are $ax$ and $x'$, and the long side is $ab$.

:::pause
Three arrows make a triangle with a right angle. Read off $\delta$ and $C$.
+++
$\tan\delta = \frac{\omega C}{aC} = \frac\omega a$, and $\cos\delta = \frac{aC}a = C$. One angle gives both the delay and the loss of height.
:::

:::atom ana.rates.lag | Smaller and later
Let $a, \omega > 0$, and let $\delta$ be the angle between $0$ and a right angle with $\tan\delta = \frac\omega a$. Every solution of $x' = a\,(\cos\omega t - x)$ approaches the wave
$$\cos\delta\,\cos(\omega t - \delta) .$$
Its height is $\cos\delta$ times the height of the wave outside, and it is late by the time $\frac\delta\omega$. This is less than a quarter of a period, and less than $\frac1a$.
:::

If the thing is quick compared with the wave, so that $a$ is much larger than $\omega$, the angle is small. Then the state follows with nearly full height, and late by nearly $\frac1a$. If the thing is slow, the angle is nearly a right one. Then hardly anything is left of the wave, and it comes late by nearly a quarter of a period. But never by a full quarter.

:::pause no
Can a cellar with this law be warmest at Christmas, long after its beginning, if the hottest day outside is in the middle of July and the year is one wave?
+++
From the middle of July a quarter of a year leads to the middle of October, and the delay is always less. A cellar that is warmest at Christmas has another law.
:::

:::recall guess
This was your day.
:::

Now the date tells us something about the walls. Say that the cellar is warmest on 29 September, $76$ days after the hottest day. Of the $365$ days of a full turn these are nearly $\frac5{24}$, so $\delta$ is about $75°$. Calculate with $75°$. Then $a = \frac\omega{\tan75°}$ is about $0.0046$ for each day, and the halving time $\frac{\log2}a$ is about $150$ days. The height is $\cos75°$, about a quarter. If the months outside go from $1$ to $21$ degrees, the cellar goes from about $8.4$ to $13.6$. [This one date has told us how much the cellar forgets in a month][^month], and how far it will ever get from the mean of the year.

[^month]: In $30$ days the factor is $e^{-0.0046 \cdot 30}$, about $0.87$. So the cellar has forgotten about an eighth of what it knew a month ago.

::live ana-rates/own-cellar

::drills lag

## Where one number is not enough

All this rested on the idea that *one* temperature describes the cellar. For a glass that is stirred this is nearly true. Around a cellar there are metres of earth, and between the summer above and the wall below lies a whole column of soil, in which each depth has a temperature of its own. Heat has to wander through it. There each depth follows the one above it, smaller and later, and the delays add up. So deep in the ground the lag can be longer than a quarter of a year, and some metres down it may well be warmest around Christmas.

That is how one could catch the simple law at a mistake: a lag of more than a quarter of a period refutes it, if the surroundings are one wave and the beginning is long past.

:::write whole-proof proof | The past as an average, with nothing in front of you
Let $a > 0$ and let $b$ be continuous. Find all solutions of $x' = a\,(b(t) - x)$ with $x(0) = x_0$. Then show: if $b(t)$ is never larger than $M$ and $x_0 \le M$, then $x(t) \le M$ for all $t \ge 0$.
+++ hint
By what must one multiply $x' + a\,x$ so that it becomes the slope of a product?
+++ hint
For the second part you may use the weights. Or look at the solution for the constant surroundings $M$ and the beginning $M$, and take the difference.
+++
Since $e^{at}$ is never $0$, the equation $x' + a\,x = a\,b$ says the same as $(e^{at}x)' = a\,e^{at}\,b$. Two functions of $t$ with the same slope on an interval and the same value at $0$ agree. So the equation together with $x(0) = x_0$ says the same as $e^{at}x(t) = x_0 + \int_0^t a\,e^{as}\,b(s)\,ds$. There is exactly one solution, $x(t) = e^{-at}x_0 + \int_0^t a\,e^{-a(t - s)}\,b(s)\,ds$.

For $t \ge 0$ the factors $e^{-at}$ and $a\,e^{-a(t - s)}$ are positive. So replacing $x_0$ and $b(s)$ by $M$ can only make the right side larger, and then it is $M\left(e^{-at} + 1 - e^{-at}\right) = M$.
:::

## What is assumed, and what follows

| | |
|---|---|
| **Assumed** | One number describes the thing. It is pulled towards its surroundings in proportion to the gap, with the same constant all the time. |
| **Follows** | The state is an average of its beginning and of the past of the surroundings, and the weights halve in equal times. A wave outside gives a wave inside, with the height $\cos\delta$ and late by less than a quarter of a period. |
| **To be measured** | Whether the gap of your glass halves in equal times. The numbers for the cellar are calculated from an invented date. |
| **Ends where** | the inside has more than one temperature, as in thick walls and in the ground, or where water freezes or evaporates. |

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A thing that is pulled towards its surroundings in proportion to the gap is an average of its beginning and of what its surroundings have been since.
- To see it, multiply by what undoes the forgetting. Then the left side is one slope.
- An average can be bounded without calculating it.
- Smaller and later come from one and the same angle.
- One knows how fast a thing forgets if one knows a halving time, or how late it follows a wave of a known period.
:::

## Problems

:::write bread short | Two doors
A room follows $x' = a\,(b - x)$. For a long time it was $20$ degrees inside and outside. Then it is $0$ degrees outside for one halving time, then again $20$ degrees. How cold does the room get? How cold does it get if the frost lasts for the same time, but comes in two halves, with a long mild break between them? Which is worse?
+++ hint
Look only at the gap to $20$ degrees. After the first half of the frost the factor is $\frac1{\sqrt2}$.
+++
In one halving time the gap to $0$ falls from $20$ to $10$, so the room has $10$ degrees at the coldest. In half of a halving time it falls to $\frac{20}{\sqrt2}$, about $14.1$ degrees. After a long break it is again nearly $20$ degrees, and the second half does nearly the same. So the frost in one piece is worse. The room has nearly forgotten the first half when the second one comes.
:::

:::write quick-waves short | What a wall lets through
Day and night are a wave as well, with a period of one day. The cellar from above has $a = 0.0046$ for each day. How much of a day's wave gets into it? If it is $12$ degrees warmer outside at the warmest hour than at the coldest one, by how much does the cellar change on such a day?
+++ hint
Now $\omega = 2\pi$ for each day. For such a small $\cos\delta$ it is nearly $\frac a\omega$.
+++
$\tan\delta = \frac{2\pi}{0.0046}$ is about $1370$, so $\cos\delta$ is about $\frac1{1370}$. The cellar changes by $\frac{12}{1370}$, less than a hundredth of a degree. Of the wave of the year a quarter comes through, of the wave of the day less than a thousandth. A slow thing is a sieve that lets only slow waves pass.
:::

:::write backwards short | Read the past from the present
You know $a$, and you know $x(t)$ exactly for all $t$ between $0$ and $T$. Can you find out what the temperature outside was at each time? And why is this a bad plan with a real thermometer in a cellar?
+++ hint
Solve the law for $b$.
+++
Yes, $b = x + \frac1a\,x'$. For the cellar $\frac1a$ is about $217$ days. So an error of a thousandth of a degree per day in the slope becomes an error of more than $0.2$ degrees in $b$. To forget is easy, and to undo the forgetting makes small errors large.
:::

::problem x.ana.rates.doses

:::note
*Only a calculation.* The law with a fixed share per hour is a first model of how a body removes a drug. No dose may be chosen from it.
:::
