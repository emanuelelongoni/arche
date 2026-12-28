---
id: dev.ana.rates.travel-time.the-last-friday
title: What happens if the rate depends on the state alone?
status: draft
commission: the reading "what-rate-by-state-alone" of the inquiry "first-equations" in docs/proposals/levels, written on issue 1636
checks: dev.ana.rates.travel-time.the-last-friday/checks/
mathematics: dev.ana.rates.travel-time.the-last-friday/mathematics.yaml
assumes: []
raised: 2026-12-27
mathematics-changed: yes
---

In 1960 three researchers at the University of Illinois published in *Science* [a day on which the number of people on Earth would approach infinity][^doomsday], if it went on growing as it had grown in the last two thousand years. It was Friday, 13 November 2026.

The day has passed, and we are still finitely many. What interests us here is not the forecast, but that a law of growth can have a last day at all. We shall look at the simplest law that has one. We have chosen it to show the idea, and do not say that it is the formula of the three.

[^doomsday]: *Reported.* H. von Foerster, P. M. Mora, L. W. Amiot, [*Doomsday: Friday, 13 November, A.D. 2026*](https://doi.org/10.1126/science.132.3436.1291), Science 132 (1960), pages 1291 to 1295. The condition is in the subtitle of the paper. We have not read the paper itself.

How can a law have a last day? Money at a fixed rate of interest grows faster and faster too, and yet it is finite on every day of the future.

:::write guess line
What must a growth do so that it reaches infinity on a certain date, and not only "in the end"? Guess, in one sentence.
:::

## Doublings that hurry

Let $x$ be the number of people in billions and $t$ the time in years. Here are two laws for the rate:

$$x' = \tfrac1{70}\,x \qquad\text{and}\qquad x' = \tfrac1{200}\,x^2 .$$

By the first law each billion people adds the same number of people in a year, however many others there are. By the second law a billion people adds more if there are more people around.

How long does a doubling take? By the first law always equally long. If twice as many people grow twice as fast, the film from $2$ to $4$ billion is the film from $1$ to $2$ billion with all numbers doubled. By the second law twice as many people grow *four* times as fast, though they have only twice as far to go. So each doubling takes half as long as the one before.

:::pause
We shall see that by the second law the doubling from $1$ to $2$ billion takes $100$ years. When are there $4$ billion, $8$ billion, $16$ billion? And then?
+++
After $100 + 50$ years, after $100 + 50 + 25$ years, after $100 + 50 + 25 + 12\tfrac12$ years. All the doublings together, infinitely many, take $200$ years, because $\frac12 + \frac14 + \frac18 + \cdots = 1$. After $200$ years the law has no more future.
:::

That is the whole secret. Infinitely many steps can fit into a finite time, [if the steps get shorter fast enough][^halves].

[^halves]: ![halves]
  The doublings of the second law in one line of time. The next one is always half as long.

And the people themselves? There were $1$, $2$, $4$ and $8$ billion of them in about the years [1805, 1927, 1974 and 2022][^data]. So the three doublings took about $122$, $47$ and $48$ years, where the law has $100$, $50$ and $25$. Up to 1974 this is not bad for such a simple law. After that something else has happened.

[^data]: *Estimated*, and for the older years roughly. From the series of [Our World in Data](https://ourworldindata.org/grapher/population), which joins the estimates of HYDE and Gapminder with those of the United Nations. The number for 1805 can easily be wrong by some percent.

## Ask when, not where

Now the general question. A quantity $x$ changes at a rate that depends on its value alone:

$$x' = f(x) .$$

We should like to know $x$ at each time $t$. That is hard to see directly, because the rate at a time depends on the very number we do not know yet. So turn the question round. Do not ask *where* $x$ is at a given time. Ask *when* it gets to a given place.

Suppose that $f$ is positive. To cross a short piece of length $ds$ at the place $s$ takes the time $\frac{ds}{f(s)}$, length divided by speed. This does not depend on the clock, and it does not depend on what went before. So the time for the whole way from $x_0$ to $y$ is an area:

$$G(y) = \int_{x_0}^y \frac{ds}{f(s)} .$$

:::pause
Calculate it for $f(s) = \tfrac1{200}s^2$, from $1$ to $2$ and from $1$ to $y$.
+++
$\int_1^y \frac{200}{s^2}\,ds = 200\left(1 - \frac1y\right)$. For $y = 2$ this is $100$ years, as I claimed above. For every $y$, as large as you like, it is less than $200$.
:::

The curve $\frac{200}{s^2}$ goes on to the right for ever, and [the area under it is finite][^area]. The area under $\frac{70}s$ is not finite. That is the difference between the two laws.

[^area]: ![area]
  From $1$ to infinity. Under the red curve, $1/s$, the area grows beyond every bound. Under the green one, $1/s^2$, it is $1$.

:::atom ana.rates.travel-time | The time is an area
Let $f$ be continuous and nowhere $0$ on an open interval $J$, and let $x_0$ lie in $J$. Then there is exactly one motion in $J$ with $x' = f(x)$ and $x(0) = x_0$ that is defined as long as possible. It is at the place $y$ at the time $G(y)$. So it is defined exactly for the times in the interval $G(J)$. The motion from another place of $J$ is the same motion with another beginning.
:::

The proof fits in one line. If $x' = f(x)$, then by the chain rule $G(x(t))$ has the derivative $\frac{x'}{f(x)} = 1$. So $G(x(t)) = t$: [along the motion $G$ is a clock][^clock]. And if $G$ is read backwards, one has the motion.

[^clock]: The place itself tells the time. This works because $G$ has an inverse: its [slope never changes sign](/read/dev.ana.deriv.sign.under-your-feet). That the area up to $y$ has the slope $\frac1{f(y)}$ is the [theorem on areas and slopes](/read/dev.ana.integral.fundamental-one.broken-milometer).

So the question "is there a last day?" has been answered for all such laws at once. If $f > 0$ for all large numbers, look at the area under $\frac1f$ out to infinity. If it is finite, the motion that goes there arrives in a finite time.

:::pause
Which of these laws have a last day, if one begins at $x_0 = 1$: $\;x' = \sqrt x$, $\;x' = x$, $\;x' = x^{1.1}$, $\;x' = 1 + x^2$?
+++
The last two. $\int_1^\infty s^{-1.1}\,ds = 10$, so the slightest power above $1$ is enough, though one has to wait longer. And $\frac1{1 + s^2} < \frac1{s^2}$, so the area is finite as well. For $\sqrt x$ and for $x$ the area grows beyond every bound.
:::

::drills when

::live ana-rates/two-ends

## See the last day in the data

If $x' = \tfrac1{200}x^2$, what does $\frac1x$ do? Its slope is $-\frac{x'}{x^2} = -\frac1{200}$. It is a straight line, and it goes down. The last day is the day on which this line reaches $0$.

This is a much better picture than the famous steep curve. Every fast growth looks like a wall on paper, and the eye can't tell one wall from another. But whether points lie on a straight line one can see.

[^reciprocal]: ![reciprocal]
  One divided by the number of people in billions, from 1850 to 2023. The red line is the law. It meets the bottom in 2026.

From 1850 to about 1990 [the points stay near the line][^reciprocal], and in the same series they do so from 1700 on. This is the astonishing part, and the law does not explain it. Then the points leave the line. They keep falling, but more slowly than the line, and so they come to lie above it. By these estimates the greatest yearly increase, about $93$ million people, was around 1990. Since then the increase has on the whole got smaller, though not in every year, while the number of people went on growing.

::live ana-rates/announce

So what does such a calculation say? *If the rate goes on growing like the square of the number*, then there is a last day. That sentence is true, and will always be. What failed is the "if", and it had failed long before the date.

:::note
*A useful habit.* If a law predicts something infinite, it does not tell you what will happen. It tells you where the law reaches its limit. If you know that the quantity stays bounded up to that day, then the law must stop describing it before the day comes.
:::

::drills reciprocal

## What the signs already tell

Often one does not need the area at all. Take a law with places where nothing moves, such as

$$x' = x\,(1 - x) .$$

At $0$ and at $1$ the rate is $0$. Between them it is positive, and outside negative. Draw the line of all states, and [put an arrow in each piece][^line]. This picture tells the direction of every motion. A motion that stays bounded goes to the place of rest to which its arrow points. For one that runs out to infinity, as here from a negative beginning, only the area says whether it has a last day.

[^line]: ![line]
  The line of states for $x' = x(1 - x)$. Above it the rate. The full point is approached from both sides, and the hollow one is left on both sides.

:::pause
What happens if one begins at $0.01$? At $1$? At $3$? Can a motion climb above $1$ and come back?
+++
From $0.01$ it climbs, slowly at first, and approaches $1$. At $1$ it stays. From $3$ it falls towards $1$. Nothing can turn round: to turn round at a place, it would have to go through this place in both directions, and the arrow there has only one.
:::

This is so for every rule on a line, if only $f$ is nowhere too steep. "Nowhere too steep" means that near each place the speeds at two states differ by [at most a fixed multiple of their distance][^tame].

[^tame]: We have called such laws *tame* in the [reading on the one future](/read/dev.ana.contract.picard.one-future). Every $f$ with a continuous derivative is tame near each place.

:::atom ana.rates.one-way | On a line there is no turning back
Let $f$ be not too steep near each place, and let $x' = f(x)$ on an interval of times. If the rate is $0$ at one time, then $x$ rests for ever, and has always rested. Otherwise $x$ goes in one direction all the time. If $x$ is defined for all $t \ge 0$ and stays bounded, it approaches a place where $f$ is $0$.
:::

Why can't a motion arrive at a zero $c$ of $f$? Near $c$ the speed is at most $L$ times the distance $u$ from $c$. So the time for the way from the distance $u_0$ to the distance $u_1$ is at least $\int_{u_1}^{u_0}\frac{ds}{Ls} = \frac1L\log\frac{u_0}{u_1}$. This grows beyond every bound when $u_1$ goes to $0$. To halve the distance always takes at least the time $\frac{\log2}L$, and there are infinitely many halvings to do. The rest is in [the proof](/atom/ana.rates.one-way).

You see the same area at work, at the other end. Out to infinity it decides whether there is a last day. Up to a place of rest it decides whether one arrives.

::live ana-rates/own-law

:::atom ana.rates.false-arrive | Does one never arrive where the speed is $0$?
Let $f$ be continuous, and let $x' = f(x)$ for all $t \ge 0$. If the rate is not $0$ at the beginning, then it is never $0$.
:::

:::pause no
Remember the condition that is missing here. Does every bucket with a hole get empty only "in the end"?
+++
No, a bucket is empty after a few minutes. By Torricelli's law the water sinks at the rate $x' = -2\sqrt x$, in suitable units. The square root is infinitely steep at $0$, and the area $\int_0^1\frac{ds}{2\sqrt s} = 1$ is finite. So from the height $1$ it takes the time $1$, with $x = (1 - t)^2$ up to then. From then on $x = 0$. At the time $1$ both pieces have the slope $0$, so the law holds all the time.
:::

::live ana-rates/two-ends show=rest

::drills signs

## Does the state really know everything?

That the rate depends *on the state alone* is a strong claim. How would one test it?

:::pause no
We have watched one quantity once, and it grew all the time, at a rate that was never $0$. Can this one film refute the claim?
+++
No. A quantity that always grows is at each place only once. So we can simply *define* $f(x)$ as the rate it had when it was there. Whatever happened, a law $x' = f(x)$ fits it.
:::

So take a stretch of history on which the number of people only grew, always at a rate greater than $0$. It can refute the law $\frac1{200}x^2$, but not the claim that there is some law $f$. To refute that claim one has to see the same state again, with another rate. Here a second film helps. And for a bottle with a hole one can have as many films as one likes.

*What you need.* A plastic bottle that is as wide at the bottom as further up, a nail, a felt pen, a basin and the clock of a phone. Make a clean hole of about three millimetres in the side near the bottom. Mark the heights $5$, $10$ and $20$ centimetres above the hole. The bottle must stay open at the top.

1. Close the hole with a finger, fill the bottle to $20$, and let it run. Note the times at which the water passes $10$ and $5$. This is the first film.
2. Fill it only to $10$, and note when the water passes $5$. This is the second film.

Suppose that both runs follow one law $x' = f(x)$, where $f$ is continuous and negative from $5$ to $10$. Then the second film is the end of the first: from $10$ to $5$ takes the same time in both, namely the area under $\frac1{-f}$. If the times differ again and again, and by more than your errors, something in this supposition is wrong. The test does not say what. The water may remember how long it has been running, or the hole may have changed. You can also test Torricelli's law itself.

:::pause
By this law the time to run from the height $h$ down to the hole is a constant times $\sqrt h$. How is the time from $20$ to $5$ related to that from $5$ to the hole?
+++
They are equal. $\sqrt{20} = 2\sqrt5$, so from $20$ to the hole it takes twice as long as from $5$ to the hole, and half of that has passed when the water stands at $5$. You had better not wait for the very last centimetre. There the water no longer shoots out, it drips, and the law fails.
:::

:::note
*How long will it take?* Calculated, not measured: for a bottle eight centimetres wide and a round hole of three millimetres, through which about $0.6$ of the ideal stream passes, the water needs about two minutes from $20$ to $5$. The factor $0.6$ is a usual value for a sharp edge. Your hole has its own. In a ratio of two times it cancels, if it stays the same in both runs and at all these heights.
:::

:::recall guess
This was your guess about growth that reaches infinity on a date.
:::

:::write whole-proof proof | The last day, with nothing in front of you
Let $k > 0$, and let $x$ be a differentiable function on an interval of times that contains $0$, with $x' = k\,x^2$ and $x(0) = x_0 > 0$. Prove that no time $t \ge \frac1{k\,x_0}$ lies in the interval. Give $x(t)$ for all times in the interval with $t \ge 0$.
+++ hint
First show that $x(t) > 0$ for $t \ge 0$. Then look at $\frac1x$.
+++
The slope $kx^2$ is never negative, so $x$ never falls, and $x(t) \ge x_0 > 0$ for all $t \ge 0$ in the interval. So $\frac1x$ is defined there, and its slope is $-\frac{x'}{x^2} = -k$. Therefore $\frac1{x(t)} = \frac1{x_0} - kt$. The left side is positive. So $kt < \frac1{x_0}$ for every $t \ge 0$ in the interval, and for these $t$

$$x(t) = \frac{x_0}{1 - k\,x_0\,t} .$$

The interval may end earlier. The formula itself goes on up to $\frac1{kx_0}$, and grows beyond every bound when $t$ approaches this time from below.
:::

## What this rests on

| | |
|---|---|
| **Assumed** | The rate depends on the state alone. For the numbers of people that is a guess, and nothing gives a reason for the square. |
| **Follows** | Where $f$ is continuous and nowhere $0$, the time from $a$ to $b$ along the motion is $\int_a^b\frac{ds}{f(s)}$. If $f$ is not too steep, a motion on a line rests for ever or never, and never turns round. |
| **Estimated from data** | The product of the number of people and the years left until the last day was between about $190$ and $230$ billion years from 1700 to 1990, and is now far less. |
| **Ends where** | something else has a say as well: the season, the past, a second quantity. Then the state on the line is not the whole state. |

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If you can't say where, ask when.
- A last day, and an arrival at a place of rest, are the same question: is the area under $\frac1f$ finite?
- Draw the line and the arrows before you calculate anything.
- To recognise a law in data, find the picture in which it is a straight line.
- One film never shows that the state knows everything. Two films through the same state can show that it does not.
:::

## Problems

:::write arctan short | A law that lives for less than four seconds
Let $x' = 1 + x^2$ and $x(0) = 0$, with the time in seconds. When does the motion end, and in what way? How long does it live altogether, if one also follows it into the past? Does the answer to the last question change if it begins at $x(0) = 1000$?
+++ hint
$\int\frac{ds}{1 + s^2}$ is the arc tangent.
+++
$G(y) = \arctan y$, so $x(t) = \tan t$. It ends at $t = \frac\pi2$, where it grows beyond every bound. In the past it goes back to $-\frac\pi2$, where it comes from minus infinity. So it lives for the time $\pi$, about $3.14$ seconds.

From $1000$ it is the same motion with another beginning: $\tan(t + \arctan1000)$. It has almost no future left, but its whole life is $\pi$ long as well. Every motion by this law lasts for the time $\pi$, if one follows it as far as it goes in both directions.
:::

:::write half-full short | The last part of the way
A population follows $x' = x\,(1 - x)$, where $1$ stands for the greatest number for which there is room, and the unit of time is chosen to suit. How long does it take from one hundredth to one half? How long from one half to ninety-nine hundredths? How long until it is full?
+++ hint
$\frac1{s(1 - s)} = \frac1s + \frac1{1 - s}$.
+++
$\int\frac{ds}{s(1 - s)} = \log\frac s{1 - s}$. From $\frac1{100}$ to $\frac12$ this is $\log1 - \log\frac1{99} = \log99$, about $4.6$. From $\frac12$ to $\frac{99}{100}$ it is $\log99$ again. The law looks the same if one exchanges the taken places $x$ with the free ones $1 - x$ and lets the film run backwards.

It is never full, for near $1$ the area grows beyond every bound. For real animals this only means that the law loses its sense when less than one animal is missing.
:::

:::write two-films proof | Two films through one place
A ball is thrown straight up and passes the height of a window twice, going up and coming down. Show that no rule $x' = f(x)$ for the height alone can describe it. Then find a quantity for which "the state knows everything" holds, if the ball follows $x'' = -g$.
+++ hint
What is the rate at the window, each time?
+++
At the window $x'$ is positive the first time and negative the second time. But $f(x)$ would be one number.

If the state is the pair of the height $x$ and the velocity $v$, there is a rule for it: $x' = v$ and $v' = -g$. The pair at one time determines the pair at all other times, namely $v(t) = v(0) - gt$ and $x(t) = x(0) + v(0)\,t - \frac g2t^2$. The state was not wrong, it was incomplete. In the plane of the pairs there is room to come back to the same height by another way.
:::
