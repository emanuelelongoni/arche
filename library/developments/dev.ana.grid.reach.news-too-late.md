---
id: dev.ana.grid.reach.news-too-late
title: How fast must a grid pass on the news?
status: draft
commission: the reading "how-fast-may-grid-hear" of the inquiry "grid" in docs/proposals/levels (issue 1645, lane numerical)
checks: dev.ana.grid.reach.news-too-late/checks/
mathematics: dev.ana.grid.reach.news-too-late/mathematics.yaml
assumes: []
raised: 2026-12-28
mathematics-changed: yes
---

A river flows to the right at one metre a second, and it carries a small hump along. The hump keeps its shape. We want to calculate it, with a value at every metre and a new line of values every two seconds.

The rule seems clear. At a fixed place the level falls by *speed* times *slope* in each second. For the slope we take the difference to the value one metre upstream. In two seconds this gives

$$\text{new} = \text{old} - 2\,(\text{old} - \text{old value to the left}) .$$

| metres | $0$ | $1$ | $2$ | $3$ | $4$ | $5$ | $6$ |
|---|---|---|---|---|---|---|---|
| at the start | $1$ | $2$ | $1$ | $0$ | $0$ | $0$ | $0$ |
| after $2$ s | $-1$ | $0$ | $3$ | $2$ | $0$ | $0$ | $0$ |
| after $4$ s | $1$ | $-2$ | $-3$ | $4$ | $4$ | $0$ | $0$ |
| the river after $4$ s | $0$ | $0$ | $0$ | $0$ | $1$ | $2$ | $1$ |

After ten seconds the top of the hump has come to the place $11$. There the table says $0$.

:::write guess line
One usually helps such a calculation by a finer grid: a value at every ten centimetres, and five lines a second. What will this table say about the place $11$ after ten seconds?
:::

## Who tells the table?

Look at a single zero. The value at the place $11$ after ten seconds was calculated from two values of the line before, at the places $10$ and $11$. These came from the places $9$, $10$ and $11$, and so on. After five steps back we stand at the start, at the places from $6$ to $11$. [All of them are $0$.][^cone] The hump was at the places from $0$ to $2$, and nobody has asked there.

[^cone]: ![cone]
  The calculated value knows only what stands below it in the triangle. The true value comes along the slanted line.

In each step the news moves one column to the right. That is one metre in two seconds, and the river is twice as fast.

:::pause
Now take the finer grid, with steps of ten centimetres and of $0.2$ seconds. From which stretch of the river does the value at the place $11$ after ten seconds come?
+++
There are fifty steps back, and each one goes ten centimetres to the left. So it is again the stretch from $6$ to $11$. The table says $0$ again.
:::

The finer table has more lines, and in each of them the news moves less far. If both steps become shorter in the same proportion, the triangle stays as it is, and the hump stays outside of it. [No amount of work will help.][^cfl]

[^cfl]: R. Courant, K. Friedrichs and H. Lewy found this in 1928. They were not planning a calculation. They used grids to prove that equations of physics have solutions, and so they had to know when a grid comes near to the truth.

For the general case let a shape move with the speed $c$, to the right if $c > 0$ and to the left if $c < 0$. The grid has the distance $h$ between its places, and a step in time has the length $k$. In one step the shape moves by $ck$. Measured in columns this is

$$r = \frac{ck}{h} .$$

This one number decides. Our table had $r = 2$.

:::atom ana.grid.reach | A grid must hear as far as the truth
Let each new value be calculated from old values at most $q$ columns to the left and at most $p$ columns to the right, always with the same numbers for the same grid. Refine the grid with $r$ kept fixed. If at some place, at some time $t > 0$, the calculated values converge to the true one for every smooth start that is $0$ outside a bounded interval, then

$$-p \le r \le q .$$
:::

The proof is the story of the hump. If $r$ is not between $-p$ and $q$, the place from which the true value comes lies outside the stretch that the table asks. Put a small hump there, and let everything else be $0$. The truth is the top of the hump, and [the table says $0$ for ever][^nothing].

[^nothing]: Nothing was said about how the new value is calculated. So nobody can find a cleverer formula with the same neighbours that would do better.

::drills hear

## Between two old values

So for a river to the right, and a rule that asks only the place itself and its left neighbour, we need $0 \le r \le 1$. What does the rule do then? Written with $r$, it is

$$\text{new}(x) = (1 - r)\,\text{old}(x) + r\,\text{old}(x - h) .$$

There is a way to find this rule without speaking of slopes. The water that is now at the place $x$ was at the place $x - ck$ one step ago. For $0 < r < 1$ this place lies [between two columns][^chord], and there the table has no value. So we connect the two neighbouring values by a straight line and read off the value there.

[^chord]: ![chord]
  The place $x - rh$ divides the piece in the ratio $1 - r$ to $r$. The rule reads the height of the chord.

:::pause
For which $r$ between $0$ and $1$ does the rule make no error at all, whatever the shape is?
+++
For $r = 1$. Then the shape moves by exactly one column in each step, and the values are only handed on. For $r = 0$ nothing moves, and nothing is changed. For all other $r$ the chord may lie beside the curve.
:::

A value on a chord is never above the higher end and never below the lower one. So each new value is an average of two old ones. This has two consequences. The table can never show a value that is higher than all old ones. And an error that has been made is not enlarged later. The errors of all steps only add up, and the error of a chord is well known.

:::atom ana.grid.upwind | Reading between two points
Let $0 \le r \le 1$, and let the shape $f$ at the start be twice differentiable with $|f''| \le M$. After any number of steps, at the time $t$, the error of the calculated values is at most

$$\frac M2\,(1 - r)\,h\,|c|\,t .$$

For $r > 1$ and for $r < 0$ there is a wave with values between $-1$ and $1$ that the rule enlarges without bound.
:::

Here is the count. If $|f''| \le M$, the chord over a piece of the length $h$ is wrong by at most $\frac M2 r(1 - r)h^2$ at the place that we need. In the time $t$ there are $\frac tk$ steps, and since $ck = rh$ this is $\frac{ct}{rh}$ steps. The product is the bound.

So half the distance and half the step in time give a bound that is half as large, for four times the work. That is slow. In practice one sees it as [a loss of height][^flat]: again and again the top is averaged with something lower, and a sharp hump becomes a gentle one.

[^flat]: ![flat]
  The hump and what is left of it after twenty steps with $r = \frac12$.

::drills between

## The other direction

Let the river flow to the left. Now $c$ and $r$ are negative. The rule from above asks the left neighbour, and the news comes from the right. By the first theorem it cannot work, and by the second one some wave explodes. One has to ask the neighbour on the side from which the water comes. For $-1 \le r \le 0$ this is

$$\text{new}(x) = (1 + r)\,\text{old}(x) - r\,\text{old}(x + h) ,$$

and all that was said holds again, seen in a mirror. For the weather this is not a small matter. The wind can turn, and the rule must turn with it.

Choose your own river. The large dot is the true top of the hump at the end, and the triangle below it shows what the table has asked for this place.

::live ana-grid/own-river

## Is it enough to hear?

There is an easy way out of the question which side to ask: ask both. This even looks like the better rule. Take for the slope at a place that of the line through its two neighbours. This is [much more exact][^middle] than the slope to a single side:

$$\begin{aligned} \text{new}(x) = \text{old}(x) &- \frac r2\,\text{old}(x + h) \\ &+ \frac r2\,\text{old}(x - h) . \end{aligned}$$

[^middle]: For a parabola the slope between two places is exactly the slope of the curve in the middle between them.

It hears from both sides, and so the first theorem allows all $r$ from $-1$ to $1$. Take a hump with the height $1$ and the width $\frac25$. Let it move by $\frac14$, with $r = \frac12$ and more and more steps.

| steps | asks the left | asks both |
|---|---|---|
| $10$ | $0.27$ | $0.54$ |
| $20$ | $0.16$ | $0.26$ |
| $40$ | $0.09$ | $0.21$ |
| $80$ | $0.05$ | $1.3$ |
| $160$ | $0.02$ | $1700$ |

These are the largest errors. The new rule becomes better for a while, and then it goes wrong more and more, although it hears everything that it should.

:::atom ana.grid.false-reach | Is it enough to hear far enough?
No. Let $c = 1$ and $0 < r \le 1$, and calculate with the rule that asks both neighbours, on finer and finer grids with this fixed $r$. There is a smooth periodic shape for which the largest error does not tend to $0$, and is even unbounded.
:::

::live ana-grid/own-river rule=both

So the condition of hearing is necessary and not sufficient. It is a question that one can ask before any calculation, and it often gives a clear no. A yes it can never give. Why the second rule explodes, and what must be asked in addition, is the story of [a wave that nobody put in](/read/dev.ana.grid.lax.wave-nobody-put-in).

::drills both

:::recall guess
What did you expect of the finer table?
:::

:::write whole-proof proof | The error of all steps
Let $0 < r \le 1$ and $c > 0$. Let $f$ be twice differentiable with $|f''| \le M$. You may use that the chord of such a function over a piece of the length $h$, at the place that divides the piece in the ratio $1 - r$ to $r$, is wrong by at most $\frac M2 r(1 - r)h^2$. Prove that after $n$ steps of the rule $\text{new}(x) = (1 - r)\,\text{old}(x) + r\,\text{old}(x - h)$ the error is at most $n\,\frac M2 r(1 - r)h^2$ at every place.
+++ hint
Compare the calculated values after $n + 1$ steps with what the rule would make of the *true* values after $n$ steps.
+++
Let $u_n(x) = f(x - nrh)$ be the true shape after $n$ steps, $v_n$ the calculated one, and $E_n$ the largest error $|v_n(x) - u_n(x)|$, more exactly the least upper bound. We have $E_0 = 0$. Write $S$ for the rule.

Then $v_{n+1} - u_{n+1} = (Sv_n - Su_n) + (Su_n - u_{n+1})$.

The first bracket is $(1 - r)(v_n - u_n)(x) + r(v_n - u_n)(x - h)$. The two weights are not negative and add up to $1$. So its absolute value is at most $E_n$.

The second bracket is the error of a chord of $u_n$. The second derivative of $u_n$ is also at most $M$ in absolute value, since $u_n$ is a shifted $f$. So this bracket is at most $\frac M2 r(1 - r)h^2$.

Together $E_{n+1} \le E_n + \frac M2 r(1 - r)h^2$, and the claim follows by induction.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Before you calculate, ask from where the true value gets its news, and from where the calculated one gets it. If the first place is not among the second ones, every refinement is wasted.
- For a shape that moves, everything depends on $r = \frac{ck}h$, the number of columns that it moves in one step.
- To read between two old values is to average. Averages do not enlarge errors, but they flatten.
- Hearing enough is necessary. It does not protect against an explosion.
:::

## Problems

::problem x.ana.grid.string

:::write changing-river proof | A river with rapids
The speed of a river depends on the place: at the place $x$ it is $c(x)$, with $0 \le c(x) \le 3$ everywhere. One calculates with

$$\begin{gathered} \text{new}(x) = (1 - \varrho)\,\text{old}(x) + \varrho\,\text{old}(x - h) \\ \text{with } \varrho = \frac{c(x)\,k}h . \end{gathered}$$

Find the longest step $k$ for which you can promise, whatever $c$ is within these bounds, that no new value is ever greater than the greatest old one. Show that a longer step can break the promise.
+++ hint
When is the new value an average?
+++
The promise holds for $k \le \frac h3$. Then $0 \le \varrho \le 1$ at every place. So each new value is an average of two old ones, and it is not greater than the greater of the two.

Let $k > \frac h3$, and let the river have the speed $3$ at some place $x$. Then $\varrho > 1$ there. Let the old value be $-1$ at $x$ and $0$ at all other places. The new value at $x$ is $-(1 - \varrho) = \varrho - 1 > 0$. This is greater than all old values.

So the fastest place decides for the whole river.
:::
