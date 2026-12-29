---
id: dev.ana.grid.fronts.nothing-left-to-average
title: Why does a sharp front blur or ripple?
status: draft
commission: the reading "why-front-blurs-or-ripples" of the inquiry "grid" in docs/proposals/levels (issue 1645, lane numerical)
checks: dev.ana.grid.fronts.nothing-left-to-average/checks/
mathematics: dev.ana.grid.fronts.nothing-left-to-average/mathematics.yaml
assumes: []
raised: 2026-12-28
mathematics-changed: yes
---

Warm water, then cold water, and a sharp front between them. The river moves the front by half a column in each step. In the table warm is $1$ and cold is $0$, and at the start the values are $1$ at all places up to $0$.

The new value at a place is the old one half a column to the left. The table has no value there, so we have to guess it from the neighbours. The first guess is read from a [straight line][^chord] through two values, the second one from a parabola through three. Here is the table after eight steps, when the front has come to the place $4$.

| place | $0$ | $1$ | $2$ | $3$ | $4$ | $5$ | $6$ | $7$ |
|---|---|---|---|---|---|---|---|---|
| line | $1$ | $1$ | $.96$ | $.86$ | $.64$ | $.36$ | $.14$ | $.04$ |
| parabola | $.95$ | $1.06$ | $1.17$ | $.99$ | $.56$ | $.21$ | $.05$ | $.01$ |
| the river | $1$ | $1$ | $1$ | $1$ | $1$ | $0$ | $0$ | $0$ |

[^chord]: The first rule is the one of [How fast must a grid pass on the news?](/read/dev.ana.grid.reach.news-too-late), with $r = \frac12$.

The line has made a gentle slope of the front. The parabola keeps it steeper, but behind it there is water that is warmer than any water ever was.

:::write guess line
A line is too simple, and a parabola goes too far. Is there a better curve, or a better choice of the numbers in the rule, that keeps the front steep and never invents a new heat?
:::

## What a front writes into the table

All rules of this kind have the same form. Each new value is a sum of old ones with fixed weights:

$$\text{new}(j) = \sum_m a_m\,\text{old}(j - m) .$$

The weight $a_m$ belongs to the value that lies $m$ columns to the left. For $r = \frac12$ the line has the weights $a_0 = a_1 = \frac12$. The parabola has $a_{-1} = -\frac18$, $a_0 = \frac34$ and $a_1 = \frac38$.

What does such a rule make of a front in one step? The old value at $j - m$ is $1$ if $m \ge j$, and $0$ if not. So the new value at $j$ is

$$a_j + a_{j+1} + a_{j+2} + \cdots .$$

Go one place to the right, and the value falls by exactly $a_j$. [The front writes the weights into the table][^stairs], one after the other.

[^stairs]: ![stairs]
  One step of the parabola. From the left to the right the value first *rises* by $\frac18$, then it falls by $\frac34$ and by $\frac38$.

:::pause
A rule leaves everything in order if a front that falls from left to right still falls, or at least does not rise. Which weights does it need?
+++
All weights must be at least $0$. A negative weight is a place at which the new front rises.
:::

This is the first half of the answer. If no weight is negative and their sum is $1$, each new value is an average of old ones, and nothing new is invented. If one weight is negative, already the simplest front shows it.

::drills stairs

## A jump at random

So let all weights be at least $0$, with the sum $1$. Numbers of this kind have another name. They are probabilities.

Imagine that each drop of water jumps, and that it jumps by $m$ columns with the probability $a_m$. After the step the front is no longer sharp, since some drops have jumped far and others not at all. The river moves everything by $r$ columns. So we want a jump whose *mean* is $r$ and whose *spread* is as small as possible. The spread is the mean square of the distance from $r$:

$$\sum_m a_m(m - r)^2 .$$

:::pause
For the line, a drop jumps by one column with the probability $r$, and stays with the probability $1 - r$. Calculate the mean and the spread.
+++
The mean is $r$. The spread is $r(1 - r)^2 + (1 - r)r^2 = r(1 - r)$. For $r = \frac12$ it is $\frac14$.
:::

In $n$ steps the jumps add up, and so do their spreads, as for [any independent numbers][^add]. The front becomes a slope whose width is about the root of $n\,r(1 - r)$, measured in columns. After $8$ steps with $r = \frac12$ this is the root of $2$, and after $800$ steps it is ten times as much.

[^add]: This is the law of the toss of a coin. The value at the place $j$ is the probability that a drop has jumped at least $j$ columns in all $n$ steps, for the start with $1$ up to the place $0$.

How could the parabola avoid this spread? It gives the right result for every parabola, also for $\text{old}(x) = x^2$. Let us see what this demands. We ask at the place $0$. The river brings there the value $r^2$, and the rule gives $\sum a_m m^2$. If these are equal, and the mean is $r$, then

$$\begin{aligned} \sum_m a_m(m - r)^2 &= \sum_m a_m m^2 - r^2 \\ &= 0 . \end{aligned}$$

The spread is zero. But a random number without spread is not random at all! Every drop jumps by the same number of columns, and this number is $r$. So $r$ must be a whole number, and the rule does nothing but push the table along.

:::atom ana.grid.no-order | No linear rule is both sharp and orderly
(Godunov) Let a rule have finitely many fixed weights $a_m$, and let the river move everything by $r$ columns in each step.

(a) The rule never makes a larger table smaller than a smaller one exactly if all $a_m \ge 0$.

(b) If all $a_m \ge 0$ and the rule is right for $1$, $x$ and $x^2$, then $r$ is a whole number, $a_r = 1$, and all other weights are $0$.
:::

A larger number of neighbours does not help, and neither does a cleverer curve. Whoever is right for all parabolas, with an $r$ between two whole numbers, [has a negative weight][^year]. And with it goes a front that rises where it should fall.

[^year]: S. K. Godunov published this in 1959, in a work on shock waves in gases.

::drills spread

## Everything between the two

If a rule asks only the place itself and its two neighbours, and if it is right for straight lines, then one number is left to choose. Let it be the spread. For the parabola the spread is $0$, and for the line it is $r(1 - r)$. All weights in between can be tried.

::live ana-grid/own-front

You will not find an orderly rule here with less spread than the line has. This is so for any number of neighbours, as the second problem shows. Among the fixed weights that are right for lines and make no ripple, the simple first guess was the best.

## Look first

The theorem speaks about rules with fixed weights. There is a door in this sentence. A rule could look at the table *before* it chooses.

Let every column be a cell of the length $1$ with some warm water in it, and let the value be the mean heat of the cell. How is the heat distributed inside? We [put a slope into each cell][^cells], move everything by $r$, and take the new means. With slope $0$ everywhere this is the first rule again. So far we have ignored the slopes, and that is what blurred the front.

[^cells]: ![cells]
  The means, and the slopes that look at both neighbours.

Which slope is the right one? Look at the difference to the left neighbour and at the difference to the right one. If they have different signs, or if one of them is $0$, the cell is a top, a valley or the edge of a plain, and it gets the slope $0$. If they have the same sign, the cell gets the gentler one of the two, the one that is nearer to $0$.

:::pause
Why does a falling table still fall after such a step?
+++
In each cell the line falls, or it is level. It moves away from the mean by at most half of the difference to the neighbour on each side. So where two cells meet, the left line ends at or above the point where the right one begins. The whole picture is falling. It still falls when it is moved, and so do its means over the cells.
:::

In a formula, for $0 \le r \le 1$ and with the slopes $\sigma_j$,

$$\begin{aligned} \text{new}(j) = {}& (1 - r)\,\text{old}(j) + r\,\text{old}(j - 1) \\ &- \frac{r(1 - r)}2(\sigma_j - \sigma_{j-1}) . \end{aligned}$$

Here is the front with $r = \frac12$ after forty steps.

| rule | highest value | places between $0.1$ and $0.9$ |
|---|---|---|
| line | $1$ | $8$ |
| parabola | $1.20$ | $4$ |
| looks first | $1$ | $4$ |

The last rule is as steep as the parabola, and nothing is warmer than it was. It keeps every falling front falling. This is no counterexample to the theorem, for [the rule is not linear][^nonlinear]. If one adds two tables and makes a step, the result is in general not the sum of the two results. Rules of this kind were found in the years after 1970, by V. P. Kolgan and Bram van Leer among others. A great part of the calculations of flying and flowing things rests on them.

[^nonlinear]: The weights depend on the table. Such a rule can still make a larger table smaller than a smaller one. For fixed weights this and a front that rises come together, and here they do not.

::live ana-grid/own-front look=1

::drills look

:::recall guess
What had you thought of the better curve?
:::

:::write whole-proof proof | Nothing left to average
Let $a_m \ge 0$ be finitely many weights, and let $r$ be a real number. For the three tables $1$, $j$ and $j^2$ the rule $\text{new}(j) = \sum_m a_m\,\text{old}(j - m)$ gives the right values $1$, $j - r$ and $(j - r)^2$. Prove that $r$ is a whole number and that the rule only moves the table by $r$ columns.
+++ hint
Ask at the place $j = 0$, and calculate $\sum a_m(m - r)^2$.
+++
At $j = 0$ the three conditions say $\sum a_m = 1$, $-\sum a_m m = -r$ and $\sum a_m m^2 = r^2$.

So $\sum a_m(m - r)^2 = \sum a_m m^2 - 2r\sum a_m m + r^2\sum a_m = r^2 - 2r^2 + r^2 = 0$.

No term of this sum is negative, since $a_m \ge 0$. So each one is $0$, and $a_m = 0$ for all $m \ne r$. The sum of the weights is $1$, so not all of them are $0$. Hence $r$ is one of the whole numbers $m$, and $a_r = 1$. The rule is $\text{new}(j) = \text{old}(j - r)$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- One step writes the weights of a rule into a front. A negative weight is a place where the front rises.
- Weights that are not negative are the chances of a jump. The blur of the front is the spread of this jump.
- To be right for all parabolas is to have no spread. Then nothing is left to chance, and the rule can only move by whole columns.
- A theorem about fixed weights shows where to go on: choose the weights after a look at the table.
:::

## Problems

::problem x.ana.grid.parabola

:::write least-spread proof | The least spread
A drop jumps by a whole number of columns, by $m$ with the probability $a_m$, where only finitely many $a_m$ are not $0$. The mean is $r$, with $0 \le r \le 1$. Prove that the spread is at least $r(1 - r)$. For which jumps is it equal to $r(1 - r)$?
+++ hint
For every whole number $m$ one has $m(m - 1) \ge 0$.
+++
For a whole number $m$ the product $m(m - 1)$ is $0$ if $m$ is $0$ or $1$, and it is positive for all others. So $\sum a_m m(m - 1) \ge 0$, and therefore $\sum a_m m^2 \ge \sum a_m m = r$.

The spread is $\sum a_m m^2 - r^2 \ge r - r^2 = r(1 - r)$.

Equality holds exactly if $a_m = 0$ for all $m$ except $0$ and $1$. Then $a_1 = r$ and $a_0 = 1 - r$. This is the rule of the straight line. So among all orderly rules with fixed weights that are right for lines it is the one with the least blur.
:::
