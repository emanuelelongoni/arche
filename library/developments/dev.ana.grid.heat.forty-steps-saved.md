---
id: dev.ana.grid.heat.forty-steps-saved
title: Why does a finer picture of heat take so much longer?
status: draft
commission: the reading "what-heat-asks-of-grid" of the inquiry "grid" in docs/proposals/levels (issue 1645, lane numerical)
checks: dev.ana.grid.heat.forty-steps-saved/checks/
mathematics: dev.ana.grid.heat.forty-steps-saved/mathematics.yaml
assumes: []
raised: 2026-12-28
mathematics-changed: yes
---

A thin rod has the length $1$. At the beginning it has the temperature $1$ in the middle, and from there the temperature falls evenly to $0$ at both ends. The ends are kept at $0$. How warm is the middle after the time $\frac1{10}$?

We cut the rod into pieces and let neighbouring places exchange heat in small steps. Here are four calculations with the same rule.

| pieces | steps | middle |
|---|---|---|
| $10$ | $20$ | $0.307$ |
| $20$ | $80$ | $0.3034$ |
| $100$ | $2000$ | $0.3022$ |
| $100$ | $1960$ | $9 \cdot 10^{29}$ |

The true value is $0.3021$. The third calculation is good, and it was a thousand times the work of the first one. In the last one somebody has saved forty steps out of two thousand.

:::write guess line
Each step of the last calculation is only two percent longer than in the one before. What could happen in a step that is a little too long?
:::

## What a place gives away

The rule is simple. Heat flows from a warmer place to a colder one, in proportion to the difference. So in one step each place receives from each neighbour $s$ times the difference, with one fixed number $s$:

$$\begin{aligned} \text{new}_j = \text{old}_j &+ s\,(\text{old}_{j-1} - \text{old}_j) \\ &+ s\,(\text{old}_{j+1} - \text{old}_j) . \end{aligned}$$

What is $s$? The law of heat is $u_t = u_{xx}$, where the units are chosen so that no further number occurs. The two differences together are about $h^2u_{xx}$, if $h$ is the distance of the places. In the time $k$ the temperature changes by about $k\,u_{xx}$. So

$$s = \frac k{h^2} .$$

:::pause
One place has the temperature $100$, and all others have $0$. What are the new values there and beside it for $s = \frac12$? And for $s = \frac35$?
+++
For $s = \frac12$ the place itself gets $100 - 50 - 50 = 0$, and each neighbour $50$. For $s = \frac35$ each neighbour gets $60$, and the hot place has $100 - 120 = -20$ left.
:::

The second case is absurd. [A place has given away more than it had.][^gives] Now it is colder than everything around it. In the next step it will receive too much, and so on, with larger and larger amounts. We see it best if we collect the terms:

$$\text{new}_j = s\,\text{old}_{j-1} + (1 - 2s)\,\text{old}_j + s\,\text{old}_{j+1} .$$

[^gives]: ![gives]
  One hot place, after one step. On the left $s = \frac12$, on the right $s = \frac35$.

The three weights always add up to $1$. For $s \le \frac12$ none of them is negative, and the new value is an average. It lies between the coldest and the warmest of the three old ones. For $s > \frac12$ a place counts its own old temperature with a minus sign.

:::atom ana.grid.heat-steps | Heat on a grid, by averages
Let $s = \frac k{h^2} \le \frac12$. Then no new value is above the highest or below the lowest old one. If the true solution has continuous derivatives $u_{tt}$ and $u_{xxxx}$ that are at most $M$ in absolute value, the error at the time $t$ is at most

$$t\,M\Bigl(\frac k2 + \frac{h^2}{12}\Bigr) .$$

If $s > \frac12$, the values $1, -1, 1, -1, \dots$ are multiplied by $1 - 4s < -1$ in each step.
:::

The bound for the error comes about as for [a river](/read/dev.ana.grid.reach.news-too-late): one step is nearly right, and averages do not enlarge the errors that are there already.

Now look at our table. With $100$ pieces $h^2$ is $\frac1{10\,000}$. So a step may have at most the length $\frac1{20\,000}$, and up to the time $\frac1{10}$ these are exactly $2000$ steps. With $1960$ steps $s$ is about $0.51$. The jagged pattern $1, -1, 1, \dots$ is then multiplied by about $-1.04$ in each step, and [a trace of it](/read/dev.ana.grid.lax.wave-nobody-put-in) was in the corner of the start.

:::pause
Somebody wants a picture that is ten times as fine as the one with $100$ pieces. How many steps are needed, and how much more work is it?
+++
$h$ is divided by $10$ and $h^2$ by $100$. So there are $200\,000$ steps, a hundred times as many. Each step has ten times as many places. The work is multiplied by $1000$.
:::

Take your own rod. The faint line is the start, and $s$ and the number of steps are yours.

::live ana-grid/own-rod

::drills give

## A walker on the rod

For the longest step that is allowed, $s = \frac12$, the rule becomes very short. A place forgets its own temperature and takes the mean of its two neighbours:

$$\text{new}_j = \tfrac12\bigl(\text{old}_{j-1} + \text{old}_{j+1}\bigr) .$$

This is a game with a coin. A walker stands at the place $j$. They toss a coin in each step and go one place to the left or to the right. On a line without ends, the value after $n$ steps at the place $j$ is [the average temperature][^walker] that the walker finds after $n$ tosses, if each place still shows its temperature from the start.

[^walker]: ![walker]
  Six tosses. The value after $n$ steps is an average over all $2^n$ walks.

:::pause
Why is this so after two steps?
+++
The value is the mean of the two neighbouring values after one step, and each of these is the mean of two old values. So it is $\frac14(\text{old}_{j-2} + 2\,\text{old}_j + \text{old}_{j+2})$. The walker comes to $j - 2$ and to $j + 2$ with the chance $\frac14$ each, and back to $j$ with the chance $\frac12$.
:::

How far does a walker come? The steps to both sides nearly cancel. The mean of the *square* of the distance is $n$ after $n$ tosses, so typically one is only about $\sqrt n$ places away. To feel something that is ten times as many places away, one has to toss a hundred times as often. That is why the finer grid needs so many steps. The walker's places are smaller, and [the walker's way to cross them][^spread] is slow.

[^spread]: In true lengths the mean square is $nh^2$. With $k = \frac12h^2$ this is $2nk = 2t$. It does not depend on the grid, and it is the same number that belongs to [the true spreading of heat](/atom/ana.pde.heat-kernel).

## No clever rule with near neighbours

Perhaps another rule is better. It could ask two neighbours on each side, or ten, and weigh them in a clever way. For the river the step was allowed to be as long as the distance of the places divided by the speed. Could one have the same here, $k = h$ or at least $k = \frac h{100}$?

In a step a rule with $p$ neighbours on each side hears from places at most $ph$ away. After the time $t$ these are places at most $ph \cdot \frac tk$ away. If $\frac kh$ is always the same number, this is a fixed stretch, and on a line without ends there are places outside of it. But heat has no greatest speed. [A fire that is lit anywhere][^fire], however far away, warms every place at once, if only by a tiny amount. So the table is deaf again to something that the truth hears.

[^fire]: In the law $u_t = u_{xx}$, that is. Nature has a greatest speed. For the temperatures of a rod the difference is far too small to be measured.

:::atom ana.grid.heat-reach | Heat is felt everywhere at once, a grid is not
On a line without ends let each step of the length $k$ ask at most $p$ neighbours on each side, on a grid with the distance $h(k)$. If at some place, at some time $t > 0$, the calculated values converge to the true ones for all continuous starts $f \ge 0$ that are $0$ outside a bounded interval, then $\frac k{h(k)} \to 0$.
:::

So on a long line no such rule can take steps in proportion to $h$, as for a river. The argument never looked at the weights, so better ones cannot help. Our short rod is soon heard from end to end, if $k = \frac h{100}$. There the argument says nothing, and one has to look at [the waves](/read/dev.ana.grid.lax.wave-nobody-put-in) instead.

## Ask at the end of the step

There is one way out, and it changes the question. In our rule the exchange depends on the *old* temperatures. But during a long step they are out of date. Let the places exchange heat according to their *new* temperatures:

$$\begin{aligned} \text{new}_j = \text{old}_j &+ s\,(\text{new}_{j-1} - \text{new}_j) \\ &+ s\,(\text{new}_{j+1} - \text{new}_j) . \end{aligned}$$

Now the unknown values stand on both sides. No place can be calculated alone, since each equation contains the neighbours too, and these contain their neighbours. One has to solve a system of equations in each step. In this way every place hears from every other one in a single step, and the last theorem does not apply.

:::pause
Is there a danger again that a place becomes hotter than all were before? Look at a place with the *greatest new* temperature. What does the equation say about it?
+++
Both neighbours are at most as warm, so both differences are at most $0$. So the greatest new temperature is at most the old temperature at the same place. It was already as hot before.
:::

That is the whole proof. Nothing was solved, and nothing was said about $s$. In the same way the coldest new place was at least as cold before. If all old values are $0$, all new ones are $0$ too, and so the system [has exactly one solution][^square].

[^square]: There are as many equations as unknowns. If the equations with $0$ on the right side have only the solution $0$, then every right side has exactly one solution.

:::atom ana.grid.heat-implicit | Asking the neighbours at the end of the step
On a ring of $N$ places let $s > 0$ be any number. The equations for the new values have exactly one solution, and no new value is above the highest or below the lowest old one. With the same $M$ as before the error at the time $t$ is again at most

$$t\,M\Bigl(\frac k2 + \frac{h^2}{12}\Bigr) .$$
:::

The same argument works for a rod whose ends are kept at $0$. For our rod with $100$ pieces one gets

| steps | $20$ | $100$ | $200$ |
|---|---|---|---|
| $s$ | $50$ | $10$ | $5$ |
| middle | $0.309$ | $0.3036$ | $0.3029$ |

Twenty steps already give a useful picture, where the other rule needed two thousand. One pays with a system of equations in each step. For a rod this is cheap. Each equation has only three unknowns, and elimination from one end to the other takes a few operations for each place. For a plate or a block it is [a large system](/read/dev.lin.numeric.descent.narrow-valley), and a subject of its own.

The number $s$ no longer has a limit. But the step has not become exact by this. The bound still contains $\frac k2$, and a long step is a coarse one. It is only never absurd. It is the same remedy that helped [the hasty thermometer](/read/dev.ana.steps.stiff.hasty-thermometer).

::live ana-grid/own-rod show=new

The third rule in this picture takes the mean of the old and the new exchange. It is more exact for smooth temperatures, and people like it. But it has lost the argument with the hottest place.

::drills new

:::recall guess
What went wrong in the step that was a little too long?
:::

:::write whole-proof proof | The hottest place
On a ring of $N$ places let $v_j$ be the old and $w_j$ the new temperatures, with $w_j - s\,(w_{j+1} - 2w_j + w_{j-1}) = v_j$ for all $j$, where $s > 0$. Suppose that in the same step a second calculation begins with $v_j + \delta_j$, where $|\delta_j| \le \varepsilon$, and arrives at $w_j + \eta_j$. Prove that $|\eta_j| \le \varepsilon$ for all $j$.
+++ hint
Which equations do the numbers $\eta_j$ satisfy?
+++
Subtract the two systems of equations. This gives $\eta_j - s\,(\eta_{j+1} - 2\eta_j + \eta_{j-1}) = \delta_j$ for all $j$.

Let $\eta_j$ be the greatest of these numbers. Then $\eta_{j+1} - \eta_j \le 0$ and $\eta_{j-1} - \eta_j \le 0$. As $s > 0$, we get $\eta_j \le \delta_j \le \varepsilon$. So all of them are at most $\varepsilon$.

Let $\eta_i$ be the smallest one. In the same way $\eta_i \ge \delta_i \ge -\varepsilon$. So all of them are at least $-\varepsilon$.

In particular one step never enlarges an error.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If a rule is an average, nothing absurd can happen. For heat with the old neighbours this means $k \le \frac12h^2$.
- To go $n$ places, a walker with a coin needs about $n^2$ steps. So a picture that is ten times as fine costs a hundred times as many steps.
- Heat is felt everywhere at once. A rule that asks a fixed number of near neighbours cannot take steps in proportion to the distance of the places.
- Look at the hottest place. This is often enough to show that nothing grows, without a formula for the solution.
:::

## Problems

::problem x.ana.grid.hot-point

:::write plate proof | A plate
On a plate with a square grid each place has four neighbours, and one calculates with
$$\text{new} = (1 - 4s)\,\text{old} + s\,\Sigma ,$$
where $\Sigma$ is the sum of the old values at the four neighbours and $s = \frac k{h^2}$. For which $s > 0$ is every new value an average of old ones? Find a pattern on an infinite plate that is enlarged without bound if $s$ is greater. How much more work is a picture that is ten times as fine?
+++ hint
Think of a chessboard.
+++
The new value is $(1 - 4s)$ times the old one plus $s$ times each neighbour. The weights add up to $1$. They are all at least $0$ exactly for $s \le \frac14$.

Let the old values be $1$ on the white squares and $-1$ on the black ones. All neighbours of a place have the opposite value. So the new value is $1 - 4s - 4s = 1 - 8s$ times the old one. For $s > \frac14$ this number is less than $-1$, and its powers are not bounded.

With $\frac h{10}$ in place of $h$ one needs a hundred times as many steps, each with a hundred times as many places. The work is multiplied by $10\,000$.
:::
