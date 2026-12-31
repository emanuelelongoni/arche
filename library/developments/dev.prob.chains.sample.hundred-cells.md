---
id: dev.prob.chains.sample.hundred-cells
title: How can one draw from a set that one cannot list?
status: draft
commission: the reading "how-can-one-sample-from" of the inquiry "chains" in docs/proposals/levels (issue 3234)
mathematics: dev.prob.chains.sample.hundred-cells/mathematics.yaml
raised: 2026-12-30
mathematics-changed: yes
assumes: [dev.prob.chains.backwards.two-dogs, dev.prob.chains.shuffle.lowest-card]
---

Colour the $100$ cells of a square grid with $9$ colours, so that cells with a common side always have different colours. There are very many ways to do this. Go through the rows from top to bottom, and through each row from left to right. Then only the neighbours above and to the left can have a colour already. So one has $9$ choices for the first cell and at least $7$ for each other one. There are more than $7^{100}$ ways, and this is a number with $85$ digits.

*Draw one of them, all with the same chance.*

One cannot write a list and throw a dart at it. There is [a formula for the number of ways][^formula], but it is a sum with $2^{180}$ terms.

[^formula]: Let $E$ be the set of the $180$ common sides. For a set $F$ of sides join the cells on both sides of each of them, and let $k(F)$ be the number of pieces, single cells included. There are $9^{k(F)}$ colourings with equal colours across every side in $F$. By inclusion and exclusion the number of right colourings is $\sum_{F \subseteq E}(-1)^{|F|}\,9^{k(F)}$.

:::write guess line | Write your guess
How would you do it? Write down the first method that comes to your mind.
:::

## Two methods that fail

"Give every cell a colour, independently and each colour with the same chance, and begin again if it is wrong." This is fair. But divide the grid into $25$ squares of four cells. For each of them the chance to be right is $\frac{8^4 + 8}{9^4} \approx 0.63$, and for all $25$ at once it is less than $\frac1{100\,000}$. And the sides between the squares make it [smaller still][^borders].

[^borders]: In a square of four cells, two opposite cells are equal in $9 \cdot 8^2$ right colourings and different in $9 \cdot 8 \cdot 7^2$. Together this is $8^4 + 8 = 4104$. Now let all $25$ squares be right, and join them one after the other, each to one that is already there. Look at one common side only each time. The new cell there has every colour with the same chance, so the side is right with the chance $\frac89$. These $24$ sides alone make the chance smaller by the factor $\left(\frac89\right)^{24} < \frac1{16}$.

"Go from cell to cell in a fixed order, and choose one of the colours that are still allowed, each of them with the same chance." This always succeeds. But is it fair?

:::pause
Try it with $3$ colours on a row of three cells. First colour the two outer cells, then the one in the middle. How often do the outer cells get the same colour? How often should they?
+++
With this method the outer cells are coloured independently, so they are equal with the chance $\frac13$. If they are equal, there are $2$ choices for the middle, otherwise only $1$. So there are $3 \cdot 2 = 6$ colourings with equal outer cells and $6 \cdot 1 = 6$ with different ones. They should be equal in *half* of all cases. *Every colouring can occur, but not equally often.*
:::

On our grid this happens [for every fixed order of the cells][^order], if all colours that are allowed at a cell get the same chance.

[^order]: Take a colouring like a chessboard with two colours, and a second one in which one neighbour of the last cell has a third colour instead. In the first one the neighbours that are coloured already never forbid more than one colour. In the second one they forbid at least as many each time, and at the last cell two. So the second colouring has fewer choices on its way, and a larger chance than the first one.

So here is a third idea. *Begin with any colouring and change it a little, again and again.* Walk about in the set that one cannot list, until the start is forgotten. One only needs to see the next step.

## First the goal, then the chain

What we want is given: a distribution $\pi$ on a finite set $S$. What we look for is a chain for which $\pi$ is stationary, so that one step does not change it: $\pi P = \pi$. [The balance between every two states](/read/dev.prob.chains.backwards.two-dogs) shows how to build it, because it is a condition on pairs only.

Suppose that we have some rule that proposes a next state, and that it proposes $y$ from $x$ as often as $x$ from $y$. We want to correct it such that $\pi_xp_{xy} = \pi_yp_{yx}$.

:::pause
Let $y$ be twice as frequent as $x$ in $\pi$, and $\pi_x > 0$. A step from $x$ to $y$ is proposed with the same positive chance as one from $y$ to $x$. Suppose that we accept every step from $x$ to $y$. How often must we refuse one from $y$ to $x$?
+++
Every second time. Then $\pi_y \cdot \frac12 = \pi_x$, and as much goes one way as the other. *One always accepts the way to the more frequent state, and the way back only with the chance $\frac{\pi_x}{\pi_y}$.* If one refuses, one stays where one is.
:::

:::atom prob.chains.metropolis | The Metropolis algorithm
Let $\pi_x > 0$ for all $x$ in a finite set, and let a rule propose $y$ from $x$ with the chance $q_{xy} = q_{yx}$. Accept the proposal with the chance $\min\left(1, \frac{\pi_y}{\pi_x}\right)$, and otherwise stay at $x$. This chain is in balance with $\pi$. If one can get everywhere with the proposals, $\pi$ is its only stationary distribution.
:::

*Only the quotients of the weights are needed.* If each state has a weight and one cannot calculate the sum of all weights, this does not matter: it cancels. Nicholas Metropolis and his coauthors used this in 1953 to calculate how particles arrange themselves. Drawing in this way is called *Markov chain Monte Carlo*.

For our grid we take the right colourings as states, all with the same weight. So we begin with a right colouring, accept every change that gives a right one, and refuse the others. The rule becomes very simple.

*In each step choose a cell and a colour, independently of each other and of the past, each cell and each colour with the same chance. Give the cell this colour, unless one of its neighbours has it.*

A right colouring stays right in this way. One can use the same rule for a wrong one, too, like the left grid below, which begins with one colour everywhere. No step makes a new pair of equal neighbours, and with nine colours the old ones disappear little by little, because there is always a colour that no neighbour has.

If one can go from one right colouring to another by a change in a single cell, this step has the chance $\frac1{900}$, and the step back too. So the uniform distribution on the right colourings is in balance.

::live prob-chains/own-grid

::drills refuse

## Two walkers who come closer

With $9$ colours the two grids of the experiment, which obey the same instructions, are equal after a while. [That this must happen some day][^some-day] is not hard to see. But when?

[^some-day]: Let the instructions be independent, each cell and each colour with the same chance. Suppose that the next $100$ instructions name all cells one after the other, each with a colour that no neighbour has in either grid. This is possible, because at most $8$ colours are excluded. Then both grids accept each time, and in the end they are equal. The chance of one such list of instructions is $900^{-100}$, wherever the grids are. This is very small, but it is the same in every block of $100$ steps, and so with certainty it happens some day.

How long must one walk? Now this is the whole question. The matrix has more than $7^{100}$ rows. We know its eigenvalue $1$, but we cannot find the others by calculating with such a matrix. But we can [let two walkers run and wait until they meet](/read/dev.prob.chains.forget.six-starts).

Each walker carries a whole colouring. Both may obey the same instructions. Let us begin with the smallest difference: *the two grids differ in one single cell $v$.*

:::pause
Give both walkers the same instruction, "the cell $u$ gets the colour $c$". Which instructions make the two grids equal? Which ones can create a second difference?
+++
If $u = v$ and $c$ is not a colour of a neighbour of $v$, both get $c$ there, and the grids are equal. At least $9 - 4 = 5$ of the colours do this.

A new difference can only arise at a neighbour $u$ of $v$, if $c$ is one of the two colours that $v$ has in the two grids. Then one walker refuses and the other one perhaps does not. These are at most $4 \cdot 2 = 8$ instructions.
:::

There are $900$ instructions. So after one step the average number of differences is at most $1 - \frac5{900} + \frac8{900}$. This is more than $1$. *The two grids do meet, but this estimate does not show how soon.*

But nobody forces us to give both walkers the same instruction. Each of them alone must follow the rule, and [this is the only condition](/read/dev.prob.chains.forget.six-starts).

:::pause
Let $v$ be red in the first grid and blue in the second one. If the cell is a neighbour of $v$, change the instruction for the second walker: for "red" they read "blue", and for "blue" they read "red". What happens for "red", and what for "blue"?
+++
For "red" the first walker refuses, because $v$ is red in their grid. The second one reads "blue" and refuses as well, because $v$ is blue in theirs. *Nothing happens.* For "blue" the first one reads "blue" and the second one "red", and a new difference may arise. So of the two colours that could do harm only one is left.
:::

:::figure swap
Two grids that differ in one cell. If the instruction concerns a neighbour of this cell, the second walker exchanges the two colours. Then of the two instructions that could do harm at this neighbour only one can still do any.
:::

And each walker alone still gets every colour with the same chance. Now at most $4$ instructions do harm and at least $5$ do good. After one step the average number of differences is at most
$$1 - \frac5{900} + \frac4{900} = 1 - \frac1{900} .$$

::drills closer

## From neighbours to all pairs

This was for two grids that differ in one cell. What about two that differ in $k$ cells?

Go from one to the other by changing one cell after the other. This gives a row of $k + 1$ grids, and any two that stand side by side differ in one cell. Now give an instruction to the first grid. It decides the instruction for the second one, this one decides the instruction for the third one, and so on, each time by our rule.

:::pause
How many differences are there on average between the first and the last grid after this step?
+++
At most as many as between the grids side by side, all added up. So at most $k\left(1 - \frac1{900}\right)$ on average. *If neighbours come closer, all pairs come closer.*
:::

There is a small trap. The grids in between may be wrong colourings, with equal colours side by side. So we define the chain for *all* colourings, right or wrong, with the same rule.

The [*distance* of two distributions](/read/dev.prob.chains.shuffle.lowest-card) is the largest difference between the two chances of an event.

:::atom prob.mixing.path-coupling | It is enough to look at neighbours
Join certain pairs of states of a chain by lines, such that one can get from every state to every other one along the lines. Such a pair is called a pair of neighbours. The way between two states is the least number of lines from one to the other, and $D$ is the longest way. Suppose that for each two neighbours $x, y$ two walkers can make their next step in such a way that the way between them is at most $r$ on average. Then after $t$ steps the distance of the distribution from a stationary one is at most $r^tD$, for every start.
:::

For our grid the neighbours are the colourings that differ in one cell. So $D = 100$ and $r = 1 - \frac1{900}$. After $t$ steps two walkers who are connected by our rule have on average at most $100\,r^t$ differences.

:::pause
Why does this bound the chance that they are still different? For which $t$ is it less than one percent?
+++
If they are different, there is at least one difference. So the chance is at most the average number, $100\,r^t$. This is less than $\frac1{100}$ for every $t \ge 8285$, because $\frac{\log10\,000}{-\log(1 - 1/900)} \approx 8284.7$. *So after $8290$ steps the chance of every event differs from that for a fair draw by less than one percentage point.*
:::

The set has more than $7^{100}$ elements, and a few thousand steps are enough. We have not counted the set, and we did not need to.

The same proof holds for any cells, whichever of them are neighbours, as long as there are more than twice as many colours as any cell has neighbours. One then speaks of a *graph*: its points are the cells, and its lines join neighbours. By $\log$ we mean the natural logarithm.

:::atom prob.mixing.colourings | Random colourings
Let a graph have $n \ge 1$ points, each with at most $\Delta$ neighbours, let there be $q > 2\Delta$ colours, and let $\varepsilon > 0$. In each step choose a point and a colour, independently of each other and of the past, each with the same chance, and give the point this colour unless a neighbour has it. After $t \ge \frac q{q - 2\Delta}\,n\log\frac n\varepsilon$ steps the distance from the uniform distribution on the right colourings is at most $\varepsilon$, whatever colouring one begins with.
:::

::drills pairs

:::write whole-proof proof | One cell apart
A graph has $n$ points, each with at most $\Delta$ neighbours, and there are $q$ colours. In each step a point and a colour are chosen, independently of each other and of the past, each with the same chance, and the point gets the colour unless a neighbour has it. Two colourings differ only at the point $v$. Give instructions for two walkers such that each one alone follows the rule and the average number of differences after one step is at most $1 - \frac{q - 2\Delta}{nq}$.
+++ hint
Exchange two colours at the neighbours of $v$.
+++
Let $v$ have the colour $a$ in the first and $b$ in the second colouring. Choose a point $u$ and a colour $c$ for the first walker. The second one takes the same $u$, and the same $c$ if $u$ is not a neighbour of $v$. If $u$ is a neighbour of $v$, they exchange $a$ and $b$ and leave the other colours as they are. For each $u$ this permutes the colours, so the second walker, too, gets every pair with the same chance.

*The point $v$.* Its neighbours have the same colours in both. At least $q - \Delta$ colours do not occur there. With one of these, both get the same colour at $v$, and no difference is left. With another one nothing changes.

*A neighbour $u$ of $v$.* For $c = a$ the first walker refuses because of $v$. The second one reads $b$ and refuses because of $v$. For $c = b$ a second difference may arise at $u$. For any other colour the neighbours of $u$ other than $v$ decide, and these are the same in both. So nothing new arises.

*Any other point.* The point and its neighbours look the same in both, so the same happens.

So on average the number is at most $1 - \frac{q - \Delta}{nq} + \frac\Delta{nq} = 1 - \frac{q - 2\Delta}{nq}$.
:::

:::recall guess
One walks about in the set. A chain that chooses a cell and a colour in each step and refuses what is forbidden is so near to a fair draw after $8290$ steps that no event is wrong by more than one percentage point. If your method was to go from cell to cell with allowed colours, it can still serve you: it gives the colouring with which the walk begins. This was your guess:
:::

The result is only nearly fair, and one has to know a bound for the time. Can one [stop at the right moment and draw exactly](/read/dev.prob.chains.past.two-rooms)?

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To draw from a set, build a chain that has the wanted distribution, and walk until the start is forgotten.
- Refuse just often enough. Only quotients of weights are needed.
- Two walkers may get different instructions, as long as each one alone sees the right chances. Choose them so that they come closer.
- If neighbours come closer on average, all pairs do.
:::

## Problems

:::write stuck proof | Too few colours
(a) Two cells lie side by side, and there are $2$ colours. Begin with a right colouring and use the rule of the text. What happens?

(b) A ring has four cells, each with two neighbours, and there are $3$ colours. Can one get from every right colouring to every other one?

(c) What does the theorem say about these two cases?
+++ hint
In (b) think of the colourings with two colours and of those with three. In which of them can a cell be changed?
+++
(a) Nothing. Each cell may only get the colour that it has already. So the walk stays for ever at its start, although there are two right colourings.

(b) Yes. Call the cells $1, 2, 3, 4$ around the ring. If all three colours occur, two cells have the same colour. They are not neighbours, so they lie opposite each other, say $1$ and $3$. Then $2$ and $4$ have different colours, and $4$ can take the colour of $2$. So one comes to a colouring with two colours, of the form $a, b, a, b$. From there the cells $2$ and $4$ can both be changed to the third colour, one after the other, and likewise $1$ and $3$. From $a, b, a, b$ one reaches $a, c, a, c$, then $b, c, b, c$, then $b, a, b, a$, and in this way all six colourings with two colours. As every step can be undone, all can be reached from all.

(c) Nothing. In (a) we have $\Delta = 1$ and $q = 2$, in (b) $\Delta = 2$ and $q = 3$. In both cases $q > 2\Delta$ is false. *The theorem gives a condition that is enough. It does not say that fewer colours fail.*
:::

:::write count proof | From drawing to counting
Let $G$ be a graph with finitely many points, $n$ of them, and an edge between $u$ and $v$. Each edge joins two different points, and no two edges join the same two. Let each point have at most $\Delta$ neighbours, and let there be $q > \Delta$ colours. Let $G'$ be the same graph without this edge.

(a) Show that among the right colourings of $G'$ the share of those in which $u$ and $v$ have different colours is at least $\frac{q - \Delta}{q - \Delta + 1}$.

(b) Suppose that one can draw from the right colourings of $G$, and also of every graph that is left if one takes away edges of $G$, all with the same chance and independently. How can one find the number of the right colourings of $G$ approximately?
+++ hint
For (a) take a right colouring of $G'$ in which $u$ and $v$ have the same colour, and give $u$ another one.
+++
(a) Call a right colouring of $G'$ good if $u$ and $v$ have different colours, and bad otherwise. In a bad one give $u$ any colour that no neighbour of $u$ in $G$ has. There are at least $q - \Delta$ of them, and each makes a good colouring. From the good one the bad one can be found again: give $u$ the colour of $v$. So there are at least $q - \Delta$ times as many good ones as bad ones, and this is the claim.

(b) The good colourings of $G'$ are exactly the right colourings of $G$. So the number for $G$ is the number for $G'$ times this share, and the share can be estimated by drawing often from the colourings of $G'$. Take away one edge after the other. At the end there is a graph with $n$ points and no edges, with $q^n$ colourings. *The number is $q^n$ times a product of shares, one for each edge.*

How often must one draw? Let there be $m \ge 1$ edges, and let the result be wrong by at most the part $\delta$ of the true number, with $0 < \delta < 1$. It is enough if each share is wrong by at most the part $\frac\delta{2m}$ of itself, because $\left(1 + \frac\delta{2m}\right)^m \le e^{\delta/2} \le 1 + \delta$ and $\left(1 - \frac\delta{2m}\right)^m \ge 1 - \frac\delta2$. By (a) each share is at least $\frac12$, so an error of $\frac\delta{4m}$ is allowed. For each share take $L \ge 1$ independent draws, and as its estimate the part of them in which $u$ and $v$ have different colours. The mean of this estimate is the true share, and its variance is at most $\frac1{4L}$. So by Chebyshev's inequality the chance that any of the $m$ shares is worse is at most $m \cdot \frac1{4L} \cdot \frac{16m^2}{\delta^2} = \frac{4m^3}{L\delta^2}$. The number of draws need not grow faster than a power of $m$. (If one draws with our chain, the draws are only nearly fair, and the theorem on the time needs $q > 2\Delta$.)
:::

:::write swap proof | Name a card and a place
A deck has $n \ge 2$ cards in a row. In each step a card $c$ and a place $p$ are chosen, independently of each other and of the past and each with the same chance, and $c$ is exchanged with the card at the place $p$. Two decks in different orders get the same instructions. Let $D$ be the number of places at which they have different cards. Show that $D$ never grows, and that from $D$ it becomes smaller with a chance of at least $\left(\frac Dn\right)^2$.
+++ hint
Call a card settled if it lies at the same place in both decks. Look at the four cases, whether $c$ and the place $p$ are settled.
+++
There are $n - D$ settled cards, and they lie at $n - D$ places, which we also call settled. The other $D$ cards lie at the other $D$ places, in both decks. After the step $c$ lies at $p$ in both decks, so it is settled then.

If $c$ and $p$ are settled, both decks do the same with the same two cards, and $D$ stays. If $c$ is settled at a place $r$ and $p$ is not settled, then $c$ is settled at $p$ now, and the two different cards from $p$ come to $r$. So $D$ stays. If $c$ is not settled and $p$ is, with the card $e$, then $c$ becomes settled at $p$, and $e$ goes to two different places. So $D$ stays. If neither is settled, no settled card is moved and $c$ becomes settled, so $D$ becomes smaller.

The last case has the chance $\frac Dn \cdot \frac Dn$. *From this one gets that two decks agree after less than $\frac23n^2$ steps on average.* [The rest of the argument](/atom/x.prob.mixing.swap-any-two) is a sum of reciprocal squares.
:::
