---
id: dev.prob.chains.first.last-hour
title: Where does the walker arrive first?
status: draft
commission: the reading "which-goal-comes-first" of the inquiry "chains" in docs/proposals/levels (issue 3234)
mathematics: dev.prob.chains.first.last-hour/mathematics.yaml
raised: 2026-12-30
mathematics-changed: yes
assumes: [dev.prob.chains.forget.six-starts]
---

A walker stands at the twelve of a large clock. In each step they toss a fair coin and go to the next hour or to the one before. They go on until they have visited all twelve hours.

*Which hour is most probably the last one?*

:::write guess line | Write your guess
Which of the eleven other hours is most often the last, and how likely is it, roughly?
:::

::live prob-chains/own-clock

## Beside the hour

Six o'clock lies farthest away. So one would think that it must often wait until the end, and that one o'clock and eleven o'clock are hardly ever the last. Let us calculate it for six o'clock.

Before the walker can come to the six, they must stand beside it, at five or at seven. Say they come to five first.

:::pause
At this moment, what must happen from now on so that the six is the last hour of all?
+++
The walker must come to seven before they come to six. For this they must go all the way round, past the twelve, and so they visit everything else. And if they come to six before seven, then six is not the last one.
:::

Cut the clock open at the six and lay it out as a line. The walker stands one step from one end and ten steps from the other hour beside the six. They must get there before they step on the six behind them.

:::figure cut
The clock, cut open at the hour that we ask for. The walker stands beside it and must first reach the far side.
:::

This is an old friend: a gambler with one coin plays for one coin in each round, until they have $11$ coins or none. We call the chance of success $q$.

:::pause
And now the same for the hour one. Is anything different?
+++
The walker begins at the twelve, *beside the one*. To make the one the last hour, they must reach the two by going round the other way. This is again the gambler with one coin who wants $11$. So the chance is $q$, too.
:::

Take any of the eleven hours other than the twelve, and the moment at which the walker stands beside it for the first time. One can recognise this moment from the steps so far, so the walk [begins afresh there, since only the present counts](/read/dev.prob.chains.forget.six-starts). At this moment neither the hour itself nor its other neighbour has been visited. Nothing in this depends on where the twelve is. And one of the eleven hours must be the last one, so $11q = 1$.

:::atom prob.chains.last-on-circle | The last place on a circle
A fair walk on a circle with $n \ge 3$ places visits every place with certainty. Each place except the start is the last one with the same chance $\frac1{n - 1}$.
:::

So all eleven hours are equally likely, with the chance $\frac1{11}$. *It is true that on average the six is reached latest. But "last of all" is another question. For it only the game counts that begins beside the hour.*

And as a present we have calculated the gambler's chance without any calculation: whoever has one coin and wants eleven succeeds with the chance $\frac1{11}$.

::drills beside

## One step ahead

The clock helped us with its symmetry. In general there is none. Take a town with finitely many squares, in which one can get from every square to every other one, and each street can be used in both directions. Each street joins two different squares, and no two streets join the same two. In each step the walker takes one of the streets of the square where they are, each with the same chance. Two different squares are the goals, the station and the lake. What is the chance to come to the station first?

Call it $f(x)$ if the walk begins at $x$. At the station $f = 1$ and at the lake $f = 0$.

:::pause
Let $x$ be any other square with three streets, to $u$, $v$ and $w$. How is $f(x)$ connected with the values there?
+++
After one step the walker is at $u$, $v$ or $w$, each with the chance $\frac13$, and from there the walk begins afresh. So $f(x) = \frac13\bigl(f(u) + f(v) + f(w)\bigr)$. *The value is the average of the values one step later.*
:::

A function with this property outside of the goals is called *harmonic* there. One gets one equation for each square and as many unknowns. But has this system a solution, and only one?

:::pause
Suppose that two functions satisfy the equations and have the same values at the goals. Look at their difference $g$. Where does $g$ take its largest value?
+++
$g$ is an average of its values one step later, too, and it is $0$ at the goals. Let $m$ be the largest value and $g(x) = m$. If $x$ is not a goal, $m$ is an average of values that are at most $m$. So all of them are $m$. Go on like this along a way to a goal. There the value is $0$, so $m = 0$. The same holds for the smallest value. *So $g = 0$, and there is only one solution.*
:::

:::atom prob.chains.harmonic | Harmonic functions
Let a set $A$ of goals be such that one can reach $A$ from every state of a finite chain. For given values on $A$ there is exactly one function that has these values and is, at every state outside of $A$, the average of its values one step later. Its value at $x$ is the average prize if one begins at $x$ and wins the value of the goal at which one arrives first. Its largest and its smallest value are taken on $A$.
:::

Our proof with the difference shows that there is at most one such function. And there is one, the average prize. The walk comes to a goal with the chance $1$. At a goal the prize is prescribed, and everywhere else one looks one step ahead, as with the station. An average of prizes lies between the smallest and the largest one.

The theorem says more than that a solution exists. *It gives the right to guess.* Whoever finds a function that satisfies all equations, also at the goals, has found the average prize, however they found it. For the chance to come to one goal first, give this goal the prize $1$ and all others the prize $0$.

:::pause
A gambler has $k$ coins and stops as soon as they have $0$ or $N$ coins, where $N \ge 1$ and $0 \le k \le N$. In each round they win or lose one coin, each with the chance $\frac12$, independently of the other rounds. Guess the chance to reach $N$.
+++
$f(0) = 0$, $f(N) = 1$, and between them each value is the average of its two neighbours. A straight line has this property: $f(k) = \frac kN$. *So this is the answer.* For $k = 1$ and $N = 11$ it is $\frac1{11}$ again.
:::

::drills harmonic

## How long does it take?

Now let $h(x)$ be the average time from $x$ to the goal. Outside of the goal we have one step ahead the same thing with one more step:
$$h(x) = 1 + \text{the average of the values of } h \text{ one step later} ,$$
and $h = 0$ at the goal. [If the goal can be reached from everywhere, these times are finite](/atom/prob.chains.hitting-finite). And there is only one finite solution, because the difference of two of them is harmonic with the value $0$ at the goal.

:::atom prob.chains.hitting | Equations for average times
The average time $h(x)$ until one reaches a set $A$ is $0$ on $A$, and outside of $A$ it is $1$ plus the average of $h$ one step later.
:::

:::pause
A town has three squares $a$, $b$, $c$ in a row, with a street from $a$ to $b$ and one from $b$ to $c$. How long does it take on average from $a$ to $b$? How long from $b$ to $a$?
+++
From $a$ there is only the way to $b$: $1$ step. From $b$ let the time be $h$. One goes to $a$ and has arrived, or to $c$. From $c$ one must come back to $b$ first. So $h = 1 + \frac12(1 + h)$, and $h = 3$.
:::

Now the town builds a new street from $a$ to $c$. No way becomes longer by it. Surely one gets from $a$ to $b$ at least as fast as before.

:::pause
Calculate the time from $a$ to $b$ in the triangle. By symmetry it is the same from $c$.
+++
$h = 1 + \frac12h$, so $h = 2$. *Before the new street it was $1$.* The walker does not know the map. A new street is also a new way to go wrong.
:::

The way back has become shorter, from $3$ to $2$. The way there and back took $4$ steps before and takes $4$ now. That these are equal is an accident of this small town. But there is a law behind it.

:::atom prob.chains.commute | There and back
Let a connected town have $e$ streets, all of them open in both directions. Each street joins two different squares, and no two streets join the same two. A walker takes each street at a square with the same chance. Let every street be a wire with the resistance $1$. For two squares $a \ne b$ the average time from $a$ to $b$ and back is $2e$ times the electric resistance between $a$ and $b$.
:::

We do not prove it here. And [a new wire never makes a resistance larger](/atom/comb.spectra.rayleigh). *So in a connected town what cannot grow is the time for the way there and back, divided by the number of streets.* Another question is [how long a walker needs to forget where they began](/read/dev.prob.chains.slowest.last-memory).

::live prob-chains/own-streets

::drills times

:::write whole-proof proof | Only one solution
Let $A$ be a nonempty set of states of a finite chain that can be reached from every state. Two functions $f$ and $g$ agree on $A$, and outside of $A$ each of them is at every state the average of its values one step later. Prove that $f = g$.
+++ hint
Take a state at which $f - g$ is largest and follow a way to $A$.
+++
Let $d = f - g$. It is $0$ on $A$, and outside of $A$ it is the average of its values one step later: $d(x) = \sum_yp_{xy}d(y)$. There are finitely many states, so $d$ has a largest value $m$, say $d(x) = m$.

If $x \notin A$, then $0 = \sum_yp_{xy}\bigl(m - d(y)\bigr)$, and no term is negative. So $d(y) = m$ for every $y$ with $p_{xy} > 0$. There is a way from $x$ to $A$ along steps with positive chances. By the same argument $d = m$ at each state on this way, up to the first one in $A$. There $d = 0$. So $m = 0$, and $d \le 0$ everywhere.

The same holds for $g - f$. So $d \ge 0$ everywhere, and $f = g$.
:::

:::recall guess
All eleven hours are the last with the same chance $\frac1{11}$. Who says "six" is right about something else: on average it takes longer to reach the six than any other hour. From an hour $d$ steps away it takes $d(12 - d)$ steps, as one finds with a gambler who stops at $0$ or $12$. This is $36$ for the six and only $11$ for the one. But "last" does not ask how long one waits for this hour. It asks whether all the others have been visited before, and for this the walker must go round, from whatever side they come. This was your guess:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Begin to count at the moment that matters. A walk begins afresh there, if one can recognise this moment from the walk so far, like the first visit beside an hour.
- Outside of the goals look one step ahead: a chance is the average of the chances one step later, and a time is one more than the average. At the goals the values are known.
- If a harmonic function takes its largest value at a place that is not a goal, it has the same value at all places that can come next. Go on like this up to the first goal. For the difference of two solutions, and for its negative, this shows that there is only one solution, if a goal can be reached from everywhere.
- If there is only one solution, one may guess. The proof is then to check every equation, also at the goals.
- A walker without a map can lose time through a new street.
:::

## Problems

:::write clock proof | Once round the clock
How many steps does the walker need on average until all twelve hours have been visited? Find first how long a gambler plays on average who has $1$ coin and stops at $0$ or $N$, for a whole number $N \ge 2$.
+++ hint
For the gambler try $h(k) = k(N - k)$. For the clock, look at the moments at which a new hour is visited for the first time.
+++
For $h(k) = k(N - k)$ we have $h(0) = h(N) = 0$. The average of $h(k - 1)$ and $h(k + 1)$ is $k(N - k) - 1$. So $h$ satisfies the equations, and it is the only solution. For $k = 1$ the average time is $N - 1$.

At each time the visited hours lie side by side. If the walker has just come to a new hour and $j$ hours have been visited so far, with $1 \le j \le 11$, they stand at one end of these $j$ hours. Beyond this end the next hour is new, $1$ step away. Beyond the other end the first new hour is $j$ steps away. The one that is reached first is the next new hour. (For $j = 11$ both are the same hour, reached from its two sides.) This is the gambler with $1$ coin and $N = j + 1$. So it takes $j$ steps on average. In all it takes $1 + 2 + \cdots + 11 = 66$ steps.
:::

:::write coins proof | Heads, heads or heads, tails
A fair coin is thrown again and again. How many throws does it take on average until two heads have come one directly after the other? How many until heads and directly after it tails have come? Both patterns have the same chance $\frac14$ at any two given throws.
+++ hint
Use three states: nothing useful yet, the last throw was heads, finished.
+++
Let $u$ be the average number of further throws if nothing useful has come yet, and $v$ if the last throw was heads.

*Heads, heads:* $u = 1 + \frac12v + \frac12u$ and $v = 1 + \frac12u$, because tails leads back to the beginning. From the first equation $u = 2 + v$. So $u = 3 + \frac12u$ and $u = 6$.

*Heads, tails:* $u = 1 + \frac12v + \frac12u$ and $v = 1 + \frac12v$, because after heads another heads does no harm. So $v = 2$ and $u = 4$.

*Where does the difference come from?* After heads the next throw finishes "heads, heads" if it is heads, and "heads, tails" if it is tails, each with the chance $\frac12$. But if it is wrong for "heads, heads", it was tails, and one begins again with nothing. If it is wrong for "heads, tails", it was heads, and already the very next throw can finish the pattern.
:::

:::write lake proof | Guess and check
A walker moves on the squares $0, 1, \ldots, N$ of a street, with $N \ge 1$. From $k$ with $0 < k < N$ they go to $k + 1$ with the chance $\frac13$ and to $k - 1$ with the chance $\frac23$. The walk ends at $0$ or $N$. Find the chance to end at $N$ if one begins at $k$, for $0 \le k \le N$.
+++ hint
Try $f(k) = c\,(r^k - 1)$ with a suitable number $r$.
+++
For $N = 1$ the walk begins at an end, and the values $0$ and $1$ are given. Let $N \ge 2$. We need $f(k) = \frac13f(k + 1) + \frac23f(k - 1)$ for $0 < k < N$. For $f(k) = r^k$ and $k = 1$ this is $r = \frac13r^2 + \frac23$, or $r^2 - 3r + 2 = 0$. The solutions are $r = 1$ and $r = 2$. Multiplied by $r^{k-1}$ the equation holds for every other $k$, too. So every function $c\,(2^k - 1)$ satisfies the equations and is $0$ at $0$. With $f(N) = 1$ we get
$$f(k) = \frac{2^k - 1}{2^N - 1} .$$
As there is only one solution, this is the chance. (For $N = 1$ the formula gives $0$ and $1$ as well.) *On a long street it is only a little less than $\frac12$ from the square just before the end, but from the middle it is tiny.*
:::
