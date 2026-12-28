title: Exactly twice
question: What does continuity force?
design: continuity
needs: functions and their graphs, how to follow a proof; least upper bounds in the second chapter
colour: #005b96
form: chapters

# Exactly twice
@ Can a graph meet every height that it reaches exactly two times?

Draw a graph over a stretch of the line without lifting the pencil. There is one rule. Each height that you reach at all, you must reach exactly twice.

:::piece count
:::

*Pull the points up and down, until the whole bar on the right shows the number two.* The bar tells for each height how often the graph is there. A valley with two equal sides looks promising. It has every height twice, except the lowest, which it has only once. If you mend this place, another one breaks.

After a while one begins to suspect that it cannot be done. But who forbids it? Nobody has said anything about hills and valleys. The only thing asked is that the pencil stays on the paper. What this means can be said exactly.

:::law Without a jump
A function $f$ is *continuous* at a place $x$, if for each tolerance $\varepsilon > 0$ there is a distance $\delta > 0$, so that $f(y)$ differs from $f(x)$ by less than $\varepsilon$ at each place $y$ of its domain that is nearer to $x$ than $\delta$. It is *continuous* if it is so at each place.
:::

So continuity is a promise about each place and what is close to it. Two of its consequences are enough for the moment. A continuous function skips no height between two heights that it reaches. And on a stretch with both its ends it has a highest and a lowest value. The reasons for both come later. Here a *stretch* always has more than one point, but it may be endless, and its ends may be missing.

:::try never
Show that no continuous function on a stretch reaches each of its values exactly twice.
+++ A hint
Let $v$ be a value, reached at $c$ and at $d$ only, with $c < d$. Between $c$ and $d$ the graph goes up or down. Look at the highest point there.
+++ Another hint
Let $M$ be the greatest value between $c$ and $d$. It has to be reached a second time. Where? Count the values just below $M$.
+++ Ours
Between $c$ and $d$ the function does not have the value $v$. So it stays above $v$ there, or it stays below, since it skips no height. Let it stay above; otherwise turn the graph upside down. Let $M > v$ be its greatest value from $c$ to $d$, reached at $p$ between them.

On the way from $c$ to $p$ all heights between $v$ and $M$ occur, and on the way from $p$ to $d$ again. That is twice already. Now $M$ must be reached a second time, at $q$.

If $q$ lies outside the stretch from $c$ to $d$, then all heights between $v$ and $M$ occur once more on the way between $q$ and the nearer one of $c$ and $d$. That is three times. If $q$ lies between $c$ and $d$, then on the way from $p$ to $q$ the graph is lower than $M$ and higher than $v$ somewhere, as $M$ is reached only twice. So the heights just below $M$ occur twice between $p$ and $q$, and once on either side. That is four times.
:::

The rule is about every height, and it broke at one of them. This is typical. The promise is made for each place alone, and what follows from it is about the whole.

Is it the number two that is bad?

:::try thrice
Find a continuous function on the whole line that reaches *every* real number exactly three times.
+++ A hint
Go two steps up, then one step down, and so on.
+++ Ours
Take a graph of straight pieces over the whole numbers. The heights at the places $\dots, 0, 1, 2, 3, 4, \dots$ are $\dots, 0, 2, 1, 3, 2, 4, \dots$, so that it goes up by $2$ and down by $1$ in turn, in both directions without end. A height between the whole numbers $k$ and $k + 1$ is met on two of the ways up, those that begin at $k - 1$ and at $k$, and on one way down, the one from $k + 1$ to $k$. The height $k$ itself is met at one lowest corner, at one highest corner, and in the middle of the way up that begins at $k - 1$. So every height occurs three times.
:::

In the same way one gets five times, by going three steps up and two steps down, and so on for each odd number. But the even numbers all fail, and this is the first small theorem.

:::law No even number
Let $n \ge 2$ be even. There is no continuous function on a stretch that reaches each of its values exactly $n$ times.
:::

*Why.* Let $v$ be a value. The $n$ places where it is reached cut out $n - 1$ parts that lie between two of them, and perhaps there is an outer part on the left and on the right. In each part the graph stays above $v$ or below $v$. Let $p$ of the $n - 1$ inner parts be above, and $q$ below. In an inner part above $v$, the heights just above $v$ occur at least twice. So $2p \le n$, and in the same way $2q \le n$. As $p + q = n - 1$ is odd, one of the two numbers is $\frac n2$. Let it be $p$; otherwise turn the graph upside down.

Then the heights just above $v$ occur $n$ times in the inner parts already. So the outer parts must lie below $v$. Hence the function has a greatest value $M$, namely the greatest that it has in the inner parts, and it reaches $M$ at $n$ places, none of which is an end of the stretch. On both sides of each of these $n$ places the graph is lower. So the heights just below $M$ occur at least $2n$ times, and this is too often.

:::try closed
Now let the stretch have both its ends, as from $0$ to $1$. Show that then no number except one works at all: for no $n \ge 2$, even or odd, does a continuous function there reach each of its values exactly $n$ times.
+++ A hint
It has a greatest value. At how many of the $n$ places can the graph go down on one side only?
+++ Ours
Let $M$ be the greatest value, reached at $n$ places. At most two of them are ends. At each of the others the graph goes down on both sides. So the heights just below $M$ occur at least $2(n - 2) + 2 = 2n - 2$ times. For $n \ge 3$ this is more than $n$. For $n = 2$ it is too often as well, unless $M$ is reached at both ends of the stretch and nowhere else. But then the least value must be reached at the two ends too, for the same reason. So the least value would be equal to the greatest, and the function would have this one value at all places. Then it is reached more than twice.
:::

The endless zigzag escapes only because it has no greatest value.

:::answer 0
A first answer, however rough. **What does continuity force?**
:::

# No height is skipped
@ When a table wobbles, does it help to turn it?

A table with four legs stands in the garden and wobbles. The legs are equally long, and it is the ground that is uneven. Before you look for a piece of wood to put under one leg, try to turn the table on the spot.

:::piece turn
:::

*Turn the table, and look when all four feet have ground.* The picture shows the feet from above. Below it stands a number, the *gap*. It compares the ground under one pair of opposite feet with the ground under the other pair. If the gap is zero, the four feet stand on the ground at once.

Why should the gap ever be zero? Because of a theorem that everybody believes at once, and that needs a proof nevertheless.

:::law No height is skipped
Let $f$ be continuous on the stretch from $a$ to $b$, both included, and let $v$ be a number between $f(a)$ and $f(b)$. Then there is a place $x$ in the stretch with $f(x) = v$.
:::

*Why.* Let $f(a) < v < f(b)$; the other case is the same upside down, and if $v$ is one of the two values, there is nothing to do. Collect all places of the stretch at which $f$ is below $v$, and let $x$ be [their least upper bound](Q:line-gaps). If $f(x)$ were below $v$, then $x$ would not be $b$, and $f$ would still be below $v$ a little to the right of $x$. So $x$ would not be an upper bound. If $f(x)$ were above $v$, then $f$ would be above $v$ already a little to the left of $x$, and $x$ would not be the least one. So $f(x) = v$.

Both ingredients are needed. A function that jumps skips heights. And over a line with gaps, such as the line of the fractions, $x^2$ goes from below $2$ to above $2$ without ever being $2$.

The theorem itself is easy to use, once one knows to what. The art is to find a quantity that must change its sign.

:::try square
Let $h(\theta)$ be the height of the ground at the point of a circle in the direction $\theta$, a continuous function. The four corners of a square on this circle are at $\theta$, $\theta + 90°$, $\theta + 180°$ and $\theta + 270°$. Four points above the corners of a square lie in one plane exactly if the two sums of opposite heights are equal. Show that this happens for some $\theta$.
+++ A hint
Write down the difference of the two sums. What becomes of it after a quarter of a turn?
+++ Ours
Let $D(\theta) = h(\theta) + h(\theta + 180°) - h(\theta + 90°) - h(\theta + 270°)$. After a quarter of a turn the two pairs have changed places, so $D(\theta + 90°) = -D(\theta)$. If $D(0°) = 0$, we are done. Otherwise $D(0°)$ and $D(90°)$ have opposite signs, and as $D$ is continuous, it is zero for some angle between $0°$ and $90°$.
:::

So a quarter of a turn is always enough. Somebody who turns a real table will object that it tilts. Then its feet are no longer exactly above the corners of a level square. For that one has to work more. Bill Baritompa, Rainer Löwen, Burkard Polster and Marty Ross showed that [turning on the spot still helps, if the ground is not too steep and the legs are long enough](https://arxiv.org/abs/math/0511490). They need ground that does not rise by more than about $35°$ between any two of its points.

:::try rectangle
What about a table that is not square? The feet of a rectangular table lie on a circle too, at $\theta$, $\theta + \alpha$, $\theta + 180°$ and $\theta + \alpha + 180°$ with some fixed angle $\alpha$. But a quarter of a turn does not exchange the pairs any more. Show that there is a good position nevertheless.
+++ A hint
Let $g(\theta)$ be the sum of the heights at $\theta$ and at $\theta + 180°$. Turn the table so that $g$ is as great as possible for one pair.
+++ Ours
Let $g(\theta) = h(\theta) + h(\theta + 180°)$. Four points above the corners of a rectangle lie in one plane if $g(\theta) = g(\theta + \alpha)$, for then the midpoints of the two diagonals are the same point. Let $D(\theta) = g(\theta) - g(\theta + \alpha)$. The function $g$ has a greatest value on the circle, at $\mu$ say. Then $D(\mu) \ge 0$, and $D(\mu - \alpha) = g(\mu - \alpha) - g(\mu) \le 0$. So $D$ is zero at some angle between $\mu - \alpha$ and $\mu$.
:::

## A cut in the middle

Lay a pancake on the table. It is convex: with any two points it contains the segment between them. In each direction there is exactly one straight cut that halves it. For if one moves a knife across the pancake without turning it, the part behind the knife grows continuously from nothing to everything, and while the knife is over the pancake, it grows all the time. If one turns the knife a little, this cut moves only a little too.

:::try quarters
Show that a convex pancake can be cut into four parts of *equal* area by two straight cuts at right angles.
+++ A hint
Take for some direction the cut that halves, and the one at right angles to it that halves. Compare the four parts. What happens if you turn both by a quarter?
+++ Ours
Let the areas of the four parts be $A, B, C, D$ in turn, and let the whole be $1$. The two cuts halve the pancake, so $A + B = \frac12$ and $B + C = \frac12$, and thus $A = C$, and in the same way $B = D$. So we only need $A = B$. Now turn both cuts together, always so that they halve. After a quarter of a turn the two cuts have changed places, and what was $A$ is now $B$ or $D$, while what was $B$ is now $C$ or $A$. So the difference $A - B$ has changed its sign. As it changes continuously, it was zero on the way.
:::

And two pancakes at once, with a single cut? One can do this too, wherever they lie. But here one number that changes its sign is not enough, as one has to choose a direction and then satisfy two conditions. It follows from [a theorem on two numbers at opposite points of a sphere](A:top.loops.ham-sandwich).

## Beads

Two thieves have stolen an open necklace with beads of two kinds. There is an even number of each. They want to divide each kind in halves, and as the thread is precious, they want to cut as rarely as possible.

:::piece beads
:::

*Move the window. It always covers half of the beads. When does it hold half of the dark ones?*

:::try beads-why
Show that two cuts are always enough, for every order of the beads.
+++ A hint
There is nothing continuous here, and yet something is never skipped. By how much does the number of dark beads in the window change in one step?
+++ Ours
Let there be $2r$ dark beads. The window covers half of all beads. The first window and the last one cover the whole necklace together, without overlap. So if the first one holds $r + k$ dark beads, the last one holds $r - k$. In each step one bead leaves the window and one comes in. So the number of dark beads changes by $1$ at most. A whole number that goes from $r + k$ to $r - k$ in steps of at most $1$ does not skip $r$. For that window one thief gets what is in it, and the other the rest: $r$ dark beads for each, and half of all, so half of the light ones too. The two ends of the window are the two cuts, or there is only one, if the window stands at an end.
:::

With more kinds one needs more cuts. If all beads of one kind come first, then all beads of the next, and so on, at least one cut has to go through each kind. And [as many cuts as there are kinds](A:geo.discrete.necklace) are always enough. This time the reason is a theorem on spheres in higher dimensions.

:::try cable
A walk in the mountains ends where it began, and it never goes lower than there. So the height is a continuous function $f$ from the stretch $[0, 1]$ of the way, with $f(0) = f(1) = 0$ and $f \ge 0$. Show that for *each* length $\ell$ between $0$ and $1$ there are two places of the way at the same height, with exactly the length $\ell$ of the way between them.
+++ Ours
Look at $D(x) = f(x + \ell) - f(x)$ for $x$ from $0$ to $1 - \ell$. At the beginning it is $f(\ell) - f(0) = f(\ell) \ge 0$. At the end it is $f(1) - f(1 - \ell) = -f(1 - \ell) \le 0$. So it is zero somewhere.
:::

It is strange how much depends on this one condition. If the walk may also go below its start, then [only the lengths $\frac12, \frac13, \frac14, \dots$ are certain](A:ana.cont.universal-chord), and for every other length less than the whole there is a walk that avoids it.

:::read R:dev.ana.cont.universal-chord.kilometre-nobody-ran | Why is no value skipped?
:::

# Two climbers
@ Can two people climb a mountain from two sides and always be at the same height?

One climber starts at the western foot of a mountain, the other at the eastern foot, at the same height. They want to meet at the summit. And they have promised each other to be at the same height at every moment. Both ways go up and down.

:::piece climbers
:::

*Move the slider.* Both have to turn back now and then, since the other one has to go down. On the right you see the same walk as the way of a single point. Its place to the right says where the first climber is, and its place upwards says where the second one is.

Can they always do it? Let the first way have the height $f(s)$ at its point $s$, and the second one the height $g(t)$ at its point $t$, where $s$ and $t$ go from $0$ to $1$. At the feet the height is $0$, at the summit it is $1$, and on the way it is never less than $0$ or more than $1$. Let each way consist of finitely many straight pieces, none of them level.

:::law The two climbers
Under these conditions the two climbers can go from the feet to the summit, at the same height at every moment.
:::

The number of possible situations is endless, and trying out does not end. The proof does not try anything. It counts roads.

All pairs $(s, t)$ with $f(s) = g(t)$ form a net in the square. Where neither climber is at a corner of their way, the net is a straight piece of a road. Roads meet, end or bend only at pairs in which somebody is at a corner, or at a foot or the summit. There are finitely many such pairs, and we call them *places*. The climbers start at the place $(0, 0)$ and want to reach $(1, 1)$.

:::try roads
How many roads begin at a place? Show that the number is even at each place, except at $(0, 0)$ and at $(1, 1)$, and that it is $1$ there.
+++ A hint
A climber stands at a corner. In how many directions can they go up from there, and in how many down?
+++ Another hint
The climbers can leave a place by going up both, or by going down both. The number of roads is the number of ways for the first one times the number for the second one, and this for going up and for going down.
+++ Ours
Somebody who is not at the end of a way stands at a slope, at a peak or in a hollow. The numbers of directions up and down are $1$ and $1$, or $0$ and $2$, or $2$ and $0$. The number of roads is the product of the two numbers for "up" plus the product of the two numbers for "down". For two slopes it is $1 + 1 = 2$. For a slope with a peak or a hollow it is $2$. For two peaks or two hollows it is $4$, and for a peak with a hollow it is $0$. All these numbers are even.

If the first climber is at the foot, the height is $0$. So the second one is at height $0$ too, and that is their foot or a hollow, since the way never goes below $0$. With a hollow the number of roads is $1 \cdot 2 = 2$. With the foot it is $1 \cdot 1 = 1$, and this is the place $(0, 0)$. At the summit it is the same with peaks in place of hollows.
:::

Now start at $(0, 0)$ and walk along the roads, and never use a road twice. If you come to a place other than $(1, 1)$, you have used up an odd number of its roads by arriving. Since it has an even number, there is one left on which you can leave. At $(0, 0)$ you cannot arrive again, for its only road is used up. So the walk can only end at $(1, 1)$. And it does end, since there are finitely many roads.

That is all. The climbers need no plan. They only have to go on, and to remember where they have been. The question has been known at least since 1952, when Tatsuo Homma solved a form of it, and [the climbers may have to turn back very often](https://en.wikipedia.org/wiki/Mountain_climbing_problem). With twice as many peaks the number of turns can be four times as large.

## A level path

:::try flat
Why have we forbidden level pieces? Let the first way go up to the height $\frac12$, then stay level for a while, and then go up to the summit. The second way is continuous, but it may have infinitely many corners. Find one for which the promise cannot be kept.
+++ A hint
If the second climber is a little above the height $\frac12$, where is the first one? And if the second climber is a little below?
+++ Another hint
Let the second way cross the height $\frac12$ infinitely often before it comes to a certain place.
+++ Ours
Let the second way go up and down on both sides of the height $\frac12$, with swings that become smaller and smaller and gather at a place $t^*$, where the height is $\frac12$. After $t^*$ it goes up to the summit. For instance, let the deviation from $\frac12$ just before $t^*$ be $(t^* - t)\sin\frac1{t^* - t}$.

The second climber has to reach $t^*$ at some first moment. Before it, that climber goes through all the swings, so through heights above and below $\frac12$ in turn, infinitely often. Whenever the height is below $\frac12$, the first climber is before the level piece, and whenever it is above $\frac12$, behind it. So the first climber has to cross the whole level piece infinitely often before that moment. Shortly before it they would have to be on both sides again and again. But the place of the first climber has to depend on the time continuously, so just before the moment it must be close to one place. This is impossible.
:::

So for continuous ways the theorem is false as it stands. How much of it can be saved we shall see soon.

:::read R:dev.top.limits.pushout.factor.two-climbers | How do gluing and matching work with spaces?
:::

# Three forces everything
@ What follows if some number comes back after three steps?

Take a function $f$ from a stretch to itself, and use it again and again. A number $x$ becomes $f(x)$, then $f(f(x))$, and so on. Some numbers come back after a while. If $x$ comes back after exactly $n$ steps, and not earlier, we say that it has the *period* $n$.

:::piece cycle
:::

*Choose a period.* The function here goes straight up from $0$ to $1$ and straight down again. The path goes from the graph to the diagonal and back to the graph, and each corner on the graph is one step. For each period on the slider there is a number that has it. For the period $3$ one can take $\frac27$, which becomes $\frac47$, then $\frac67$, then $\frac27$ again.

Is this a special property of this function? In a way it is, for there are functions whose numbers have only the periods $1$ and $2$, such as $1 - x$ on the stretch from $0$ to $1$. But as soon as there is the period $3$, nothing can be prevented.

:::law Three forces everything
Let $f$ be a continuous function from a stretch to itself. If some number has the period $3$, then for each $n \ge 1$ some number has the period $n$.
:::

The whole proof is made of the theorem that no height is skipped. All stretches in it have both their ends. We say that a stretch $I$ *covers* a stretch $J$, if each number of $J$ is $f(x)$ for some $x$ in $I$.

:::try cover
Show two things.

- If $I$ covers $I$, there is an $x$ in $I$ with $f(x) = x$.
- If $I$ covers $J$, then $I$ has a part, again a stretch, whose values are exactly the numbers of $J$.
+++ A hint
For the first, look at $f(x) - x$. For the second, take a place where the value is the left end of $J$, and one where it is the right end, and choose them as close to each other as possible.
+++ Ours
*The first.* Let $I$ go from $a$ to $b$. There are $x$ and $y$ in $I$ with $f(x) = a$ and $f(y) = b$. Then $f(x) - x \le 0$ and $f(y) - y \ge 0$. So the continuous function $f(x) - x$ is zero somewhere between them, or at one of them.

*The second.* Let $J$ go from $c$ to $d$, and let $f(x) = c$ and $f(y) = d$ with $x, y$ in $I$. Say that $x < y$; the other case is the same. Let $x'$ be the last place between $x$ and $y$ at which the value is $c$, and $y'$ the first place after $x'$ at which it is $d$. There is a last and a first one, since a limit of places with the value $c$ has the value $c$ too, by continuity. From $x'$ to $y'$ the values $c$ and $d$ occur only at the ends. So no value there is below $c$ or above $d$, for otherwise one of the two would have been passed in between. And no value from $c$ to $d$ is skipped.
:::

:::try loop
Let $I_0, I_1, \dots, I_{n-1}$ be stretches, not necessarily different, with $n \ge 1$. Let $I_0$ cover $I_1$, let $I_1$ cover $I_2$, and so on, and let $I_{n-1}$ cover $I_0$. Show that there is a number $x$ in $I_0$ that is back after $n$ steps, and that is in $I_k$ after $k$ steps for each $k < n$.
+++ A hint
Go backwards. Which part of $I_{n-1}$ is mapped exactly onto $I_0$? Which part of $I_{n-2}$ is mapped exactly onto that part?
+++ Ours
By the second statement above, $I_{n-1}$ has a part $K_{n-1}$ whose values are exactly the numbers of $I_0$. Now $I_{n-2}$ covers $K_{n-1}$, so it has a part $K_{n-2}$ whose values are exactly the numbers of $K_{n-1}$. Go on until you have a part $K_0$ of $I_0$. A number of $K_0$ is in $K_1$ after one step, in $K_2$ after two, and so on, and after $n$ steps the numbers of $K_0$ have become exactly those of $I_0$. So for the function "$n$ steps of $f$", which is continuous, the stretch $K_0$ covers $I_0$, and so it covers itself. By the first statement a number of $K_0$ is back after $n$ steps.
:::

Now let $a < b < c$ be the three numbers of a period $3$. There are two cases, and one is the mirror image of the other. So let $a \to b \to c \to a$. Call the stretch from $a$ to $b$ the *left* one, $L$, and the stretch from $b$ to $c$ the *right* one, $R$. As $a$ goes to $b$ and $b$ to $c$, the stretch $L$ covers $R$. As $b$ goes to $c$ and $c$ to $a$, the stretch $R$ covers both $L$ and $R$.

*The period $1$.* $R$ covers itself, so some number stays where it is.

*The period $n \ge 2$.* Take the loop that starts in $L$, spends $n - 1$ steps in $R$ and returns to $L$. There is a number $x$ in $L$ that follows it and is back after $n$ steps. Could it be back earlier? Then $x$ would be one of the numbers that it visits in $R$. The only number in both $L$ and $R$ is $b$. But $b$ goes to $c$ and then to $a$. After two steps $x$ would be at $a$, which is not in $R$, and it is not $b$ either. For $n = 2$ it should be back at $x = b$ after two steps, and for $n \ge 3$ it should be in $R$ then. So it is not $b$, and its period is exactly $n$.

The library has [this theorem](A:top.dynamics.period-three) too. It became famous in 1975 with an article by Tien-Yien Li and James Yorke, whose title says it all: "Period three implies chaos". Oleksandr Sharkovskii had already found much more in 1964. [All periods stand in one line](https://en.wikipedia.org/wiki/Sharkovskii%27s_theorem), and each forces those that come after it:
$$\begin{aligned}&3, 5, 7, \dots,\; 2 \cdot 3, 2 \cdot 5, \dots,\; 4 \cdot 3, 4 \cdot 5, \dots\\ &\dots,\; 16, 8, 4, 2, 1 .\end{aligned}$$
And no period forces one that stands before it.

:::try five
Show the first case of this. Let $f$ on the stretch from $1$ to $5$ be made of straight pieces, with $1 \to 3$, $2 \to 5$, $3 \to 4$, $4 \to 2$, $5 \to 1$. Then $1$ has the period $5$. Show that no number has the period $3$.
+++ A hint
Follow each of the four stretches $[1, 2]$, $[2, 3]$, $[3, 4]$, $[4, 5]$ for three steps. When does a stretch meet itself again?
+++ Ours
The way of $1$ is $1 \to 3 \to 4 \to 2 \to 5 \to 1$, so its period is $5$, and that of each of the five numbers. Now follow the stretches:
$$\begin{aligned}{} [1,2] &\to [3,5] \to [1,4] \to [2,5]\\ [2,3] &\to [4,5] \to [1,2] \to [3,5]\\ [4,5] &\to [1,2] \to [3,5] \to [1,4]\end{aligned}$$
Each of the three meets itself after three steps only in one whole number, which has the period $5$. So no number in them is back after three steps.

There remains $[3,4] \to [2,4] \to [2,5] \to [1,5]$. On $[3, 4]$, on $[2, 4]$ and on $[2, 5]$ the function falls all the time. So three steps together make a function on $[3, 4]$ that falls all the time. The difference between it and $x$ falls too, so it is zero only once. Hence only one number of $[3, 4]$ is back after three steps. But there is one that stays where it is, since $[3, 4]$ covers itself. So this is the one, and its period is $1$.
:::

Where did we use that the numbers lie on a line? In the word "between". On a circle one can turn everything by a third. Then every point has the period $3$, and [no other period occurs](A:top.dynamics.false-circle).

:::answer 1
**What does continuity force?** So far there are heights that are not skipped, and what one can build from this. What do the table, the necklace, the climbers and the period three have in common?
:::

# The best one is there
@ On a billiard table without corners, is there a path that returns after three bounces?

A billiard table has a rim that is curved everywhere, like an egg. The rim is a closed curve without corners: at each point it has one tangent. It contains no straight piece, and the table is convex. A ball runs without friction, and at the rim it leaves at the same angle at which it came. Is there a triangle that the ball runs through again and again?

:::piece bounce
:::

*Pull the three points along the rim, until the ball leaves at each of them as it came.* At each point the two angles with the rim are shown. It is hard to get all three right at once. As soon as one is right, another one is wrong. Now press the button and watch the length of the triangle.

The best triangle does not try to have the right angles. It is only the longest one.

:::law The longest triangle
On such a table there is a triangle with corners on the rim whose three sides together are as long as possible. At its corners the ball leaves as it came.
:::

*Why the angles are right.* Let $P, Q, R$ be the corners of a longest triangle. They are three different points: if $P$ were equal to $Q$, one could move $P$ to another point of the rim and get a longer way, since a detour is longer than the straight way. Now hold $Q$ and $R$, and let $m$ be the length of the way from $Q$ over $P$ to $R$. For every point $X$ of the rim, the way from $Q$ over $X$ to $R$ is at most $m$. So the whole table lies in the set of all points for which this way is at most $m$. That is a filled ellipse, and $P$ is on its edge. The tangent of the ellipse at $P$ has the ellipse on one side, so it has the table on one side too. As the rim has only one tangent at $P$, it is this one.

So all points $X \ne P$ of the tangent lie outside the ellipse, and for them the way over $X$ is longer than $m$. This means that among all ways from $Q$ to the tangent line and on to $R$, the one over $P$ is the shortest. Everybody who has looked into a mirror knows which one this is. Reflect $R$ in the line. Then the ways to $R$ become ways to the mirror image, and the shortest is the straight one. It makes equal angles with the line.

In this argument the longest triangle was the hero, and we have taken for granted that there is one. Why may one do that? Among the numbers less than $1$ there is no greatest, although all of them have a bound. Perhaps for each triangle there is another that is a little longer, and so on without end.

:::law The best one is there
Let $f$ be continuous on a stretch that has both its ends. Then $f$ has a greatest value and a least value.
:::

*Why.* Suppose first that the values have no upper bound. Halve the stretch. On one of the halves they have no bound either. Halve this one, and go on. The halves [close in on one point](Q:line-gaps) $c$. But near $c$ the values differ from $f(c)$ by less than $1$, and one of the halves lies wholly in that neighbourhood. This is a contradiction. So the values have a least upper bound $M$. If $M$ were not a value, then $\frac1{M - f(x)}$ would be continuous as well, and it would have no upper bound, as $f$ comes as close to $M$ as one likes. We have just seen that this is impossible.

The triangle depends on three points, not on one number. Nothing changes. If one runs once around the rim, a triangle is given by three numbers from $0$ to $1$, so by a point of a cube. A cube can be halved too, in all three directions at once, and one of the eight parts is bad. In general [every continuous function on a bounded set that contains all its limits](A:top.trace.extrema) has a greatest value, unless the set is empty.

:::try nolongest
Now let the three points be *inside* a round table, not on its rim. Is there a longest triangle? And what is missing?
+++ Ours
There is none. Let the radius of the table be $1$. If all three points lie inside, there is a number $r < 1$ so that they are nearer to the centre than $r$. If one stretches the triangle from the centre by the factor $\frac1r > 1$, the points still lie inside, and the length has grown. What is missing is the rim. The better and better triangles approach something that does not belong to the set.
:::

:::try fades
A continuous function on the whole line has only positive values, and it comes as close to zero as one likes far out on both sides: for each $\varepsilon > 0$ it is less than $\varepsilon$ outside some bounded stretch. Show that it has a greatest value. Has it a least one?
+++ Ours
Take any value $v = f(x_0) > 0$. Outside some stretch with both its ends all values are less than $v$. So $x_0$ is in that stretch, and there is a greatest value there, which is at least $v$. It is the greatest of all. There is no least one. All values are positive, and they come as close to $0$ as one likes.
:::

:::try longest
Show that there is also a path on the egg that goes to and fro between two points, so that the ball meets the rim at a right angle at both of them.
+++ A hint
Which two points of the rim would you take?
+++ Ours
Take two points $P$ and $Q$ of the rim whose distance is as great as possible. There are such points, for the same reason as before. Draw the circle around $Q$ through $P$. The whole table lies in it. So the tangent of the circle at $P$ has the table on one side, and it is the tangent of the rim at $P$. It is at a right angle to the segment from $Q$ to $P$. The same holds at $Q$, with the circle around $P$. So the ball that comes along the segment goes back the same way.
:::

The method gives no hint where the triangle is, and it does not say that it is the only one. It only says that somebody who looks for it does not look in vain.

:::read R:dev.ana.cont.extreme.fastest-kilometre | What does a closed interval give?
:::

# One tolerance for all
@ How many entries must a table have, so that one can read off every value?

Before there were pocket calculators, people looked up roots in printed tables. Between two entries one took the nearer one. Whoever printed such a table had to decide how close to each other the entries must be, so that nobody makes an error of more than, say, one hundredth.

:::piece mesh
:::

*Choose a function and make the steps finer.* The marked part of the graph is where the function changes most within one step. For $x^2$ from $0$ to $2$ it is at the right end. For the root from $0$ to $1$ it is at the left end, where the graph is steep without bound, and yet fine steps help there too. For $\frac1x$ on the numbers from $0$ to $1$, without $0$, no step is fine enough. However fine it is, close to zero the function changes by more than any bound within one step.

The function $\frac1x$ is continuous at each place. So for each place and each tolerance there is a distance that is good enough. But close to zero these distances become smaller and smaller, and no single one serves all places. If the stretch has both its ends, this cannot happen.

:::law One tolerance for all
Let $f$ be continuous on a stretch with both its ends. For each $\varepsilon > 0$ there is one distance $\delta > 0$, so that $f(x)$ and $f(y)$ differ by less than $\varepsilon$ whenever $x$ and $y$ are nearer to each other than $\delta$.
:::

*Why.* Fix $\varepsilon$, and call a stretch *bad* if no $\delta$ is good for it. Take three halves of a stretch: the left one, the right one, and the one in the middle, from one quarter to three quarters. If all three were good, the whole would be good. For two points that are nearer to each other than a quarter of the whole always lie together in one of the three halves, so one can take the smallest of the three distances and of this quarter. So a bad stretch has a bad half. If the whole were bad, we could go on for ever and get bad stretches that close in on a point $c$. But near $c$ all values differ from $f(c)$ by less than $\frac\varepsilon2$, so from each other by less than $\varepsilon$. A stretch that lies in that neighbourhood is not bad.

This property is called *uniform* continuity. In general it holds [for continuous functions on compact spaces](A:top.compact.heine-cantor).

:::try root
How many steps does the table of the root from $0$ to $1$ need, so that within one step the root changes by at most $\frac1{100}$?
+++ A hint
Compare $\sqrt y - \sqrt x$ with $\sqrt{y - x}$ for $x \le y$.
+++ Ours
For $0 \le x \le y$ we have $(\sqrt x + \sqrt{y - x})^2 = y + 2\sqrt{x(y - x)} \ge y$. So $\sqrt y - \sqrt x \le \sqrt{y - x}$. If $y - x \le \frac1{10\,000}$, the root changes by at most $\frac1{100}$. So ten thousand equal steps are enough. With fewer equal steps the first one is longer than $\frac1{10\,000}$, and there the root changes by more than $\frac1{100}$. One can do better with steps that are *not* equal. If the entries are the numbers $\left(\frac k{100}\right)^2$ for $k = 0, \dots, 100$, a hundred steps are enough.
:::

:::try ends
Let $f$ be continuous on the numbers strictly between $0$ and $1$. Show that it is uniformly continuous exactly if one can give it values at $0$ and at $1$, so that it is continuous there too.
+++ A hint
For one direction, look at the values of $f$ at $\frac12, \frac13, \frac14, \dots$ Do they come close to each other?
+++ Ours
If one can give it such values, it is continuous on a stretch with both its ends, and so uniformly continuous.

Now let it be uniformly continuous. The numbers $\frac1n$ come as near to each other as one likes, and so do the values $f(\frac1n)$. Hence they [have a limit](Q:line-gaps) $v$. Put $f(0) = v$. Given $\varepsilon$, let $\delta$ be good for $\frac\varepsilon2$. If $0 < x < \delta$, then for all large $n$ the number $\frac1n$ is nearer to $x$ than $\delta$, so $f(x)$ differs from $f(\frac1n)$ by less than $\frac\varepsilon2$, and from $v$ by at most $\frac\varepsilon2$. So $f$ is continuous at $0$. At $1$ it is the same.
:::

## The climbers again

With this we can save the promise of the two climbers, up to a hair.

:::try nearly
Let the two ways be continuous, with level pieces, infinitely many corners, or whatever one likes. The feet are at height $0$, the summit is at height $1$, and no height is below $0$ or above $1$. The climbers promise that their heights differ by less than one millimetre at every moment. Show that they can keep this promise.
+++ A hint
Replace each way by one of straight pieces that is close to it everywhere.
+++ Another hint
Take finitely many places of the way, with both ends, so close to each other that the height changes very little between neighbours. Join the heights there by straight pieces. What can you do if a piece is level?
+++ Ours
Let $\varepsilon$ be a third of a millimetre, and let $\delta$ be good for $\frac\varepsilon2$ on the first way $f$. Divide the way by finitely many places into parts shorter than $\delta$. Join the heights at these places by straight pieces. In one part all values of $f$ differ from the heights at both its ends by less than $\frac\varepsilon2$, and so they differ from the straight piece by less than $\frac\varepsilon2$. If neighbouring heights are equal, move the heights at the inner places by less than $\frac\varepsilon2$ each, within the bounds $0$ and $1$, so that no two neighbours are equal. The straight pieces move by less than $\frac\varepsilon2$ by this. So there is a way $f'$ of finitely many straight pieces, none of them level, which differs from $f$ by less than $\varepsilon$ everywhere, and has the right ends. Take $g'$ in the same way for $g$.

For $f'$ and $g'$ the two climbers can keep the strict promise. They take the walk that belongs to these ways, but on the true ways. Then at each moment their heights differ by less than $2\varepsilon$, and that is less than a millimetre.
:::

For each tolerance there is a walk. For the tolerance zero there may be none, as the level path has shown. The better and better walks need not approach a walk, since the climbers have to run to and fro more and more often.

:::answer 2
**What does continuity force?** What does a stretch with both its ends have that others have not? Compare what is true at each place with what is true for all places at once.
:::

# What it does not force
@ Can a line fill a square?

A continuous way has no jumps. So one thinks of a thin line, and one is wrong. In 1890 Giuseppe Peano found a curve that goes through *every* point of a square. David Hilbert gave it a simpler form a year later.

:::piece hilbert
:::

*Make it finer.* The square is divided into $4$ smaller ones, then into $16$, then into $64$ and so on. In each stage the line visits all the small squares in a certain order. The time is divided in the same way. While the clock goes through the first quarter, the curve is in the first of the four squares.

For the construction one has to know only two things. Two squares that follow each other always have a side in common. And at the next stage each square is replaced by its four parts, which are visited one after the other, while the order of the large ones stays.

That one can always go on like this one sees as follows. Let the curve enter a square in one corner and leave it in a neighbouring one, say in the lower left and the lower right. Visit the parts in the order lower left, upper left, upper right, lower right. Go through the first from its lower left corner to its upper left one, through the second and the third from the lower left to the lower right one, and through the last from the upper right corner to the lower right one. Then each part begins where the one before it ends. And each of them is entered in one corner and left in a neighbouring one, so one can do the same in it.

:::try fills
At the time $t$ the curve is at the point $h(t)$ that lies in all the squares that belong to $t$, one of each stage. Show that $h$ is continuous, and that it goes through every point of the square.
+++ A hint
How far apart are two points that lie in two squares with a common side at the stage $n$? How much time does one square take?
+++ Ours
At the stage $n$ each square has the side $\frac1{2^n}$ and takes the time $\frac1{4^n}$. If two times differ by at most $\frac1{4^n}$, they belong to the same square or to two that follow each other. These form a rectangle with the sides $\frac1{2^n}$ and $\frac2{2^n}$, so the two points are at most $\frac{\sqrt5}{2^n}$ apart. This becomes as small as one likes, so $h$ is continuous. It also shows that $h(t)$ does not depend on the choice at those times that belong to two squares.

Now take a point of the square. It lies in a square of the first stage, in one of its parts at the second stage, and so on. The times that belong to them close in on one time $t$, and $h(t)$ lies in all these squares. So it is the point.
:::

:::try values
Look only at how far to the right the point is at the time $t$. This is a continuous function on the stretch from $0$ to $1$. How often does it reach each of its values?
+++ Ours
Infinitely often. Let $a$ be a number from $0$ to $1$. All points of the square that are at the distance $a$ from the left side form a segment, and the curve goes through each of them, at different times. So the value $a$ is reached at least as often as there are points on a segment, which is [more than one can count in a list](Q:line-gaps).
:::

Never exactly twice, but more often than one can count, and this for every value: this is possible for a continuous function.

What has continuity not forbidden here? Something must be lost if one presses a square into a line.

:::try once
Show that no continuous curve on the stretch from $0$ to $1$ goes through each point of the square *exactly once*.
+++ A hint
Suppose that there is one. Then each point has its time. Does the time depend on the point continuously? And then take away one point.
+++ Ours
Suppose that $h$ is such a curve. We first show that the time depends continuously on the point. If not, there would be a point $h(t)$ and points $h(t_1), h(t_2), \dots$ that approach it, while the times $t_k$ stay away from $t$ by at least some fixed distance. By halving again and again one finds a time $s$ to which some of the $t_k$ come as near as one likes. Then $h(s) = h(t)$ by continuity, but $s \ne t$. So this point would be visited twice.

Now take two points of the square with the times $u < v$, and a time $w$ between them. In the square without the point $h(w)$ one can go from $h(u)$ to $h(v)$, along a straight way or with a small detour. On this way the time changes continuously from $u$ to $v$. So somewhere it is $w$. But the point with the time $w$ was avoided.
:::

:::try speed
The curve must be in a hurry. Show that a curve with a speed limit, one for which $h(s)$ and $h(t)$ are never farther apart than $L \cdot |s - t|$ with some fixed number $L$, cannot fill the square.
+++ A hint
Divide the time into $n$ equal parts. How much area can the curve visit in one of them?
+++ Ours
We may take $L > 0$. In a part of the length $\frac1n$ the curve stays within a disc with the radius $\frac Ln$ around the point at which the part begins. The area of this disc is $\frac{\pi L^2}{n^2}$. All $n$ discs together have the area $\frac{\pi L^2}n$ at most. For large $n$ this is less than the area of the square.
:::

## Every value, everywhere

Continuity forces that no height is skipped. Is the converse true, that a function which skips no height is continuous? The sine of $\frac1x$ is [a known counterexample](A:ana.cont.false-converse). It misbehaves at one place only. Here is a function that misbehaves at all places.

Write a number between $0$ and $1$ with its decimal digits, and never so that it ends in nines for ever. If there is a digit $2$, and a last one, and after it come only the digits $0$ and $1$, read the digits after it as a number $0.\ldots$ in the *binary* system. This is the value of the function. For all other numbers let the value be $0$.

:::try wild
Show that on each stretch between $0$ and $1$, however short, this function takes every value from $0$ to $1$. So it skips no height between any two places. Show that it is continuous nowhere.
+++ A hint
You may choose the first digits so that the number lies in the given stretch.
+++ Ours
Take a stretch and a value $v$ from $0$ to $1$. Choose the first digits so that every number that begins with them lies in the stretch. Then write a $2$, and after it the binary digits of $v$; for $v = 1$ take only ones. This number does not end in nines, and the function has the value $v$ there. So between any two places all values from $0$ to $1$ occur.

The function is not continuous at any place $x$. In each neighbourhood of $x$ there are places with the value $0$ and places with the value $1$. They cannot both differ from the value at $x$ by less than $\frac12$.
:::

So the theorem on heights catches only a small part of continuity. It says what a continuous function cannot avoid, and not what makes it continuous.

# Your turn
@ What must be somewhere, although nobody says where?

Each time something was found that nobody has seen. One looked for a quantity that changes its sign, or for the best one, or for one distance that serves all places. In each of the following problems you have to choose.

## Four problems

:::try mean
**One half.** On a road of the length $1$ stand finitely many houses, at least one, anywhere from the beginning to the end. Show that there is always a place on the road whose average distance from the houses is *exactly* $\frac12$. Show that no other number has this property for all possible positions of the houses.
+++ A hint
What is the average distance from the two ends of the road, added together?
+++ Ours
Let $F(x)$ be the average distance of the place $x$ from the houses. It is continuous. A house at $y$ has the distance $y$ from the beginning and $1 - y$ from the end. So $F(0) + F(1) = 1$. Then one of the two numbers is at most $\frac12$ and the other at least $\frac12$, and $F$ does not skip $\frac12$.

For two houses, one at each end, the average distance is $\frac{x + (1 - x)}2 = \frac12$ from every place. So here no other number occurs.
:::

:::try boxed
**A square frame.** A flat stone is convex. Show that there is a square frame that touches it on all four sides.
+++ A hint
Hold a rectangular frame around the stone, and turn it.
+++ Ours
For each direction there is exactly one rectangle around the stone that has a side in this direction and touches the stone on all four sides. Let its length in this direction be $a$, and its width at right angles to it $b$. Both depend continuously on the direction, since the extent of the stone changes only a little if one looks at it from a slightly different direction. After a quarter of a turn, the rectangle is the same one, but $a$ and $b$ have changed their roles. So $a - b$ has changed its sign, and it was zero on the way.
:::

:::try knife
**Both agree.** Two people look at a long cake. Each has their own idea of what its parts are worth, but for both the whole is worth $1$, each piece from one place to another has a positive worth, and the worth changes continuously if one moves the knife. The worth of two pieces side by side is the sum. Show that one can cut out *one* piece in the middle or at an end, with two cuts at most, that *both* find to be worth exactly one half.
+++ A hint
Let the first person hold two knives, so that the piece between them is always worth one half to them. Move the left knife from the beginning on.
+++ Ours
For the first person let $m$ be the place that halves the cake. If the left knife is at $x$, with $x$ from the beginning to $m$, there is exactly one place $y(x)$ for the right knife, so that the piece between them is worth $\frac12$ to the first person. It changes continuously with $x$. At first the piece goes from the beginning to $m$, and at the end it goes from $m$ to the end of the cake. To the second person these two pieces are worth $w$ and $1 - w$ for some number $w$. So on the way the piece was worth exactly $\frac12$ to them as well.
:::

:::try commute
**In either order.** Let $f$ and $g$ be continuous functions from the stretch $[0, 1]$ to itself, and let the order not matter: $f(g(x)) = g(f(x))$ for all $x$. Show that there is a place $x$ with $f(x) = g(x)$.
+++ A hint
Otherwise one of them is always greater, say $f(x) > g(x)$ for all $x$. Look at the places that $g$ leaves where they are.
+++ Another hint
Among the places with $g(x) = x$ there is a last one.
+++ Ours
Suppose that there is no such place. Then $f - g$ never changes its sign, so say $f(x) > g(x)$ for all $x$. There are places with $g(x) = x$, since $g(x) - x$ is at least $0$ at the place $0$ and at most $0$ at the place $1$. By continuity there is a last one, $p$. Now $g(f(p)) = f(g(p)) = f(p)$. So $g$ leaves $f(p)$ where it is, too. But $f(p) > g(p) = p$, and $p$ was the last one. This is a contradiction.
:::

One might hope for more in the last problem, namely for a place that *both* functions leave where it is. Eldon Dyer asked this in 1954, and many tried to prove it. In 1967 William Boyce and John Huneke [independently found two functions for which there is no such place](https://en.wikipedia.org/wiki/Common_fixed_point_problem).

## Still open

**A square on every loop.** Draw a closed curve that does not cross itself. Are there always four points on it that form a square? Otto Toeplitz asked this in 1911. For convex curves, for polygons and for many other kinds of curves [the answer is yes](https://en.wikipedia.org/wiki/Inscribed_square_problem). For all smooth curves Joshua Greene and Andrew Lobb showed in 2020 that even rectangles of every shape occur. But for a curve that is only continuous the question was still open in December 2026. One can approach such a curve by polygons, and each of them has a square. But the squares may become smaller and smaller and shrink to a point.

**A path on every table.** On the egg there is a closed path for the billiard ball. On a table with straight sides the argument fails, since a longest triangle has its corners in the corners of the table. If the table is a triangle whose angles are all acute, or one with a right angle, there is a closed path, and also for many others. Whether each triangle has one was [an open question for a long time](https://en.wikipedia.org/wiki/Triangular_billiards). In June 2026 Giovanni Forni published [a preprint with a proof for every polygon](https://arxiv.org/abs/2606.10102). It is a proof by contradiction. If it is right, there is always a closed path, but the proof does not show how to find it.

:::answer 3
**What does continuity force?** Answer for the last time. Say what follows, on which stretches, and what does not follow.
:::

:::ours
**Our answer.** Continuity is a promise about each place and what is near to it. If the places form a line without gaps, much more follows from it than one has promised.

A continuous function on a stretch skips no height between two of its values. This is all one needs for the table, the pancake and the two climbers, and for the theorem that the period three brings all others with it. Each time one finds a quantity that has different signs in two situations, and a way from one to the other.

If the stretch has both its ends, there is a greatest and a least value, and one distance is good enough for all places at once. Without the ends both can fail. The proofs have the same form: what is bad on the whole would be bad on smaller and smaller parts, and so in the end at one place, where continuity forbids it.

But continuity does not force that a way is thin, or has a speed, or meets a height only finitely often. And that no height is skipped does not make a function continuous.

What one gets is that something exists. Where it is, one has to find out in another way.
:::

:::found
- That no continuous function on a stretch reaches each of its values exactly twice, or exactly $n$ times for an even number $n$
- That a continuous function skips no height between two of its values, and how to find a quantity to which this can be applied
- That a table on uneven ground can find its place by turning, if one neglects its tilt
- That two climbers on ways of finitely many straight pieces without level parts can stay at the same height
- That on a stretch the period three forces all periods, while the period five does not force three
- That on a stretch with both its ends there is a greatest value, and with it a closed path on every table that is curved like an egg
- That there one distance is good enough for all places
- That a continuous curve can fill a square, but not if it visits each point only once or has a speed limit
:::
