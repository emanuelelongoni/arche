---
id: dev.top.functions.normal-tests.contour-lines
title: How is a function made from open sets only?
status: draft
commission: the reading "how-function-made-from-open" of the inquiry "functions-enough" in docs/proposals/levels
mathematics: dev.top.functions.normal-tests.contour-lines/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes: []
---

A map shows only two things: the coast, at the height $0$, and the line around the summit, at the height $1$. Draw one contour line somewhere between them. Say that it has the height $\frac12$. Then draw one more line in each of the two gaps, for $\frac14$ and $\frac34$, then one more in each of the four gaps, and so on. After ten rounds there are $1023$ lines between the coast and the summit, and [each point knows its height up to $\frac1{1024}$][^between].

[^between]: ![contours]
  Coast, summit, and three lines between them. A point between the lines for $\frac14$ and $\frac12$ has a height between these numbers.

Nobody has measured anything. And yet, if one goes on for ever, every point has a height.

::live top-functions/scale

:::write guess line | Does the mountain have cliffs?
Is this height a continuous function? What must one ask of the lines, so that it is? Write down your first idea.
:::

## If there is a distance

Let $A$ (the sea) and $B$ (the summit) be two closed sets in a space with a distance, not empty and without a common point. Then a height can be written down at once. Let $d(x, A)$ be the distance from $x$ to $A$, that is, the greatest lower bound of the distances from $x$ to the points of $A$.

:::atom top.compact.urysohn-metric | A formula
$$f(x) = \frac{d(x, A)}{d(x, A) + d(x, B)}$$
is a continuous function with values from $0$ to $1$. It is $0$ exactly on $A$ and $1$ exactly on $B$.
:::

The distance from $A$ is continuous, since [it changes by at most $d(x, y)$][^lipschitz] when one goes from $x$ to $y$. And it is $0$ only for points of $A$, because $A$ is closed. So the denominator is never $0$: no point lies in both sets.

[^lipschitz]: From $x$ one can go to $y$ first and from there to $A$. So $d(x, A) \le d(x, y) + d(y, A)$. Exchange $x$ and $y$.

:::pause
Let $A$ be the horizontal axis in the plane, and $B$ the curve $y = \frac1x$ for $x > 0$. The two come as near to each other as one likes. Is the formula still good?
+++
Yes. The set $B$ is closed in the plane, for it consists of the points with $xy = 1$ and $x \ge 0$, and both conditions give closed sets. It has no point on the axis. So no *point* has the distance $0$ from both sets. Far to the right the mountain becomes steeper and steeper, since the height climbs from $0$ to $1$ on a shorter and shorter way. But it is continuous at each point.
:::

Now take the distance away. There are only open sets. What is left of the formula?

## Lines that never touch

In the drawing each line has the sea on one side. Let $U(r)$ be the set of all points on this side of the line $r$, without the line itself. This is an open set, and there is one for each fraction $r = \frac k{2^n}$ from $0$ to $1$. Now the line $0$ does not run along the shore itself. Draw it a little way up from the sea, below all the other lines, so that all of $A$ lies in the open set $U(0)$. And $U(1)$ consists of all points outside $B$. If $r < s$, then $U(r)$ lies in $U(s)$. In a general space there are no lines, and we begin with such open sets $U(r)$.

And the height of a point $x$ can be read off from these sets. It is the greatest lower bound of all $r$ with $x \in U(r)$. If there is no such $r$, it is $1$.

*Is this enough?* Suppose that on the line all $U(r)$ with $r < 1$ are the same set, all $x < 0$, and only $U(1)$ is larger, all $x < 1$. They are nested. The points $x < 0$ have the height $0$, and [the point $0$ has the height $1$][^cliff].

[^cliff]: ![cliff]
  All lines but the last run along $0$. The whole mountain is climbed there in one jump.

:::atom top.functions.false-nested | Not true
"If the open sets $U(r)$ are nested, the height is continuous."
:::

What went wrong? The lines lie on top of each other, or, said with open sets, there are $r < s$ and a point $x$ that touches $U(r)$ without belonging to $U(s)$. Then the height is not continuous at $x$. For $x$ has at least the height $s$, and in every open set around it there are points of $U(r)$, whose heights are at most $r$. So we must ask for more: *no two lines touch.* The set $U(r)$ together with all the points that touch it, its closure $\overline{U(r)}$, must lie in the open set $U(s)$ for all $r < s$. Such a family of open sets is called a *scale*.

:::pause
In the tool, let each new line lie very near to the left end of its gap, but not at the end. Is there a cliff?
+++
No. The mountain is very steep near the left end, but it does not jump. Each new line lies strictly between its two neighbours. So for $r < s$ the line $r$ stands to the left of the line $s$, and the closure of $U(r)$ lies in $U(s)$. Only if the new lines lie *at* the end, there is a cliff.
:::

## Why there is no cliff now

A function to the numbers is continuous if for each $t$ the points with $f(x) < t$ form an open set, and those with $f(x) > t$ too. For then the points with $a < f(x) < b$ form an open set, and every open set of numbers is a union of intervals. So let us describe these two sets by the lines.

*Lower than $t$.* Let $0 < t \le 1$. For all other $t$ the set is empty or the whole space. The height of $x$ is less than $t$ exactly if $x$ lies in some $U(r)$ with $r < t$. This is what greatest lower bound means. So the set is a union of open sets.

*Higher than $t$.* Let $0 \le t < 1$. For all other $t$ the set is again empty or the whole space. We claim that $f(x) > t$ holds exactly if $x$ lies [outside the *closure* of some $U(r)$ with $r > t$][^two-steps]. The points outside a closure form an open set. So this set is a union of open sets too.

- If $f(x) > t$, choose two fractions $r$ and $s$ of the scale with $t < r < s < f(x)$. They exist: if $n$ is so large that $\frac2{2^n} < f(x) - t$, take the first two multiples of $\frac1{2^n}$ that are greater than $t$. The point $x$ is not in $U(s)$. And $\overline{U(r)}$ lies in $U(s)$. So $x$ is not in $\overline{U(r)}$.
- If $x$ is not in $\overline{U(r)}$, where $r > t$, then it lies in no $U(q)$ with $q \le r$. So its height is at least $r$, and more than $t$.

[^two-steps]: ![steps]
  Between $t$ and the height of $x$ there is room for two lines. This is the only place where we use that lines do not touch.

*The first line is the definition. The second is where the condition is needed.*

::drills heights

## Always room for one more

How does one get the lines? In each round one needs only this. Between a closed set $C$ and an open set $U$ around it there is an open set $V$ with
$$C \subseteq V \quad \text{and} \quad \overline V \subseteq U.$$
We call this *room for one more*. If there is always room, start with $A$ and $U(1)$ and insert $U(0)$. Then insert $U(\frac12)$ between $\overline{U(0)}$ and $U(1)$. Then insert [one more set in each gap][^finitely], for ever.

[^finitely]: Any two of the fractions occur in one round, and in this round only finitely many steps lead from one to the other. So $\overline{U(r)} \subseteq U(s)$ holds for all $r < s$, not only for neighbours.

When is there always room? Look at the set $D$ of all points outside $U$. It is closed, and it has no common point with $C$. *Room for one more set between $C$ and $U$ means that $C$ and $D$ have disjoint open sets around them.*

- If $V$ is given, then $V$ and the outside of $\overline V$ are two such sets.
- If $V$ and $W$ are disjoint and open around $C$ and $D$, then all points outside $W$ form a closed set that contains $V$. So $\overline V$ does not meet $D$, and it lies in $U$.

:::atom top.functions.normal-tests | Four ways to say that there is room
For a space $X$ the following say the same. If they hold, $X$ is called *normal*.

1. Two disjoint closed sets always have disjoint open sets around them.
2. Between a closed set and an open set around it there is always an open set whose closure still lies in the open set.
3. For any two disjoint closed sets $A$ and $B$ there is a continuous function from $X$ to $[0, 1]$ that is $0$ on $A$ and $1$ on $B$.
4. Every continuous real function on a closed part of $X$ extends to a continuous function on $X$.
:::

We have seen that 1 and 2 are the same, and that 3 follows from 2. From 3 one gets 1 back with the sets where $f < \frac12$ and where $f > \frac12$. [How functions extend](/read/dev.top.compact.tietze.two-thirds) is another story, with the same mountain in it.

The equivalence of 1 and 3 is a small wonder. *The first speaks of two open sets, the third of a continuous function to the numbers.* It is called Urysohn's lemma.

:::pause no
Must the function be different from $0$ outside of $A$?
+++
No. On $B$ the value must be $1$, but elsewhere outside of $A$ there can be more zeros. All of $U(0)$ gets the height $0$, and this set is open and contains $A$. For example, let $A = \lbrace 0 \rbrace$ and $B = \lbrace 1 \rbrace$ on the line. Every open set around $0$ contains other points too, and at those in $U(0)$ our function is $0$. When one can have $f = 0$ *only* on $A$ is the first problem below.
:::

## Where there is room, and where there is none

*Spaces with a distance* are normal, by the formula. (If one of the two closed sets is empty, a constant function will do.)

*Compact Hausdorff spaces* are normal. There [a point can be separated from a compact set that does not contain it, and then two disjoint compact sets from each other](/read/dev.top.separation.compact.enough-opens), by a choice of finitely many open sets. In such a space there may be no distance that gives its open sets. For example, add [one new point](/read/dev.top.finite.new-point.over-the-top) to an uncountable set in which every subset is open. Each open set around the new point leaves out only finitely many points. So countably many of them always have further points in common, but the balls with the radii $1, \frac12, \frac13, \dots$ around a point have only this point in common. The formula is of no use here, and the scale is.

*And a space whose only continuous real functions are the constant ones.* On the positive whole numbers there is a choice of open sets such that [the space is in one piece, and any two points have disjoint open sets around them](/read/dev.top.connected.golomb.what-colour-has-thirty). Let $f$ be a continuous real function on it. Its values form one piece too, so with two values it takes all values between them. But these are too many: the points can be put in a list, and an interval cannot. *So every continuous real function is constant.* Single points are closed sets here, and no continuous real function is $0$ at one point and $1$ at another one. So the space is not normal. Between two of its points one can find a first set of a scale, but nobody will ever finish the scale.

:::recall guess
Did you ask that the lines do not cross? This is not enough. They must not touch either: for all $r < s$ the closure of $U(r)$ lies in the open set $U(s)$. Then the height has no cliff.
:::

::drills room

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A function can be made from open sets only. It is the height on a mountain whose contour lines are given.
- The lines must not touch: for $r < s$ the closure of $U(r)$ lies in the open set $U(s)$. Nested sets alone may give cliffs.
- To get all the lines one needs only room for one more, again and again. This is the same as separating disjoint closed sets by open ones.
- Spaces with a distance and compact Hausdorff spaces have this room. A countable Hausdorff space in one piece with at least two points does not.
:::

## Problems

:::write zero-set proof | Which closed sets are the zeros of a function?
Let $X$ be a normal space and $A$ a closed subset.

(a) Let $f$ be a continuous real function on $X$, and let $A$ be the set where $f = 0$. Show that $A$ is an intersection of countably many open sets.

(b) Conversely let $A$ be an intersection of countably many open sets. Show that there is a continuous $f$ from $X$ to $[0, 1]$ that is $0$ on $A$ and *nowhere else*. (You may use that a uniformly convergent series of continuous functions has a continuous sum.)

(c) Let $A$ and $B$ be disjoint closed sets, both intersections of countably many open sets. Find a continuous function that is $0$ exactly on $A$ and $1$ exactly on $B$.

(d) Which closed sets have this property in a space with a distance?
+++ hint
For (b), one function for each of the open sets. How does one add infinitely many functions?
+++ hint
For (c), look at the formula with the two distances.
+++
(a) $A$ consists of the points that lie in all the open sets where $|f| < \frac1n$, for $n = 1, 2, 3, \dots$

(b) Let $A$ be the intersection of the open sets $U_1, U_2, \dots$ The points outside $U_n$ form a closed set that does not meet $A$. So there is a continuous $f_n$ from $X$ to $[0, 1]$ that is $0$ on $A$ and $1$ outside $U_n$. The series $f = \sum 2^{-n} f_n$ converges uniformly, so $f$ is continuous, with values from $0$ to $1$. It is $0$ on $A$. A point outside $A$ lies outside some $U_n$, and there $f \ge 2^{-n}$.

(c) Take $f$ and $g$ as in (b) for $A$ and for $B$. They have no common zero. So $\frac f{f + g}$ is continuous. It is $0$ exactly where $f$ is $0$, and $1$ exactly where $g$ is $0$.

(d) All of them. The points at a distance less than $\frac1n$ from some point of $A$ form an open set $U_n$, a union of balls. A point that lies in all $U_n$ is touched by $A$, so it belongs to $A$. (For the empty set take $U_n$ empty.)
:::

:::write memory proof | From memory
Let there always be room for one more open set in the space $X$, and let $A$ and $B$ be disjoint closed sets. Construct a continuous function from $X$ to $[0, 1]$ that is $0$ on $A$ and $1$ on $B$, and prove that it is continuous. Mark the place where you use closures.
+++ hint
Describe the points with $f(x) < t$ and those with $f(x) > t$ by the sets of the scale.
+++
Let $U(1)$ be the set of the points outside $B$. Choose an open $U(0)$ with $A \subseteq U(0)$ and $\overline{U(0)} \subseteq U(1)$. If the sets for all $\frac k{2^n}$ with $0 \le k \le 2^n$ are chosen, such that the closure of each lies in the next one, choose for each $k$ with $0 \le k < 2^n$ an open set $U(\frac{2k + 1}{2^{n + 1}})$ that contains $\overline{U(\frac k{2^n})}$ and whose closure lies in $U(\frac{k + 1}{2^n})$. In the end $\overline{U(r)} \subseteq U(s)$ for all $r < s$.

Let $f(x)$ be the greatest lower bound of the number $1$ and all $r$ with $x \in U(r)$. On $A$ this is $0$. A point of $B$ lies in no $U(r)$, so there it is $1$.

For $0 < t \le 1$ we have $f(x) < t$ exactly if $x \in U(r)$ for some $r < t$. For $0 \le t < 1$ we have $f(x) > t$ exactly if $x \notin \overline{U(r)}$ for some $r > t$. Indeed, if $f(x) > t$, there are fractions $r$ and $s$ of the scale with $t < r < s < f(x)$, because the multiples of $\frac1{2^n}$ are as close together as one likes. Then $x \notin U(s)$, and $U(s)$ contains the closure $\overline{U(r)}$. This is the place. Conversely, if $x \notin \overline{U(r)}$, then $x \notin U(q)$ for all $q \le r$, so $f(x) \ge r > t$. Both sets are open. For all other $t$ they are empty or the whole space. So the points with $a < f(x) < b$ always form an open set, and $f$ is continuous.
:::

:::write two-weights proof | Two sets that cover
A normal space $X$ is the union of two open sets $U$ and $V$.

(a) Show that there are closed sets $C \subseteq U$ and $D \subseteq V$ that together still make up $X$.

(b) Find two continuous functions $u$ and $v$ from $X$ to $[0, 1]$ with $u + v = 1$, such that $u = 0$ outside $U$ and $v = 0$ outside $V$.

(c) Give $u$ and $v$ by a formula if $X$ is the line, $U$ consists of all $x < 1$ and $V$ of all $x > 0$.
+++ hint
What do the points outside $U$ and those outside $V$ have in common?
+++
The points outside $U$ form a closed set $A$, and those outside $V$ a closed set $B$. Since $U$ and $V$ cover $X$, the sets $A$ and $B$ have no common point.

(a) Let $S$ and $T$ be disjoint open sets with $A \subseteq S$ and $B \subseteq T$. Let $C$ be the set of all points outside $S$, and $D$ that of all points outside $T$. They are closed. $C$ does not meet $A$, so $C \subseteq U$, and in the same way $D \subseteq V$. A point in neither of them would lie in $S$ and in $T$.

(b) Take a continuous $u$ from $X$ to $[0, 1]$ that is $0$ on $A$ and $1$ on $B$, and $v = 1 - u$.

(c) $A$ consists of all $x \ge 1$, and $B$ of all $x \le 0$. For $0 \le x \le 1$ let $u(x) = 1 - x$ and $v(x) = x$. For $x < 0$ let $u = 1$ and $v = 0$, and for $x > 1$ let $u = 0$ and $v = 1$.
:::
