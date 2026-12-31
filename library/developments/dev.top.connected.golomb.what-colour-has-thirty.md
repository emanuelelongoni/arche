---
id: dev.top.connected.golomb.what-colour-has-thirty
title: Can countably many points hold together?
status: draft
commission: the reading "countably-many-points" of the inquiry "connected" in docs/proposals/levels
mathematics: dev.top.connected.golomb.what-colour-has-thirty/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes: []
---

Paint the positive whole numbers in two colours by the following rule. Each number $a$ chooses a positive whole number $b$ as its step, [one that has no common factor with $a$][^factor], and then $a$, $a + b$, $a + 2b$ and so on all get the colour of $a$.

[^factor]: This means that no number greater than $1$ divides both. So $7$ may choose $10$, but $6$ may not. Every number may choose the step $1$.

Suppose that $7$ is blue and has chosen the step $10$. Then $17$, $27$, $37$ and so on are blue. Suppose that $4$ is red and has chosen the step $15$. Then $19$, $34$, $49$ and so on are red. These two rows [never meet][^apart].

[^apart]: The blue numbers leave the remainder $2$ after division by $5$, and the red ones the remainder $4$.

What colour has $30$?

It has a step of its own, say $7$, for this has no common factor with $30$. So $30, 37, 44, 51, \dots$ all have the colour of $30$. But $37$ is blue. So $30$ is blue. Go on: $30, 37, 44, 51, 58, 65, 72, 79$. And $79$ is red, for it is $4 + 5 \cdot 15$.

Then let $30$ choose another step.

::live top-connected/rows

:::write guess line | Can it be painted?
Both colours are to be used, and every number may choose its step as it likes. Is there a painting? Guess, and say in one line what might stop you.
:::

## Why thirty has no colour

Let the step of $30$ be $e$. It has no common factor with $30$, so it has none with $10$ and none with $15$.

Look at the last digits of $30, 30 + e, 30 + 2e, \dots$ These numbers are $30 + ke$. Since $e$ and $10$ have no common factor, $ke$ [runs through all remainders][^remainders] after division by $10$. So there are numbers in the row that end in $7$, as large as one likes. They are blue. In the same way there are numbers in the row that leave the remainder $4$ after division by $15$. They are red. So $30$ would have to be blue and red.

[^remainders]: If $ke$ and $k'e$ leave the same remainder, then $10$ divides $(k - k')e$, and so it divides $k - k'$. So for $k = 0, 1, \dots, 9$ the ten remainders are different, and all occur. [Which remainders occur?](/read/dev.ring.crt.pair.which-remainders-occur)

What was special about $30$? It is a multiple of both steps, $10$ and $15$. Whatever the two rows are, the product of their steps is such a number. So there is no painting, whatever the steps are.

:::pause
Somebody proposes: all even numbers blue, all odd numbers red. Each odd number chooses the step $2$. What goes wrong?
+++
The number $2$ has to choose a step without a common factor with $2$, so an odd one. Then $2 + b$ is odd, and it would be blue. The odd numbers may live as they like, but the even ones cannot keep to themselves.
:::

## The rule is a topology

A painting in which every point has a neighbourhood in its own colour: we have met this before. The rule of the game says which sets are neighbourhoods. For numbers $a, b \ge 1$ let
$$B(a, b) = \lbrace a, a + b, a + 2b, \dots \rbrace .$$
We call a set *open* if it contains with each of its numbers $a$ a row $B(a, b)$ whose step $b$ has no common factor with $a$.

:::atom top.connected.golomb | The space of rows
These open sets form a topology on the positive whole numbers. Every row $B(a, b)$ whose step has no common factor with $a$ is open. Any two different numbers lie in open sets that have no common point.
:::

*Unions* are no difficulty. For *intersections* let $a$ lie in the open sets $U$ and $V$, with $B(a, b)$ in $U$ and $B(a, d)$ in $V$. Then the row $B(a, bd)$ lies in both. A prime number that divides $bd$ divides $b$ or $d$, so it does not divide $a$. Hence $bd$ is a permitted step.

*A row is open.* Let $a$ and $b$ have no common factor, and let $x = a + kb$. A common factor of $x$ and $b$ would divide $a$. So $x$ may choose the step $b$ too, and $B(x, b)$ lies in $B(a, b)$.

*Two numbers can be kept apart.* Let $x < y$, and choose a prime number $p > y$. It divides neither $x$ nor $y$. The rows $B(x, p)$ and $B(y, p)$ have [no common number][^apart2].

[^apart2]: Otherwise $x$ and $y$ would leave the same remainder after division by $p$, and $p$ would divide $y - x$. But $0 < y - x < p$. A space in which any two points lie in disjoint open sets is called a *Hausdorff* space. [When are there enough opens to tell points apart?](/read/dev.top.separation.compact.enough-opens)

:::note
*Where it comes from.* The space is called *Golomb space*, after Solomon Golomb, who studied it in 1959. If *every* step is allowed, one gets [another topology](/atom/top.nearness.eg-progressions) (there on all whole numbers, with rows that go on in both directions), on which a famous proof rests that there are infinitely many prime numbers. There the even numbers and the odd ones can be painted differently.
:::

::drills rows

## Everything touches

Now our argument about $30$ says something about the space. A number $m$ *touches* a set if each open set that contains $m$ also contains a number of the set. One also says that $m$ lies in the *closure* of the set.

Let $a$ and $b$ have no common factor, and let $m$ be a multiple of $b$. An open set around $m$ contains a row $B(m, e)$ whose step has no common factor with $m$. So $e$ has none with $b$. Hence the numbers $m + ke$ run through all remainders after division by $b$, and [some of them belong to $B(a, b)$][^thirty].

[^thirty]: ![thirty]
  Every row that starts at $30$ meets both rows, if its step has no common factor with $30$. Here the step is $7$.

:::atom top.connected.golomb | Multiples of the step
Every multiple of $b$ touches the row $B(a, b)$, if $a$ and $b$ have no common factor. So for any two nonempty open sets there is a number that touches both.
:::

For the last sentence choose a row $B(a, b)$ in the first set and a row $B(c, d)$ in the second. The number $bd$ touches both.

For a space with at least one point this is far more than being in one piece. In a space that falls into two nonempty open parts no point touches both. But here any two nonempty open sets are touched by a common number, even if they have no number in common. The line is in one piece too, and there the intervals $(0, 1)$ and $(2, 3)$ are touched by no common number.

::drills touching

## No continuous real function tells two numbers apart

Let $f$ be a continuous real function on this space, and suppose that $f(x) \ne f(y)$. We can put a gap between the two values. Let $3r$ be their distance. The numbers $z$ whose value $f(z)$ is nearer to $f(x)$ than $r$ form an open set $U$. Those whose value is nearer to $f(y)$ than $r$ form an open set $V$. Some number $w$ touches both.

But if $w$ touches $U$, then $f(w)$ has [at most the distance $r$ from $f(x)$][^limit]. In the same way it has at most the distance $r$ from $f(y)$. So $f(x)$ and $f(y)$ have at most the distance $2r$, and it was $3r$. This is impossible, and $f(x) = f(y)$.

[^limit]: If the distance were $r + s$ with $s > 0$, then all points $z$ of some open set around $w$ would have values nearer to $f(w)$ than $s$, hence farther from $f(x)$ than $r$. So this open set would contain no point of $U$.

The argument used only that the values have a distance. They need not be numbers.

:::atom top.connected.golomb | Every continuous map to a space with a distance is constant
Every continuous map from the space of rows to a space with a distance is constant. In particular the space is connected.
:::

So we have an answer to the question whether countably many points can hold together. One has to say what makes this difficult. If only the empty set and the whole space are called open, any set of at least one point holds together, for nothing can keep the points apart. We ask for more: *any two points must lie in two open sets without a common point.* The space of rows has this property, and still it is in one piece.

:::recall guess
There is no such painting. What stops you is not a lack of small steps: however a blue number and a red one choose, the product of their steps would have to have both colours.
:::

:::pause
Why can a countable space in one piece not have a distance, if it has more than one point? Let $X$ be a countable space with a distance and at least two points $x$ and $y$.
+++
Look from $x$. The distances from $x$ to the points of $X$ are only countably many numbers. So some number $c$ between $0$ and the distance of $y$ does not occur. [Paint blue what is nearer than $c$][^gap], and red what is farther. Then each point has a neighbourhood in its own colour, and both colours are used.
:::

[^gap]: ![gap]
  Seen from $x$, no point lies on the circle of radius $c$.

The function "distance from $x$" is a continuous real function that is not constant. In the space of rows there is no such function. There are enough open sets to keep any two points apart, and still no continuous real function notices a difference between them. What must one ask of the open sets, so that some continuous real function is not constant? This is [a question of its own][^functions].

[^functions]: There are spaces in between, in which continuous real functions tell any two points apart, and still no distance gives the open sets. For example, take uncountably many points, each of them open by itself, and one more point $p$. Its neighbourhoods are the sets that contain $p$ and all but finitely many of the other points. For each of the other points the function that is $1$ there and $0$ everywhere else is continuous. So any two points are told apart. Suppose that there were a distance. Then each of the balls around $p$ with the radii $1, \frac12, \frac13, \dots$ would leave out only finitely many points, and all together would leave out only countably many. Some point other than $p$ would lie in all of them, at the distance $0$ from $p$. For every space with a distance the function "distance from $x$" tells $x$ from all other points.

::drills functions

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- "Every point has a neighbourhood in its own colour" makes sense wherever neighbourhoods are given by a rule, also among numbers.
- Two rows with the steps $b$ and $d$ are both touched by the number $bd$. That is the whole reason.
- To show that every continuous real function is constant, show that any two nonempty open sets are touched by a common point.
- Countably many points with a distance always fall apart, if there are at least two. Without a distance they may hold together.
- That points can be kept apart by open sets does not mean that they can be kept apart by continuous real functions.
:::

## Problems

:::write memory proof | From memory
Let $a$ and $b$ be positive whole numbers without a common factor, and also $c$ and $d$. Every row whose first number and step have no common factor is an open set, and every open set that contains $m$ contains such a row that starts at $m$. Show that $bd$ touches both $B(a, b)$ and $B(c, d)$. Conclude that the space is connected.
+++ hint
Let $e$ be a step of $bd$. What do you know about $e$ and $b$?
+++
Let $U$ be an open set that contains $m = bd$. It contains a row $B(m, e)$, where $e$ and $bd$ have no common factor. So $e$ and $b$ have none. Therefore the numbers $m + ke$ with $k = 0, 1, \dots, b - 1$ leave different remainders after division by $b$, so one of them leaves the remainder of $a$. Adding multiples of $b$ to $k$ we find such a number that is at least $a$. It lies in $B(a, b)$ and in $U$. So $m$ touches $B(a, b)$, and in the same way $B(c, d)$.

The space has points. Suppose that it is the union of two disjoint nonempty open sets $U$ and $V$. They contain rows $B(a, b)$ and $B(c, d)$ of the permitted kind. The number $bd$ lies in $U$ or in $V$, say in $U$. Then $U$ is an open set around $bd$, so it contains a number of $B(c, d)$, which lies in $V$. But $U$ and $V$ are disjoint.
:::

:::write primes proof | Where are the prime numbers?
(a) Show that the following two statements are equivalent, without proving either of them. *First:* every nonempty open set of the space of rows contains a prime number. *Second:* if $a$ and $b$ have no common factor, then infinitely many of the numbers $a, a + b, a + 2b, \dots$ are prime.

(b) Show that the multiples of a prime number $p$ form a closed set.

(c) Show that no nonempty open set is finite. Conclude from (b) that there are infinitely many prime numbers.
+++ hint
For (a): a row contains rows that begin later.
+++ hint
For (c): which numbers are a multiple of no prime number?
+++
(a) Let the first hold. The rows $B(a + kb, b)$ are open for every $k \ge 0$. So each contains a prime number, and it is at least $a + kb$. Hence $B(a, b)$ contains prime numbers as large as one likes. Conversely, a nonempty open set contains a row $B(a, b)$ of the permitted kind. If the second holds, there is a prime number in it. (Dirichlet proved the second statement in 1837, so [both are true](/atom/nt.analytic.dirichlet).)

(b) If $a$ is not a multiple of $p$, then $a$ and $p$ have no common factor, and the row $B(a, p)$ contains no multiple of $p$. So the numbers that are not multiples of $p$ form an open set.

(c) A nonempty open set contains a whole row, and this is infinite. Suppose that there were only finitely many prime numbers. Every number except $1$ is a multiple of a prime number. So the set of all numbers except $1$ would be a union of finitely many closed sets, hence closed. Then $\lbrace 1 \rbrace$ would be open. But it is finite.
:::

:::write factorials short | What do the factorials approach?
In the space of rows, does the sequence $1!, 2!, 3!, \dots$ converge to some number? Does the sequence $5 + 1!, 5 + 2!, 5 + 3!, \dots$ converge to $5$? To anything else?
+++ hint
Which steps divide $n!$ for all large $n$?
+++
Let $b \ge 2$ be any step. For $n \ge b$ the number $n!$ is a multiple of $b$. If $a$ and $b$ have no common factor, then $a$ is no multiple of $b$, so no multiple of $b$ lies in $B(a, b)$. For every $a$ there is such a step $b$, for instance a prime number greater than $a$. So $n!$ leaves the open set $B(a, b)$ for good, and the sequence converges to no $a$.

The numbers $5 + n!$ for $n \ge b$ lie in $B(5, b)$, for every step $b$. So the second sequence converges to $5$. It converges to nothing else, because two different numbers lie in disjoint open sets.
:::

:::write squeeze proof | Continuous images of such a space
Let $X$ be a space with at least one point in which any two nonempty open sets are touched by a common point, and let $g : X \to Y$ be continuous and onto. Show that $Y$ has the same property. Which subsets of the plane are images of the space of rows under continuous maps?
+++ hint
Carry open sets of $Y$ back to $X$, and a touching point forward.
+++
Let $U$ and $V$ be nonempty open sets in $Y$. The points that $g$ sends into $U$ form an open set, and it is not empty, since $g$ is onto. The same holds for $V$. So some $w$ touches both. Let $N$ be an open set around $g(w)$. The points that $g$ sends into $N$ form an open set around $w$, so it contains a point that is sent into $U$. Its image lies in $N$ and in $U$. So $g(w)$ touches $U$, and in the same way $V$.

The plane has a distance. So every continuous map from the space of rows to it is constant, and the images are the single points.
:::
