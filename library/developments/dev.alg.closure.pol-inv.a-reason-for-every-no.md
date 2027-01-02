---
id: dev.alg.closure.pol-inv.a-reason-for-every-no
title: Is there always a reason why an operation cannot be built?
status: draft
commission: the reading "operations-and-relations" of the inquiry "two-orders" in docs/proposals/levels (lane algebra of docs/commissions/first-readings)
checks: dev.alg.closure.pol-inv.a-reason-for-every-no/checks/
mathematics: dev.alg.closure.pol-inv.a-reason-for-every-no/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

From "and" gates and "or" gates [one cannot build][^box] a "not". There is a short reason: turning on a switch never turns off the lamp.

[^box]: With $1$ for current and $0$ for none, "and" is the smaller of two numbers, $x \wedge y$, and "or" is the larger, $x \vee y$. What can be built are the operations that one gets by composing. A wire straight from a switch counts too, so $x$ and $y$ themselves can always be built. [More about the box of gates](/read/dev.alg.laws.boolean-operations.box-of-gates).

Here is another box. It contains only one kind of gate, with three wires leading in, and it gives current if *exactly one or all three* have current. Try to build an "and". You will not succeed, and again there is a reason. But this time turning on a switch can turn the lamp off. So it is another reason.

One could think that luck is needed. For each box and each wish that cannot be fulfilled somebody must have an idea, and find something that all the gates respect and the wish does not.

:::write guess line
Is there always such a reason? Or can it happen that an operation cannot be built, and nothing is there that forbids it? Guess. And what would you count as a "reason"?
:::

## What is a reason?

The reason for "and" and "or" can be said with pairs. Let $\le$ be the set of the three pairs $(0,0)$, $(0,1)$ and $(1,1)$. Write two of these pairs as rows, one below the other, and apply $\wedge$ in each column. The new row is again one of the three. The same is true for $\vee$. But apply "not" to the row $(0, 1)$, and you get $(1, 0)$, and this is none of them.

So a *reason* will be a set of rows. The rows may have two entries, or three, or a hundred.

:::atom alg.closure.invariant | An operation preserves a relation
Let $A$ be a set. A *relation with $k$ places* on $A$ is a set $\varrho$ of rows $(a_1, \dots, a_k)$ of elements of $A$.

An operation $f$ on $A$ with $n$ places *preserves* $\varrho$ if the following holds: whenever one writes $n$ rows of $\varrho$ one below the other and applies $f$ to each column, the new row belongs to $\varrho$.

Here $k \ge 1$ and $n \ge 1$. A constant counts as an operation with one place.
:::

[See it once in the margin][^rows]. A subset of $A$ is a relation with one place, and $f$ preserves it if the subset is closed under $f$. An equivalence relation on an algebra that is preserved by all operations of the algebra is a [congruence](/read/dev.alg.structures.quotient.what-one-may-forget).

[^rows]: ![rows]
  Two rows of a relation with four places, and $\wedge$ applied in each column. If $\wedge$ preserves the relation, then the row below the line belongs to it too.

:::pause
Find the reason for the second box. Its gate is $g(x, y, z) = x + y + z$ modulo $2$. Look at the relation $\varrho$ with four places that consists of all rows $(a, b, c, d)$ with $a + b + c + d = 0$ modulo $2$. Why does $g$ preserve it, and why does "and" not?
+++
If one adds three rows with an even sum, place by place, the new row has an even sum. So $g$ preserves $\varrho$. For "and" take the rows $(0, 0, 1, 1)$ and $(0, 1, 0, 1)$. The smaller entries give $(0, 0, 0, 1)$, with the sum $1$. So "and" does not preserve $\varrho$.
:::

If some gates preserve a relation, then so does everything that is built from them. For one applies them one after the other, and never leaves the set of rows. (A wire straight from a switch gives back one of the rows.) So a relation that all gates preserve and the wish does not is really a proof that the wish cannot be fulfilled.

::drills preserve

## A reason that is always there

Now the other direction. Let $A$ be *finite*, let some operations be given, and let $f$ be an operation with $n$ places that cannot be composed from them. We know nothing else. Where should we take a relation?

We have only one thing at hand: the operations with $n$ places that *can* be built. So write them down. Each of them is known by its table of values, and a table can be written as one long row, with one place for each way of putting in values.

Let us do it for $\wedge$ and $\vee$ with two places. There are four ways to put in values: $00$, $01$, $10$, $11$. And there are [four operations][^tables] that can be built:

$$\begin{array}{c|cccc} & 00 & 01 & 10 & 11 \\ \hline x & 0 & 0 & 1 & 1 \\ y & 0 & 1 & 0 & 1 \\ x \wedge y & 0 & 0 & 0 & 1 \\ x \vee y & 0 & 1 & 1 & 1 \end{array}$$

[^tables]: Whatever two of these four operations one connects with $\wedge$ or $\vee$, the result is one of the four.

These four rows are our relation $\varrho$. It has four rows and four places.

:::pause
Which operations with two places preserve this $\varrho$? First, why do $\wedge$ and $\vee$ preserve it? And then let $f$ with two places preserve it. Apply $f$ to the rows of $x$ and of $y$. What do you get?
+++
If one applies $\wedge$ to the rows of two operations $g$ and $h$, place by place, one gets the row of $g \wedge h$. This can be built if $g$ and $h$ can. So it is one of the rows. In the same way $\vee$ gives the row of $g \vee h$. The operations $x$ and $y$ preserve $\varrho$ too: each returns one of the rows it was given.

In the four columns the rows of $x$ and $y$ have the entries $00$, $01$, $10$, $11$. So if one applies $f$ to them, one gets $f(0,0), f(0,1), f(1,0), f(1,1)$. *This is the row of $f$ itself.* If $f$ preserves $\varrho$, this row belongs to $\varrho$. So $f$ is one of the four operations.
:::

That was the whole proof, and it does not depend on $\wedge$ and $\vee$. The list of all that can be built is itself the reason why the rest cannot be built.

:::atom alg.closure.pol-inv | Every impossibility has a reason
Let $A$ be finite and not empty, and let some operations on $A$ be given. If an operation $f$ with $n \ge 1$ places cannot be composed from them and the projections, then there is a relation that all given operations preserve and $f$ does not. One can find one with $|A|^n$ places.
:::

Here $|A|$ is the number of elements of $A$, and a *projection* returns one of its arguments.

:::recall guess
What had you counted as a reason? Is the order among them, or something with more places?
:::

So [operations and relations][^table] are in the same position as people and languages, or as laws and algebras. An operation fits a relation if it preserves it. On a finite set that is not empty, the sets of operations that contain the projections and are closed under composing are answered by sets of relations. The theorem is due to [Geiger](https://doi.org/10.2140/pjm.1968.27.95) (1968) and to [Bodnarčuk, Kalužnin, Kotov and Romov](https://doi.org/10.1007/BF01070906) (1969).

[^table]: From a table of what fits what one gets two maps, and going there and back is a closure. [More about such tables](/read/dev.alg.closure.from-relation.who-speaks-what).

::drills reason

::live alg-closure/own-gates

## On an infinite set one can be deceived

Where did we use that $A$ is finite? The row of an operation has $|A|^n$ places. A relation has only finitely many.

:::atom alg.closure.false-pol-inv | Too much to hope for
*"Also on an infinite set, an operation that preserves all relations that the given operations preserve can be composed from them and the projections."*

On $\{0, 1, 2, \dots\}$ let all those maps $g$ with one place be given that move only finitely many numbers: $g(a) \neq a$ for only finitely many $a$. The map $a \mapsto a + 1$ cannot be composed from them. But it preserves every relation that all of them preserve.
:::

:::pause
Prove both. Why can $a \mapsto a + 1$ not be composed? And let $(a_1, \dots, a_k)$ be a row of a relation that all the $g$ preserve. Why does $(a_1 + 1, \dots, a_k + 1)$ belong to it?
+++
If two maps move only finitely many numbers, then so does one after the other. But $a \mapsto a + 1$ moves all of them.

Let $g$ send each of the numbers $a_1, \dots, a_k$ to the next one, and leave all others where they are. It moves only finitely many numbers. So it preserves the relation, and $(g(a_1), \dots, g(a_k)) = (a_1 + 1, \dots, a_k + 1)$ belongs to it.
:::

A relation looks through a [window with $k$ places][^elsewhere]. Through each such window the map $a \mapsto a + 1$ looks like one that can be built. For any finite list of numbers there is one map that can be built and agrees with it there. But no single one agrees with it on all numbers, and no relation can say so.

[^elsewhere]: Open sets of an infinite product look through such windows too: around each of its points, such a set contains a smaller open set that restricts only finitely many coordinates. In that topology $a \mapsto a + 1$ is a limit of maps that move finitely many numbers. [How many coordinates may an open set restrict?](/read/dev.top.built.product-map.all-coordinates)

::drills infinite

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- An operation preserves a set of rows if, applied to the columns of any of its rows, it gives a row of the set.
- To show that $f$ cannot be composed from given operations, find a relation that they preserve and $f$ does not.
- On a finite set there is always one: the tables of all operations with $n$ places that can be composed, each written as a row.
- On an infinite set there need not be one. A relation sees only finitely many places at once.
:::

:::write whole-proof proof | The reason that is always there, from memory
Let $A$ be finite and not empty, let some operations on $A$ be given, and let $C$ be the set of all operations that can be composed from them and the projections. Let $f$ have $n \ge 1$ places and preserve every relation that the given operations preserve. Prove that $f$ is in $C$.
+++ hint
Let $u_1, \dots, u_k$ be all lists of $n$ elements of $A$. Which rows belong to the relation that you need?
+++ hint
Which rows must you write below each other so that the columns are $u_1, \dots, u_k$?
+++
Let $u_1, \dots, u_k$ be all lists of $n$ elements of $A$, so $k = |A|^n$. Let $\varrho$ be the set of the rows $(g(u_1), \dots, g(u_k))$ for all $g$ in $C$ with $n$ places.

Each given operation $h$ preserves $\varrho$: applied to the rows of $g_1, \dots, g_m$ it gives the row of the composed operation $h(g_1, \dots, g_m)$, and this is in $C$.

So $f$ preserves $\varrho$. The projections to the first, second, ..., $n$-th place are in $C$. Write their rows below each other. The $j$-th column consists of the $n$ entries of $u_j$. So $f$ gives the row $(f(u_1), \dots, f(u_k))$. It belongs to $\varrho$, so it is the row of some $g$ in $C$. Then $f$ and $g$ agree at all lists, and $f = g$.
:::

## Problems

::problem x.alg.closure.gates

:::write three-colours proof | Three colours
Let $A$ be a set of three colours, and let $\neq$ be the relation of all pairs $(a, b)$ of different colours. Which operations $f$ on $A$ with two places preserve $\neq$?

1. Say what it means for the square table of $f$, in which $x$ chooses one of three rows and $y$ one of three columns.
2. Show that two cells with the same colour always lie in the same row or in the same column. So how large can a set of cells with one colour be?
3. Show that $f$ depends only on $x$ or only on $y$. How many such $f$ are there?
+++ hint
If three cells pairwise share a row or a column, must all three lie in one row or in one column?
+++
1. If $a \neq a'$ and $b \neq b'$, then $f(a, b) \neq f(a', b')$. So two cells of the table that lie in different rows *and* in different columns have different colours.
2. This is the first part, turned round. Now let several cells pairwise lie in one row or in one column. Take two of them, say in the same row. A third one outside this row would have to share a column with each of the two, and these are different columns. So all cells of one colour lie in one line, and there are at most three.
3. There are nine cells and three colours, and each colour has at most three cells. So each has exactly three, and they fill a whole row or a whole column. A row and a column always meet. So the three lines are all rows or all columns. In the first case $f(a, b)$ depends only on the row, in the second case only on the column. The three lines can get the three colours in $6$ ways. So there are $6 + 6 = 12$ such operations: $f(x, y) = p(x)$ or $f(x, y) = p(y)$ with a permutation $p$ of the colours. Each of them does preserve $\neq$, for $p$ sends different colours to different colours.

   Whoever colours the countries of a map with three colours, so that neighbours are different, works with the relation $\neq$. Nobody knows a fast way to decide for every map whether this is possible. That so few operations preserve $\neq$ is closely connected with this, but that is another story.
:::
