---
id: dev.comb.graphs.connected.every-point
title: When can one get from every point to every other?
status: draft
commission: the reading "when-can-one-go" of the inquiry "graph-means" in docs/proposals/levels
checks: dev.comb.graphs.connected.every-point/checks/
mathematics: dev.comb.graphs.connected.every-point/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

On a tiny chessboard with $3 \times 3$ cells stand four knights: two white ones in the upper corners and two black ones in the lower corners. A knight moves two cells straight and one to the side, and here only to an empty cell. It jumps over whatever stands between. The knights may move in any order.

Two aims. *First:* white and black change places, so that white stands below and black above. *Second:* equal colours stand in [opposite corners][^board].

[^board]: ![board]
  The beginning, and one of the two positions that fulfil the second aim. The cells are numbered from $1$ to $9$, row by row.

For the first aim all four knights have to leave their places. For the second, two may stay where they are, and only two others have to change. One of the two aims can be reached. The other never, whatever one does.

:::write guess line
Which one is impossible? Guess in one line. How could one ever be sure that something is impossible, with so many ways to move?
:::

The board is yours. Try it before you guess, and try it again afterwards.

::live comb-graphs/knights

## Pull the lines straight

On the board it is hard to see where a knight can go. So let us forget the board and keep only the answers. The cells are the points of [a graph](/read/dev.comb.graphs.maps.same-graph), and two of them are neighbours if a knight can go from one to the other in one move.

From the cell $1$ one can go to $6$ and $8$, from $6$ to $1$ and $7$, from $7$ to $2$ and $6$. If one goes on in this way, one comes back to $1$ after eight moves:

$$1, \; 6, \; 7, \; 2, \; 9, \; 4, \; 3, \; 8, \; 1 .$$

Nobody ever reaches the cell $5$. So the board is [a ring with eight places][^ring], and one lonely point. (From now on we say point or vertex, line or edge, as it is convenient.) The knights are four beads on this ring. They can move forwards and backwards, but no bead can pass another one.

[^ring]: ![ring]
  The same board as a graph. On the left the moves drawn on the board, on the right with the lines pulled straight. The knights stand where they stood before.

Now the first aim is easy. Around the ring, beginning at $1$, stand white, black, black, white, on the places $1, 7, 9, 3$. Let all four go forward by one place, one after another, and do this four times. Then each stands on the opposite side of the ring. White is on $9$ and $7$, and black is on $3$ and $1$. This takes $16$ moves.

And the second aim? The corners follow each other around the ring in the order $1, 7, 9, 3$. If equal colours stand in opposite corners, $1$ and $9$ have one colour and $7$ and $3$ the other. So around the ring the colours *alternate*. At the beginning they do not, and the beads cannot pass each other.

::live comb-graphs/knights show=ring

That was convincing. But what kind of proof is it? It speaks of beads and passing. There is one sentence behind it, and it has nothing to do with beads.

## Ways

:::atom comb.graphs.graph | Walks
A *walk* of length $k \ge 0$ in a graph is a sequence $v_0, v_1, \dots, v_k$ of vertices in which consecutive ones are neighbours. It is *closed* if $v_k = v_0$. It is a *path* if all its vertices are different. A *cycle* is a closed walk of length $k \ge 3$ in which $v_1, \dots, v_k$ are different.

Two vertices are *connected* if a walk leads from one to the other. This is an equivalence relation, and its classes are the *components* of the graph. The graph is *connected* if it has exactly one component.
:::

Why is it an equivalence relation? One can stay where one is, one can go back, and one can go on. These three sentences are the walk of length $0$, the walk read backwards, and two walks one after the other.

A walk may turn and cross itself. But detours are never necessary:

:::atom comb.walks.shorten | Shortest walks are paths
Let $G$ be a graph.

**(Shorten.)** If a walk of length $k$ leads from $x$ to $y$, then a path of length at most $k$ leads from $x$ to $y$, and all its vertices and edges occur in the walk.

**(Distance.)** Let $G$ be connected, and let the *distance* $d(x, y)$ be the least length of a walk from $x$ to $y$. Then for all vertices $x, y, z$

$$\begin{aligned} & d(x, y) = 0 \iff x = y , \\ & d(x, y) = d(y, x) , \\ & d(x, z) \le d(x, y) + d(y, z) . \end{aligned}$$
:::

For the first part, take a shortest walk from $x$ to $y$ among those that use only what occurs in the given one. If it met a vertex twice, one could leave out the part between the two visits, and it would be shorter still. And it is not longer than the given one, which was among them. So a shortest walk is always a path. The second part is again the three sentences: stay, go back, go on. (And whoever makes no step at all has not left $x$.) So a connected graph is a space with [distances](/read/dev.ana.near.limits.distances-alone).

::drills ways

## Three ways to say it

:::atom comb.walks.connected | Three ways to say that a graph is connected
Let $G$ be a graph with the vertex set $V \ne \varnothing$. The following statements are equivalent.

**(Walks.)** $G$ is connected: a walk leads from each vertex to each other one.

**(Divisions.)** If $V$ is divided into two non-empty disjoint sets, then some edge has one end in each of them.

**(Functions.)** If a map $f$ from $V$ to any set has the same value at neighbours, then $f$ is constant.
:::

Each has its own use. To prove that something *can* be reached, one shows a walk. To prove that something *cannot* be reached, one would have to look at all paths, and there may be very many. But a function helps. If it never changes along an edge, and has different values at $x$ and at $y$, then no walk leads from $x$ to $y$. *One* such function replaces all the paths. And as soon as it is not constant, the graph is not connected.

::live comb-graphs/own show=pieces

:::write whole-proof proof | Around the circle
Prove that the three statements are equivalent. You need only three implications, if you choose them well.
+++ hint
What does a function that does not change along edges do along a walk?
+++ hint
A division into two sets gives a function with two values, and conversely.
+++ hint
From the divisions to the walks: take one vertex, and let $A$ be the set of all vertices that can be reached from it.
+++
*From walks to functions.* Let $f$ have the same value at neighbours. Along a walk from $x$ to $y$ the value never changes, so $f(x) = f(y)$.

*From functions to divisions.* Let $V$ be divided into non-empty sets $A$ and $B$, and suppose that no edge has one end in each. The function that is $0$ on $A$ and $1$ on $B$ has the same value at neighbours, but it is not constant. This contradicts the third statement.

*From divisions to walks.* Let $x$ be a vertex, and let $A$ be the set of all vertices that a walk from $x$ reaches. It contains $x$. If $y \in A$ and $z$ is a neighbour of $y$, then $z \in A$. So no edge leads out of $A$. By the second statement the set of the other vertices is empty. So a walk leads from $x$ to every vertex, and $x$ was any vertex.
:::

:::recall guess
This was your guess. How would you say now, in one sentence, why the second aim is impossible?
:::

## The graph of all positions

Look at the knights once more. We have used one graph, with the cells as points. Now take a second one, much larger. Its points are the *positions*: all ways to put two white and two black knights on the eight places of the ring. Two positions are neighbours if one move leads from one to the other. The question of the beginning is whether two points of *this* graph are connected.

Let $f$ of a position be the order of the colours if one goes once around the ring in a fixed direction, where it does not matter with which knight one begins. A move takes one knight to an empty place next to it. It does not change the order. So $f$ has the same value at neighbours. At the beginning the value is "two white ones follow each other, then two black ones". For the second aim it is "the colours alternate". So no walk leads from the one to the other. This is the sentence behind the beads: *a function that is the same at neighbours is the same along every walk.*

Such a function is called an *invariant*. Whenever something is changed by steps that can be undone, there is a graph of this kind. To show that an aim cannot be reached, one looks for a function that no step changes and that is different at the aim.

:::pause
There are $\binom84\binom42 = 420$ positions. How many components has this graph?
+++
Two. The two white knights follow each other or they do not, so $f$ has two values, and there are at least two components. To see that there are no more, one needs walks. Four beads on the ring can always be pushed together, so that they stand side by side. Such a block can be moved around the ring, one bead after another, and the bead at one end can also go round to the other end. So every position is connected with one in which four fixed places side by side are filled, and in which we can choose the bead that stands first. The function does not prove this. It never proves that something is possible.
:::

::drills invariants

## Why the same word is used for spaces

:::note
*If you know open sets.* If not, go on to the next heading.
:::

An interval is in one piece, and two separate intervals are not. A space is called *connected* if it is not empty and is not the union of two disjoint non-empty open sets. This looks like the statement on divisions, but where are the edges?

Make a space of a graph: take one copy of the interval $[0, 1]$ for each edge, and glue its two ends to the two ends of the edge. (A vertex without edges remains a single point.) A set in this space is open if its part in each copy is open in $[0, 1]$.

:::atom comb.walks.space | The space of a graph is connected exactly if the graph is
Let $G$ be a graph with at least one vertex, and $\Gamma$ its space. Then $\Gamma$ is connected if and only if $G$ is connected.
:::

The whole proof rests on what happens on one edge. Divide $\Gamma$ into two disjoint open sets, and let $f$ be $0$ on one of them and $1$ on the other. On each copy of $[0, 1]$ the function $f$ is continuous, and it has only the values $0$ and $1$. By the intermediate value theorem it is constant there. So $f$ has the same value at the two ends of each edge. If the graph is connected, $f$ is constant on the vertices, and so on every edge, and one of the two sets was empty. Conversely, if the vertices can be divided into two non-empty sets so that no edge crosses, then the edges are divided too, and both parts of the space are open.

So the interval is what an edge is made of: something that no continuous function with two values can divide. The third statement on graphs has the same form for spaces. A space that is not empty is connected if and only if every continuous map to the space $\lbrace 0, 1 \rbrace$, in which every set is open, is constant. What maps to two points can say about a space is [a subject of its own](/read/dev.top.sierpinski.restore.two-point-maps). There only one of the two points is open.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If moves confuse you, draw a graph: positions are points, moves are lines.
- "It can be reached" is proved by a walk, "it cannot be reached" by a function that no step changes and that is different at the aim.
- An invariant only says no. If it does not forbid something, one still needs a walk.
- Stay, go back, go on: these make an equivalence relation, and they make a distance.
- To show that a non-empty set of points of a connected graph is everything, show that no line leads out of it.
:::

## Problems

:::write trains proof | Trains or buses
Any two different cities of a country are connected directly either by train or by bus, and never by both. There is at least one city. Show that one can travel from every city to every other one by train only, or from every city to every other one by bus only, possibly with changes. If the trains do not connect all cities, how often does one have to change at most when one travels by bus?
+++ hint
Suppose that the trains do not connect everything. Take two cities. Do they lie in the same component of the train graph, or not?
+++
Suppose that the graph of the trains is not connected, and let $x$ and $y$ be two different cities. If they lie in different components of the train graph, no train goes directly from $x$ to $y$. So a bus does. If they lie in the same component, there is a city $z$ in another one. Then buses go from $x$ to $z$ and from $z$ to $y$. So one can reach every city by bus, with at most one change.

One change can be necessary. If there are three cities and one single train line, between the first and the second, then one has to change in the third city to go from the first to the second by bus.

In other words: a graph with at least one vertex, or its [complement](/read/dev.comb.graphs.maps.same-graph), is connected, and perhaps both.
:::

:::write clock proof | Jumps on a clock
Let $n$ and $k$ be positive whole numbers. Take the $n$ remainders on division by $n$ as points around a circle, and jump from $x$ to $x + k$ or to $x - k$, always taking remainders. (A jump may lead back to the same point.) Which points can one reach from $0$? If two different points are neighbours whenever a jump joins them, how many components has this graph?
+++ hint
Try $n = 12$ with $k = 5$ and with $k = 8$. Which common divisors are there?
+++ hint
Let $g$ be the greatest common divisor of $n$ and $k$. Find a function that no jump changes, and a walk from $0$ to $g$.
+++
Let $g$ be the greatest common divisor of $n$ and $k$. There are $g$ components, and from $0$ one reaches exactly the multiples of $g$.

*Not more can be reached.* Let $f(x)$ be the remainder of $x$ on division by $g$. This makes sense for the points of the circle, because $g$ divides $n$: numbers with the same remainder on division by $n$ have the same remainder on division by $g$. Since $g$ divides $k$, no jump changes $f$. And $f$ has $g$ different values. So there are at least $g$ components.

*Points with the same value are connected.* There are whole numbers $s$ and $t$ with [$g = sk + tn$](/read/dev.nt.division.linear-equation.reached-from-two). So $s$ jumps lead from $x$ to $x + g$ (if $s$ is negative, jump backwards). By repeating this one reaches every point $x + mg$, and these are all points with the same remainder on division by $g$. So there are exactly $g$ components.

*If you know groups:* the points form a cyclic group, the component of $0$ is [the subgroup generated by $k$](/read/dev.grp.foundations.generated-subgroup.what-you-can-reach), and the other components are its cosets.
:::

:::write many proof | So many lines that it must hold together
A graph has $n \ge 1$ vertices and more than $\binom{n-1}2$ edges. Show that it is connected. Show also that $\binom{n-1}2$ edges are not enough if $n \ge 2$.
+++ hint
Suppose that the vertices are divided into $k$ and $n - k$, and no edge goes across. How many pairs are missing at least?
+++
Suppose that the graph is not connected. Then the vertices can be divided into two non-empty sets with $k$ and $n - k$ elements and no edge between them. So at least $k(n - k)$ pairs are not edges. For $1 \le k \le n - 1$ we have

$$k(n - k) - (n - 1) = (k - 1)(n - k - 1) \ge 0 .$$

So at least $n - 1$ pairs are missing, and there are at most $\binom n2 - (n - 1) = \binom{n-1}2$ edges. This contradicts the assumption.

If $n \ge 2$, take a complete graph with $n - 1$ vertices and one separate vertex. It has $\binom{n-1}2$ edges and is not connected.
:::
