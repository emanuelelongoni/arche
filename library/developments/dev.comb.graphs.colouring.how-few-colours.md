---
id: dev.comb.graphs.colouring.how-few-colours
title: How few colours keep neighbours apart?
status: draft
commission: the reading "how-few-colours" of the inquiry "graph-means" in docs/proposals/levels
checks: dev.comb.graphs.colouring.how-few-colours/checks/
mathematics: dev.comb.graphs.colouring.how-few-colours/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Five committees want to meet today. Anna sits in the first and the second, Bruno in the second and the third, Clara in the third and the fourth, David in the fourth and the fifth, and Eva in the fifth and the first. Nobody else sits in more than one of them. Each meeting takes one hour, and nobody can be in two rooms at once.

No three committees are such that *each* two of the three share a member. So nowhere do three committees stand in each other's way. Are two hours enough for all five? And if not, who is to blame?

:::write guess line
Are two hours enough? If you think not, is one of the committees the reason? Guess in one line.
:::

::live comb-graphs/rooms

## Two hours

Draw the committees as points, and join two of them if they share a member. This is a graph, a *ring* with five points, that is, a cycle and nothing else. A timetable gives each point an hour such that neighbours have different hours. Instead of hours one usually speaks of *colours*. A *colouring* of a graph gives each vertex a colour, and neighbours get different colours. Not every colour has to be used. All graphs here are finite.

With two colours there is not much to decide. Give one vertex the colour $1$. Then all its neighbours must have the colour $2$, all their neighbours the colour $1$, and so on. Along every [walk](/read/dev.comb.graphs.connected.every-point) the colours alternate. So in a connected graph the first choice decides everything, and the only question is whether we run into a contradiction.

When do we? If two colours suffice, then a closed walk returns to its first colour, so it has an *even* number of steps. In a ring of five points there is a closed walk with five steps. *Two hours are not enough.*

:::recall guess
This was your guess. Who is to blame?
:::

No single committee is. If any one of the five is cancelled, the other four can meet in two hours. Every *smaller part* of the ring is fine, and the whole is not. Along a chain everything can be arranged, and once around it does not close. The heights of the [mountain huts](/read/dev.comb.graphs.trees.hold-together) have the same kind of defect, and [one theorem](/read/dev.comb.heights.loops.which-sign-is-wrong) covers both.

And there is no other defect:

:::atom comb.graphs.bipartite | Two colours and odd cycles
The vertices of a graph can be coloured with two colours such that neighbours always have different colours if and only if the graph has no cycle of odd length.
:::

:::write whole-proof proof | Nothing but odd cycles
Prove: if a graph has no cycle of odd length, then its vertices can be coloured with two colours such that neighbours have different colours.
+++ hint
It is enough to colour each component. Choose a vertex $o$ in it. Which colour must a vertex $x$ get?
+++ hint
Give $x$ a colour by the length of a shortest path from $o$ to $x$. Suppose that two neighbours get the same colour. Then you find a closed walk of odd length.
+++ hint
A closed walk of odd length need not be a cycle. If it visits a vertex twice, cut it there into two closed walks. What can you say about their lengths?
+++
*First step: every closed walk of odd length contains a cycle of odd length.* Suppose not, and take a shortest closed walk of odd length whose edges do not contain an odd cycle. Its length is not $1$, because no vertex is its own neighbour. So it is at least $3$. If it visits no vertex twice, except that it ends where it began, it is a cycle of odd length. That was excluded. So it visits some vertex $v$ twice. Cut it at $v$ into two shorter closed walks. The two lengths add up to an odd number, so one of them is odd. This is a shorter closed walk of odd length. Its edges are among those of the first walk, so they contain no odd cycle either. This contradicts the choice of a shortest one.

*Second step: the colours.* Let the graph have no odd cycle. By the first step it has no closed walk of odd length. In each component choose a vertex $o$. Give a vertex $x$ of this component the colour $1$ if a shortest path from $o$ to $x$ has even length, and the colour $2$ if its length is odd.

Suppose that two neighbours $x$ and $y$ have the same colour. They lie in the same component. Go from $o$ to $x$ on a shortest path, then along the edge $xy$, and from $y$ back to $o$ on a shortest path. The two paths have both even or both odd length, so together they have even length. With the edge this is a closed walk of odd length, a contradiction.
:::

::drills two

## A colouring is a map

With three hours the committees can meet, for example at the hours $1, 2, 1, 2, 3$. Look at this timetable as [a map][^map]. It sends the ring of five to the triangle with the points $1$, $2$, $3$, and neighbours go to neighbours. For in the triangle any two different points are neighbours, and "different hours" is all that we have asked.

[^map]: ![map]
  The timetable $1, 2, 1, 2, 3$ as a map from the ring of five to a triangle. The number at a point of the ring is its hour, and also the point of the triangle to which it goes.

This is a [homomorphism](/read/dev.comb.graphs.maps.same-graph) of graphs, and from now on a *map* between graphs always means a homomorphism. We did not have to invent colourings. They were there before, among the maps. Let $K_q$ be the complete graph with the vertices $1, \dots, q$. Let $G$ be a graph with at least one vertex. The least number of colours with which $G$ can be coloured is called the *chromatic number* $\chi(G)$. A *clique* is a set of vertices of which any two are neighbours, and $\omega(G)$ is the size of a largest one.

:::atom comb.walks.colour-map | A colouring is a map to a complete graph
Let $G$ and $H$ be finite graphs with at least one vertex.

**(Colourings.)** For $q \ge 1$ the colourings of $G$ with the colours $1, \dots, q$ are exactly the homomorphisms $G \to K_q$.

**(Comparison.)** If there is a homomorphism $G \to H$, then $\chi(G) \le \chi(H)$.

**(Cliques.)** We have $\omega(G) \le \chi(G)$.
:::

The second part now needs only one line. Take a map $G \to H$ and a colouring $H \to K_q$ with $q = \chi(H)$, and do one after the other: $G \to H \to K_q$. *A timetable for $H$ is at once a timetable for everything that maps to $H$.*

The third part is the same thought at the other end. Number the vertices of a clique with $q$ vertices. This is a map $K_q \to G$. So $K_q \to G \to K_{\chi(G)}$, and a map between complete graphs cannot send two vertices to the same one. Hence $q \le \chi(G)$. A numbered clique is a map *from* a complete graph, a colouring is a map *to* one, and $G$ stands between them.

::drills maps

## From below and from above

To show that $q$ colours are *enough*, it suffices to give one colouring. To show that fewer are *not* enough, one needs a reason. A clique is such a reason. The ring of five shows that it is not the only one:

:::atom comb.walks.false-clique | Are many colours needed only because of cliques?
*False:* if a graph needs $q$ colours, then it contains $q$ vertices of which any two are neighbours.
:::

The ring needs three colours and contains no triangle. The claim fails much more badly still. For each $q$ there are graphs without any triangle that need more than $q$ colours. Jan Mycielski gave [a construction](/atom/comb.graphs.mycielski) in 1955.

There are two further bounds. For one of them we just begin to colour, and for the other one we count how often a colour can be used.

:::atom comb.graphs.colouring | Two bounds
Let $G$ be a graph with $n \ge 1$ vertices.

**(From above.)** If every vertex has at most $D$ neighbours, then $\chi(G) \le D + 1$.

**(From below.)** If every set of vertices without an edge between them has at most $a$ elements, then $a \cdot \chi(G) \ge n$.
:::

For the first bound colour the vertices one after another, in any order. When a vertex has its turn, at most $D$ colours are forbidden, so one of $D + 1$ colours is free. For the second, vertices of the same colour have no edge between them. So each colour is used at most $a$ times, and all $n$ vertices need one.

Of any three points in the ring of five, two are neighbours. So at most two committees can meet at the same hour. So $2 \cdot \chi \ge 5$, and three hours are needed. This is a second proof, and it does not speak of walks at all. It shows something that the first one did not: two hours have only four places.

::proofs walk-places

The bound from above is reached by the complete graphs and by the odd cycles. Rowland Brooks proved in 1941 that all other connected graphs with largest degree $D$ need at most $D$ colours.

:::pause
Colouring one after another never needs more than $D + 1$ colours. Does it always find the least number?
+++
No. Take a path with four points $a, b, c, d$ and colour first the two ends, then $b$, then $c$, always with the least colour that is free. The ends both get the colour $1$. Then $b$ gets the colour $2$, and $c$ has neighbours with the colours $1$ and $2$ and gets the colour $3$. But two colours are enough for a path.
:::

::live comb-graphs/greedy

::drills bounds

Compare three questions about a connected graph that sound much alike. Whether one can walk along every line once can be decided by [looking at the degrees](/read/dev.comb.graphs.eulerian.every-line-once). Whether *two* colours are enough can be decided by following the colours from one vertex. But whether *three* colours are enough is a question for which nobody knows a method that is quick for every graph. The step from two to three changes everything. With two colours each choice forces the next one, and with three there is freedom, and so there is searching.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- With two colours one choice in each component decides everything. Follow the colours, and see whether some vertex would need both.
- Two colours fail only because of an odd cycle.
- A colouring is a map to a complete graph. So colourings can be carried back along any map of graphs.
- That something is possible is shown by one example. That it is impossible needs a reason, for example a clique, an odd cycle, or too few places. Sometimes none of these is enough.
- Each smaller part may be fine while the whole is not.
:::

## Problems

:::write order proof | The order in which one colours
Colour the vertices of a finite graph one after another, each with the least of the colours $1, 2, 3, \dots$ that none of its neighbours has so far. We have seen that a bad order can waste colours. Show that there is always an order in which this method uses only $\chi(G)$ colours.
+++ hint
Someone gives you a colouring with $\chi(G)$ colours. How can it tell you an order?
+++
Take a colouring $c$ with the colours $1, \dots, \chi(G)$. Call the vertices with the same $c(x)$ a class. Colour first the class with $c(x) = 1$, then those with $c(x) = 2$, and so on. We show that each vertex $x$ gets a colour that is at most $c(x)$.

Suppose that this holds for all vertices before $x$. The neighbours of $x$ that already have a colour come from classes before that of $x$, because two vertices of the same class are never neighbours. So for such a neighbour $y$ we have $c(y) < c(x)$, and it has got a colour that is at most $c(y)$. So the colour $c(x)$ is free for $x$, and the least free colour is at most $c(x)$.

So at most $\chi(G)$ colours are used, and fewer are never enough. How bad a bad order can be is shown [here](/atom/x.comb.walks.bad-order): for every $k \ge 2$ there is a graph for which two colours suffice, and an order in which the method uses $k$ colours.
:::

:::write ladder proof | Between two and three
Let $C_m$ be the ring with the points $0, 1, \dots, m - 1$, where neighbours differ by $1$, and also $m - 1$ and $0$ are neighbours. Let $m, n \ge 3$ be odd. All these rings need three colours, and $1, 2, 1, 2, \dots, 1, 2, 3$ is enough. Show that nevertheless they are not all alike: there is a homomorphism $C_m \to C_n$ if and only if $m \ge n$.
+++ hint
A homomorphism $C_m \to C_n$ is a closed walk with $m$ steps in $C_n$.
+++ hint
Each step is $+1$ or $-1$, up to a multiple of $n$. What do you know about the sum of all steps?
+++
Let $f \colon C_m \to C_n$ be a homomorphism. Then $f(0), f(1), \dots, f(m-1), f(0)$ is a closed walk in $C_n$ with $m$ steps. In each step the number changes by $+1$ or $-1$, up to a multiple of $n$. Let $s$ be the sum of these $m$ signs. The walk is closed, so $s$ is a [multiple of $n$](/read/dev.nt.division.linear-congruence.what-remainders-keep). And $s$ is a sum of an odd number of odd numbers, so $s$ is odd and not $0$. Hence $n \le |s| \le m$.

Conversely let $m \ge n$. Begin at $0$ and walk around $C_n$ once. These are $n$ steps. Then $m - n$ steps are left, an even number. Use them to go back and forth between $0$ and $1$. This is a closed walk with $m$ steps, so it is a homomorphism.

So we have $\dots \to C_9 \to C_7 \to C_5 \to C_3 = K_3$, and never a map back. Two neighbouring points $K_2$ can be mapped to each of these rings, and each of them to $K_3$. So an infinite ladder lies between two colours and three. A map to $C_5$ is more than a colouring with three colours: every graph with a map to $C_5$ has one, but $K_3$ itself has no map to $C_5$. The number $s / n$ says how often, and in which direction, the ring $C_m$ is wound around the ring $C_n$.
:::

:::write plane proof | Colour the plane
Colour every point of the plane with one of three colours, in any way. Show that there are always two points with the distance $1$ that have the same colour.
+++ hint
Suppose not. What do you know about the three corners of a triangle whose sides have the length $1$?
+++ hint
Put two such triangles together along a side. What about the two corners that do not lie on this side? Their distance is $\sqrt 3$.
+++
Suppose that two points with the distance $1$ always have different colours. The corners of an equilateral triangle with side $1$ then have all three colours. Let $p$ and $q$ be two points with the distance $\sqrt 3$. Go from the middle between $p$ and $q$ by $\frac12$ to both sides, at a right angle to $pq$. This gives two points $a$ and $b$ such that $p, a, b$ and $q, a, b$ are two such triangles with the common side $ab$. So $p$ and $q$ both have the one colour that $a$ and $b$ do not have. *Two points with the distance $\sqrt 3$ always have the same colour.*

Now take a point $p$ and the circle around it with the radius $\sqrt 3$. All its points have the colour of $p$. But this circle has two points with the distance $1$, because its diameter is greater than $1$. This is a contradiction.

So the plane needs at least four colours. It is known that seven are enough, and [since 2018](https://arxiv.org/abs/1804.02385) that four are not. In October 2026 OpenAI announced [a proof](https://github.com/openai/math/tree/main/preprints/The-Euclidean-plane-is-not-five-colorable-September-23-2026) that five are not enough either, and [a version of it](https://github.com/openai/math/blob/main/lean/docs/158.md) for the computer program Lean, which checks proofs line by line. When this page was written, in December 2026, we knew of no published review by independent experts. If the proof is right, the number is $6$ or $7$, and nobody knows which.
:::
