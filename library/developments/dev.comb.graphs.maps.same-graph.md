---
id: dev.comb.graphs.maps.same-graph
title: What is a graph, and when are two graphs the same?
status: draft
commission: the reading "when-same-graph" of the inquiry "graph-means" in docs/proposals/levels
checks: dev.comb.graphs.maps.same-graph/checks/
mathematics: dev.comb.graphs.maps.same-graph/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Draw a pentagon. In another colour draw the lines that are missing, its five diagonals. They form [a star][^star]. Now follow the star with a pencil: from corner to corner, always along a diagonal. One comes through all five corners and back to the first. So the star is a closed line with five corners. It is a pentagon again.

[^star]: ![star]
  A pentagon (thin), and in red its missing lines. On the right the same five missing lines, after the corners have been moved.

With four points the same thing happens: a zigzag line from $a$ over $b$ and $c$ to $d$ uses three of the six possible lines, and the three missing ones form [a zigzag from $b$ over $d$ and $a$ to $c$][^zigzag]. But with six points one can try for as long as one likes. A figure and its missing lines never have the same shape. For which numbers of points is it possible?

[^zigzag]: ![zigzag]
  Four points with the zigzag (thin) and the three missing lines (in red). On the right the missing lines alone.

:::write guess line
Six points fail. What about $7$, $8$, $9$? Guess in one line, and say what makes six impossible.
:::

## Only neighbours count

What does "the same shape" mean here? The star does not look like a pentagon. Its lines are longer, and they cross. To say that it is one, we have to forget where the points lie. What remains is this.

:::atom comb.graphs.graph | Graphs
A *graph* consists of a finite set $V$ of *vertices* and a set $E$ of pairs $\lbrace x, y \rbrace$ of different vertices, the *edges*. We write $xy$ for the edge $\lbrace x, y \rbrace$, and call $x$ and $y$ *neighbours*. The *degree* $d(x)$ of a vertex $x$ is the number of its neighbours.
:::

So a graph is only a list of answers. For any two different vertices one asks "Are they neighbours?", and it says yes or no. A drawing shows the answers, and many drawings show the same ones. A crossing of two lines means nothing.

If one reverses all answers, one gets the *complement* of the graph. It has the same vertices, and two different vertices are neighbours in it exactly if they are not neighbours in the graph itself. The star is the complement of the pentagon.

Some graphs have names. In the *complete graph* $K_n$ there are $n$ vertices, and any two of them are neighbours. The *path* $P_n$ has the vertices $1, \dots, n$ and the edges $12, 23, \dots$ up to $n$. For $n \ge 3$ the *cycle* $C_n$ has the edge $n1$ in addition. A set of vertices is a *clique* if any two of them are neighbours, and it is *independent* if no two are.

:::aloud
$K_n$ | K n
$d(x)$ | d of x: the degree of x
:::

::drills answers

## A matching that respects the answers

Number the corners of the pentagon by $0, 1, 2, 3, 4$, and calculate with the remainders on division by $5$. Two corners are neighbours if their difference is $1$ or $-1$. They are joined in the star if it is $2$ or $-2$. Now multiply every number by $2$:

$$0 \mapsto 0, \quad 1 \mapsto 2, \quad 2 \mapsto 4, \quad 3 \mapsto 1, \quad 4 \mapsto 3 .$$

A difference $\pm1$ becomes $\pm2$. And a difference $\pm2$ becomes $\pm4$, which is $\mp1$. Every corner occurs exactly once on the right. So neighbours go to neighbours of the star, and those who are not neighbours go to those who are not. *This* is the proof that the star is a pentagon.

:::atom comb.walks.maps | Maps between graphs
Let $G$ and $H$ be graphs with the vertex sets $V$ and $W$. A *homomorphism* $f \colon G \to H$ is a map $f \colon V \to W$ that sends neighbours to neighbours.

An *isomorphism* is a bijective map $f \colon V \to W$ such that $x, y$ are neighbours in $G$ if and only if $f(x), f(y)$ are neighbours in $H$. If there is one, $G$ and $H$ are *isomorphic*. Then they differ only in the names of the vertices.
:::

Why does one demand "if and only if"? Would it not be enough that neighbours go to neighbours?

:::pause
*Is this true?* If a homomorphism of graphs is bijective on the vertices, then it is an isomorphism. Prove it, or find a counterexample.
+++
It is [false](/atom/comb.walks.false-bijective). Take two points without a line, and two points with a line. Every map from the first graph to the second is a homomorphism, because in the first there are no neighbours that must be respected. But the way back sends neighbours to points that are not neighbours.
:::

:::note
*If you know groups.* There a bijective map that respects the products [is enough](/read/dev.grp.homs.isomorphism.what-is-kept). A product is a *value*: if it goes to the right place, nothing is left open. To be neighbours is a *condition*, and it may hold in $H$ and fail in $G$. For continuous maps the situation is [similar](/read/dev.top.nearness.homeomorphism-tests.the-same-space).
:::

Such a map need not be guessed. One can lay the points of one graph on those of the other, and exchange them until the lines fit.

::live comb-graphs/overlay

::drills matching

## How does one see that two graphs differ?

If two graphs are isomorphic, one shows a map. If they are not, one would have to try all bijective maps. For ten vertices there are $10! = 3\,628\,800$, and for twenty more than $10^{18}$. So one looks for a *property* that every isomorphism preserves, and that one graph has and the other has not.

The simplest are numbers. Isomorphic graphs have equally many vertices and equally many edges, and the same degrees, perhaps in another order. With the degrees there is a rule that holds in every graph.

:::atom comb.count.handshake | The handshake lemma
In every finite graph the sum of all degrees is twice the number of edges. In particular the number of vertices with an odd degree is even.
:::

The second sentence follows from the first: in a sum that is even, the number of odd terms is even. The first is a table that is [counted in two ways](/read/dev.comb.tally.double-count.two-ways): one row for each vertex, one column for each edge, and a mark if the edge ends at the vertex. In every row there are as many marks as the degree says, and in every column there are two. (The lemma also holds if several edges may join the same two vertices, provided that the degree counts the edges and not the neighbours.)

Do the degrees say everything? Try graphs in which all degrees are $2$.

:::atom comb.graphs.false-degrees | Do the degrees determine a graph?
*False:* if two graphs have the vertices $1, \dots, n$ and each vertex has the same degree in both, then a renaming of the vertices turns one graph into the other.
:::

Take [a hexagon, and two separate triangles][^six]. In both graphs there are six vertices, and all have the degree $2$. But an isomorphism sends three mutual neighbours to three mutual neighbours, and the hexagon has no triangle. There is a second reason. In the hexagon one can go from each vertex to each other one, always from neighbour to neighbour. An isomorphism preserves such ways, and in the second graph there is none from one triangle to the other.

[^six]: ![six]
  Six vertices of degree $2$, twice.

These properties may fail to see a difference. Is there a method that always decides, and that is quick also for large graphs? Nobody knows, if "quick" means that the number of steps is at most a fixed power of the number of vertices.

::drills differ

## How many pentagons are there?

On the vertices $1, \dots, 5$ there are $\binom52 = 10$ questions with two answers each, so there are $2^{10} = 1024$ graphs. (Here two graphs count as different if their lists of edges are different, even if they are isomorphic.) How many of them are pentagons?

Write the five vertices in some order and join each with the next, and the last with the first. There are $5! = 120$ orders. But [ten orders give the same edges][^ten]: one can begin at any of five vertices and go in two directions. So there are $\frac{120}{10} = 12$ pentagons.

[^ten]: Compared with one fixed order they are the ten isomorphisms from the pentagon to itself: five turns (standing still is one of them) and five reflections.

This works for every graph. Take a graph $G$ with $n$ vertices, and give it the names $1, \dots, n$ in all $n!$ ways. Each way gives a list of edges. Two ways give the same list exactly if they differ by an isomorphism from $G$ to itself, a *symmetry* of $G$. So each list arises [equally often](/read/dev.comb.tally.multinomial.how-many-choices), and

$$\text{number of copies of } G = \frac{n!}{\text{number of symmetries}} ,$$

where the copies are the graphs on $1, \dots, n$ that are isomorphic to $G$. Among the graphs with $n$ vertices, the more symmetric ones have fewer copies. $K_n$ has all $n!$ symmetries, and there is only one copy.

:::note
*If you know groups.* The symmetries of a graph form a group, and the group of all permutations of the names acts on the $2^{\binom n2}$ graphs. An orbit is a class of isomorphic graphs. The formula says that [the points of an orbit correspond to the cosets](/read/dev.grp.actions.orbit-map.fibres-are-cosets) of the group of symmetries.
:::

::drills names

::live comb-graphs/own show=copies

## Back to the missing lines

:::recall guess
This was your guess. What is wrong with six points?
:::

If a graph with $n$ vertices is isomorphic to its complement, both have equally many edges. Together they have all $\binom n2$ pairs. For $n = 6$ there are $15$ pairs, and $15$ is odd. So six is impossible. For $n = 7$ there are $21$, again odd. For $8$ and $9$ there are $28$ and $36$, and half of these are $14$ and $18$. But that a number does not forbid a graph does not yet give one.

:::atom comb.walks.self-complementary | Graphs that look like their complement
Let $n \ge 1$. There is a graph with $n$ vertices that is isomorphic to its complement if and only if $n$ or $n - 1$ is divisible by $4$.
:::

How does one find such graphs for $n = 8$, $12$, $100$? By [blowing up the zigzag][^blow]. Replace the points $a, b, c, d$ by sets $A, B, C, D$ of $k$ points each. Between two sets draw all lines if there was a line, and none otherwise. Only one question is new: which lines must be drawn *inside* a set?

[^blow]: ![blow]
  Eight points. The two inner sets are cliques, the two outer ones are independent. Neighbouring sets are joined completely.

Draw a graph of your own, and look at the lines that are missing.

::live comb-graphs/own show=missing

:::write whole-proof proof | A figure and its missing lines
Prove the theorem: a graph with $n \ge 1$ vertices that is isomorphic to its complement exists exactly if $n$ or $n - 1$ is divisible by $4$.
+++ hint
Count the edges for one direction. When is $\frac{n(n-1)}2$ an even number?
+++ hint
For $n = 4k$ take four sets $A, B, C, D$ with $k$ vertices each, as described above. The isomorphism from the zigzag to its complement sends $a, b, c, d$ to $b, d, a, c$. Let $f$ send the sets in the same way. If $A$ is independent, what must $B$ be, then $D$, then $C$?
+++ hint
For $n = 4k + 1$ one more vertex $z$ is added. It must stay where it is, and it must be joined to half of the others.
+++
*If there is such a graph, then $4$ divides $n$ or $n - 1$.* An isomorphism matches the edges, so the graph and its complement have equally many. Together these are $\frac{n(n-1)}2$. So this number is even, and $4$ divides $n(n-1)$. One of the two factors is odd. So $4$ divides the other one.

*The case $n = 4k$ with $k \ge 1$.* Let $A, B, C, D$ be disjoint sets with $k$ vertices each. Let $A$ and $D$ be independent and $B$ and $C$ cliques. Join every vertex of $A$ with every one of $B$, every one of $B$ with every one of $C$, and every one of $C$ with every one of $D$. There are no other edges.

In the complement $A$ and $D$ are cliques and $B$ and $C$ independent, and exactly the pairs of sets $B, D$ and $D, A$ and $A, C$ are joined completely. Let $f$ send $A$ to $B$, $B$ to $D$, $C$ to $A$ and $D$ to $C$, each by some bijection. Then the independent sets $A, D$ go to $B, C$, which are independent in the complement. The cliques $B, C$ go to $D, A$, which are cliques there. And the joined pairs $A, B$ and $B, C$ and $C, D$ go to $B, D$ and $D, A$ and $A, C$, which are joined there. The other pairs of sets are not joined and go to pairs that are not joined. So $f$ is an isomorphism.

*The case $n = 4k + 1$.* For $k = 0$ take one vertex. For $k \ge 1$ add a vertex $z$ to the graph above and join it with all vertices of $B$ and $C$. In the complement it is joined with all vertices of $A$ and $D$. The map $f$ sends $B$ and $C$ to $D$ and $A$, and it sends $A$ and $D$ to $B$ and $C$. So $f$ together with $z \mapsto z$ is an isomorphism.

For $k = 1$ this graph has five vertices. It is *not* the pentagon, because $z$ and the vertices in $B$ and $C$ form a triangle.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A graph says who is a neighbour of whom, and nothing else. The drawing helps, but it is not the graph.
- To show that two graphs are the same, give a map. To show that they differ, give a property that every isomorphism preserves and that only one of them has.
- For conditions, a bijective map that respects them need not have an inverse that does.
- The number of ways to give names, divided by the number of symmetries, is the number of copies.
- Counting can show that something is impossible. If it does not, one still has to build it.
:::

## Problems

:::write friends proof | Two with equally many friends
Show that in every group of at least two people there are two with the same number of friends in this group. (Friendship is mutual, and nobody is counted as a friend of themself.)
+++ hint
Which numbers of friends are possible among $n$ people? Can the smallest and the largest of them both occur?
+++
Let there be $n \ge 2$ people. Each has between $0$ and $n - 1$ friends. These are $n$ possible numbers. But if somebody has $0$ friends, nobody has $n - 1$, for such a person would be a friend of everybody else. So at most $n - 1$ of the numbers occur. For $n$ people this is one too few. So two people have the same number.
:::

:::write eleven proof | All graphs with four points
Find all graphs with four vertices up to isomorphism: make a list such that every graph with four vertices is isomorphic to exactly one in the list. Which of them are isomorphic to their complement?
+++ hint
Begin with the graphs that have at most three edges, and use the complement for the others.
+++ hint
You can test the list. How many copies on the vertices $1, 2, 3, 4$ does each graph have? What must be the sum?
+++
There are $11$ graphs, with $0, 1, \dots, 6$ edges $1, 1, 2, 3, 2, 1, 1$ of them.

With no edge and with one edge there is one graph each. Two edges have a common vertex, or they do not: two graphs. Now let there be three edges. If one vertex has the degree $3$, all edges end there: a *claw*. Otherwise all degrees are at most $2$, and their sum is $6$. If they are $2, 2, 2, 0$, we have a triangle and a separate vertex. If they are $2, 2, 1, 1$, the two vertices of degree $2$ are neighbours. (Otherwise both would be joined to both of the others, and these would have the degree $2$ as well.) Each of them has one more neighbour. It is not the same one, for this would have the degree $2$. So this is the path $P_4$. The degrees show that the three graphs are different. Graphs with four, five and six edges are the complements of those with two, one and no edge, and two graphs are isomorphic exactly if their complements are.

*The test.* The numbers of copies are $1$; $6$; $12$ and $3$; $4$, $4$ and $12$; $3$ and $12$; $6$; $1$. The sum is $64 = 2^6$, as it should be.

A graph that is isomorphic to its complement has three edges. The path is one. The claw and the triangle with a separate vertex are complements of each other. So the path is the only one.
:::

:::write squares proof | Thirteen points and the squares
For the pentagon the multiplication by $2$ did the work. Take the remainders $0, 1, \dots, 12$ on division by $13$ as vertices, and join two of them if their difference is the remainder of a square that is not divisible by $13$. Show that this is a graph, and that it is isomorphic to its complement. What are the degrees?
+++ hint
Write down the squares $1, 4, 9, 16, \dots$ and their remainders. Why does it not matter in which direction one takes the difference?
+++ hint
Look for a remainder that does not belong to any square. What does multiplication by it do to squares, and to the others?
+++
The remainders of $1, 4, 9, 16, 25, 36$ are $1, 4, 9, 3, 12, 10$, and the squares of $7, \dots, 12$ give the same ones again. So let $Q = \lbrace 1, 3, 4, 9, 10, 12 \rbrace$. With each $q$ also $13 - q$ lies in $Q$. So it does not matter whether one takes $x - y$ or $y - x$, and we have a graph. Each vertex $x$ has the six neighbours $x + q$ with $q \in Q$.

The other remainders, besides $0$, are $N = \lbrace 2, 5, 6, 7, 8, 11 \rbrace$. If one multiplies the elements of $Q$ by $2$, one gets $2, 6, 8, 5, 7, 11$, which is all of $N$. The elements of $N$, multiplied by $2$, give $4, 10, 12, 1, 3, 9$, which is all of $Q$. Multiplication by $2$ is bijective on the remainders, since $7 \cdot 2 = 14$ leaves the remainder $1$: the multiplication by $7$ is its inverse. And it multiplies every difference by $2$. So neighbours go to vertices that are not neighbours, and conversely. This is an isomorphism to the complement.

The same works for every prime number $p$ for which $p - 1$ is divisible by $4$. Then exactly half of the remainders $1, \dots, p - 1$ are squares, and $-1$ is one of them. (This is [a problem of its own](/atom/x.grp.foundations.cyclic-by-counting.11).) One has to multiply by a number that is not a square. This need not be $2$: for $p = 17$ the number $6^2 = 36$ leaves the remainder $2$, but $3$ will do. For $p = 5$ the squares are $1$ and $4$, and the graph is the pentagon.
:::
