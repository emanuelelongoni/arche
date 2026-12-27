---
id: dev.comb.graphs.eulerian.every-line-once
title: When can one walk along every line exactly once?
status: draft
commission: the reading "when-every-line-once" of the inquiry "graph-means" in docs/proposals/levels
checks: dev.comb.graphs.eulerian.every-line-once/checks/
mathematics: dev.comb.graphs.eulerian.every-line-once/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

Draw [the house of Santa Claus][^house]: a square with both diagonals, and a roof. Do not lift the pencil, and do not draw a line twice. (Where the diagonals cross there is no corner. One has to go straight on.) Try it. You may begin at any corner.

[^house]: ![house]
  Eight lines and five corners. The numbers say how many lines end at each corner.

If you begin at the lower left corner, there are $44$ ways to do it. At the lower right corner there are $44$ as well. But whoever begins at the tip of the roof has never succeeded, and nobody ever will.

::live comb-graphs/house

:::write guess line
What is wrong with the tip of the roof? And if you begin at the lower left corner, where does the drawing end? Guess in one line.
:::

## To come and to go

Follow the pencil, and look at one corner only. Each time the pencil passes through it, it comes on one line and leaves on another. So it uses *two* of the lines at this corner. Only at the very beginning it leaves without having come, and at the very end it comes and does not leave.

So let a [walk](/read/dev.comb.graphs.connected.every-point) use every edge of a graph exactly once. If a vertex is neither the beginning nor the end, its degree is even. So a vertex of odd degree must be the beginning or the end. There are at most two such places.

The house has two corners with the odd degree $3$, the lower ones. So one of them is the beginning and the other one the end. The tip of the roof has the degree $2$. Whoever begins there has two lower corners that both want to be the end.

:::recall guess
This was your guess. Did you see why the tip fails, or only that it does?
:::

If the walk is closed, that is, if it ends where it began, then the last line and the first one are also a pair. So *all* degrees are even.

::drills ends

## Is this enough?

We have found something that must hold. A graph for which it holds could still have another defect. One defect is clear: if there are lines in two different pieces, no walk uses them all. But nothing else can go wrong.

:::atom comb.graphs.eulerian | Walks that use each edge once
Let $G$ be a finite connected graph. There is a closed walk that uses every edge exactly once if and only if all degrees are even.
:::

How does one find such a walk in a graph with a million edges? Walk on, as long as there is an unused line where you stand. Since all degrees are even, you can get stuck in one place only: at the beginning. For at every other vertex you have just used an odd number of lines, two for each passage and one to arrive, so there is still one left.

But perhaps you are back [too early][^early], with some lines unused. What now?

[^early]: ![early]
  All degrees are even. The walk $1, 2, 3, 1$ (red) is stuck at its beginning, but three lines are left.

:::write whole-proof proof | No line is left over
Let $G$ be a finite connected graph in which all degrees are even. Prove that there is a closed walk that uses every edge exactly once.
+++ hint
Take a walk that uses no edge twice and that is as long as possible. Why does it end where it began?
+++ hint
Suppose that some edge is not used. Then there is an unused edge at a vertex of the walk. Why?
+++ hint
A closed walk can be begun at any of its vertices.
+++
Among the walks that use no edge twice, let $W$ be a longest one. There is one, since there are only finitely many edges. Let $v$ be its last vertex.

*$W$ is closed.* All edges at $v$ are used, for otherwise $W$ could be continued. Suppose that $W$ began at another vertex. Then it has used two edges at $v$ for each passage and one at the end, an odd number in all. But all edges at $v$ are used, and the degree of $v$ is even. This is a contradiction.

*$W$ uses all edges.* Suppose that some edge is not used. Since $G$ is connected, a walk leads from $v$ to an end of this edge, and then along it. On this way take the first edge that $W$ does not use, and call it $xy$, where one comes to $x$ first. Then $x$ is a vertex of $W$: either it is $v$, or the edge by which one came to $x$ is used by $W$.

A closed walk can be begun at any of its vertices. So let $W$ begin and end at $x$, and then continue it to $y$. This is a longer walk without a repeated edge, a contradiction.
:::

The proof is also a method. If you are back too early, go to a vertex of your walk that has an unused line, and walk on from there along unused lines. At every vertex an even number of lines is unused, so again you can get stuck only where you began. Insert this second round into the first, and go on in this way until no line is left.

:::note
*If you know linear algebra.* Mark some of the edges of a graph such that at each vertex an even number of marked edges ends. Take two such markings and mark the edges that are in exactly one of them. This is again such a marking. So these markings can be [added](/read/dev.lin.spaces.solutions.one-and-all), with $1 + 1 = 0$. They are the solutions of a homogeneous system with one equation for each vertex, over the field with two elements. If there are $m$ edges, $n$ vertices and $c$ components, there are exactly $2^{m - n + c}$ of them. The exponent is the [number of holes](/read/dev.comb.graphs.trees.hold-together).
:::

## More than one stroke

What if more than two degrees are odd? Then one has to lift the pencil. Call each piece that is drawn without lifting it a *stroke*, and let no line be drawn twice. How many strokes does a connected drawing need?

The number of vertices of odd degree [is always even](/read/dev.comb.graphs.maps.same-graph). Let it be $2k$. Each of them must be an end of one of the strokes, and a stroke has two ends. So at least $k$ strokes are needed.

And $k$ are enough, by a trick. The theorem speaks only of even degrees. So let us *make* them even. Group the $2k$ odd vertices into pairs, in any way. For each pair add a new point and [join it to both][^added]. Now all degrees are even, and there is a closed walk along every line. A new point has only two lines, so the walk visits it exactly once. Let it begin at a new point. Remove the $k$ new points, and the walk falls into $k$ strokes.

[^added]: ![added]
  The house with a new point (hollow), joined by two new lines (red) to the two odd corners. All degrees are now even.

:::atom comb.walks.open-euler | How many strokes does a drawing need?
Let $G$ be a finite connected graph in which exactly $2k$ vertices have odd degree, where $k \ge 1$. We consider walks that together use every edge of $G$ exactly once.

**(Enough.)** It can be done with $k$ walks.

**(Necessary.)** Fewer than $k$ walks are not enough. If there are $k$ walks, their $2k$ ends are the $2k$ vertices of odd degree, each once.
:::

For $k = 1$ this answers the question of the house. If exactly two degrees are odd, one stroke is enough, and it leads from one of the two odd points to the other. And if there are $k$ strokes, they have $2k$ ends, and each of the $2k$ odd points needs one of them. So nothing is left over.

::live comb-graphs/own show=strokes

::drills strokes

## Seven bridges

The question is older than the word "graph". In Königsberg a river divided the town into [four pieces of land, with seven bridges][^bridges] between them. People there asked whether one can take a walk that crosses each bridge exactly once. Leonhard Euler answered them in a paper dated 1736. The pieces of land have $5$, $3$, $3$ and $3$ bridges.

[^bridges]: ![bridges]
  The island $I$ and the pieces $N$, $E$, $S$. The small points are the bridges.

There are two bridges between the same two pieces, and our graphs have at most one edge between two vertices. This is no obstacle: take each bridge as a vertex as well, and join it to the two pieces of land at its ends. A bridge has the degree $2$, and to cross it means to use its two edges one after the other. The walks begin and end on land.

:::pause
All four numbers are odd. How many walks are needed? And if the town builds one more bridge, wherever it likes between two different pieces, what changes?
+++
Two walks are needed, and two are enough. A new bridge makes two of the four numbers even. Then two odd ones are left, and there is a walk that crosses every bridge exactly once. It leads from one of the two pieces that are still odd to the other. So *any* new bridge between two pieces would have helped, but nobody can come home on such a walk.
:::

## Every point instead of every line

Now change one word. Is there a closed way that visits every *vertex* exactly once? This is a cycle through all vertices. It sounds like the same question.

:::atom comb.walks.false-vertices | All degrees even, so a cycle through all points
*False:* let $G$ be a finite connected graph with at least three vertices in which all degrees are even. Then $G$ has a cycle through all vertices.
:::

Two triangles with a common vertex are a counterexample. All degrees are even. But whoever wants to go from one triangle to the other and back has to pass through the common vertex twice.

Once we know that a graph is connected, the first question is answered by looking at each vertex by itself, one after the other. For the second the degrees do not decide. Here are [two connected graphs][^two] with the degrees $3, 3, 2, 2, 2$. One of them has a cycle through all points and the other one has none. And nobody knows a method that decides this for every graph and whose number of steps always stays below a fixed power of the number of points. Two questions can look like twins and still be far apart.

[^two]: ![two]
  Both graphs have the degrees $3, 3, 2, 2, 2$. On the left the outer ring visits all five points. On the right each step changes between two dark and three hollow points, so a cycle visits equally many of both and misses one.

::drills points

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To come and to go makes two. So an odd number at a vertex means a beginning or an end.
- First find what must hold. Then ask whether it is enough, and what else could go wrong.
- Take a longest walk, and show that it can only stop when all is done.
- If a theorem does not fit, change the object until it fits, and take the change back at the end.
- For a connected graph the degrees decide "every line once". They do not decide "every vertex once".
:::

## Problems

:::write dominoes proof | All dominoes in a line
A domino tile carries two numbers from $0$ to $6$, which may be equal. The game has one tile for each choice, so there are $28$ tiles. In a line of tiles neighbouring tiles must touch with equal numbers. Can all tiles be laid in one line? What can you say about the two numbers at the ends of such a line? And how many lines are needed if there are only the numbers from $0$ to $5$, which gives $21$ tiles?
+++ hint
Put the tiles with two equal numbers aside. What is a tile then, and what is a line of tiles?
+++
Take the numbers $0, \dots, 6$ as vertices. A tile with two different numbers is an edge, and there is one for each pair. So we have the complete graph $K_7$. A line of such tiles is a walk that uses no edge twice. A tile with two equal numbers can be put in wherever the walk visits this number.

In $K_7$ all degrees are $6$. So there is a closed walk along all edges, and all $28$ tiles fit into one line. The two numbers at the ends of a line of all tiles are always equal. For if they were different, each of them would have an odd degree.

With the numbers $0, \dots, 5$ we have $K_6$, where all six vertices have the degree $5$. So at least three lines are needed, and three are enough.
:::

:::write lock proof | A door with two buttons
A door has two buttons, $0$ and $1$. It opens as soon as the last three signs that were pressed are the right ones. Whoever wants to be sure to open it could press all $8$ words of three signs one after another, which makes $24$ signs. How few are enough? Answer the question first for three signs, by trying. Then find the number for a code of $n \ge 2$ signs, and prove it.
+++ hint
Take the words of $n - 1$ signs as points. If you press one more sign, from which point to which do you go?
+++ hint
Now each line has a direction. What takes the place of "all degrees are even"? Go through the proof with the longest walk once more.
+++
The number is $2^n + n - 1$.

*Never fewer.* Each of the $2^n$ words must occur, and different words end at different places. The first word can end at the $n$-th sign at the earliest. So one needs at least $n - 1 + 2^n$ signs.

*Enough.* Take the $2^{n-1}$ words of $n - 1$ signs as points. For each word $w = s_1s_2 \dots s_n$ of $n$ signs draw an arrow from $s_1 \dots s_{n-1}$ to $s_2 \dots s_n$. (The words $00 \dots 0$ and $11 \dots 1$ give arrows from a point to itself.) At each point two arrows end, and two begin. A walk along the arrows is the same as a sequence of signs, and the arrows that it uses are the words of $n$ signs in it. So we look for a walk that uses every arrow exactly once.

The proof with the longest walk works for arrows as well. Let $W$ be a longest walk that uses no arrow twice, and let $v$ be its last point. Both arrows that begin at $v$ are used. If $W$ had begun elsewhere, it would have come to $v$ once more than it has left it. It has left it twice, but only two arrows end there. So $W$ is closed. From each point one can go to each other one along arrows, by pressing the $n - 1$ signs of the point where one wants to go. So if an arrow were not used, there would be an unused arrow that begins at a point of $W$. Begin $W$ there, and go on along this arrow. This is a longer walk, a contradiction.

So there is a closed walk with $2^n$ arrows. Write down the $n - 1$ signs of its first point, and then the new sign of each arrow. This makes $n - 1 + 2^n$ signs. For $n = 3$ one gets $10$ signs, for example $0001011100$.
:::

:::write rounds proof | Rounds without a common line
Let $G$ be a finite graph in which all degrees are even. Show that its edges can be divided into cycles such that each edge belongs to exactly one of them. Is the number of these cycles determined by $G$?
+++ hint
If there is an edge, there is a cycle. Why? And what happens to the degrees if one takes away the edges of this cycle?
+++
If there is no edge, there is nothing to do. So let there be an edge. Take a component that has an edge. All its degrees are even and not $0$, so they are at least $2$. A tree with at least two vertices [has a leaf](/read/dev.comb.graphs.trees.hold-together), and here there is none. So the component is no tree, and there is a cycle in it. Take away the edges of this cycle. The degree of each of its vertices goes down by $2$, and all others stay the same. So all degrees are still even, and there are fewer edges. By induction the rest can be divided into cycles.

The number is not determined. Take six points in a ring, $1, \dots, 6$, and join each with the two next to it and with the two after those. These are $12$ edges, and all degrees are $4$. They are divided into the hexagon $1, 2, 3, 4, 5, 6$ and the two triangles $1, 3, 5$ and $2, 4, 6$. That is three cycles. But one can also divide them into the four triangles $1, 2, 3$ and $3, 4, 5$ and $5, 6, 1$ and $2, 4, 6$.
:::
