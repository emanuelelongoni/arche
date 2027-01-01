---
id: dev.comb.graphs.trees.hold-together
title: How few lines hold everything together?
status: draft
commission: the reading "what-holds-together" of the inquiry "graph-means" in docs/proposals/levels
checks: dev.comb.graphs.trees.hold-together/checks/
mathematics: dev.comb.graphs.trees.hold-together/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Butane is a gas in lighters. A molecule of it has four carbon atoms. A carbon atom has four bonds, and a hydrogen atom has one. The carbon atoms can form a chain, or [a branch][^butane]. Count the hydrogen atoms: there are $10$ in both cases.

[^butane]: ![butane]
  The two shapes with four carbon atoms (dark) and their hydrogen atoms (light).

Pentane has five carbon atoms. It comes in three shapes, and each has $12$ hydrogen atoms. Hexane has six. It comes in five shapes, and each has $14$. Why does the shape not matter?

And now a bottle on which is written: six carbon atoms, *twelve* hydrogen atoms, and no two atoms joined by more than one bond. Nobody has drawn the molecule. What do you know about its shape?

:::write guess line
Guess in one line: what must a molecule with $6$ carbon atoms and only $12$ hydrogen atoms look like, if no two atoms are joined by more than one bond?
:::

## Which lines can be spared?

A molecule holds together: from each atom one can [get to each other one](/read/dev.comb.graphs.connected.every-point) along the bonds. So it is a connected graph. Cut one bond. Does it fall apart?

This depends on one thing only. Let $xy$ be an edge. If it lies on [a cycle][^cycle], one can go around the rest of the cycle instead, and nothing is lost. If it lies on no cycle, there is no way from $x$ to $y$ that avoids this edge. For if there were one, there would also be a path, and this path together with $xy$ would be a cycle.

[^cycle]: ![superfluous]
  The four red lines lie on a cycle. Any one of them can be spared. None of the three others can.

A *tree* is a connected graph without cycles. So in a tree no edge can be spared. That is only half of what is true:

:::atom comb.walks.minimal | The least that connects, the most without a cycle
Let $G$ be a graph with at least one vertex. The following statements are equivalent.

**(Tree.)** $G$ is a tree.

**(Least.)** $G$ is connected, and whichever edge is removed, the rest is no longer connected.

**(Most.)** $G$ has no cycle, and whichever two different vertices that are not neighbours are joined by a new edge, a cycle arises.
:::

The first two are equivalent by what we have just seen. For the third, a new edge $xy$ closes a cycle exactly if there was already a way from $x$ to $y$. So the third statement says that there is no cycle and that there are ways everywhere.

If a finite connected graph has a cycle, remove an edge of this cycle. The graph remains connected. Go on until there is no cycle any more. What remains is a tree with the same vertices, a *spanning tree*. Usually one has many choices on the way. Will different choices leave different numbers of edges?

::drills lines

## Count the pieces

Now go the other way. Begin with $n$ points and no line at all. These are $n$ pieces, that is, components. Now draw the edges one after another. There are only two cases. If the new edge joins two points of *different* pieces, two pieces become one, and no cycle arises. If it joins two points of the *same* piece, the number of pieces stays the same, and a cycle is closed.

At the end there are $m$ edges and, say, $c$ pieces. The number of pieces has gone down from $n$ to $c$, by one for each joining edge. So exactly $n - c$ edges have joined pieces, and all others have closed a cycle:

$$\text{closing edges} = m - (n - c) = m - n + c .$$

Look at this once more. *Which* edges close a cycle can depend on the order in which one draws. *How many* there are does not, for the right side knows nothing about an order. We call this number the number of *holes* of the graph.

::live comb-graphs/own show=tree

:::atom comb.graphs.tree | What makes a graph a tree?
Let $G$ be a graph with $n \ge 1$ vertices and $m$ edges.

**(Pieces.)** $G$ has at least $n - m$ components, and exactly this number if and only if it has no cycle.

**(Trees.)** These statements are equivalent: $G$ is a tree; $G$ is connected and has $n - 1$ edges; $G$ has no cycle and has $n - 1$ edges; any two vertices of $G$ are joined by exactly one path.

**(Leaves.)** A tree with $n \ge 2$ vertices has at least two *leaves*, that is, vertices of degree $1$.

**(Spanning trees.)** Every connected graph has a spanning tree.
:::

The first part is our count: the number $m - n + c$ of closing edges is never negative, and it is $0$ exactly if no cycle is ever closed. (If there is a cycle, the edge of it that is drawn last closes one.) The first three statements about trees follow with $c = 1$, and the fourth has its turn below. So all spanning trees of a connected graph have the same number of edges, $n - 1$, whatever one has chosen on the way. Of the three properties "connected", "without a cycle" and "$n - 1$ edges" any two give the third.

:::pause
And one of them alone? Is a graph with $n$ vertices and $n - 1$ edges a tree?
+++
[Not always](/atom/comb.walks.false-count). Take a triangle and a separate fourth vertex. There are $4 - 1 = 3$ edges. But the third edge of the triangle joins two points of the same piece and is wasted. So one piece too many remains. The other two properties are not enough by themselves either. A triangle is connected, and two separate points have no cycle.
:::

:::note
*If you know linear algebra.* Give each vertex its own basis vector, and each edge $xy$ the vector $e_x - e_y$. A set of edges contains no cycle exactly if its vectors are linearly independent, and the spanning trees of a connected graph are the [bases](/read/dev.lin.bases.existence.always-a-basis), chosen among these vectors, of the space that they span. That all spanning trees have the same number of edges is then a case of the theorem that all bases of a space have the same number of elements.
:::

:::note
*If you know groups.* Let each edge $xy$ stand for the exchange of $x$ and $y$. Doing such exchanges one after another gives every permutation of the vertices [exactly if the graph is connected](/read/dev.grp.permutations.transposition-graph.five-chairs). So a set of exchanges that is just enough for this, and of which none can be spared, is a tree.
:::

::drills count

## Only one way

If there is exactly one path between any two points, then the graph is connected, and it has no cycle, since on a cycle there are two ways around. Conversely, let a tree have two different paths from $x$ to $y$. Then they part somewhere: one of them has an edge $uv$ that [the other one does not use][^part]. Remove it. From $u$ one can still reach $v$, back along the first path to one end, over the second path, and along the first path from the other side. So $uv$ lies on a cycle, which cannot be.

[^part]: ![part]
  Two paths from $x$ to $y$. They part and meet again, and between these two places they form a cycle (red). The edge $uv$ belongs to one of them only.

So in a tree one may speak of *the* way from $x$ to $y$. This is why trees are used wherever a place should have one address: folders in a computer, chapters in a book, the species with their common ancestors.

And why are there leaves? If $n \ge 2$, every vertex has at least the degree $1$, because the tree is connected. The degrees [add up](/read/dev.comb.graphs.maps.same-graph) to $2(n-1) = 2n - 2$. If all but one were at least $2$, the sum would be at least $2n - 1$. So there are two leaves at least. This is useful in proofs. Take a leaf away together with its edge. A smaller tree remains, because no path between two other vertices goes through a leaf. For example, *a tree with $n \ge 2$ vertices can be drawn point by point, so that each point after the first is joined to exactly one of the earlier ones*: draw the smaller tree in this way first, and the leaf at the end.

::drills leaves

## Back to the bottle

Let a molecule have $k \ge 1$ carbon atoms and $h$ hydrogen atoms. Let no two atoms be joined by more than one bond, and let there be no ring. Then it is a tree with $k + h$ vertices, so it has $k + h - 1$ bonds. Count the ends of the bonds: each bond has two, and they are also $4k + h$. So

$$2(k + h - 1) = 4k + h , \qquad \text{that is,} \qquad h = 2k + 2 .$$

*The shape does not matter, because in every tree the number of edges is one less than the number of vertices.* For $k = 4, 5, 6$ this gives $10$, $12$ and $14$.

:::recall guess
This was your guess about the bottle. What do you say now?
:::

In the bottle there are $18$ atoms. The bonds have $4 \cdot 6 + 12 = 36$ ends, so there are $18$ bonds. A tree would have $17$. So $m - n + 1 = 1$, and exactly one edge closes a cycle. Without this edge $uv$ there is a tree, and in a tree exactly one path leads from $u$ to $v$. So there is exactly one ring. We do not know how long it is. But without having seen the molecule we know that *it has a hole, and only one*.

Build it. The hydrogen atoms take every bond that the carbon atoms leave free.

::live comb-graphs/own show=bottle

:::write whole-proof proof | One less than the points
Write the count of the pieces out in full. Prove: a connected graph with $n \ge 1$ vertices has at least $n - 1$ edges, and it has exactly $n - 1$ if and only if it has no cycle.
+++ hint
Draw the edges one after another, and count the pieces.
+++ hint
When does a new edge join two different pieces, and when does it close a cycle? Can both happen, or neither?
+++
Begin with the $n$ vertices without edges, and add the $m$ edges in some order. Let $xy$ be the next edge.

*Case 1.* Before it is added, no walk leads from $x$ to $y$. Then the components of $x$ and $y$ become one, and all others stay as they are. So the number of components goes down by $1$. The new edge lies on no cycle of the graph drawn so far, because the rest of such a cycle would have been a walk from $x$ to $y$.

*Case 2.* Before it is added, a walk leads from $x$ to $y$. Then the components do not change. There is also a path from $x$ to $y$, and it has at least the length $2$, since $xy$ was not yet an edge. Together with $xy$ it is a cycle.

At the beginning there are $n$ components and at the end there is one. So the first case occurs exactly $n - 1$ times. Hence $m \ge n - 1$, and $m = n - 1$ holds exactly if the second case never occurs.

If the second case occurs, the graph has a cycle. If the graph has a cycle, then the second case occurs, at the latest when the last edge of this cycle is added. So $m = n - 1$ exactly if there is no cycle.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- In a connected graph an edge can be spared exactly if it lies on a cycle.
- Build the graph line by line and watch the number of pieces. Each line joins two pieces or closes a cycle.
- Which edges close a cycle can depend on the order. How many do so does not.
- Of "connected", "no cycle" and "$n - 1$ edges" any two give the third, and one alone is not enough.
- To prove something about trees, take away a leaf.
:::

## Problems

:::write leaves proof | How many leaves?
Let a tree have $n \ge 2$ vertices, let $d(x)$ be the degree of the vertex $x$, and let $l$ be the number of leaves. Show that

$$l = 2 + \sum_{d(x) \ge 3} \bigl(d(x) - 2\bigr) ,$$

where the sum goes over all vertices $x$ with at least three neighbours. What does this say about a tree with exactly two leaves, and about a tree in which some vertex has $100$ neighbours?
+++ hint
What is the sum of $d(x) - 2$ over *all* vertices?
+++
The sum of all degrees is twice the number of edges, that is, $2(n - 1)$. So the sum of $d(x) - 2$ over all $n$ vertices is $2(n-1) - 2n = -2$. A leaf contributes $-1$, and a vertex of degree $2$ contributes $0$. There is no vertex of degree $0$, because the tree is connected and has at least two vertices. So

$$-l + \sum_{d(x) \ge 3} \bigl(d(x) - 2\bigr) = -2 .$$

This is the formula. If $l = 2$, no vertex has three neighbours, and the tree is a path: walk from one leaf, and you never have a choice. If some vertex has $100$ neighbours, there are at least $2 + 98 = 100$ leaves.
:::

:::write heights proof | Do the notes fit together?
Some huts in the mountains are joined by trails, at most one between two huts. For each trail from a hut $x$ to a hut $y$ a hiker has noted, perhaps wrongly, a number $a(x, y)$: how much higher $y$ is than $x$. For the way back the number is $a(y, x) = -a(x, y)$. Let the graph of the huts be connected. When are there heights $p(x)$ of the huts with $p(y) - p(x) = a(x, y)$ for each trail? If there are some, how many choices are there? What happens if the graph is a tree?
+++ hint
Take one hut and give it the height $0$. What must the height of the others be?
+++ hint
Add up the notes along a closed walk.
+++
*The condition.* If there are heights, then the sum of the notes along a walk from $x$ to $y$ is $p(y) - p(x)$, because everything between cancels. So along every *closed* walk the sum is $0$.

*It is enough.* Suppose that the sum along every closed walk is $0$. Choose a hut $o$. For each hut $x$ take a walk from $o$ to $x$, and let $p(x)$ be the sum of the notes along it. This does not depend on the walk: go there on one walk and back on another. The way back has the opposite sum, and the whole walk is closed. If a trail leads from $x$ to $y$, take the walk to $x$ and go on to $y$. So $p(y) = p(x) + a(x, y)$.

*How many choices?* Let $p$ and $q$ be two solutions. Then $p - q$ has the same value at neighbours, and the graph is connected. So $p - q$ [is constant](/read/dev.comb.graphs.connected.every-point). Conversely one may add a constant to a solution. The notes determine the differences of heights, but not where the height $0$ is. There is one solution for each height that one gives to the hut $o$. The solutions form [a line without an origin](/read/dev.grp.actions.torsor.points-without-origin).

*In a tree* every choice of notes fits. For there is exactly one path from $o$ to $x$, and one may take the sum along it as $p(x)$. If $x$ and $y$ are neighbours, then the path from $o$ to one of them goes through the other. For if the path to $x$ does not visit $y$, then with the edge $xy$ it becomes the path to $y$. If it does visit $y$, then its part up to $y$ is the path to $y$ and does not visit $x$, so with the edge $yx$ it becomes the path to $x$. In both cases the equation for $xy$ holds.

In general take a spanning tree. Its $n - 1$ notes may be chosen freely, and they determine all differences. Each of the $m - n + 1$ other edges then gives one condition. So the number of holes is the number of [tests that the notes have to pass](/read/dev.lin.systems.obstruction.no-solution). Can they also tell [which note is wrong](/read/dev.comb.heights.loops.which-sign-is-wrong)?
:::

:::write rings proof | Which bottles are possible?
A molecule consists of $k \ge 1$ carbon and $h$ hydrogen atoms, and no two atoms are joined by more than one bond. How many bonds must be removed at least so that no ring is left? Why is $h$ always even? Can a molecule with $k = 3$ have $h = 4$?
+++ hint
Let there be $n$ atoms and $m$ bonds. Express the number $m - n + 1$ by $k$ and $h$.
+++ hint
For the last question: how many bonds can there be among three carbon atoms?
+++
There are $n = k + h$ atoms, and $2m = 4k + h$. So $h = 2m - 4k$ is even. A graph with $n$ vertices and no cycle has at most $n - 1$ edges. So one has to remove at least

$$m - n + 1 = 2k + \frac h2 - k - h + 1 = k + 1 - \frac h2$$

bonds. This is enough, because there is a spanning tree. For $h = 2k + 2$ it is $0$.

Let $k = 3$. A hydrogen atom has only one bond, and its partner is a carbon atom. (Two hydrogen atoms that are joined to each other would be a molecule of their own.) So each hydrogen atom uses one bond of a carbon atom. The three carbon atoms have $12$ bonds to give, and at most $3$ bonds join two of them, which uses $6$. So $h \ge 12 - 6 = 6$, and $h = 4$ is impossible. With $h = 6$ the three form a ring.
:::
