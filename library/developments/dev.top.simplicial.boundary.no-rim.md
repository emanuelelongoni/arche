---
id: dev.top.simplicial.boundary.no-rim
title: Why has a boundary no boundary?
status: draft
commission: the reading "why-has-boundary-no-boundary" of the inquiry "homology" in docs/proposals/levels, lane c6 of issue 1645
checks: dev.top.simplicial.boundary.no-rim/checks/
mathematics: dev.top.simplicial.boundary.no-rim/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

The rim of a sheet of paper is a closed line. It has no ends. The skin of an apple is the border of the apple, and it has no rim. Bite into the apple, and the skin of what is left, fresh surface included, still has no rim.

Is this a law? *The border of a thing has no border itself.* If it is one, it should be possible to calculate it. So let us try, with the simplest thing that has a border of some interest, a triangle.

Its border is the sum of its three sides. The border of a side is the sum of its two ends. So the border of the border is every corner twice, [six corners in all][^twice]. And it should be nothing.

[^twice]: ![twice]
  Each corner is an end of two sides. So it is counted twice.

:::write guess line
What would you change in this calculation, so that the result is nothing?
:::

## Twice is nothing

There are two ways out. Here is the first. Count only whether something occurs an even or an odd number of times. Then twice is nothing, and the law is saved.

This is a good idea, and it is used. But it forgets a lot. If you run three times along a road, or once, or five times back, it is all the same. We shall look for a way that keeps the whole numbers.

The second way out comes from walking. Walk round the triangle, from $a$ to $b$ to $c$ and back to $a$. At each corner you arrive once and leave once. So give each side a direction, and let its border be *its end minus its beginning*:
$$\partial [a, b] = [b] - [a].$$
Here $[a, b]$ is the side from $a$ to $b$, and $\partial$ is read "border of". Then
$$\partial \bigl( [a, b] + [b, c] + [c, a] \bigr) = 0,$$
because each corner comes with a plus and with a minus. It is the rule for [currents in a network][^current]: what arrives at a corner leaves it again.

[^current]: There the wires stand for our edges, and nothing may pile up at a junction. [What is left over if a sequence is not exact?](/read/dev.mod.sequences.graph.nine-junctions)

So a triangle needs a sense of going round, and its border is the walk around it in this sense. But what does it mean to go round a tetrahedron? Or round a solid with five corners in a space of dimension four, which nobody can see?

## Build a cone and the signs appear

Do not ask what the right sense is. Ask what the law demands.

Take a piece $c$ whose border we know already, and a new point $p$. Join $p$ to every point of $c$. This gives a cone $p \cdot c$ with [base $c$ and apex $p$][^cone]. A cone over an edge is a triangle, and a cone over a triangle is a tetrahedron. So one can build every solid of this kind corner by corner.

[^cone]: ![cone]
  A cone over an edge. Its border is the base, and the cone over the two ends of the base.

What is the border of the cone? The base $c$ belongs to it, and so do the sides, which are the cone over the border of $c$. So up to signs it is $c$ and $p \cdot \partial c$. Let us keep the sign of the base, and look for the other one:
$$\partial (p \cdot c) = c \pm p \cdot \partial c.$$

:::pause
Which sign does the law demand? Take the border of both sides. Use the same formula for the cone $p \cdot \partial c$, and use that $\partial \partial c = 0$ is already known for the base.
+++
The border of $p \cdot \partial c$ is $\partial c \pm p \cdot \partial \partial c = \partial c$. (If $c$ is an edge $[a, b]$, then $\partial c$ consists of two corners, and $p \cdot \partial c = [p, b] - [p, a]$. Its border is $[b] - [a]$, since $[p]$ cancels.) So
$$\partial \partial (p \cdot c) = \partial c \pm \partial c.$$
This is $0$ with the minus sign. With the plus sign it is $2 \, \partial c$. So
$$\partial (p \cdot c) = c - p \cdot \partial c.$$
:::

The signs are not an invention. *The law itself chooses them.* Start with the edge, $\partial [a, b] = [b] - [a]$, and put a point $p$ in front:
$$\partial [p, a, b] = [a, b] - [p, b] + [p, a].$$
Once more, with a point $q$ in front:
$$\begin{aligned} \partial [q, p, a, b] = {} & [p, a, b] - [q, a, b] \\ & + [q, p, b] - [q, p, a]. \end{aligned}$$
One sees the pattern. Leave out one corner after the other, and let the signs alternate.

## Corners are enough

Now we can say what we are calculating with. Nothing about points in a space is needed.

:::atom top.simplicial.complex | Simplices, chains and their borders
A *simplex* of dimension $n$ is a set of $n + 1$ corners: a corner, an edge, a triangle, a tetrahedron, and so on. A *simplicial complex* $K$ is a finite collection of simplices, not empty sets, that contains with each simplex also all its *faces*, the non-empty subsets.

Write $[v_0, \dots, v_n]$ for a simplex with an order of its corners. If one exchanges two corners, the symbol changes its sign. The sums of such symbols with whole numbers in front, for all simplices of $K$ of dimension $n$, are the *$n$-chains* of $K$. They form an abelian group $C_n(K)$.

The *border* of a simplex is
$$\begin{aligned} & \partial [v_0, \dots, v_n] \\ & \quad = \sum_{i = 0}^{n} (-1)^i \, [v_0, \dots, \widehat{v_i}, \dots, v_n], \end{aligned}$$
where the hat says that $v_i$ is left out. The border of a corner is $0$.
:::

:::note
*Why exchange means minus.* $[b, a]$ is the edge walked backwards, $-[a, b]$. And $[a, b, c]$, $[b, c, a]$ and $[c, a, b]$ are the same triangle with the same sense, for from one to the next there are two exchanges. One can show that the border does not depend on the order in which one writes the corners.
:::

:::note
*Other numbers.* In place of the whole numbers one may take any commutative ring. Modulo $2$ all signs are the same, and we are back at the first way out.
:::

:::atom top.simplicial.boundary | A border has no border
For every chain $c$ of dimension at least $1$ we have $\partial \partial c = 0$.
:::

We have found this by building cones. One can also see it at one glance, for all dimensions at once.

:::pause
In $\partial \partial [v_0, \dots, v_n]$ two corners $v_i$ and $v_j$ with $i < j$ are left out, one after the other. The same simplex is reached in two ways. Which signs does it get?
+++
If $v_j$ goes first, it has the place $j$ and the sign $(-1)^j$, and then $v_i$ still has the place $i$. Together this is $(-1)^{i + j}$.

If $v_i$ goes first, with the sign $(-1)^i$, then all the later corners move up one place. So $v_j$ is now at the place $j - 1$. Together this is $(-1)^{i + j - 1}$.

The two signs are opposite, so [everything cancels in pairs][^flat].
:::

[^flat]: ![flat]
  The shell of a tetrahedron, laid out flat. The three outer corners are the same point. On each edge two triangles meet, and they pass it in opposite directions.

::proofs two-proofs

*Two things done in two orders, with opposite signs.* That is the whole reason, and you will meet it again wherever a sequence of maps has the property that two in a row give zero.

::drills signs

::live top-simplicial/senses

## And the other way round?

A chain without a border is called a *cycle*. We know now that every border is a cycle. Is every cycle a border?

The walk $[a, b] + [b, c] + [c, a]$ is a cycle. If the triangle $[a, b, c]$ belongs to the complex, it is the border of this triangle. If it does not belong to it, there is nothing in the complex whose border it could be. The cycle runs around a hole.

:::atom mod.sequences.complex | A group for the holes
Let $Z_n(K)$ be the group of the cycles of dimension $n$, and $B_n(K)$ the subgroup of the borders. The quotient
$$H_n(K) = Z_n(K) / B_n(K)$$
is called the *homology* of $K$ in dimension $n$.
:::

So two cycles count as the same if they differ by a border. A complex has no holes of dimension $n$, in this sense, if $H_n(K) = 0$. For $n = 0$ one has to say it differently. A single corner is a cycle, and it is never a border. But a difference of two corners is a border as soon as one can walk along edges from one to the other. So $H_0$ counts the [pieces][^pieces].

[^pieces]: In $H_0(K)$ all corners of one piece have the same class, and corners in different pieces are independent. Two corners lie in one piece if one can walk from one to the other along edges.

When can we be sure that there is no hole? Read the formula for the cone from right to left. If $c$ is a cycle, then $\partial (p \cdot c) = c - p \cdot \partial c = c$. So $c$ is the border of the cone over it.

:::atom top.simplicial.cone | A cone has no holes, the shell of a simplex has one
Let $K$ be a complex with a corner $p$ that can be added to each of its simplices without leaving $K$. Then $H_n(K) = 0$ for all $n \ge 1$, and $H_0(K) \cong \mathbb{Z}$.

Let $K$ consist of all faces of a simplex $s$ of dimension $m \ge 2$, except $s$ itself. Then $H_{m - 1}(K) \cong \mathbb{Z}$, and it is generated by the class of $\partial s$. For $1 \le n < m - 1$ we have $H_n(K) = 0$, and $H_0(K) \cong \mathbb{Z}$.
:::

:::pause
Prove the second part from the first. What is different if one takes $s$ away?
+++
With $s$ all faces together form a cone: any corner of $s$ may be the apex. So there every cycle of dimension $n \ge 1$ is a border.

Without $s$ the chains of dimension up to $m - 1$ are the same as before, and so are the cycles. For $n < m - 1$ the borders are the same too, since they come from chains of dimension $n + 1 \le m - 1$. So nothing changes there.

In dimension $m - 1$ the cycles are the borders of the chains $k \cdot s$ with a whole number $k$, that is, the multiples of $\partial s$. But now there is no simplex of dimension $m$ left, so none of them is a border except $0$. And $k \, \partial s = 0$ only for $k = 0$.
:::

So the skin of the apple is a cycle. In the apple it is a border, in the skin alone it is not. *A hole is a border of something that is not there.*

::drills holes

:::recall guess
In the triangle nothing had to be thrown away. Only one of the two times that a corner occurs has to count as minus.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Write the border as a sum of faces with alternating signs. The signs are there so that the border of a border is zero.
- The proof is always the same: leave out two corners in two orders, and compare the signs.
- A border is a cycle. Whether a cycle is a border depends on what else is in the complex.
- If you want to show that a cycle is a border, look for one corner that can be added to every simplex without leaving the complex.
- The shell of a simplex has one hole, and the missing simplex shows it.
:::

:::write whole-proof proof | The law, from memory
Prove that $\partial \partial = 0$, and that in a complex that is a cone with the apex $p$ every cycle of dimension $n \ge 1$ is a border.
+++ hint
For the second part, first say what $p \cdot [v_0, \dots, v_n]$ should be if $p$ is one of the corners.
+++
Let $[v_0, \dots, v_n]$ be a simplex with $n \ge 1$. In $\partial \partial [v_0, \dots, v_n]$ the symbol without $v_i$ and $v_j$, for $i < j$, occurs twice. If $v_j$ is left out first, its sign is $(-1)^j (-1)^i$. If $v_i$ is left out first, $v_j$ stands at the place $j - 1$, and the sign is $(-1)^i (-1)^{j - 1}$. The sum is $0$. As $\partial$ is linear, $\partial \partial c = 0$ for each chain $c$.

Let $p \cdot [v_0, \dots, v_n] = [p, v_0, \dots, v_n]$ if $p$ is not among the corners, and $0$ if it is. Extend this to chains. We show $\partial (p \cdot c) = c - p \cdot \partial c$ for $c$ of dimension $n \ge 1$, and it is enough to take one simplex $c$.

If $p$ is not a corner of $c$, leaving out the first corner of $[p, v_0, \dots, v_n]$ gives $c$. Leaving out $v_i$ gives the sign $(-1)^{i + 1}$, so these terms together are $-p \cdot \partial c$.

If $p$ is a corner of $c$, we may write it first, $c = [p, v_1, \dots, v_n]$. Then $p \cdot c = 0$. In $\partial c$ only the first term $[v_1, \dots, v_n]$ does not contain $p$. So $p \cdot \partial c = c$, and both sides are $0$.

If $c$ is a cycle, then $c = \partial (p \cdot c)$.
:::

## Problems

:::write five-shells proof | Five shells
Take five corners, and let $K$ consist of all sets of one, two or three of them. So $K$ has $5$ corners, $10$ edges and $10$ triangles. Each four corners give the shell of a tetrahedron, made of four triangles. There are five such shells.

1. The five shells are cycles. Are they independent?
2. Show that every cycle of dimension $2$ in $K$ is a combination of the shells, and that four of them are enough.
3. Which $H_n(K)$ are not $0$?
+++ hint
The five corners are those of a simplex of dimension $4$.
+++ hint
For the second part add the tetrahedra to $K$. What do you get if you use one corner as the apex of a cone?
+++
1. They are not independent. Let $s = [0, 1, 2, 3, 4]$. Then $\partial s$ is a sum of the five tetrahedra with signs, and $\partial \partial s = 0$ says that the five shells, with these signs, have the sum $0$. (The simplices $s$ and the tetrahedra do not belong to $K$, but their borders of dimension $2$ do.)
2. Let $z$ be a cycle of dimension $2$ in $K$. Let $\Delta$ be the complex of all non-empty subsets of the five corners. It is a cone with the apex $0$. So $z = \partial (0 \cdot z)$, and $0 \cdot z$ is a combination of the four tetrahedra that contain $0$. Hence $z$ is a combination of the four shells of these tetrahedra. These four are independent: the triangle that is left if one takes $0$ out of a tetrahedron belongs to no other of the four.
3. $H_2(K) \cong \mathbb{Z}^4$, since $K$ has no simplices of dimension $3$. And $H_0(K) \cong \mathbb{Z}$. For $H_1$ the cycles and the borders are the same as in $\Delta$, so $H_1(K) = 0$.
:::

:::note
*A small change in dimension zero.* The next problem speaks of *reduced* homology. It is the same as homology, but in dimension $0$ one takes only the combinations of corners whose coefficients have the sum $0$, modulo the borders. So a complex in one piece has the reduced group $0$ there.
:::

::problem x.top.simplicial.skeleton
