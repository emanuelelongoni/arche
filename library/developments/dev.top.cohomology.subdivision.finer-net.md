---
id: dev.top.cohomology.subdivision.finer-net
title: Does a finer net catch more holes?
status: draft
commission: the reading "does-finer-net-find-more" of the inquiry "homology" in docs/proposals/levels, lane c6 of issue 1645
checks: dev.top.cohomology.subdivision.finer-net/checks/
mathematics: dev.top.cohomology.subdivision.finer-net/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Lay a net of triangles on a tyre, with $7$ corners, $21$ edges and $14$ triangles. Now [cut each triangle into six][^six] by its three middle lines. The new net has $42$ corners, $126$ edges and $84$ triangles.

[^six]: ![six]
  The new corners are the old corners, the centres of the edges, and the centres of the triangles. Hence $7 + 21 + 14 = 42$.

In a net in one piece with $e$ edges and $v$ corners there are $e - v + 1$ [independent round trips][^trips]. For the old net this is $21 - 7 + 1 = 15$, for the new one $126 - 42 + 1 = 85$. Do the same once more, and there are $505$. A finer net has many more round trips.

[^trips]: Choose edges that join all corners without a round trip. There are $v - 1$ of them. Each further edge closes one round trip, and these form a basis of the cycles.

:::write guess line
Has it caught more holes? What else has grown?
:::

## Two is left each time

A round trip around a triangle is a border, and we count it as nothing. The new net has more triangles, so more trips count as nothing. On the first net the $14$ borders of the triangles have [one relation][^one], so $13$ of them are independent. And $15 - 13 = 2$.

[^one]: If all triangles have the same sense of going round, the sum of their borders is $0$. [Which round trips go around a hole?](/read/dev.top.simplicial.torus.seven-towns)

:::pause
Calculate the same for the second and for the third net. For the third net start from $42$, $126$, $84$.
+++
For the second net there are $84$ borders with one relation, so $85 - 83 = 2$.

The third net has $42 + 126 + 84 = 252$ corners. Each edge is halved, and in each triangle there are six new edges, so $2 \cdot 126 + 6 \cdot 84 = 756$ edges. It has $6 \cdot 84 = 504$ triangles. So $756 - 252 + 1 = 505$ round trips are independent, and $505 - 503 = 2$.
:::

So the two numbers grow together. But this is a calculation, and it does not say why. It would have to be done again for each net on each space, in every dimension. We want one reason for all of them.

*Do not compare the numbers. Compare the nets, by a map.*

## Down and up

From the old net to the new one there is a natural way: cut. Let $a, b$ be the ends of an edge and $m$ its centre. Then
$$S[a, b] = [a, m] + [m, b].$$
For a triangle with the centre $t$, first cut its border, and then join everything to $t$. This is a [cone over the border][^cone], and it has the six small triangles with the right signs. In the same way one continues in higher dimensions: *cut the border, and take the cone with the apex in the centre.*

[^cone]: *Recall.* $p \cdot c$ is the cone over the chain $c$ with the apex $p$, and $\partial (p \cdot c) = c - p \cdot \partial c$ if $c$ has dimension at least $1$. So if $c$ is a cycle, it is the border of the cone. [Why has a boundary no boundary?](/read/dev.top.simplicial.boundary.no-rim)

:::pause
Let $s$ be a triangle with the centre $t$, and $S(s) = t \cdot S(\partial s)$. Show that $\partial S(s) = S(\partial s)$. Use that this is already known for edges.
+++
$S(\partial s)$ is a cycle, since $\partial S(\partial s) = S(\partial \partial s) = 0$. So the cone over it has the border $S(\partial s)$.
:::

So $S$ commutes with $\partial$. Such a map is called a *chain map*. It sends cycles to cycles and borders to borders, so it gives a map of the homology groups.

And back? A new corner lies in the middle of an old simplex. [Push it to one of the corners][^push] of this simplex. To have a rule, put all old corners into one order, and push each new corner to the *last* corner of its simplex. Call this map $\lambda$. The old corners stay where they are.

[^push]: ![push]
  The order is $a, b, c$. The centre $m$ of $ab$ goes to $b$. The centre of the triangle and the centres of its other two sides go to $c$.

The corners of a small triangle all lie in one old triangle, so they go to corners of this triangle. If two of them go to the same corner, the small triangle is flattened. We count it as $0$. Then $\lambda$ is a chain map too.

## First cut, then push

What happens to an edge? It becomes $[a, m] + [m, b]$. Then $m$ goes to $b$, and we have $[a, b] + [b, b]$. The second half has become a point and counts as $0$. So we are back at $[a, b]$.

For a triangle one could look at the six small ones. There is a better way, and it works in all dimensions.

:::write only-one proof | Only one map keeps everything in place
Let $f$ be a chain map from the chains of a simplex with all its faces to itself. Suppose that $f$ keeps each corner, and that it sends each face to a multiple of this face. Show that $f$ is the identity.
+++ hint
Let $f(s) = k s$, and suppose that the claim is known for the border of $s$.
+++
For corners it is assumed. Let $s$ be a face of dimension $n \ge 1$, and suppose that $f$ is the identity on all faces of smaller dimension. We have $f(s) = k s$ with a whole number $k$. Then
$$k \, \partial s = \partial f(s) = f(\partial s) = \partial s.$$
As $\partial s \ne 0$, we get $k = 1$.
:::

The map $\lambda S$ is of this kind. If one cuts a face and pushes the pieces to corners of the same face, one gets a chain on this face, and in the top dimension this is a multiple of the face. So $\lambda S$ is the identity. *A map cannot stretch the inside if it keeps the border.*

::drills cut-push

## First push, then cut

The two maps seem to undo each other. Do they?

:::pause no
Take the half edge $[m, b]$ of the new net, where $m$ is pushed to $b$. Is $S \lambda [m, b] = [m, b]$?
+++
It is pushed to a point, so it is $0$ after the push and also after the cut. The other half $[a, m]$ becomes the whole edge $[a, b]$, and this is cut into $[a, m] + [m, b]$.

So one half has vanished, and the other has become twice as long.
:::

So $S \lambda$ is not the identity. In fact it cannot be, for there are many more chains in the new net than in the old one. But we do not need so much. It is enough if a cycle $z$ and its image $S \lambda z$ differ by a border.

Take a round trip in the new net. Each of its corners is moved a little, inside one old triangle. From each old place to the new place we draw a thread. *Between the trip, the moved trip and the threads there are small loops. If we can fill each of them, we have filled the space between the two trips.*

Let us do it. Write $\varphi = S \lambda$.

*Corners.* For a corner $x$ choose a thread $h(x)$ from $x$ to its new place $\varphi(x)$, inside the smallest old simplex that contains $x$. So $\partial h(x) = \varphi(x) - x$. If $x$ stays, let $h(x) = 0$.

*Edges.* Let $a, b, c$ be an old triangle with the centre $t$, and let $m'$ be the centre of $ac$. Take the new edge $[a, t]$. The corner $a$ stays, and $t$ goes to $c$. So the edge goes to $S[a, c] = [a, m'] + [m', c]$.

:::pause
Which loop do $[a, t]$, its image and the threads form? Which triangles fill it?
+++
[The loop][^fill] goes from $a$ to $m'$ to $c$, along the thread back to $t$, and then to $a$. The two small triangles with the corners $a, m', t$ and $m', c, t$ fill it.
:::

[^fill]: ![fill]
  The edge from $a$ to $t$ and its image, the side from $a$ to $c$. The thread runs from $t$ to $c$. Two small triangles fill the loop.

Must there always be a filling? The loop lies in one old triangle, cut into six, and this is a cone with the apex $t$. *In a cone every cycle is a border.* So yes, without looking.

For an edge $e = [x, y]$ the loop is $\varphi(e) - e - \bigl( h(y) - h(x) \bigr)$. Choose a filling and call it $h(e)$. So
$$\partial h(e) = \varphi(e) - e - h(\partial e).$$

:::pause
And for a triangle $s$ of the new net? Which chain do you want to fill, and why is it a cycle?
+++
The chain is $c = \varphi(s) - s - h(\partial s)$. It is the image, the triangle itself and the three filled loops at its sides. So it is a closed surface. Its border is
$$\begin{aligned} \partial c &= \varphi(\partial s) - \partial s - \partial h(\partial s) \\ &= h(\partial \partial s) = 0. \end{aligned}$$
For the second line use the equation for edges, for each edge of $\partial s$. The chain $c$ lies in one old triangle, cut into six, and this is a cone. So $c$ is a border.
:::

And so on, from dimension to dimension. What we have built is a map $h$ that raises the dimension by one, with
$$\partial h + h \partial = \varphi - \mathrm{id}.$$
Such an $h$ is called a *chain homotopy*. If $z$ is a cycle, then $h(\partial z) = 0$, so $\varphi(z) - z = \partial h(z)$ is a border. That was the aim.

::live top-cohomology/own-walk

## What was used

We used only two things. In each step the chain to be filled lay in a small piece, and the small pieces had no holes. So the same proof shows more.

:::atom top.cohomology.carriers | Two maps that stay in the same small pieces
Let $K$ and $L$ be finite simplicial complexes. For each simplex $\sigma$ of $K$ let $L_\sigma$ be a subcomplex of $L$ that is a cone, and let $L_\sigma$ be contained in $L_\tau$ if $\sigma$ is a face of $\tau$. Let $\varphi$ and $\psi$ be chain maps from the chains of $K$ to those of $L$ that send each simplex $\sigma$ to a chain of $L_\sigma$, and each corner to a chain with the sum of coefficients $1$.

Then there is a map $h$, which raises the dimension by one, with $\partial h + h \partial = \varphi - \psi$. So $\varphi$ and $\psi$ give the same maps on homology.
:::

One says that $\varphi$ and $\psi$ are *carried* by the same pieces. One may allow any pieces [without holes][^acyclic], not only cones. For example, it does not matter to which of its corners one pushes a new corner. The result is the same on homology.

[^acyclic]: That is, each cycle of dimension at least $1$ is a border, and so is each combination of corners with the sum $0$.

:::atom top.cohomology.subdivision | A finer net catches the same holes
Let $K$ be a finite simplicial complex, and let $K'$ be the complex in which each simplex has been cut from its centre. Cutting and pushing give isomorphisms $H_n(K) \cong H_n(K')$ for all $n$, inverse to each other.
:::

:::pause
Put the proof together. What do $\lambda S = \mathrm{id}$ and $\partial h + h \partial = S \lambda - \mathrm{id}$ say about the maps on homology?
+++
On homology the first equation says that the class of a cycle $z$ of $K$ comes back if one cuts and pushes. The second says the same for a cycle of $K'$ if one pushes and cuts. So the two maps on homology are inverse to each other, and both are isomorphisms. We never had to know what the groups are.
:::

:::recall guess
The borders have grown as much as the round trips. A new round trip can be pushed back to an old one, and what lies between them can be filled with small triangles.
:::

::drills filling

:::note
*How far does it go?* We can compare a net with the net that is cut from it, and with the next one. Two nets that somebody has drawn on the same tyre without knowing of each other need not be related in this way. That is [another question](/read/dev.top.singular.simplicial.no-corners).
:::

:::note
*The same argument in algebra.* A module can be described by generators, relations, relations between the relations, and so on. Two such descriptions are compared in the same way. One chooses a map step by step, and in each step the choice is possible because the description has no holes.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To compare two complexes, look for maps in both directions, not for equal numbers.
- Maps need not be inverse to each other on chains. It is enough if the difference can be filled.
- Fill from below: first corners, then edges, then triangles. In each step one has a cycle, and it lies in a piece without holes.
- Nothing need be computed. One only has to know that each piece is, for instance, a cone.
:::

:::write whole-proof proof | Fill the space between two maps
Let $\varphi$ and $\psi$ be as in the statement on two maps that stay in the same small pieces. Prove that there is an $h$ with $\partial h + h \partial = \varphi - \psi$, and that $\varphi$ and $\psi$ give the same maps on homology.
+++ hint
Construct $h$ first for corners, and then from one dimension to the next, so that $h(\sigma)$ lies in $L_\sigma$.
+++
*Corners.* For a corner $v$ the chain $\varphi(v) - \psi(v)$ is a combination of corners of the cone $L_v$ with the sum of coefficients $0$. Each corner of the cone is joined to its apex by an edge or is the apex. So this chain is the border of a combination of such edges. Let $h(v)$ be this combination. It lies in $L_v$.

*From dimension $n - 1$ to $n$, where $n \ge 1$.* Let $s$ be a simplex of dimension $n$ on the corners $\sigma$, and $c = \varphi(s) - \psi(s) - h(\partial s)$. The faces of $s$ have pieces inside $L_\sigma$. So $c$ lies in $L_\sigma$. We have $\partial h(\partial s) = \varphi(\partial s) - \psi(\partial s) - h(\partial \partial s)$ by the equation for dimension $n - 1$. For $n = 1$ read $h(\partial \partial s)$ as $0$. As $\partial \partial s = 0$ and $\varphi, \psi$ commute with $\partial$, we get $\partial c = 0$. The dimension of $c$ is $n \ge 1$, and $L_\sigma$ is a cone. So $c = \partial d$ with $d$ in $L_\sigma$. Let $h(s) = d$.

*Homology.* If $z$ is a cycle, then $\varphi(z) - \psi(z) = \partial h(z) + h(\partial z) = \partial h(z)$ is a border.
:::

## Problems

:::write one-town proof | Everybody moves to the next town
On the net with seven towns the towns are the numbers modulo $7$, and the triangles are $\lbrace i, i+1, i+3 \rbrace$ and $\lbrace i, i+2, i+3 \rbrace$. Let $\varphi$ be the map that sends each town $i$ to $i + 1$. It sends triangles to triangles. Choose the threads $h(i) = [i, i+1]$.

1. Fill the loops that belong to the edges $[0, 1]$, $[0, 2]$ and $[0, 3]$.
2. For a triangle $s$, show that the chain $\varphi(s) - s - h(\partial s)$ consists of at most three of the $14$ triangles, and conclude that it is $0$. You may use that a combination of triangles without border has the same coefficient at all triangles, if these have the same sense of going round.
3. What does $\varphi$ do to the classes of $H_1$ and $H_2$?
+++ hint
The loop of $[0, 3]$ is $0 \to 1 \to 4 \to 3 \to 0$. Which two triangles lie between?
+++
1. The loop is $\varphi(e) - e - h(\partial e)$. For $[0, 1]$ it is $[1, 2] - [0, 1] - ([1, 2] - [0, 1]) = 0$, so nothing has to be filled. For $[0, 2]$ it goes through $0, 1, 3, 2$ and back to $0$. It is filled by the triangles $\lbrace 0, 1, 3 \rbrace$ and $\lbrace 0, 2, 3 \rbrace$. For $[0, 3]$ it goes through $0, 1, 4, 3$ and back to $0$, and it is filled by $\lbrace 0, 1, 3 \rbrace$ and $\lbrace 1, 3, 4 \rbrace$. For the other edges add the same number to all towns.
2. Let $s$ have the corners $0, 1, 3$. Its image has the corners $1, 2, 4$. The edge $[0, 1]$ has nothing to fill, $[1, 3]$ uses $\lbrace 1, 2, 4 \rbrace$ and $\lbrace 1, 3, 4 \rbrace$, and $[0, 3]$ uses $\lbrace 0, 1, 3 \rbrace$ and $\lbrace 1, 3, 4 \rbrace$. So only three triangles occur. Let $s$ have the corners $0, 2, 3$, with the image $1, 3, 4$. The edge $[2, 3]$ has nothing to fill, $[0, 2]$ uses $\lbrace 0, 1, 3 \rbrace$ and $\lbrace 0, 2, 3 \rbrace$, and $[0, 3]$ uses $\lbrace 0, 1, 3 \rbrace$ and $\lbrace 1, 3, 4 \rbrace$. Again only three occur. The chain has no border, as always in this construction. So all $14$ coefficients are equal, up to the senses, and at least $11$ of them are $0$. Hence the chain is $0$, and we may take $h(s) = 0$.
3. By the equation $\partial h + h \partial = \varphi - \mathrm{id}$ nothing changes on homology. Every class of $H_1$ and of $H_2$ stays, although no town stays.
:::

:::write derivative proof | Derivative and integral
Let $P$ be the space of the real polynomials in $x$, and let $\partial : P \to P$ be the derivative. Read this as a complex with $P$ in dimension $1$, $P$ in dimension $0$ and nothing else. Let $\varphi$ be the identity. Let $\psi$ send a polynomial $f$ in dimension $1$ to the constant $f(0)$, and each polynomial in dimension $0$ to $0$.

1. Is $\psi$ a chain map?
2. For $g$ in dimension $0$ let $h(g)$ be the integral of $g$ from $0$ to $x$. What do the equations $\partial h = \varphi - \psi$ in dimension $0$ and $h \partial = \varphi - \psi$ in dimension $1$ say?
3. What are the homology groups?
+++ hint
$h$ goes from dimension $0$ to dimension $1$, and there is nothing in dimension $2$.
+++
1. Yes. For $f$ in dimension $1$ we have $\partial \psi(f) = 0$, since $f(0)$ is a constant, and $\psi(\partial f) = 0$ by definition.
2. In dimension $0$: the derivative of the integral of $g$ is $g$. In dimension $1$: the integral of $f'$ from $0$ to $x$ is $f(x) - f(0)$. These are the two halves of the fundamental theorem of calculus. So the integral is a chain homotopy from $\psi$ to the identity.
3. So $\psi$ is the identity on homology. In dimension $0$ it is $0$, so $H_0 = 0$: every polynomial is a derivative. In dimension $1$ the cycles are the polynomials with the derivative $0$, that is the constants. So $H_1 \cong \mathbb{R}$.
:::
