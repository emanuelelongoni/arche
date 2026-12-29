---
id: dev.top.simplicial.mayer-vietoris.two-tubes
title: Can one count the holes of a whole from two halves?
status: draft
commission: the reading "how-holes-computed-from-two" of the inquiry "homology" in docs/proposals/levels, lane c6 of issue 1645
checks: dev.top.simplicial.mayer-vietoris.two-tubes/checks/
mathematics: dev.top.simplicial.mayer-vietoris.two-tubes/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

[Cut a tyre across][^cut], at two places. You get two tubes. Each tube has one way around it, and every other round trip in the tube is a multiple of this one, up to borders. The two tubes meet in two rings, and each ring has one way around, too.

[^cut]: ![cut]
  Two cuts give two tubes. They meet in two rings.

So let us count the ways around the whole tyre. Each half has one, that makes $1 + 1$. In the two rings we have counted something twice, so take away $1 + 1$. The result is $0$.

But the tyre has [two independent ways around][^seven].

[^seven]: On the tyre with seven towns every round trip has a sum of steps, and these sums form a group that is isomorphic to $\mathbb{Z}^2$. [Which round trips go around a hole?](/read/dev.top.simplicial.torus.seven-towns)

:::write guess line
Which way around the tyre has nobody in the two halves noticed? Why not?
:::

## The lost trip

It is the trip *along* the tyre, through both tubes. In neither of them is it a round trip. In each tube one sees somebody come in at one ring and go out at the other.

Let us look at what is left of this trip in one half. Call the whole complex $K$, the halves $A$ and $B$, and let every triangle of $K$ lie in $A$ or in $B$. Write the trip $z$ as [a sum][^split]
$$z = a + b$$
with $a$ in $A$ and $b$ in $B$. As $z$ has no border, $\partial a = - \partial b$. The left side lies in $A$ and the right side in $B$, so $\partial a$ lies in the common part $A \cap B$. For the trip along the tyre it is a point of one ring minus a point of the other.

[^split]: ![split]
  The trip is cut into a part $a$ in one tube and a part $b$ in the other. The border of $a$ consists of two points, one in each ring.

:::pause
In $A \cap B$, is this difference of two points a border? And in $A$?
+++
In $A$ it is, it is the border of $a$. In $A \cap B$ it is not. The two points lie in different rings, and within the rings one cannot walk from one to the other. A difference of two points is a border only if they lie in the same piece.
:::

So the lost trip has left a trace, in the common part and one dimension lower. *The halves meet in two pieces, and that is why there is a way around that uses both.*

## The class of the cut

Let us do the same for a [cycle][^cycle] $z$ of any dimension $n$ in $K = A \cup B$. Write $z = a + b$ and look at $\partial a$. This is a cycle in $A \cap B$, of dimension $n - 1$. We send the class of $z$ to the class of $\partial a$ in $H_{n-1}(A \cap B)$.

[^cycle]: *Recall.* A chain is a sum of simplices with whole numbers in front. A cycle is a chain with the border $0$. The homology $H_n$ is the group of the cycles of dimension $n$ modulo the borders. [Why has a boundary no boundary?](/read/dev.top.simplicial.boundary.no-rim)

But we had a choice. A simplex that lies in both halves may be put into $a$ or into $b$. And $z$ may be replaced by another cycle of the same class.

:::pause
Show that the class of $\partial a$ does not depend on these choices.
+++
If $z = a + b = a' + b'$, then $a - a' = b' - b$ lies in $A$ and in $B$, so it is a chain of $A \cap B$. So $\partial a - \partial a'$ is the border of a chain of $A \cap B$, and the class is the same.

If $z$ is replaced by $z + \partial w$, write $w = u + v$ with $u$ in $A$ and $v$ in $B$. Then $z + \partial w = (a + \partial u) + (b + \partial v)$, and $\partial (a + \partial u) = \partial a$.
:::

Call this map $\delta$, the *connecting map*. When does it give $0$? If $\partial a = \partial c$ for a chain $c$ of the common part, then $a - c$ is a cycle in $A$, and $b + c$ is a cycle in $B$, and their sum is $z$. So then $z$ is made of a cycle of each half. Conversely, if $z$ is a sum of two such cycles, one may take them for $a$ and $b$, and $\partial a = 0$. *The connecting map finds exactly those cycles that the halves do not know.*

:::atom top.simplicial.mayer-vietoris | The sequence of two halves
Let the complex $K$ be the union of the subcomplexes $A$ and $B$. There is a long exact sequence
$$\begin{aligned} \cdots &\to H_n(A \cap B) \to H_n(A) \oplus H_n(B) \\ &\to H_n(K) \xrightarrow{\ \delta\ } H_{n-1}(A \cap B) \to \cdots \end{aligned}$$
The first map sends a class $x$ to $(x, -x)$, the second adds the two classes, and $\delta$ sends the class of $a + b$ to the class of $\partial a$. The sequence ends with $H_0(K) \to 0$.
:::

It is named after Walther Mayer and Leopold Vietoris. [Exact][^exact] means that at each place exactly that dies which has arrived.

[^exact]: The kernel of each map is the image of the map before. [What does it mean that an arrow kills exactly what arrives?](/read/dev.mod.sequences.ends.twice-on-four-hours)

We have just proved this at $H_n(K)$. The other two places are of the same kind.

:::pause
Prove it at $H_n(A) \oplus H_n(B)$: if a cycle $x$ of $A$ and a cycle $y$ of $B$ have the sum $0$ in $H_n(K)$, then there is a cycle $c$ of $A \cap B$ that is the same as $x$ up to borders in $A$, and the same as $-y$ up to borders in $B$.
+++
Let $x + y = \partial w$ and $w = u + v$ with $u$ in $A$ and $v$ in $B$. Then $x - \partial u = \partial v - y$. The left side lies in $A$, the right side in $B$. So this is a chain $c$ of $A \cap B$. It has no border, since $x$ has none. And $c$ differs from $x$ by $\partial u$, and from $-y$ by $\partial v$.

(That the sum is $0$ if one starts with such a $c$ is clear.)
:::

At $H_{n-1}(A \cap B)$ one argues in the same way. In fact all three are one theorem. Whenever complexes stand in a short exact sequence, their homology stands in a long one.

::drills cut-cycles

::live top-simplicial/own-trip show=cut

## Count again

Now for the tyre. The rings have $H_1(A \cap B) \cong \mathbb{Z}^2$ and $H_0(A \cap B) \cong \mathbb{Z}^2$, for there are two of them. Let $r$ and $r'$ be the two rings, both run through in the same direction. In a tube one can push one ring to the other over the triangles. So in $H_1(A)$ and in $H_1(B)$ both have the same class, and it generates the group.

What survives of the halves? The map
$$H_1(A \cap B) \to H_1(A) \oplus H_1(B)$$
sends $r$ to $(1, -1)$, and $r'$ to $(1, -1)$ as well. So in $\mathbb{Z}^2$ only the multiples of $(1, -1)$ die, and [one copy][^sum] of $\mathbb{Z}$ is left: the way *around* the tube. The two ways of the two halves have become one.

[^sum]: Send $(s, t)$ to $s + t$. This is onto $\mathbb{Z}$, and it sends exactly the multiples of $(1, -1)$ to $0$.

What does $\delta$ add? Its image consists of what dies in $H_0(A) \oplus H_0(B)$. A point $p$ of one ring and a point $p'$ of the other go to the same class there. So $p - p'$ dies, and this is again one copy of $\mathbb{Z}$: the way *along* the tyre.

So one from the halves and one from the cut, together $\mathbb{Z}^2$. The first count, $1 + 1 - 2 = 0$, was not only wrong because of the cut. It also supposed that the two rings are independent in the halves, and they are not.

:::note
*The numbers alone are right if one counts all dimensions.* In an exact sequence of vector spaces the dimensions, with alternating signs, have the sum $0$. So the alternating sum of the numbers of holes in all dimensions is the one of $A$ plus the one of $B$ minus the one of $A \cap B$. For the tyre this gives $0 + 0 - 0 = 0$, and indeed $1 - 2 + 1 = 0$.
:::

:::pause
What does the sequence say about $H_2$ of the tyre? A tube has $H_2 = 0$.
+++
$H_2(K)$ is mapped by $\delta$ injectively to $H_1(A \cap B)$, and the image consists of what dies in the halves. The element $m r + n r'$ goes to $(m + n)(1, -1)$, so it dies exactly if $n = -m$. These are the multiples of $r - r'$. So $H_2 \cong \mathbb{Z}$. The generator is the whole surface. Its part in $A$ has the two rings as its border, with opposite signs.
:::

::drills count-again

## A way that must be made twice

The sequence can find things that one would not guess. Take [six corners][^six]: $0, 1, 2, 3, 4$ in a circle, read modulo $5$, and one more corner $c$. The triangles are
$$\lbrace c, i, i + 1 \rbrace \quad \text{and} \quad \lbrace i, i + 1, i + 3 \rbrace.$$
That makes ten triangles, and each edge lies in two of them.

[^six]: ![six]
  A disc of five triangles around $c$, and a band of five triangles. The left and the right side of the band are the same edge, between $1$ and $3$, but one of them is turned over.

The five triangles at $c$ are a disc $D$, a cone, and [a cone has no holes][^noholes]. The other five form a band $M$. It closes up after a half turn, so it is a Möbius band. Both meet in the ring $p$ with the corners $0, 1, 2, 3, 4$.

[^noholes]: A cycle $z$ is the border of the cone over it.

:::pause
Let $w$ be the round trip $0 \to 2 \to 4 \to 1 \to 3 \to 0$ in the band. Compare it with $p$. *Hint:* add the borders of the five triangles $[i, i + 1, i + 3]$.
+++
The border of $[i, i+1, i+3]$ is $[i, i+1] + [i+1, i+3] + [i+3, i]$. The first edge belongs to $p$. The other two are $[j, j + 2]$ with $j = i + 1$ and with $j = i + 3$, for $i + 5 = i$. Both are edges of $w$, in the direction of $w$. If one adds over all $i$, one gets $p$ once and $w$ twice.

So $p + 2 w$ is a border. *Up to borders the rim is minus twice the middle.*
:::

The class of $w$ generates $H_1(M) \cong \mathbb{Z}$. For each edge $[i, i+1]$ lies in only one triangle of the band, and one can use this triangle to push the edge onto the other two sides. So every cycle can be pushed onto $w$.

Now the sequence. The disc has no way around, and the common ring is in one piece. So $H_1(K)$ is what is left of $H_1(M) = \mathbb{Z}$ if the class of $p$ dies, and $p$ is $-2 w$.

:::atom top.simplicial.projective-plane | The projective plane with six corners
For this complex $H_0 \cong \mathbb{Z}$, $H_1 \cong \mathbb{Z}/2$ and $H_2 = 0$.
:::

There is a round trip on this surface that is not a border. But if one makes it *twice*, it is one. No counting of holes by a number can say this. *Homology is a group, and a group can say more than a number.* With rational numbers as coefficients the class of $w$ would disappear, since $w = \frac 12 (2 w)$ would be half a border.

:::note
*Where the surface comes from.* It is a sphere on which any two opposite points are glued. It is called the projective plane, because its points are the lines through the origin of space. The round trip $w$ comes from half a great circle, and twice $w$ from a whole one.
:::

::drills twice

::live top-simplicial/senses on=projective

:::recall guess
It is the way along the tyre. It is closed in neither half. Its trace is a difference of two points in the common part, and this is a border in each half but not in the common part.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Cut a cycle into two parts, one in each half, and take the border of one part. It lies in the common part, and its class says whether the cycle comes from the halves.
- The holes of a whole are of two kinds: those that survive from the halves, and those that the way of gluing makes.
- To compute them one needs the maps and not only the groups.
- A cycle may fail to be a border although twice this cycle is one.
:::

:::write whole-proof proof | The cycles that the halves do not know
Let $K = A \cup B$ with subcomplexes $A$ and $B$. Define the map $\delta : H_n(K) \to H_{n-1}(A \cap B)$, show that it is well defined, and prove that its kernel consists of the sums of a class from $A$ and a class from $B$.
+++ hint
Each chain of $K$ is a sum of a chain of $A$ and a chain of $B$. When are two such sums equal?
+++
Each simplex of $K$ lies in $A$ or in $B$. So a cycle $z$ can be written $z = a + b$ with $a$ in $A$ and $b$ in $B$. From $0 = \partial z = \partial a + \partial b$ we get $\partial a = - \partial b$. This chain lies in $A$ and in $B$, so in $A \cap B$, and it is a cycle. Let $\delta$ of the class of $z$ be the class of $\partial a$ in $H_{n-1}(A \cap B)$.

If $z = a' + b'$ is another choice, $a - a' = b' - b$ is a chain of $A \cap B$, and $\partial a - \partial a'$ is its border there. If $z' = z + \partial w$ and $w = u + v$ with $u$ in $A$ and $v$ in $B$, take $a' = a + \partial u$ and $b' = b + \partial v$. Then $\partial a' = \partial a$. So $\delta$ is well defined. It is a homomorphism, since one may add the choices.

If $z$ is a sum of a cycle $a$ of $A$ and a cycle $b$ of $B$, then $\delta$ gives the class of $\partial a = 0$. Conversely let $\partial a = \partial c$ with a chain $c$ of $A \cap B$. Then $z = (a - c) + (b + c)$. Here $a - c$ is a cycle of $A$. And $\partial(b + c) = - \partial a + \partial c = 0$, so $b + c$ is a cycle of $B$.
:::

## Problems

::problem x.top.simplicial.two-tubes

:::write shells proof | Spheres of every dimension
Let $S_n$ be the shell of a simplex with the corners $0, 1, \dots, n + 1$, that is, all its faces except the simplex itself, $n \ge 1$. Find its homology again, by induction, with two halves: let $A$ consist of all faces of the simplex $[0, 1, \dots, n]$, and let $B$ consist of all simplices of $S_n$ that can be enlarged by the corner $n + 1$ inside $S_n$, or contain it.

1. What are $A \cap B$, and the homology of $A$ and of $B$?
2. Show that $H_k(S_n) \cong H_{k - 1}(S_{n - 1})$ for $k \ge 2$ and $n \ge 2$.
3. Find $H_1(S_n)$ for $n \ge 2$ from the end of the sequence, and $H_n(S_n)$.
+++ hint
Both halves are cones.
+++
1. $A$ is a cone, for example with the apex $0$, and $B$ is a cone with the apex $n + 1$. So both have $H_0 \cong \mathbb{Z}$ and no other homology. The common part consists of the simplices with corners among $0, \dots, n$ that can be enlarged by $n + 1$ inside $S_n$. These are all except $[0, \dots, n]$. So $A \cap B = S_{n-1}$, the shell of $[0, \dots, n]$.
2. For $k \ge 2$ the groups $H_k$ and $H_{k-1}$ of both halves are $0$. So in the sequence $\delta : H_k(S_n) \to H_{k-1}(S_{n-1})$ stands between two zeros and is an isomorphism.
3. $H_1$ of the halves is $0$, so $\delta$ maps $H_1(S_n)$ injectively to $H_0(S_{n-1})$. For $n \ge 2$ the shell $S_{n-1}$ is in one piece. So $H_0(S_{n-1}) \cong \mathbb{Z}$, generated by a corner, and it is mapped injectively to $H_0(A) \oplus H_0(B)$. Hence the image of $\delta$ is $0$, and $H_1(S_n) = 0$. The ring $S_1$ of three edges has $H_1(S_1) \cong \mathbb{Z}$. By the second part $H_n(S_n) \cong H_{n-1}(S_{n-1}) \cong \dots \cong H_1(S_1) \cong \mathbb{Z}$.
:::
