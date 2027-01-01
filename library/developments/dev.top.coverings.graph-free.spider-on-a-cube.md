---
id: dev.top.coverings.graph-free.spider-on-a-cube
title: How many loops does a net of wires have?
status: draft
commission: the reading "what-graph-unfolds-to" of the inquiry "coverings" in docs/proposals/levels
mathematics: dev.top.coverings.graph-free.spider-on-a-cube/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes: []
---

A spider walks along the edges of a cube made of wire. It begins and ends at one corner, and it leaves a thread behind. The thread may slide along the wire, but it cannot leave it.

Going around one face is such a walk: go to a corner of the face by some way, around the face, and back by the same way. The cube has six faces.

:::write guess line | How many walks does one need?
Can every walk of the spider be put together from walks around faces? Are all six needed? Would four walks be enough, if they were chosen cleverly?
:::

## A net and a tree

A *net* consists of knots, and of wires that join knots. A wire may also begin and end at the same knot. In mathematics this is called a graph. We look at it as a space: take a point for each knot and an interval for each wire, and glue the ends of the intervals to their knots.

For the moment a *walk* in a net is a finite list of wires, each run through from one end to the other, one after the other. The list may be empty. A *tree* is a net in which from each knot to each knot, also to itself, there is exactly one walk that never turns back on a wire at once. On a tree the thread can always be pulled together: every way out is also the way back.

:::atom top.coverings.tree | On a tree no loop is caught
(a) A compact part of a net meets only finitely many wires in points that are not knots, and it contains only finitely many knots.

(b) A tree with at least one knot is simply connected.
:::

:::pause
Why does (b) follow from (a), also for a tree with infinitely many wires?
+++
The thread is compact. So it passes only finitely many knots, and it meets the inner points of only finitely many wires. Take these knots, these wires with their ends, and the ways in the tree between all these knots. This gives a *finite* tree. If the thread begins inside a wire, make its beginning a new knot. A finite tree with more than one knot has at least two knots at which only one wire ends. For a walk in a tree that never turns back at once passes no knot twice, since the part between would be a closed walk that is not empty. So there is a longest walk of this kind. Its two ends are different, and at each of them only one wire ends, for another wire would make the walk longer. So one of these two knots is not the beginning of the thread. Pull its wire together to the other end. After finitely many such steps only the beginning is left.
:::

Now choose in the net of the cube a tree that reaches all eight corners. [It needs seven wires][^tree], for each new wire reaches one new corner. The cube has twelve wires, so five are left. *These five are the ones that matter.*

[^tree]: ![cube]
  A tree with seven wires that reaches every corner of the cube, and the five wires that are left.

## Write down a letter

Give each of the five wires a name, $s_1, \dots, s_5$, and a direction. The spider writes down $s_i$ whenever it runs along the $i$-th wire forwards, and $s_i^{-1}$ when it runs backwards. On the tree it writes nothing. If it turns back at once on one of the five wires, it writes a letter and then its inverse. Cross out such neighbours, until there are none. *So each walk gives [a word][^word] that cannot be shortened.*

[^word]: Such words form a group, the *free group*: write one after the other, and cross out neighbours that are inverse to each other. [That the result does not depend on the order of crossing out](/atom/grp.free.reduced-words) needs a proof.

::live top-coverings/spider

For each word there is a walk: for $s_i$ go in the tree to the beginning of this wire, along the wire, and back in the tree.

:::pause
If two walks from the corner $v$ to itself give the same word, why can their threads be deformed into each other?
+++
First cross out in each walk. If a letter and its inverse are neighbours, the way between them in the tree is closed, and it can be pulled together. Then the wire is run through forwards and at once backwards, and this can be pulled together too. At the end both walks write the same letters. Before the first letter, between two letters and after the last one the spider moves in the tree. There any two ways with the same ends can be deformed into each other with fixed ends. So both threads can be deformed into each other.
:::

The other direction is the hard one. *Could the threads of two different words still be deformed into each other, in some way that no crossing out describes?*

## The net unfolds to a tree

Here [unfolding](/read/dev.top.coverings.universal.map-of-walks) helps. Take a copy of the tree for *each* reduced word $g$. From the copy of $g$ let the wire $s_i$ lead to the copy of $g s_i$. This gives a new net, and [it lies evenly over the old one][^fourfold].

[^fourfold]: ![fourfold]
  Two rings that touch have one knot and two wires $a$ and $b$. The tree in the net is only the knot. The unfolded net has a knot for each word, and four wires end at each.

:::pause
Why is the new net a tree?
+++
It is connected, since one can write every word letter by letter. Suppose that a walk in it that is not empty returns to its beginning without ever turning back at once. If it stays in one copy of the tree, this is impossible, for in a tree only the empty walk does this. Otherwise it reads the letters of a word that leads from $g$ to $g$. So this word is $1$, and somewhere two neighbouring letters are inverse to each other. Between them the walk is in one copy of the tree and comes back to the same knot. As it never turns back at once, it has not moved. So it runs along a wire and at once back, a contradiction.
:::

The unfolded net is a tree, so it is simply connected. The free group moves it by multiplying the words *from the left*, and every small piece is moved off itself. By [the theorem on spaces of orbits](/read/dev.top.sheets.rotations.belt) the group of loops of the net is the free group.

:::atom top.coverings.graph-free | The loops of a net
Let a connected net with a knot $v$ be given, and in it a tree that reaches all knots. For each wire $s$ outside the tree let $\gamma_s$ be the loop from $v$ in the tree to the beginning of $s$, along $s$, and back in the tree. Then the group of loops at $v$ is free, and the classes of the $\gamma_s$ are a free basis.

If the net has finitely many wires and knots, the number of these loops is, with the numbers of wires and of knots,
$$\text{wires} - \text{knots} + 1.$$
:::

For the cube this is $12 - 8 + 1 = 5$.

## Five faces, and never four

A free group on five letters [cannot be generated by four elements](/atom/grp.free.free-group-needs-rank-generators). So *four walks are never enough*, however cleverly they are chosen.

And the faces? Leave out one face, and turn the cube so that it is on top. For the tree take the four vertical wires and three wires of the bottom. Outside the tree lie the fourth wire $b$ of the bottom, and the four wires $t_1, \dots, t_4$ of the top. Let $t_4$ be the one above $b$.

:::pause
Which words belong to the walks around the bottom and around the four sides?
+++
Go to each face from $v$ in the tree, and back by the same way. The bottom gives $b$ or $b^{-1}$. Three of the sides give one letter $t_i$ or its inverse. The fourth side contains $t_4$ and $b$, so it gives a word with these two letters. From the bottom one gets $b$, then from the fourth side $t_4$, and the other three directly. *So the walks around any five faces are enough, if one goes to them in this tree.* 
With other ways to the faces five such walks may fail. For example, go once around $\gamma_{t_2}$ before you go to the first side, and once around $\gamma_{t_1}$ before you go to the second side, and come back the same way each time. For the other three keep the ways in the tree. Now send $\gamma_{t_1}$ to the exchange of $1$ and $2$, $\gamma_{t_2}$ to the exchange of $2$ and $3$, and the other three loops to the shuffle that does nothing. The walks around the first and the second side both go to the exchange of $1$ and $3$, and the other three do nothing. So from these five walks one gets only two shuffles of three things, but from all walks one gets all six.
:::

With the ways in the tree the walk around the sixth face is put together from the others. On the surface of the cube one could simply pull it over the other faces.

:::recall guess
This was your guess. Five are needed, and any five faces will do, if one chooses good ways to them.
:::

::drills count-loops

## Subgroups of free groups

Now something comes for nothing. Let $F$ be a free group on some letters. It is the group of loops of a net with one knot and a ring for each letter. The unfolded net is a tree that $F$ moves. *Let $H$ be any subgroup of $F$. It moves the same tree*, and it also moves every small piece off itself. So $H$ is the group of loops of the tree modulo $H$. But a tree modulo $H$ is a net again, and it is connected. So its group of loops is free.

:::atom grp.free.nielsen-schreier | The theorem of Nielsen and Schreier
Every subgroup of a free group is free.
:::

:::pause
Let $F$ be free on $n$ letters and let $H$ have the index $k$, both finite. How many letters does $H$ need?
+++
The net for $H$ lies with $k$ sheets over the net with one knot and $n$ wires. So it has $k$ knots and $kn$ wires. The number is $kn - k + 1 = k(n - 1) + 1$. *For $n \ge 2$ a proper subgroup of finite index needs more letters than the whole group.*
:::

For example [the net with three knots][^pair], in which $a$ exchanges $1$ and $2$ and $b$ exchanges $2$ and $3$, has six wires. So its group of loops is free on $6 - 3 + 1 = 4$ letters.

[^pair]: ![row]
  Three knots over one. A tree has two wires, and four are left.

::drills nets-and-subgroups

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- In a connected net choose a tree that reaches all knots. Each wire that is left gives one loop, and these loops generate all others.
- Between these loops there is no relation. The reason is that the net unfolds to a tree.
- Their number is wires less knots plus one, for a finite connected net with at least one knot.
- A cube of wire has five independent loops. The walks around any five faces are enough, if one goes to them in a suitable tree, and four walks never are.
- A subgroup of a free group moves the same tree. So it is the group of loops of a net, and it is free.
:::

## Problems

:::write cube-walks proof | A spider on the edges of a cube
(a) Show that there are five loops at the corner $v$ such that every loop at $v$ is homotopic to a product of these five and their reverses, and such that no product in which a loop never stands next to its own reverse is homotopic to standing still, except the empty product.

(b) Show that four loops are never enough to get every loop.

(c) Choose five of the six faces. Show that one can choose for each of the five a walk from $v$ to one of its corners such that the five loops that go this way, once around the face, and the same way back generate all loops.
+++ hint
For (c), take the face that was not chosen as the top.
+++
(a) The cube has $8$ corners and $12$ edges. A tree that reaches all corners has $7$ edges, and $5$ are left. By the theorem the loops $\gamma_s$ for these five edges are a free basis of the group of loops at $v$. This is what (a) says.

(b) A free group with a basis of five elements is not generated by four.

(c) Turn the cube so that the face that was not chosen is on top. Let the tree consist of the four vertical edges and three edges of the bottom. Outside it lie the fourth edge $b$ of the bottom and the edges $t_1, t_2, t_3, t_4$ of the top, with $t_4$ above $b$. For each chosen face go in the tree from $v$ to one of its corners. The class of the loop is the product of the classes that belong to the edges outside the tree, in the order in which one passes them. For the bottom this is $[\gamma_b]$ or its inverse. For the side with $t_i$, $i \le 3$, it is $[\gamma_{t_i}]$ or its inverse. For the side with $t_4$ it is a product of $[\gamma_{t_4}]^{\pm 1}$ and $[\gamma_b]^{\pm 1}$. From these one gets first $[\gamma_b]$, then $[\gamma_{t_4}]$, and the other three. So all five basis elements are generated.
:::

:::write commuting-nets proof | Nets whose loops commute
Every net in this problem has at least one knot.

(a) Find all finite connected nets whose group of loops is commutative, by a condition on the numbers of wires and knots. Describe what they look like.

(b) A finite connected net has the group of loops $\mathbb Z$. Show that it contains exactly one ring, that is, one closed walk that is not empty, never turns back at once and passes no knot twice, except that it ends where it begins. Walks that differ only in beginning and direction count as one.

(c) Show that the plane without two points is not homeomorphic to any space whose group of loops is that of a finite connected net with as many wires as knots.
+++ hint
When is a free group commutative?
+++
(a) A free group on two or more letters is not commutative, for $st \ne ts$ as reduced words. A free group on no letter has one element, and on one letter it is $\mathbb Z$. So the condition is: *wires less knots is $-1$ or $0$.* In the first case the net is a tree. In the second case it is a tree with one more wire.

(b) Take a tree in the net that reaches all knots. Exactly one wire $s$ is left. The ends of $s$ are joined by exactly one walk in the tree that never turns back, and it passes no knot twice. Together with $s$ it is a ring. (If $s$ begins and ends at one knot, $s$ alone is the ring.) Conversely a ring cannot lie in the tree, so it passes $s$. It passes $s$ only once, for it passes no knot twice. The rest of the ring is the walk in the tree between the ends of $s$, and there is only one.

(c) Such a net has the group $\mathbb Z$, which is commutative. The group of the plane without two points [is not commutative](/read/dev.top.turns.two-nails.picture-on-two-nails). Homeomorphic spaces that are path connected have isomorphic groups of loops.
:::

:::write memory proof | From memory
Show that every subgroup of a free group is free. You may use that the free group on a set $B$ moves the net of words, which is a tree, such that every point has a neighbourhood that all elements except $1$ move off itself. You may also use the theorems on spaces of orbits and on the loops of a net.
+++ hint
What does the subgroup do with the same tree?
+++
Let $F$ be free on $B$, and let $\Gamma$ be the net with a knot for each $g \in F$ and a wire from $g$ to $gb$ for all $g \in F$ and $b \in B$. $F$ moves it by multiplication from the left. It is a tree, so it is simply connected.

Let $H$ be a subgroup of $F$. It moves $\Gamma$ too, and a neighbourhood that all elements of $F$ except $1$ move off itself is good for $H$. So by the theorem on spaces of orbits $H$ is isomorphic to the group of loops of $\Gamma / H$. This space is a net: its knots are the cosets $Hg$, and its wires lead from $Hg$ to $Hgb$. No wire is folded, for an element that carries a wire to itself keeps its direction and so fixes its beginning, and only $1$ does this. The net is connected, as an image of a connected net. So by the theorem on nets its group of loops is free, and $H$ is free.
:::
