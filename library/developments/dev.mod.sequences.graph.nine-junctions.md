---
id: dev.mod.sequences.graph.nine-junctions
title: What is left over if a sequence is not exact?
status: draft
commission: the reading "what-is-left-over" of the inquiry "sequences" in docs/proposals/levels (lane algebra of docs/commissions/first-readings)
checks: dev.mod.sequences.graph.nine-junctions/checks/
mathematics: dev.mod.sequences.graph.nine-junctions/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

A network of wires has nine junctions and twelve wires. It looks like [a window with four panes][^grid]. In each wire a current may flow, in one direction or the other. There is just one rule: at a junction nothing may pile up. As much flows in as flows out.

You may choose the current in some wires as you like. The rule then decides about the others.

[^grid]: ![grid]
  Nine junctions, twelve wires, four panes.

:::write guess line
In how many wires can you choose the current freely, before all the others are decided? Guess a number, and say how you found it.
:::

## Write it as a map

Begin with something smaller, [a triangle][^triangle]. The junctions are $1, 2, 3$. The wires are $a$ from $1$ to $2$, $b$ from $2$ to $3$, and $c$ from $1$ to $3$. The direction of a wire is only an agreement: a current $-5$ in $a$ flows from $2$ to $1$.

[^triangle]: ![triangle]
  Three wires with directions.

Let $x$, $y$, $z$ be the currents in $a$, $b$, $c$. We collect them in one sum, $xa + yb + zc$, an element of a vector space with the basis $a, b, c$. What piles up is a sum too, $p \cdot [1] + q \cdot [2] + r \cdot [3]$, in a space with the basis $[1], [2], [3]$.

A current $1$ in the wire $a$ takes something away at $1$ and brings it to $2$. So we say $d(a) = [2] - [1]$, and in the same way $d(b) = [3] - [2]$ and $d(c) = [3] - [1]$. This gives a linear map $d$ from currents to what piles up.

:::pause
Which currents does $d$ kill in the triangle?
+++
$d(xa + yb + zc) = -(x + z) [1] + (x - y) [2] + (y + z) [3]$. It is $0$ exactly when $y = x$ and $z = -x$. So the currents are $x(a + b - c)$: along $a$, along $b$, and back against $c$. One can choose one number.
:::

So the question is about the kernel of $d$. And the image? In the triangle everything that is brought to one junction is taken away at another. So $[2] - [1]$ arrives, but $[1]$ alone does not. Here too something remains: not everything can pile up.

## Arrives and dies, but not exactly

We write $\{\text{currents}\}$ for the vector space with the wires as basis, and $\{\text{junctions}\}$ for the one with the junctions as basis. For every network give each wire a direction, and let $d$ of a wire be its end minus its beginning. For $0 \to \{\text{currents}\} \xrightarrow{d} \{\text{junctions}\} \to 0$ two arrows in a row always give $0$. But for the triangle the sequence is not [exact][^exact]: at both places more dies than arrives. How much more? One should not only say "it is not exact", but say what is left over.

[^exact]: A sequence of linear maps is *exact* at a place if what arrives there is exactly what the next map sends to $0$. [More about exactness](/read/dev.mod.sequences.ends.twice-on-four-hours).

:::atom mod.sequences.complex | Complexes and homology
A *complex* is a sequence of [modules][^module] and linear maps
$$\dots \to C_2 \xrightarrow{d_2} C_1 \xrightarrow{d_1} C_0 \to \dots$$
in which any two maps in a row give $0$. So at each place the image lies in the kernel.

The *homology* at $C_n$ is the quotient $H_n = \ker d_n / d_{n+1}(C_{n+1})$.
:::

[^module]: Here one may think of vector spaces. A module is the same with coefficients from a ring. [More about modules](/read/dev.mod.first.action.what-a-ring-does)

:::aloud
$\ker d_n / d_{n+1}(C_{n+1})$ | what d n kills, modulo what arrives by d n plus one
$H_1$ | H one
:::

The homology has only the element $0$ exactly if the sequence is exact at this place. Otherwise it is a module of its own, and one can ask which. *Homology is what dies, where two elements count as the same if they differ by something that has arrived.*

For a network there are two of them. At the currents nothing arrives, so $H_1$ is the kernel of $d$: the currents without piling up. At the junctions everything dies, so $H_0$ consists of the classes of $\{\text{junctions}\}$ modulo what $d$ brings.

:::pause
Two junctions $v$ and $w$ are joined by a wire. What can you say about the classes of $[v]$ and $[w]$ in $H_0$? And if one can only go from $v$ to $w$ along several wires?
+++
$[w] - [v]$ or its negative is $d$ of the wire, so the two classes are equal. Along several wires one goes step by step, and the classes are equal again. *Two junctions in the same piece of the network are the same in $H_0$.*
:::

::drills complex

## Count

We calculate with coefficients in a field, for example with real numbers. The *pieces* of a network are the largest parts within which one can go along wires, in either direction, from each junction to each other one.

:::atom mod.sequences.graph | Pieces and loops
Let a network have $V$ junctions, $E$ wires and $c$ pieces, all finite in number.

- Choose one junction from each piece. Their classes are a basis of $H_0$. So $\dim H_0 = c$.
- $\dim H_1 = E - V + c$.
- $H_1$ has only the element $0$ exactly if the network has no *loop*, that is, no closed walk with at least one wire that uses no wire twice.
:::

*Why are the chosen classes independent?* Send each junction to its piece. This gives a linear map from the space of the junctions to a space with one basis element for each piece. It kills $d(e)$ for each wire $e$, since both ends lie in the same piece. So it is a map on the classes in $H_0$, and it sends the chosen ones to a basis. And they generate $H_0$, since each junction has the same class as the chosen one in its piece.

*Why is $H_1$ zero exactly if there is no loop?* Send a current $1$ round a loop. It piles up nowhere and is not $0$. Conversely, take a current that is not $0$ and piles up nowhere. Walk along wires that carry current. Where such a wire arrives, it cannot be the only one with current, so one can always go on by another wire. (If a wire leads from a junction to itself, it is already a loop.) As there are only finitely many junctions, one comes to one of them for the second time, and there a loop is closed.

:::pause
Prove the formula for $\dim H_1$. You know $\dim H_0 = c$, and for each linear map the dimension of the start is the dimension of the kernel plus the dimension of the image.
+++
The space of the currents has the dimension $E$. So $E = \dim \ker d + \dim(\text{image})$. The quotient $H_0$ of the junctions by the image has the dimension $V - \dim(\text{image})$, and this is $c$. So the image has the dimension $V - c$, and $\dim H_1 = E - (V - c)$.
:::

:::recall guess
For the window $12 - 9 + 1 = 4$. One can choose four currents.
:::

Four, and there are four panes. This is no accident. For each pane let a current $1$ [go round it][^round], for all four in the same sense. These four currents are independent, for each contains a wire at the border that belongs to no other pane. So they form a basis: *every current that piles up nowhere is a combination of four whirls.* And the walk round the whole window? It is the sum of all four. In each wire inside, two whirls flow against each other and cancel.

::live mod-seq/whirls

[^round]: ![round]
  The four whirls. The red arrows show the sense, the same for all. In the four wires inside, neighbours flow against each other.

But no pane is needed for the formula. It holds for networks that cannot be drawn in the plane.

::drills count

::live mod-seq/network

## Which wires may one choose?

Not any four. If you choose all wires at one junction, the rule may already be broken. How does one find four good ones?

Remove wires, one after the other, as long as the network stays in one piece. In the end no loop is left, for from a loop one could still take a wire. What is left is a [tree](/read/dev.comb.graphs.trees.hold-together). It is in one piece and has $H_1 = 0$, so by the formula it has $V - 1 = 8$ wires, and four have been removed. *In the removed wires one can choose freely.*

:::pause
Why do the removed wires decide everything else? Suppose that two currents without piling up agree in all four of them. Look at the difference.
+++
The difference also piles up nowhere, and it is $0$ in the removed wires. So it is a current in the tree alone. A tree has no loop, so by the theorem its $H_1$ has only the element $0$. So the difference is $0$. This shows that a current is known from its four values. And the map that reads these four values goes from a space of dimension $4$ to a space of dimension $4$ and kills only $0$. So it is surjective: all values occur.
:::

Kirchhoff [calculated electric networks in this way](https://doi.org/10.1002/andp.18471481202) in 1847. That nothing piles up is one of his two rules. The other one, on voltages, then determines the free currents, if one knows the batteries and the resistances of the wires, and no resistance is $0$. He counted independent loops long before topologists spoke of homology.

::drills tree

::live mod-seq/choose-wires

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- In a complex two arrows in a row give zero. What arrives dies, but more may die.
- The homology is the kernel modulo the image. It has only the element $0$ exactly where the sequence is exact.
- For a network $H_0$ counts the pieces, and $H_1$ is the space of the currents that pile up nowhere.
- $\dim H_1 = E - V + c$.
- Choose the currents in the wires that one can remove until each piece is a tree. They decide all the others.
:::

:::write whole-proof proof | The number of free currents, from memory
A network has $V$ junctions and $E$ wires and is in one piece. Let $d$ send each wire to its end minus its beginning, with real coefficients. Prove that the kernel of $d$ has the dimension $E - V + 1$. Prove also what you need about the image of $d$.
+++ hint
Show that a sum of junctions arrives exactly when its coefficients add up to $0$.
+++
Let $\sigma$ send a sum of junctions to the sum of its coefficients. This is a linear map onto $\mathbb{R}$, so its kernel has the dimension $V - 1$. (The network has at least one junction.)

$\sigma(d(e)) = 1 - 1 = 0$ for each wire $e$. So the image of $d$ lies in the kernel of $\sigma$. Conversely, let $v$ be a fixed junction. For each junction $w$ there is a walk from $v$ to $w$. Add its wires, with a minus sign where one goes against the direction. Then $d$ of this sum is $[w] - [v]$, since all junctions in between cancel. If the coefficients $p_w$ add up to $0$, then $\sum p_w [w] = \sum p_w ([w] - [v])$. So this arrives.

So the image has the dimension $V - 1$, and the kernel has the dimension $E - (V - 1)$.
:::

## Problems

:::write cube proof | Put in the faces
A cube has $8$ corners, $12$ edges and $6$ faces. Let $C_0$, $C_1$, $C_2$ be the real vector spaces with the corners, the edges and the faces as bases. The edges have directions, and $d_1$ is end minus beginning. For a face choose a sense of going round it, and let $d_2$ of the face be the sum of its four edges, with a minus sign where one goes against the direction.

1. Why is this a complex?
2. Choose for all six faces the sense that is anticlockwise if one looks at the face from outside. Show that $d_2$ kills the sum of all faces. Show that it kills only the multiples of this sum.
3. Calculate the dimensions of $H_0$, $H_1$ and $H_2$.
4. Take away one face. What changes?
+++ hint
In the second part look at an edge. Two faces meet there. In which direction does each of them pass it?
+++
1. $d_1(d_2(\text{face}))$ is the sum of end minus beginning on a closed walk, and this is $0$.
2. Two faces that meet at an edge pass it in opposite directions. So in the sum of all faces every edge cancels. Now let $d_2(\sum p_i F_i) = 0$. At the edge between two faces $F_i$ and $F_j$ the coefficient is $\pm(p_i - p_j)$, so $p_i = p_j$. From each face one can go to each other one over edges, so all $p_i$ are equal.
3. $\dim H_2 = 1$ by the second part, since nothing arrives at $C_2$. So the image of $d_2$ has the dimension $6 - 1 = 5$. The kernel of $d_1$ has the dimension $12 - 8 + 1 = 5$. So $H_1$ has the dimension $0$, and $\dim H_0 = 1$. Every loop on the cube is made of faces.
4. Now $d_2$ kills only $0$: the coefficients must be equal again, for the five faces still hang together, but at an edge of the missing face there is only one of them, so they are $0$. So $H_2$ becomes $0$, and the image still has the dimension $5$. $H_1$ stays $0$, and $H_0$ still has the dimension $1$. The walk round the hole is no new loop: it is also the border of the five other faces together.
:::

:::write alternating proof | What the counting knows
Let $0 \to C_n \to C_{n-1} \to \dots \to C_1 \to C_0 \to 0$ be a complex of vector spaces of finite dimension.

1. Show that $\dim C_0 - \dim C_1 + \dim C_2 - \dots$ is equal to $\dim H_0 - \dim H_1 + \dim H_2 - \dots$
2. What does this say if the complex is exact?
3. A surface like that of the cube is divided in another way into faces, edges and corners. Suppose that $H_0$, $H_1$, $H_2$ still have the dimensions $1, 0, 1$. What do you get for the number of corners minus edges plus faces? Test it with a tetrahedron and with a pyramid over a square.
+++ hint
Let $z_i$ be the dimension of the kernel at $C_i$ and $b_i$ the dimension of what arrives there. Write $\dim C_i$ and $\dim H_i$ with these numbers.
+++
1. Let $z_i = \dim \ker d_i$, and let $b_i$ be the dimension of the image of $d_{i+1}$ in $C_i$. Then $\dim H_i = z_i - b_i$. And $\dim C_i = z_i + b_{i-1}$, with $b_{-1} = 0$ and $b_n = 0$. In the alternating sum of the $\dim C_i$ the number $b_{i-1}$ has the sign of $i$, which is opposite to the sign of $i - 1$. So the sum is the alternating sum of the $z_i - b_i$.
2. The alternating sum of the dimensions is $0$.
3. $1 - 0 + 1 = 2$. For the tetrahedron $4 - 6 + 4 = 2$, for the pyramid $5 - 8 + 5 = 2$. This is Euler's formula.
:::
