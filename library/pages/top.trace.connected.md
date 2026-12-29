---
id: top.trace.connected
status: draft
reading:
  - id: dev.top.connected.intervals.nobody-at-a-border
    says: Two colours without a border, which parts of the line are in one piece, and what a continuous map does to them.
  - id: dev.top.connected.building.no-first-step
    says: How a connected part makes larger ones, and a connected space that no path crosses.
  - id: dev.top.nearness.homeomorphism-tests.the-same-space
    says: How one tells spaces apart by what is left when a point is taken away.
  - id: dev.ana.linearise.antiderivatives.two-altimeters
    says: Two functions with the same derivative, and why they need not differ by a constant if the space falls into pieces.
says: |-
  A space $X$ is **connected** if it is not made of two parts that are both open, both not empty, and have no point in common.

  A subset of a space is connected if it is so as a space of its own: its open sets are what the open sets of the large space
  have in common with it.
needs: 'What the *open* sets of [a space](/atom/top.limits.continuity) are, and what a *continuous* map is. On the real line and in the plane a set is open if with each of its points it contains all points near it. A set is *closed* if its complement is open. A *path* or *walk* in a space is a continuous map from an interval $0 \le t \le 1$ to it.'
techniques:
  - name: Show that the good points and the bad points are open
    says: 'To show that something holds at every point of a connected space, show three things. It holds at some point. Where it holds, it holds nearby. Where it fails, it fails nearby.'
  - atom: top.trace.test
    name: Two colours
    says: 'Colour the points red and green, so that near each point all have the same colour. If you can show that there is only one colour, the space is connected. Such a colouring is a continuous map to a space of two points in which every set is open.'
  - atom: top.trace.overlap
    name: Put it together from pieces that meet
    says: 'If two connected sets have a common point, their union is connected. For a colouring is constant on each of them, and the common point has only one colour.'
neighbours:
  same:
    items:
      - atom: top.trace.test
        name: A map to two points does not change
        says: 'Every continuous map from $X$ to the space $\lbrace 0, 1 \rbrace$, in which all sets are open, has only one value (or none, if $X$ is empty).'
      - name: Nothing is open and closed but the whole and the empty set
        says: 'If a part is open and closed, its complement is open too. So the two parts divide the space, or one of them is empty.'
  stronger:
    items:
      - atom: top.windows.components
        name: The pieces of a space
        says: 'Every space falls into largest connected parts, its *components*, and each point lies in exactly one of them. A space that is not empty is connected exactly if it has only one.'
  weaker:
    items:
      - atom: top.trace.paths
        name: A space in which one can walk everywhere
        says: 'Any two points can be joined by a path. [Such a space is connected.](/atom/top.trace.forward) [The converse is false.](/atom/top.trace.converse)'
      - atom: top.trace.intervals
        name: Intervals
        says: 'On the real line the connected sets are exactly the intervals, of every kind: with or without ends, bounded or not, single points and the empty set included. For if a number between two points of a set is missing, the points below it and the points above it are two open parts.'
  elsewhere:
    items:
      - atom: comb.graphs.graph
        name: A connected graph
        how: 'the same sentence, with “an edge between them” in place of “near”'
        says: 'Let the graph have a vertex. One cannot divide the vertices into two parts, both not empty, without an edge between the parts. This is the same as: from each vertex one can go to each other one along edges.'
      - name: A ring in which only $0$ and $1$ are their own square
        how: a translation, word for word
        says: 'Take the ring of all continuous functions $X \to \mathbb R$. If $e^2 = e$, then $e$ has only the values $0$ and $1$, and the points with the value $1$ form a part that is open and closed. So $X$ is connected exactly if $0$ and $1$ are the only such functions.'
  confused:
    items:
      - atom: top.windows.global
        name: Connected near every point
        says: 'This is another property. Two separate intervals have it and are not connected. And a space can be connected although near some point it is not.'
      - name: Parts without distance between them
        says: 'The numbers below $0$ and the numbers above $0$ come as near to each other as one likes. Still, together they are not connected.'
      - name: Two open sets that cover the space
        says: 'This is not forbidden. On the line the sets $x < 1$ and $x > 0$ do it. Only they must meet, if both are not empty.'
  next:
    items:
      - atom: ana.cont.intermediate
        name: The intermediate value theorem
        says: 'A continuous function to the real numbers on a connected space takes, with any two values, every number between them. For if $c$ is missing, the points with $f(x) < c$ and those with $f(x) > c$ are two open parts.'
      - atom: top.trace.image
        name: Continuous images
        says: 'If $X$ is connected and $f$ is continuous on $X$, then $f(X)$ is connected. So a continuous map never tears a space apart.'
---

## When does the lamp go on?

:::note
![lamp]
*Two ways to go on.* Above, there is a last moment without light, and no first one with light. Below, it is the other way round. No picture shows both, or neither.
:::

At noon the lamp is off, and at midnight it is on. In between somebody switched it on, once. Which was the last moment without light, and which the first with light?

One would like to answer: this one, and then the next. But no moment comes next after another. If there is a last moment $s$ without light, then there is light at all later moments, and none of them is the first. If there is a first moment with light, there is no last one without. Could it be that there is neither? Then around each moment there would be a little time in which the lamp does not change. At no moment would anything happen. And still the lamp would be on in the end.

This cannot be, and it is no matter of lamps. It says something about time. Suppose that around each moment the lamp does not change for a little while. Consider all moments $t$ such that the lamp is off from noon to $t$, and let $s$ be [the least upper bound](/atom/ana.line.supremum) of these moments. Around $s$ the lamp does not change for a little while, and in this while, at $s$ or before it, there is a moment of our kind. So the lamp is off during the whole of this while. If $s$ is midnight, then the lamp is off at midnight, which is false. If not, then it is off from noon to some moment after $s$, against the choice of $s$.

*What does not change near any moment does not change at all.* A space of which this is true is called connected. The state of the lamp divides the space into two parts, and “does not change nearby” says that both are open.

| The space | Connected? | Two open parts |
| --- | --- | --- |
| the time from noon to midnight, and any other interval | yes | |
| the hours of a shop that closes at noon for two hours | no | morning and afternoon |
| the fractions | no | those below $\sqrt2$ and those above |
| the line without a point | no | the two sides |
| the plane without a point | yes | |
| the plane without a line | no | the two sides |
| the matrices $\begin{pmatrix} a & b \\ c & d \end{pmatrix}$ of real numbers that have an inverse | no | $ad - bc > 0$ and $ad - bc < 0$ |
| two points, where only $\varnothing$, one of the points alone, and the whole are open | yes | |

In an interval without ends, use what we know about the lamp for the time between any two moments.

In the lines with “no” one need only name the parts. (A part need only be open in the space itself. At its last moment the morning ends, and nearby the shop has no other hours. Two matrices are near each other if their entries are, and $ad - bc$ depends continuously on them.)

In the lines with “yes” think of a *colouring*: each point is red or green, and near each point all points have its colour. We must show that there is only one colour. In the plane without a point one can walk from every point to every other, around the hole if necessary. Give each moment of the walk the colour of the place. Near each moment this colour does not change, so it does not change at all. In the last line two open parts, both not empty, would each be a single point, and one of these points alone is not open.

::drills pieces

## The move it allows

Let $U$ be an open connected set in the plane, not empty, however ragged. Can one walk inside $U$ from every point to every other one? One cannot describe the way, for one does not know $U$.

Fix a point $p$ of $U$. Call a point of $U$ *good* if one can walk to it from $p$ inside $U$, and *bad* if not.

- The point $p$ is good.
- Near a good point all points are good. For $U$ contains a small disc around it. Walk to the good point, and then straight on inside the disc.
- Near a bad point all points are bad. For $U$ contains a small disc around it. If some point of the disc were good, one could walk there, and then straight to the bad point.

So the good points form an open set, and the bad points as well. They have no common point, together they are $U$, and there is a good one. As $U$ is connected, there is no bad one.

This is the move: **show that it holds somewhere, and that near each point it holds everywhere or nowhere. Then it holds everywhere.** The third step is the one that is easily forgotten. It says that a point is good if there are good points as near to it as one likes.

:::pause
Where was it used that $U$ is open?
+++
In the second and in the third step: around each point of $U$ there is a disc that lies in $U$. Without this the statement is false. An example stands below, a curve and a wall.
:::

::drills everywhere

## Why this is the right definition

:::write right-one line
“In one piece” should mean that one can get from every point to every other. But in many spaces there are hardly any walks, and nobody has said what a step is. Can one say it with open sets only? Guess in one line.
:::

:::note
![stepping-stones]
*Stepping stones.* Each open set has a point in common with the next one. The other sets are not needed for this way.
:::

Cover the space with open sets, that is, let each point lie in at least one of them. They may be as small and as many as you like. Let each of them be a stone, and let it be allowed to step from one stone to another if they have a point in common. Can one get from every point to every other?

:::claim chains | Connected means: with every kind of stones
For a space $X$ the following are equivalent.

(a) $X$ is connected.

(b) For every family of open sets that covers $X$, and for any two points $x$ and $y$ of $X$, there are finitely many sets $U_1, \dots, U_n$ of the family with $x \in U_1$ and $y \in U_n$, such that each $U_k$ has a point in common with $U_{k + 1}$, for $1 \le k < n$.
+++
*From (a) to (b).* Fix $x$ and the family. Call a set of the family *reachable* if such a chain leads from $x$ to it. Let $A$ be the union of all reachable sets, and $B$ the union of all others. Both are open, and together they are $X$. They have no point in common: if a reachable set meets another set of the family, this one is reachable too, with one more step. And $x$ is in $A$, for some set of the family contains $x$. Since $X$ is connected, $B$ is empty. So $y$ lies in a reachable set.

*From (b) to (a).* Let $X$ be made of two open parts $A$ and $B$ without a common point, and suppose that both are not empty. Take the family that consists of $A$ and $B$ only, and points $x \in A$ and $y \in B$. A chain from $x$ to $y$ begins with $A$ and ends with $B$. So somewhere $A$ is followed by $B$. But they have no point in common.
:::

So the definition looks only at the coarsest stones, a family of two sets, and gets the answer for all families. This is why it speaks of two parts. And finitely many steps suffice, however small the stones are, though their number depends on the stones and on the two points.

:::recall right-one
This was your guess.
:::

Now change the words.

| What if one had said … | What one gets |
| --- | --- |
| “not made of two parts that are not empty and have no common point”, without “open” | only spaces with at most one point |
| “not covered by two open sets, equal or not, that are not empty”, without “no common point” | only the empty space, for $X$ and $X$ cover $X$ |
| “closed” in place of “open” | the same, for each of the two parts is the complement of the other |
| “for each division into two parts that are not empty, the parts come as near to each other as one likes”, where there is a distance | too little. The fractions satisfy it. |
| “any two points can be joined by a path” | too much, see the next lines |

:::note
![wall]
*One piece, and no way to the wall.* The curve swings infinitely often before it would arrive.
:::

Let $K$ consist of the curve $y = \sin\frac1x$ for $0 < x \le 1$ and of the wall, all points $(0, y)$ with $-1 \le y \le 1$. No path in $K$ leads from the wall to the curve. For one can walk along the wall and along the curve, and so one could also get [from $(0, 0)$ to $(1, \sin 1)$, which is impossible](/atom/top.trace.obstruction). And still $K$ is connected. For colour $K$ so that near each point the colour does not change. The curve has only one colour, since one can walk along it, and so has the wall. Near each point $(0, y)$ of the wall there are points of the curve, since $\sin\frac1x$ takes the value $y$ for numbers $x$ as small as one likes. So both have the same.

::drills words

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write equator proof | Two opposite places
At some moment each point of the equator has a temperature, and it depends continuously on the point. Show that there are two opposite points with the same temperature. Where do you use that the equator is connected?
+++ hint
Look at the difference between the temperature of a point and that of the opposite point. How does it change if you go to the other side?
+++
Let $T(x)$ be the temperature at the point $x$ and $x^*$ the opposite point. The function $g(x) = T(x) - T(x^*)$ is continuous, and $g(x^*) = -g(x)$. Suppose that $g$ is nowhere $0$. Then the points with $g > 0$ and the points with $g < 0$ form two open parts without a common point, and together they are the whole equator. If $x$ is in one of them, then $x^*$ is in the other, so both are not empty. But the equator is connected: it is the image of an interval under a continuous map. So $g(x) = 0$ for some $x$.
:::

:::write product proof | Rows and columns
Let $X$ and $Y$ be connected spaces. Show that the space $X \times Y$ of all pairs is connected. (Its open sets are the unions of sets $U \times V$ with $U$ open in $X$ and $V$ open in $Y$.) You may use that for each $y$ the map $x \mapsto (x, y)$ is continuous, and for each $x$ the map $y \mapsto (x, y)$.
+++ hint
Colour the pairs with two colours, so that near each pair the colour does not change. What do you know about one row?
+++
Let $c : X \times Y \to \lbrace 0, 1 \rbrace$ be continuous, where in $\lbrace 0, 1 \rbrace$ all sets are open. Take two pairs $(x, y)$ and $(x', y')$. The map $X \to \lbrace 0, 1 \rbrace$ that takes $u$ to $c(u, y)$ is continuous, and $X$ is connected, so it has only one value: $c(x, y) = c(x', y)$. In the same way $c(x', y) = c(x', y')$, since $Y$ is connected. So $c(x, y) = c(x', y')$. Every colouring has only one colour, and $X \times Y$ is connected.
:::

:::write line-plane proof | The line is not the plane
Show that there is no bijection between the line and the plane that is continuous in both directions.
+++ hint
Take one point away.
+++
Suppose that $f : \mathbb R \to \mathbb R^2$ is such a bijection. Take away $0$ from the line and $f(0)$ from the plane. What remains of the line is still mapped by $f$ onto what remains of the plane. The way back is continuous. The plane without a point is connected, so its image under the way back is connected as well. But this image is the line without $0$, and it is not connected.
:::
