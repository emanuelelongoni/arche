---
id: dev.grp.actions.orbit-counting.colourings
title: How many necklaces, bracelets and coloured cubes are there?
status: draft
commission: colourings in docs/proposals/levels/designs/orbit-counting.yaml
purpose: >-
  For a reader who can count orbits by averaging fixed points: how the cycles of a symmetry tell how many colourings
  it leaves unchanged, and how one counts necklaces, bracelets and coloured cubes from this without drawing them.
mathematics: dev.grp.actions.orbit-counting.colourings/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes:
  - {atom: grp.actions.orbit-counting, capability: apply}
  - {atom: grp.actions.free-action, capability: read}
  - {atom: grp.foundations.order-of-power, capability: apply}
  - {atom: grp.foundations.elements-of-order-d-in-cyclic, capability: apply}
---

Write the numbers from $1$ to $6$ on the faces of a cube, each number once. How many different dice can you make? Two dice are the same if one can be turned so that it looks like the other.

There are $6! = 720$ ways to write the numbers on a cube that is held fixed. And a cube can be turned in $24$ ways: each of the $6$ faces can come to the top, and then each of $4$ faces to the front. All these turns make a numbered cube look different. So each die has been counted $24$ times, and there are $720/24 = 30$ dice.

Now paint the faces of a cube black or white. There are $2^6 = 64$ ways to do it on a fixed cube.

:::pause
Are there $64/24$ kinds of painted cubes? What is different now?
+++
$64/24$ is not even a whole number. A painted cube can look the same after a turn. The white cube does so after every turn. So not every kind has been counted $24$ times.
:::

So we have to look at what each turn leaves unchanged.

:::write guess short | A guess
How many kinds of cubes with black and white faces are there? Try to list some of them, by the number of black faces. And which turns, apart from the identity, do you expect to leave the most colourings unchanged?
:::

## What a symmetry leaves unchanged

Let a finite group $G$ act on a finite set $X$, for instance on the faces of a cube. A *colouring* of $X$ gives each point one of $k$ colours. Not every colour has to be used. If $g$ moves the points, it takes the colours with it: the new colour of the point $g \cdot x$ is the old colour of $x$. So $G$ acts on the colourings too. Two colourings are the same up to symmetry if they lie in one orbit.

The number of orbits is the average, over all $g$ in $G$, of the number of colourings that $g$ leaves unchanged. So we need this number for each $g$.

:::pause
Six beads lie on a ring, numbered $0$ to $5$. Turn the ring by two places. Which colourings look the same afterwards?
+++
Each bead must have the colour of the bead two places before it. If one goes on from bead to bead in this way, one comes back after three steps. So beads $0$, $2$, $4$ must have one colour, and beads $1$, $3$, $5$ must have one colour. With $k$ colours there are $k^2$ such colourings.
:::

A permutation divides the points into [*cycles*](/read/dev.grp.permutations.cycle-decomposition.eight-shuffles). A point that does not move is a cycle by itself. Let $c(g)$ be the number of cycles of $g$ on $X$, all of them counted.

:::atom grp.actions.colouring-count | One colour for each cycle
Let a finite group $G$ act on a finite set $X$, and let there be $k$ colours.

1. An element $g$ leaves a colouring unchanged exactly when each cycle of $g$ has a single colour. So $g$ leaves $k^{c(g)}$ colourings unchanged.
2. The number of colourings up to symmetry is
$$\frac{1}{|G|} \sum_{g \in G} k^{c(g)} .$$
:::

:::aloud
$k^{c(g)}$ | k to the c of g
:::

:::atom grp.actions.colouring-count.proof-fixed-means-constant-on-cycles | Follow the cycle
The colouring is unchanged exactly when $g \cdot x$ has the same colour as $x$, for each point $x$. Then also $g^2 \cdot x$ has this colour, and so on through the whole cycle. Conversely, if each cycle has a single colour, then $x$ and $g \cdot x$ have the same one, since they lie in the same cycle.

So one chooses a colour for each cycle, and the choices do not depend on each other. That makes $k^{c(g)}$ colourings. The second part is the average.
:::

So for the total number it matters only [how many cycles][^cycles] each symmetry has.

[^cycles]: ![cycles]
  A ring of six beads, turned by one, two and three places. In each ring, dots of one kind form a cycle. A line without arrows joins two beads that change places.

::drills cycles

The number of colourings up to symmetry is a polynomial in $k$. Its highest power is $k^n$, if $X$ has $n$ points, and it comes from the elements that move no point.

## Necklaces

A *necklace* is a ring of $n$ beads, where we count two as the same if one can be turned into the other. It may not be turned over. The group consists of the $n$ turns. Give the beads the numbers $0, 1, \ldots, n - 1$ modulo $n$. The turn by $j$ places sends bead $i$ to bead $i + j$.

:::pause
There are twelve beads. How many cycles has the turn by $8$ places, and how long are they?
+++
From $0$ one goes to $8$, to $16$, which is $4$ modulo $12$, and then to $12$, which is $0$. So this cycle has three beads. From every other bead it is the same, only shifted. So there are $12/3 = 4$ cycles.
:::

In general all cycles of a turn are equally long, and the length is the order $d$ of the turn. So there are $n/d$ cycles. And how many of the $n$ turns have the order $d$? The turns form a cyclic group. For each divisor $d$ of $n$ it has $\varphi(d)$ elements of order $d$: the turns by $\frac nd \cdot a$ places, where $1 \le a \le d$ and $a$ has no common divisor with $d$ except $1$. Here $\varphi(d)$ is Euler's function, the number of integers from $1$ to $d$ that have no common divisor with $d$ except $1$.

:::atom grp.actions.necklace-count | The number of necklaces
The number of necklaces with $n$ beads in $k$ colours is

$$N(n, k) = \frac{1}{n} \sum_{d \mid n} \varphi(d)\, k^{n/d},$$

where $d$ runs through the positive divisors of $n$. If $n = p$ is a prime, this is $\frac{k^p - k}{p} + k$.
:::

:::aloud
$\sum_{d \mid n}$ | the sum over all d that divide n
$\varphi(d)$ | phi of d
:::

:::atom grp.actions.necklace-count.proof-cycles-of-a-rotation | Sort the turns by their order
The turn by $j$ places has some order $d$. Applied again and again to bead $i$, it gives $i$, $i + j$, $i + 2j$, and so on. This comes back to $i$ for the first time when the multiple of $j$ is $0$ modulo $n$, that is, after $d$ steps. This does not depend on $i$. So all cycles have length $d$, there are $n/d$ of them, and the turn leaves $k^{n/d}$ colourings unchanged. There are $\varphi(d)$ turns of order $d$. Now take the average.

If $n = p$ is a prime, the divisors are $1$ and $p$, and the sum is $k^p + (p - 1)k$.
:::

For six beads in two colours one gets

$$\frac{1}{6}\left(1 \cdot 2^6 + 1 \cdot 2^3 + 2 \cdot 2^2 + 2 \cdot 2^1\right) = \frac{84}{6} = 14 .$$

::drills necklaces

::live grp-actions/necklace

The formula for a prime says something else on the side. The number of necklaces is a whole number. So $p$ divides $k^p - k$ for every prime $p$ and every positive integer $k$. This is Fermat's little theorem, and we have proved it with beads.

## Bracelets

A *bracelet* may be turned over as well. If one turns the ring over about a line in its plane, the beads move as under the reflection in this line. Let $n \ge 3$. The group now consists of the $n$ turns and $n$ reflections.

A reflection exchanges beads in pairs and may leave some where they are. So its cycles have length $2$ or $1$, and we only have to know how many beads stay.

:::pause
How many beads can lie on the axis of a reflection? Distinguish whether $n$ is odd or even.
+++
If $n$ is odd, each axis goes through one bead and passes between two beads on the other side. So one bead stays. If $n$ is even, half of the axes go through two opposite beads, and the other half go between the beads. So two beads stay, or none.
:::

So [the parity of $n$ decides][^mirrors]. For odd $n$ each reflection has $1 + \frac{n - 1}{2} = \frac{n + 1}{2}$ cycles. For even $n$ half of them have $2 + \frac{n - 2}{2} = \frac{n}{2} + 1$ cycles, and the others have $\frac{n}{2}$. The turns leave $n \cdot N(n, k)$ colourings unchanged, all together. Add what the reflections leave unchanged, and divide by $2n$.

:::atom grp.actions.bracelet-count | The number of bracelets
Let $n \ge 3$. The number of bracelets with $n$ beads in $k$ colours is

$$\begin{cases} \frac12 N(n, k) + \frac12 k^{(n+1)/2} & \text{if } n \text{ is odd}, \\[1ex] \frac12 N(n, k) + \frac14 \left(k^{n/2} + k^{n/2 + 1}\right) & \text{if } n \text{ is even}. \end{cases}$$
:::

Here is what this gives for two colours:

| beads | $3$ | $4$ | $5$ | $6$ |
|---|---|---|---|---|
| necklaces | $4$ | $6$ | $8$ | $14$ |
| bracelets | $4$ | $6$ | $8$ | $13$ |

With two colours and three, four or five beads the two numbers agree. So there each necklace can be carried to its mirror image by a turn. With six beads in two colours there is one pair of necklaces that are [mirror images of each other][^mirror], and no turn carries one to the other.

[^mirror]: ![mirror]
  Two necklaces with six beads that make only one bracelet.

[^mirrors]: ![mirrors]
  Rings with five and six beads and an axis for each kind of reflection. The light beads stay, and the number below counts them. The thin lines join beads that are exchanged.

:::pause
How can one see in the picture that no turn carries the left ring to the right one?
+++
Go round clockwise, and count the white beads between one black bead and the next. On the left one meets the numbers $0$, $1$, $2$ in this order, again and again. On the right one meets $0$, $2$, $1$. A turn changes where one begins. It does not change the order round the ring.
:::

::drills bracelets

::live grp-actions/necklace show=mirror

## Cubes

Back to the painted cube. The $24$ turns are sorted by [their axes][^axes].

[^axes]: ![axes]
  Three kinds of axes: through the middles of two opposite faces, through two opposite corners, and through the middles of two opposite edges.

There are three axes through faces. Round each of them one can make two quarter turns and one half turn. There are four axes through corners, with two turns by a third each. And there are six axes through edges, with one half turn each. With the identity this makes $1 + 6 + 3 + 8 + 6 = 24$.

:::pause
How many cycles has each kind of turn on the six faces? Take a box in your hand.
+++
A quarter turn leaves two faces where they are and carries the other four round: $3$ cycles. The half turn about the same axis leaves two faces and exchanges the others in pairs: $4$ cycles. A turn about an axis through corners carries the three faces at each of the two corners round: $2$ cycles. A half turn about an axis through edges leaves no face where it is. It exchanges them in pairs: $3$ cycles.
:::

In the same way one finds the cycles on the corners and on the edges. A quarter turn carries the corners round in two cycles of four, and the edges in three. A third turn leaves two corners where they are and carries the others round in two cycles of three. A half turn leaves no corner where it is, whatever its axis, so it exchanges the eight corners in four pairs. The last three columns of the table give the number of cycles.

| turns | how many | faces | corners | edges |
|---|---|---|---|---|
| identity | $1$ | $6$ | $8$ | $12$ |
| quarter turns | $6$ | $3$ | $2$ | $3$ |
| half turns, face axes | $3$ | $4$ | $4$ | $6$ |
| third turns | $8$ | $2$ | $4$ | $4$ |
| half turns, edge axes | $6$ | $3$ | $4$ | $7$ |

:::atom grp.actions.cube-colourings | Colouring a cube
Up to turning, the numbers of colourings of a cube in $k$ colours are

- $\frac{1}{24}\left(k^6 + 3k^4 + 12k^3 + 8k^2\right)$ for its faces,
- $\frac{1}{24}\left(k^8 + 17k^4 + 6k^2\right)$ for its corners,
- $\frac{1}{24}\left(k^{12} + 6k^7 + 3k^6 + 8k^4 + 6k^3\right)$ for its edges.
:::

:::atom grp.actions.cube-colourings.proof-sort-the-rotations-by-axis | Read the columns
Each column of the table gives one sum. For the faces it is $k^6 + 6k^3 + 3k^4 + 8k^2 + 6k^3$. Divide by $24$.

The entries for the edges, for instance, are found like this. A half turn about an axis through two edges leaves these two where they are and exchanges the other ten in pairs. So it has $2 + 5 = 7$ cycles. A turn about an axis through corners has order $3$ and leaves no edge where it is. So it has $12/3 = 4$ cycles.
:::

:::atom grp.actions.eg-cube-numbers | In numbers
With two colours there are $(64 + 48 + 96 + 32)/24 = 10$ ways to paint the faces, $23$ ways to paint the corners, and $218$ ways to paint the edges. With three colours there are $57$ ways to paint the faces.
:::

:::pause
Can you find the ten by hand? Sort them by the number of black faces.
+++
For $0, 1, 2, 3, 4, 5, 6$ black faces there are $1, 1, 2, 2, 2, 1, 1$ kinds. Two black faces are next to each other or opposite. Three either meet at a corner, or two of them are opposite and the third lies between. For four, look at the two white faces.
:::

:::recall guess
How many of the ten did you find? The number of faces that move does not decide. A quarter turn and a half turn about the same axis both move four faces. But the quarter turn has three cycles, and the half turn has four, so it leaves more colourings unchanged.
:::

:::note
![nets]
The ten cubes, unfolded. The number counts the black faces.
:::

::drills solids

And the dice? They fit in as well.

:::atom grp.actions.distinct-colourings | All colours different
Let a finite group $G$ act on a set $X$ with $n$ points, and suppose that only the identity of $G$ leaves every point where it is. Let $k \ge n$. The colourings that give different colours to different points fall into

$$\frac{k(k - 1) \cdots (k - n + 1)}{|G|}$$

orbits.
:::

For the first point there are $k$ colours to choose from, for the next $k - 1$, and so on. This gives the numerator. If all colours are different, a symmetry that moves some point changes the colouring. So only the identity leaves such a colouring unchanged, each orbit has $|G|$ members, and one may simply divide. For the die this gives $720/24 = 30$. If some other symmetry leaves a thing unchanged, simple division gives too little: the identity alone already contributes the number of all things to the sum.

::drills plain-division

## How many with two black beads?

We have fourteen necklaces with six beads in two colours. How many of them have exactly two black beads?

One could begin again and count only the colourings with two black beads. But there is a way to get all the numbers at once. Write $b$ for black and $w$ for white, and describe a colouring by a product: $b^2w^4$ means two black and four white beads. If we expand $(b + w)^6$, each of the $64$ colourings gives one term.

Now let $g$ be a symmetry. A cycle of length $i$ that has a single colour contributes $b^i$ or $w^i$. So for such a cycle we write the factor $b^i + w^i$, instead of the number $2$.

:::atom grp.actions.polya-enumeration | Pólya's count
Let a finite group $G$ act on a finite set $X$, and let there be the colours $1, \ldots, k$ with the variables $y_1, \ldots, y_k$. For each $g$ in $G$ take the product of the factors $y_1^i + \cdots + y_k^i$, one for each cycle of $g$, where $i$ is its length. The average of these products over $G$ is a polynomial. The coefficient of $y_1^{m_1} \cdots y_k^{m_k}$ in it is the number of colourings up to symmetry that use colour $j$ exactly $m_j$ times, for each $j$.
:::

The reason is the same as before. A symmetry does not change how often each colour is used. So one may take the average only over the colourings with the given numbers $m_1, \ldots, m_k$. And how many of these does $g$ leave unchanged? One chooses a colour for each cycle. To expand the product for $g$, one also chooses from each factor one term $y_j^i$, which stands for the colour $j$ on this cycle of length $i$. The choices that use each colour $j$ exactly $m_j$ times give the term $y_1^{m_1} \cdots y_k^{m_k}$. So their number is its coefficient.

If one puts $1$ for every variable, each factor becomes $k$, and we are back at the first count.

:::atom grp.actions.eg-six-bead-inventory | Six beads, sorted by black beads
The identity has six cycles of length $1$. The turn by three places has three cycles of length $2$. The turns by two and by four places have two cycles of length $3$, and those by one and by five places have one cycle of length $6$. So the polynomial is

$$\begin{aligned} \tfrac16 \big( &(b + w)^6 + (b^2 + w^2)^3 \\ &+ 2(b^3 + w^3)^2 + 2(b^6 + w^6) \big) . \end{aligned}$$

The term $b^2w^4$ occurs $15$ times in the first power and $3$ times in the second, and not in the others. So there are $18/6 = 3$ necklaces with two black beads. The numbers for $0, 1, \ldots, 6$ black beads are $1, 1, 3, 4, 3, 1, 1$, and their sum is $14$.
:::

:::pause
Check the number $4$ for three black beads with the polynomial. Then describe the four necklaces.
+++
The term $b^3w^3$ occurs $20$ times in $(b + w)^6$. It does not occur in the second power, for there all exponents are even. Nor does it occur in $b^6 + w^6$. In $(b^3 + w^3)^2$ it occurs $2$ times, and this square has the factor $2$. So there are $(20 + 4)/6 = 4$. The white beads between the black ones are $0, 0, 3$ or $1, 1, 1$ or $0, 1, 2$ or $0, 2, 1$ in number, going round clockwise. The last two are the mirror images that we have met.
:::

::drills inventory

## What to take with you

- To count things up to symmetry, ask of each symmetry what it leaves unchanged.
- A symmetry leaves a colouring unchanged exactly when each of its cycles has a single colour. So count its cycles, and do not forget the points that stay.
- One may simply divide by the number of symmetries exactly when only the identity leaves any of the things unchanged that are counted.
- If you want to know more than the total number, replace the number $k$ by a sum of powers of variables, with one variable for each colour.

:::write whole-proof proof | Colourings, with nothing in front of you
Let a finite group $G$ act on a finite set $X$, and let there be $k$ colours. Prove that the number of colourings up to symmetry is $\frac{1}{|G|} \sum_{g \in G} k^{c(g)}$, where $c(g)$ is the number of cycles of $g$ on $X$. You may use that the number of orbits is the average number of things that stay unchanged.
+++ hint
Let $g$ leave a colouring unchanged. What do you know about the colours of $x$, $g \cdot x$, $g^2 \cdot x$ and so on?
+++
The group acts on the colourings, and we want the number of orbits. So it is enough to show that $g$ leaves exactly $k^{c(g)}$ colourings unchanged.

The element $g$ gives the point $g \cdot x$ the old colour of $x$. So the colouring is unchanged exactly when $g \cdot x$ and $x$ have the same colour, for every $x$. Then all points $x, g \cdot x, g^2 \cdot x, \ldots$ of a cycle have one colour. Conversely, if each cycle has one colour, then $x$ and $g \cdot x$ have the same colour, since they lie in one cycle.

So the unchanged colourings arise by choosing one of $k$ colours for each of the $c(g)$ cycles, where a point that does not move is also a cycle. That makes $k^{c(g)}$.
:::

## Problems

In the second problem two colourings are the same if a turn of the cube carries one to the other. Its part (c) is our first question, and it helps with part (d). In the last problem the beads are black or white. For six beads you know the answer already. The problem asks you to look, to guess and then to prove. A *gap* is the number of white beads between a black bead and the next black one.

::problem x.grp.actions.colourings.09

::problem x.grp.actions.colourings.07

::problem x.grp.actions.colourings.14

::problem x.grp.actions.colourings.15
