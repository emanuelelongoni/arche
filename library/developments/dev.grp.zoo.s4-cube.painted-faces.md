---
id: dev.grp.zoo.s4-cube.painted-faces
title: What does one lose by watching only the axes of a cube?
status: draft
commission: the reading "what-cube-show" of the inquiry "larger-specimens" in docs/proposals/levels
mathematics: dev.grp.zoo.s4-cube.painted-faces/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

Take a wooden cube and paint it with three colours, opposite faces alike: one pair red, one pair green, one pair blue. Put it on the table, draw a line round its bottom face, and look away. Somebody picks it up, turns it, and puts it down so that its bottom face fills the drawn square exactly. Now you look again.

If the colours have changed places, the cube has been turned. If every colour is where it was, has nothing happened?

Now rub off the paint. Instead mark the four *long diagonals*, each of which joins two opposite corners. Give both ends of a diagonal the same colour, and use four colours. Again somebody turns the cube while you look away.

:::write guess line
What do you know about the turn in the first case, and what in the second?
:::

## Three axes

We only count the start and the end, not the way between. Then the cube has $24$ *turns*, if one counts the one that moves nothing. Any of the six faces can come to the top, and then there are four positions.

The painted pairs of faces belong to three axes, the lines through the middles of opposite faces. Give the cube a half turn about the upright axis. The front face goes to the back and the left one to the right. *All colours are as before.*

::live grp-solids/cube

:::pause
Which turns leave every colour in its place?
+++
Such a turn carries each of the three axes to itself. If it leaves the direction of an axis alone, it is a turn about this axis, by $0°$ or $180°$, since a quarter turn exchanges the other two axes. If it reverses all three directions, it is the map $x \mapsto -x$, and this is no turn. So there are four such turns: the identity and one half turn about each axis.
:::

Let $V$ be the set of these four. For each turn $g$ let $\varphi(g)$ be the permutation of the three axes that it makes. This is a homomorphism, because first $h$ and then $g$ gives first $\varphi(h)$ and then $\varphi(g)$. Its kernel is $V$. So [two turns make the same permutation of the axes](/read/dev.grp.homs.first-isomorphism.dividing-out-the-kernel) exactly if they lie in the same coset of $V$. There are $\frac{24}4 = 6$ cosets, and three axes have six permutations. *So every arrangement of the colours occurs, and each comes from exactly four turns.*

:::atom grp.linear.false-cube-rotations-faithful-on-face-pairs | Three pairs of faces are not enough
"The rotations of the cube act faithfully on the three pairs of opposite faces."

No. Each half turn about an axis through the middles of two faces carries every pair of opposite faces to itself.
:::

Whoever looks at the colours loses a factor of four, and always the same one.

::drills axes

## Four diagonals

A turn carries opposite corners to opposite corners. So it permutes the four long diagonals. Can it hide here, too?

Put the middle of the cube at $0$ and its corners at $(\pm1, \pm1, \pm1)$. The four diagonals are the pairs $\pm u_1, \dots, \pm u_4$ with
$$\begin{aligned} u_1 &= (1,1,1), & u_2 &= (-1,1,1), \\ u_3 &= (1,-1,1), & u_4 &= (1,1,-1) . \end{aligned}$$

:::write faithful proof | Nothing hides
Let $g$ be a turn of the cube that carries every long diagonal to itself. Show that $g$ is the identity.
+++ hint
$g$ is a linear map. What can $gu_i$ be?
+++ hint
$u_2 + u_3 + u_4 = u_1$. Apply $g$ to this equation.
+++
For each $i$ the corner $gu_i$ is $u_i$ or $-u_i$. So $gu_i = \varepsilon_i u_i$ with $\varepsilon_i = \pm1$. The signs could be different. But $u_2 + u_3 + u_4 = u_1$, and $g$ is linear. So
$$\varepsilon_2 u_2 + \varepsilon_3 u_3 + \varepsilon_4 u_4 = \varepsilon_1 u_1 = \varepsilon_1 u_2 + \varepsilon_1 u_3 + \varepsilon_1 u_4 .$$
The vectors $u_2, u_3, u_4$ are linearly independent. So all signs are equal to $\varepsilon_1$, and $g$ is the identity or $x \mapsto -x$. The second map is no turn, for its determinant is $-1$.
:::

So different turns make different permutations of the diagonals. There are $24$ turns, and there are $4! = 24$ permutations. *So each permutation comes from exactly one turn.*

:::atom grp.zoo.s4-cube | The cube and four things
Send each turn of a cube to the permutation of the four long diagonals that it makes. This is an isomorphism onto $S_4$.
:::

This is a strong statement. Colour the ends of the diagonals, name any arrangement of the four colours, and there is a way to turn the cube so that it shows this arrangement. There is only one.

What do [the turns look like as permutations][^five]?

| turn | how many | diagonals | example |
|---|---|---|---|
| none | $1$ | all stay | $e$ |
| quarter turn, axis through two faces | $6$ | a cycle of four | $(1\,2\,4\,3)$ |
| half turn, axis through two faces | $3$ | two exchanges | $(1\,4)(2\,3)$ |
| third of a turn about a long diagonal | $8$ | a cycle of three | $(2\,3\,4)$ |
| half turn, axis through the middles of two edges | $6$ | one exchange | $(1\,2)$ |

[^five]: ![five]
  An axis of each kind: through two faces, along a diagonal, through the middles of two edges.

There are two kinds of half turns, three and six. In the table of $S_4$ one can tell them apart, for the three are squares of other elements, and the six are not.

::drills diagonals

## Pairs of pairs

The four diagonals know everything, so they must also know what the three axes do. How do they tell it?

Four things can be split into two pairs in three ways:
$$12\,|\,34, \qquad 13\,|\,24, \qquad 14\,|\,23 .$$

:::write pairs proof | Three ways and three axes
Show that each axis through the middles of two faces belongs to one of the three splittings, such that a turn carries an axis to another one exactly if it carries its splitting to the other splitting.
+++ hint
What does the half turn about an axis do to the four diagonals?
+++
The half turn $h$ about an axis exchanges the diagonals in two pairs. With the numbers above, the half turn about the first coordinate axis is $(1\,2)(3\,4)$, about the second $(1\,3)(2\,4)$, about the third $(1\,4)(2\,3)$. So the three axes belong to the three splittings.

If $h$ is the half turn about the axis $a$ and $g$ is any turn, then $ghg^{-1}$ is the half turn about $ga$. If $h$ exchanges the diagonals $i$ and $j$, then $ghg^{-1}$ exchanges $gi$ and $gj$. So the splitting of $ga$ is the one that $g$ makes from the splitting of $a$.
:::

So we have found a homomorphism from the permutations of *four* things to the permutations of *three* things. Every permutation of the three splittings occurs, because every permutation of the three axes does.

:::atom grp.zoo.s4-quotient-by-v4 | From four things to three
Let $S_4$ permute the three splittings of $\lbrace 1, 2, 3, 4 \rbrace$ into two pairs. This gives a homomorphism onto $S_3$, and its kernel is $V = \lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$. If one point is held fixed, the six permutations of the other three go to the six permutations of the splittings, one to each.
:::

The second part speaks of six turns that lose nothing. On the cube they are the turns that keep one long diagonal: three about the diagonal, and three half turns that reverse it. *If you know that the cube was turned in one of these six ways, then the painted faces tell you which.* And every turn is, in exactly one way, one of these six after one of the four in $V$.

:::atom grp.permutations.klein-four-in-s4 | The four that hide
$V$ is a normal subgroup of $S_4$. The product of two different elements of $V$, both other than $e$, is the third one, and for any two points $i$ and $j$ exactly one element of $V$ carries $i$ to $j$.
:::

## Everything inside the cube

A *mark* on the cube gives a subgroup: the turns that keep the mark. This is a good way to see subgroups. Here are all thirty, sorted by [what they keep][^marks].

[^marks]: ![marks]
  Five marks: an axis through two faces, a long diagonal, an axis through two edges, the three axes through faces, of which each is to be kept by itself, and one of the two tetrahedra.

| elements | how many | which turns |
|---|---|---|
| $1$ | $1$ | the identity |
| $2$ | $3 + 6$ | one half turn, of the first or the second kind |
| $3$ | $4$ | about a long diagonal |
| $4$ | $3$ | about an axis through two faces |
| $4$ | $1$ | $V$: those that keep each of the three axes through faces |
| $4$ | $3$ | those that keep an axis through the middles of two edges |
| $6$ | $4$ | those that keep a long diagonal |
| $8$ | $3$ | those that keep an axis through two faces |
| $12$ | $1$ | those that keep a tetrahedron |
| $24$ | $1$ | all |

The tetrahedron has its corners at four corners of the cube, of which no two are joined by an edge. The other four corners form a second one. Let the corners of the cube be $(\pm1,\pm1,\pm1)$. The four with $xyz = 1$ are the corners of one tetrahedron, and the four with $xyz = -1$ those of the other. A turn permutes the coordinates and changes some signs, so it multiplies $xyz$ by the same sign at all eight corners. So it keeps both tetrahedra or exchanges them, and the quarter turn $(x,y,z) \mapsto (-y,x,z)$ exchanges them. So the turns that keep one of them are half of all turns. The group of the cube has a half, while [the group of the tetrahedron has none](/read/dev.grp.zoo.a4-tetrahedron.half-a-group).

:::atom grp.zoo.s4-subgroups | The thirty subgroups
$S_4$ has exactly $30$ subgroups. There are $1, 9, 4, 7, 4, 3, 1, 1$ with $1, 2, 3, 4, 6, 8, 12, 24$ elements.
:::

The list hides a trap. In two of its lines there are groups that consist of the identity and three half turns.

:::pause no
In each of these groups any two half turns commute, and the product of two different ones is the third. As groups they are isomorphic. So $V$ is normal, and the others are normal as well?
+++
No. Take the axis through $(0,1,1)$ and $(0,-1,-1)$, the middles of two opposite edges. The half turn about it is $(x,y,z) \mapsto (-x,z,y)$. It exchanges the diagonals $1$ and $2$ and keeps the other two. The turns that keep it are the identity, the half turn about it, the half turn about another such axis at a right angle to it, and one half turn about an axis through two faces. As permutations of the diagonals these are $e, (1\,2), (3\,4), (1\,2)(3\,4)$. A turn that carries the marked axis to that of $(1\,3)$ carries this group to $\lbrace e, (1\,3), (2\,4), (1\,3)(2\,4) \rbrace$, and that is another group. $V$ contains *all* half turns of the first kind, and so every turn keeps it. Being normal depends on how a subgroup lies in the group and not only on its own table.
:::

The normal subgroups are few.

:::atom grp.zoo.s4-normal-series | The normal subgroups
The normal subgroups of $S_4$ are $\lbrace e \rbrace$, $V$, $A_4$ and $S_4$. Each contains the one before it, and the quotients have $4$, $3$ and $2$ elements.
:::

::drills groups

:::recall guess
The painted faces leave four possibilities, and all colours in their places can mean one of three half turns. The coloured diagonals tell the turn exactly.
:::

## What to take with you

- The turns of a cube are the $24$ permutations of its four long diagonals.
- On the three axes through faces they make all six permutations, each four times. What gets lost is the group $V$ of the identity and the three half turns about these axes.
- Four things can be split into two pairs in three ways. This is where the map from $S_4$ to $S_3$ comes from.
- To see a subgroup, look for a mark and take the turns that keep it.
- Two subgroups can have the same table and lie in the group in different ways.

## Problems

:::write what-can-hide proof | How much can be lost
You mark some things on a cube, so that every turn carries marks to marks, and you watch only how the marks change places. The turns that leave every mark in its place are lost.

Show without the theorem on normal subgroups: exactly $1$, $4$, $12$ or $24$ turns are lost.
+++ hint
The lost turns form a normal subgroup. What does this say about the five lines of the table of turns?
+++ hint
The kinds have $1, 6, 3, 8, 6$ elements. Which sums that contain the $1$ divide $24$? For each number that remains, find marks.
+++
The lost turns form the kernel of a homomorphism. So they are a normal subgroup $N$, and with a turn $h$ it contains all $ghg^{-1}$. In the table the turns of one line are conjugate to each other, because conjugacy in $S_4$ is [decided by the lengths of the cycles](/read/dev.grp.permutations.conjugacy-is-cycle-type.other-names). So $N$ consists of the identity and some whole lines with $6$, $3$, $8$ and $6$ elements.

The number of elements of $N$ divides $24$. If a line with six elements is in $N$, there are at least $7$, so $8$, $12$ or $24$. From $1 + 6$ and some of $3, 8, 6$ one gets $7, 10, 13, 15, 16, 18, 21, 24$. Only $24$ is possible. Without the lines with six elements one gets $1, 4, 9, 12$, and $9$ does not divide $24$. So $1$, $4$, $12$ and $24$ remain.

All four occur: with the four diagonals, with the three axes through faces, with the two tetrahedra, and with one mark in the middle of the cube.
:::

:::write four-letters proof | Four letters
The genes of living beings are written with four letters, $A$, $C$, $G$, $T$. In the double strand, as it should be, $A$ is opposite $T$, and $C$ opposite $G$. We look only at mistakes in copying that put one letter in the place of another one. We sort them into three sorts. The first exchanges $A$ with $G$ or $C$ with $T$, the second $A$ with $T$ or $C$ with $G$, and the third $A$ with $C$ or $G$ with $T$.

(a) Which three splittings into pairs occur here?

(b) How many permutations of the four letters keep the splitting $AT\,|\,CG$ of the double strand, where the two pairs may also change places? How many carry each of the three sorts of mistakes to itself?

(c) Motoo Kimura proposed in 1981 to calculate as follows. In a certain time each letter stays as it is with the probability $p$, and it is changed by a mistake of the first, second or third sort with the probabilities $a$, $b$, $c$, where $p + a + b + c = 1$. After that, a second time follows, with other numbers $p', a', b', c'$. What happens to the letter in the second time is independent of what happened in the first. Show that both times together are again described by four such numbers, and that the order of the two times does not matter.
+++ hint
In (c), each sort of mistake is one permutation of the four letters. Which group do the three form with $e$?
+++
(a) All three: $AG\,|\,CT$, $AT\,|\,CG$, $AC\,|\,GT$.

(b) The permutations that keep one splitting correspond to the turns of the cube that keep one axis. There are $8$. Those that keep all three splittings form $V$. There are $4$.

(c) A mistake of the first sort is the permutation $v_1 = (A\,G)(C\,T)$, the others are $v_2 = (A\,T)(C\,G)$ and $v_3 = (A\,C)(G\,T)$. With $e$ they form the group $V$. In the first time one of the four permutations happens, with the probabilities $p, a, b, c$, in the second one with $p', a', b', c'$, and independently of the first. So the probability of a pair is the product of the two. If $v$ happens first and then $w$, the result is $wv$, and it is again in $V$. So both times together are described by four probabilities. For example, the result is $v_1$ if the pair is $(e, v_1)$, $(v_1, e)$, $(v_2, v_3)$ or $(v_3, v_2)$, so its probability is $pa' + ap' + bc' + cb'$. This does not change if the two times are exchanged, and the same holds for the other three. The reason is that $V$ is commutative.
:::

In the last problem number the pairings as above: $\pi_1 = 12\,|\,34$, $\pi_2 = 13\,|\,24$ and $\pi_3 = 14\,|\,23$.

::problem x.grp.permutations.s4-and-a4.06
