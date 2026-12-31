---
id: dev.grp.zoo.a5-icosahedron.five-colours
title: Can one watch less of an icosahedron and still see a group?
status: draft
commission: the reading "what-icosahedron-show" of the inquiry "larger-specimens" in docs/proposals/levels
mathematics: dev.grp.zoo.a5-icosahedron.five-colours/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

A regular icosahedron has $20$ triangles, $12$ corners and $30$ edges. Join the middle of each edge to the middle of the opposite edge. This gives fifteen axes. *They can be sorted into five triples, such that the three axes of a triple are at right angles to each other*, and there is only one way to do it.

Colour the triples with five colours, and then turn the solid so that it covers its old place. The colours change places. Five colours can be arranged in $120$ ways.

:::write guess line
How many of the $120$ arrangements can one get by turning? And if you see the arrangement, do you know the turn?
:::

[^triple]: ![triple]
  One triple of axes, and the cube that belongs to it. Its eight corners are the middles of eight of the twenty triangles.

## Sixty turns

Where do the triples come from? With $\varphi = \frac{1 + \sqrt5}2$ the twelve corners of a regular icosahedron are
$$(0, \pm1, \pm\varphi), \qquad (\pm1, \pm\varphi, 0), \qquad (\pm\varphi, 0, \pm1) .$$
The corners $(0, 1, \varphi)$ and $(0, -1, \varphi)$ are the ends of an edge. Its middle is $(0, 0, \varphi)$, so the third coordinate axis is one of the fifteen. The other two are among them as well. This is [one triple][^triple].

*There is no other choice.* Which of the fifteen axes are at right angles to the third coordinate axis? Those that belong to an edge whose middle has the height $0$. The heights of the two ends of such an edge have the sum $0$. The corners have the heights $0$, $\pm1$ and $\pm\varphi$, and an edge has the length $2$. Two corners with height $0$ that form an edge are $(\pm1, \varphi, 0)$ or $(\pm1, -\varphi, 0)$, and they give the second axis. The heights $1$ and $-1$ give $(\varphi, 0, \pm1)$ or $(-\varphi, 0, \pm1)$, and so the first axis. And corners with the heights $\varphi$ and $-\varphi$ are too far apart. So exactly two of the axes are at right angles to the third one, and they are at right angles to each other. A turn can carry each edge to each other edge, so the same holds for every axis. Hence each axis lies in exactly one triple. The turns carry our triple to all five.

Any corner can come to the top, and then there are five positions. So there are $12 \cdot 5 = 60$ turns, with the identity. They are of these kinds.

| turn | axes | how many |
|---|---|---|
| none | | $1$ |
| half turn | through the middles of two edges | $15$ |
| by $120°$ | through the middles of two triangles | $10 \cdot 2 = 20$ |
| by $72°$ | through two corners | $6 \cdot 2 = 12$ |
| by $144°$ | through two corners | $6 \cdot 2 = 12$ |

:::pause
Do these really are all?
+++
$1 + 15 + 20 + 12 + 12 = 60$. So nothing is missing.
:::

:::write one-kind proof | Each line is one class
Show that any two turns in the same line of the table are conjugate, and that turns in different lines are not. You may use that turns carry each corner to each other corner, each edge to each other edge, and each triangle to each other triangle.
+++ hint
Let $t$ be the turn by the angle $\alpha$, anticlockwise if one looks from outside at the point $p$. What is $gtg^{-1}$?
+++ hint
A clockwise turn at $p$ is an anticlockwise turn at the opposite point. Is this of the same sort as $p$?
+++
Let $t$ be the turn by $\alpha$ that goes anticlockwise, seen from outside at the point $p$. Then $gtg^{-1}$ is the turn by $\alpha$ that goes anticlockwise at $gp$. So conjugate turns have the same angle, and different lines are not conjugate.

Now take the turns by $72°$. Each is anticlockwise at one of the two ends of its axis, and both ends are corners. So these twelve turns belong to the twelve corners, one to each. Since $g$ can carry each corner to each other one, they are all conjugate. The same holds for $144°$, and for the twenty turns by $120°$ with the middles of the twenty triangles. A half turn belongs to two opposite edges, so the fifteen half turns belong to the fifteen pairs of opposite edges. Since $g$ can carry each edge to each other one, it can carry each pair to each other one, and the half turns are conjugate as well.
:::

For the tetrahedron [the turns by a third were of two kinds](/read/dev.grp.zoo.a4-tetrahedron.half-a-group), because its axes have a corner at one end only.

::drills kinds

## Nothing in between

Suppose that somebody watches something on the solid: colours, corners, pairs of triangles, whatever the turns move about among themselves. The things can be told apart, and one sees where each of them goes. Some turns may leave every single one in its place. These hidden turns form a normal subgroup $N$. How large can it be?

With a turn, $N$ contains its whole class. So the number of its elements is $1$ plus some of the numbers $15, 20, 12, 12$. And it divides $60$.

::live grp-solids/sums

:::write sums proof | Try all sums
Show that $N$ has $1$ or $60$ elements.
+++ hint
Which divisors of $60$ are larger than $12$? Is there anything to test below that?
+++
If $N$ contains more than the identity, it contains a class of at least $12$ turns, so it has at least $13$ elements. The divisors of $60$ from $13$ on are $15$, $20$, $30$ and $60$. We would have to write $14$, $19$ or $29$ as a sum of some of the numbers $12, 12, 15, 20$, each used once. The sums below $30$ are $12, 15, 20, 24, 27$. None of them fits. So $N$ has $60$ elements.
:::

A group with more than one element that has only these two normal subgroups is called *simple*.

:::atom grp.zoo.a5-normal-subgroups | The group is simple
The only normal subgroups of $A_5$ are $\lbrace e \rbrace$ and $A_5$. So every homomorphism from $A_5$ to a group is injective, or it sends everything to the identity.
:::

*Let the turns of an icosahedron permute some things that can be told apart. Then the permutation of all of them tells the turn, or no turn moves any of them.* The cube is different. If one watches its three axes, [three turns besides the identity stay hidden](/read/dev.grp.zoo.s4-cube.painted-faces).

What does the same test say about the tetrahedron? Its classes have $1, 3, 4, 4$ elements, and $1 + 3 = 4$ divides $12$. There really is a normal subgroup with four elements. But a sum that fits proves nothing by itself. It only says where to look.

::drills sums

## The five colours again

Now the question from the beginning answers itself.

:::write colours proof | Sixty even arrangements
(a) Show that no two different turns give the same arrangement of the five colours.

(b) Show that all arrangements that occur are even permutations of the colours.
+++ hint
For (a): is there a turn that moves some triple?
+++ hint
For (b): send each turn to the sign of its permutation. What is the kernel?
+++
(a) The turns that leave every colour in its place form a normal subgroup. It is not everything, since the turns carry the triple of the coordinate axes to the other triples. So it consists of the identity alone. If $g$ and $h$ give the same arrangement, then $h^{-1}g$ leaves all colours in place, and $g = h$.

(b) Send each turn to the sign of its permutation. This is a homomorphism to $\lbrace 1, -1 \rbrace$. It is not injective, because $60 > 2$. So its kernel is a normal subgroup with more than one element, and this is the whole group. So everything goes to $1$.
:::

There are $60$ even permutations of five things. So all of them occur.

:::atom grp.zoo.a5-icosahedron | The icosahedron and five things
The turns of a regular icosahedron permute its five triples of axes at right angles. This is an isomorphism from the group of turns onto $A_5$.
:::

The argument in (b) is worth a second look. We did not compute a single sign. It was enough that the group is simple and has more than two elements.

:::pause no
With reflections the icosahedron has $120$ symmetries, and there are $120$ permutations of five things. So the reflections give the odd arrangements?
+++
No. The map $x \mapsto -x$ carries each axis to itself, so it leaves all five colours in their places. Each symmetry is a turn, or a turn followed by this map. *So a symmetry with a reflection gives an even arrangement, too. Each even arrangement comes from exactly two symmetries, and the odd ones do not occur.* The group of all $120$ symmetries is not isomorphic to $S_5$. In it $x \mapsto -x$ commutes with everything, and in $S_5$ only $e$ does. For if $s$ commutes with the exchange $(i\,j)$, it carries the pair $\lbrace i, j \rbrace$ to itself. If it commutes with $(i\,k)$ too, it carries $\lbrace i, k \rbrace$ to itself, and so it leaves $i$ alone. This holds for each $i$.
:::

## Missing subgroups

Lagrange's theorem allows subgroups with $15$, $20$ or $30$ elements. For the tetrahedron [we looked at squares](/read/dev.grp.zoo.a4-tetrahedron.half-a-group). Here something stronger is at hand.

:::write missing proof | Too few places to go
Show that $A_5$ has no subgroup with $15$, $20$ or $30$ elements.
+++ hint
If $H$ is such a subgroup, what does the group [move](/read/dev.grp.actions.coset-action.every-transitive-action)?
+++
The group moves the cosets of $H$ by $g \cdot aH = gaH$. There are $4$, $3$ or $2$ of them, so there are at most $24$ permutations of them. So the homomorphism to these permutations is not injective, and by the theorem it sends every element to the identity. But an element $g$ that is not in $H$ carries the coset $H$ to $gH \ne H$. This is a contradiction.
:::

:::atom grp.zoo.a5-missing-subgroup-orders | Three divisors without a subgroup
$A_5$ has no subgroup with $15$, $20$ or $30$ elements, although these numbers divide $60$.
:::

So a subgroup other than the whole group has at most $12$ elements. Choose a colour. The turns that keep this colour form such a subgroup, with $\frac{60}5 = 12$ elements. They carry a triple of axes to itself, but they may permute its three axes. *They are the turns of a tetrahedron.* For the triple of the coordinate axes they are the maps that permute the coordinates in a cycle, or not at all, and change an even number of signs. These are $3 \cdot 4 = 12$ turns, they carry the set of the twelve corners to itself, and they also keep the regular tetrahedron with the corners $(\pm1, \pm1, \pm1)$ with product $1$. If one chooses an axis through two opposite corners, $\frac{60}6 = 10$ turns carry this axis to itself. If one chooses an axis through the middles of two opposite triangles, $\frac{60}{10} = 6$ turns do. *Every subgroup other than the whole group [lies in one of these three sorts](/atom/grp.zoo.a5-subgroups).*

::drills missing

## A symmetry that no motion shows

A turn by $72°$ and one by $144°$ about the same axis are not conjugate, although both have order five.

:::atom grp.zoo.false-five-cycles-form-one-class-in-a5 | Are all cycles of five alike?
"The $24$ cycles of five form one conjugacy class of $A_5$."

No. They form two classes with twelve elements each. If $x$ is a cycle of five, then $x$ is conjugate to $x^{-1}$ and not to $x^2$. That there is more than one class one also sees from the numbers, because $24$ does not divide $60$, and [the size of a class divides the order of the group](/read/dev.grp.actions.class-equation.conjugating-itself).
:::

The rest can be seen without the solid, too. Let $x = (1\,2\,3\,4\,5)$. A permutation that commutes with $x$ is known as soon as one knows where it sends $1$. So there are only five, and these are the powers of $x$. All are even, so the class of $x$ in $A_5$ has $\frac{60}5 = 12$ elements. The even permutation $(2\,5)(3\,4)$ carries $x$ to $x^{-1}$ by conjugation. And $(2\,3\,5\,4)$ carries $x$ to $x^2$. Every other permutation that does this is $(2\,3\,5\,4)$ after a power of $x$, and so it is odd.

But is there really a difference between the two kinds, if one only knows the table of the group and not the angles? Exchange two of the five colours *on paper*. That is, take the odd permutation $s = (1\,2)$ and replace every permutation $g$ by $sgs^{-1}$. This is a symmetry of the group $A_5$. And it exchanges [the two classes](/atom/grp.zoo.a5-classes). For let $x$ be a cycle of five, and let $t$ be an odd permutation with $txt^{-1} = x^2$. Then $st^{-1}$ is even, and it carries $x^2$ to $sxs^{-1}$ by conjugation. So $sxs^{-1}$ lies in the class of $x^2$, and not in that of $x$.

:::atom grp.zoo.a5-automorphisms | All symmetries of the group
Every automorphism of $A_5$ has the form $g \mapsto sgs^{-1}$ with exactly one $s \in S_5$. If $s$ is even, it is a conjugation from inside.
:::

For the tetrahedron, too, there was a symmetry that no turn gives. There it was a mirror. Here a mirror does not help. *A motion $m$ of space that carries the solid to itself changes $g$ into $mgm^{-1}$, and this turns by the same angle, with or without a mirror.* So no motion of the icosahedron can carry the turns by $72°$ to those by $144°$. The table of the group has a symmetry that the solid does not show.

The angle belongs to the solid and not to the group. Whoever knows only the group can say that there are two kinds of elements of order five, but not which is which.

:::recall guess
Sixty of the $120$ arrangements occur, namely the even ones, and each comes from exactly one turn.
:::

## What to take with you

- The sixty turns of the icosahedron are the even permutations of five triples of axes.
- In a finite group a normal subgroup is a union of classes, one of them that of the identity, and its order divides the order of the group. For $1, 15, 20, 12, 12$ only the identity alone or the whole group is left.
- If a simple group permutes some things, then different elements make different permutations, or nothing moves at all. So $A_5$ has no subgroup of index $2$, $3$ or $4$, and however it moves finitely many things, it makes only even permutations.
- With reflections one gets $120$ symmetries, but not $S_5$.
- Turns by $72°$ and $144°$ are different in space. An automorphism of the group exchanges the two classes.

## Problems

:::write how-many-things proof | Which numbers of things?
Let $A_5$ act on a set of $n$ things.

(a) Show: if $n \le 4$, nothing moves.

(b) Show: an orbit with fewer than ten things has $1$, $5$ or $6$ things.

(c) For which $n$ is there an action of $A_5$ on $n \ge 1$ things in which no thing stays in its place under the whole group?
+++ hint
The number of things in an orbit divides $60$.
+++ hint
For (c) put together orbits with $5$ and with $6$ things. Which orbits with $10$ or more things can there be, and do they give new numbers?
+++
(a) The action is a homomorphism to the permutations of $n$ things, and there are at most $24$. So it is not injective, and it sends everything to the identity.

(b) The number of things in an orbit divides $60$, so $7$, $8$ and $9$ are excluded. The group also acts on the orbit alone, and with $2$, $3$ or $4$ things nothing would move, by (a). But then the orbit would have only one thing. So $1$, $5$ and $6$ remain. All three occur: the middle of the solid is an orbit with one thing, the five colours are one with five, and the six axes through corners one with six.

(c) The orbits must have more than one thing. So their sizes are divisors of $60$ and at least $5$, that is $5, 6, 10, 12, 15, 20, 30, 60$. Each of these numbers is a sum of fives and sixes. So $n$ occurs exactly if $n = 5a + 6b$ with $a, b \ge 0$, and then it occurs with orbits of $5$ and $6$ things. This gives $5, 6, 10, 11, 12, 15, 16, 17, 18$ and all numbers from $20$ on, because $20, 21, 22, 23, 24$ occur and one can add fives. The numbers $1, 2, 3, 4, 7, 8, 9, 13, 14, 19$ do not occur.
:::

:::write football proof | A football made of carbon
In 1985 a molecule with $60$ carbon atoms was found. The proposal was that it looks like a football. Cut off the twelve corners of an icosahedron, a third of the edge from each side. The middle third of each edge remains, and at its two ends sit the atoms.

(a) Show that for any two atoms there is exactly one turn that carries the first to the second.

(b) A certain measurement gives one line for each sort of atoms. Two atoms are of one sort if a symmetry of the molecule carries one to the other. We suppose that different sorts give different lines. In 1990 the measurement for this molecule gave exactly one line. Why does this fit the football?

(c) What does it say about any other proposal for a molecule with $60$ atoms, if only finitely many symmetries carry it to itself?

(d) A related molecule has $70$ atoms and only $20$ symmetries, with reflections. Show that at least four lines are to be expected. In fact there are five.
+++ hint
For (a) begin with the turns that leave an atom in its place.
+++
(a) An atom lies on an edge, but not in its middle. A turn that leaves the atom alone has an axis through the atom, or it is the identity. The axes go through corners, middles of edges and middles of triangles only. So the stabiliser of an atom is $\lbrace e \rbrace$, and its orbit has $60$ atoms. These are all. If $g$ and $h$ carry the first atom to the second, then $h^{-1}g$ leaves the first alone, so $g = h$.

(b) By (a) all atoms are of one sort, so one line is to be expected.

(c) If all atoms are of one sort, they form one orbit, and its size $60$ divides the number of symmetries. So the proposal must have at least $60$ symmetries. This excludes most shapes that one can think of.

(d) Each orbit has at most $20$ atoms, and $3 \cdot 20 < 70$. So there are at least four sorts.
:::

::problem x.grp.zoo.a5-and-s5.15
