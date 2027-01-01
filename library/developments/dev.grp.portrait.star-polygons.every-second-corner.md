---
id: dev.grp.portrait.star-polygons.every-second-corner
title: Can the group of the pentagon tell the pentagon from the star?
status: draft
commission: the reading "what-pentagon-forgets" of the inquiry "small-specimens" in docs/proposals/levels
mathematics: dev.grp.portrait.star-polygons.every-second-corner/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

Mark five points at equal distances on a circle. Join neighbours, and you get a pentagon. Join [every second point][^both] instead, and you get a star with five points.

[^both]: ![both]
  The same five corners, joined in two ways.

Now write down which permutations of the five points carry the pentagon to itself. We mean by this that they carry joined points to joined points. Lengths and crossings do not count. There are ten, five turns and five reflections. Then write down which permutations carry the star to itself.

There are ten again. And they are *the same ten*.

:::write guess line
But a fifth of a turn takes one step along the pentagon, and along the star it takes more than one. So the two figures are treated differently. Somebody has only the list of the ten permutations and does not see the drawing. Can they tell which pairs of corners are the sides of the pentagon?
:::

## Two figures, one list

Number the points $0, 1, 2, 3, 4$ and calculate modulo $5$. The motions of the pentagon are the maps
$$x \mapsto x + b \qquad\text{and}\qquad x \mapsto -x + b .$$

:::atom grp.zoo.dn-vertex-labelling | The motions as formulas
Number the corners of a regular polygon with $n \ge 3$ corners $0, 1, \dots, n-1$, as they follow one another, and calculate modulo $n$. The $2n$ motions of the polygon permute the corners by the $2n$ maps $x \mapsto \pm x + b$. Different motions give different maps.
:::

In the pentagon $x$ has the neighbours $x \pm 1$, in the star $x \pm 2$. A map $x \mapsto \pm x + b$ keeps differences up to the sign. So it carries neighbours to neighbours in both figures.

For the pentagon there are no others. If a permutation carries joined points to joined points, and one knows where a corner and one of its neighbours go, then the next corner must go to the other neighbour of the last image, and so on all round. That leaves at most $5 \cdot 2$ permutations. In the same way a regular polygon with $n$ corners has only its $2n$ motions.

Now give the points new names. Go along the star and count: the first point is called $0$, the second on the way $1$, and so on. [With these names the star is a pentagon][^renamed]: neighbours are those whose names differ by one. Its motions are the maps $x \mapsto \pm x + b$ in the *new* names. And the list has not changed.

[^renamed]: ![renamed]
  The star with names given along its own way. In these names $x$ is again joined to $x + 1$ and $x - 1$.

So a renaming that exchanges the pentagon with the star gives the same list of ten. Whoever has only the list cannot know which of the two was drawn.

The list knows something, though. It carries the pair $\lbrace 0, 1 \rbrace$ to the five sides of the pentagon and to no other pair. It carries the pair $\lbrace 0, 2 \rbrace$ to the five lines of the star. So it divides the ten pairs of points into two families of five. It does not say which of the families is the one with the lines.

Below, the lines join the names that follow one another. The list beside them shows the motions of the *regular polygon* round the circle, written with the present names. Such a motion carries the drawn lines to drawn lines exactly if it was also on the old list.

::live grp-portrait/star-names

::drills two-lists

## Where the smallest turn can go

[Which renamings](/read/dev.grp.portrait.visible-automorphisms.new-names) give the same list, for a polygon with $n$ corners? There are $n!$ renamings. One question about one motion is enough to sort them.

Let $\pi$ be such a renaming. Take the turn by one step, $\rho(x) = x + 1$. With the new names it is again a motion on the list, and it has the order $n$. A reflection has the order $2$, and $n$ is at least $3$. So the turn becomes a turn, $x \mapsto x + a$.

:::pause
What do we know about $a$?
+++
The turn by $a$ steps must have the order $n$, so it must reach every corner from $0$. This is so exactly if $a$ has no common divisor with $n$ except $1$, or in other words if $a$ [has an inverse modulo $n$](/read/dev.grp.cosets.fermat-euler.what-powers-do).
:::

The equation $\pi\rho\pi^{-1}(x) = x + a$ says $\pi(x + 1) = \pi(x) + a$. One step on in the old names is $a$ steps on in the new ones. So if $0$ gets the name $b$, then $1$ gets $b + a$, and $2$ gets $b + 2a$, and
$$\pi(x) = ax + b .$$

And all of these renamings are good. One calculates $\pi g\pi^{-1}$ for $g(x) = \pm x + c$ and gets a map of the same form, with the same sign.

:::atom grp.portrait.polygon-relabellings | All renamings that give the same list
Let $n \ge 3$. A renaming $\pi$ of the corners $0, \dots, n-1$ of a regular polygon gives the same list of $2n$ motions exactly if it has the form $\pi(x) = ax + b$, where $a$ has an inverse modulo $n$. There are $n\varphi(n)$ renamings of this kind, and $2n$ of them are motions themselves.
:::

Here $\varphi(n)$ is the number of remainders modulo $n$ that have an inverse. For $n = 5$ these are $1, 2, 3, 4$, so there are $20$ renamings, and $x \mapsto 2x$ is one that is no motion.

:::pause
Take infinitely many points in a row, numbered by all integers, with the maps $x \mapsto \pm x + b$. Which renamings give the same list?
+++
The shift by one step becomes a shift by $a$ steps, because a reflection has the order $2$. In the old names one reaches every point from any other by steps of one, forward or backward. So in the new names one must reach *every* integer by steps of $a$, forward or backward. So $a$ is $1$ or $-1$. The renaming is itself a motion of the row. [The endless row keeps its neighbours](/atom/grp.portrait.line-keeps-neighbours), and there is no star there.
:::

::drills smallest-turn

## How many stars?

Now we ask which other figures of this kind share the list: closed trips along straight lines that pass through every corner exactly once. If such a figure shares the list, the turn by one step carries it to itself. We look for all trips with this property.

Let $0$ have the neighbours $d$ and $d'$. By the turn every $x$ has the neighbours $x + d$ and $x + d'$. The point $d$ has $0$ as a neighbour, so $d + d = 0$ or $d + d' = 0$. In the same way $d' + d' = 0$ or $d + d' = 0$. If $d + d' \ne 0$, both $d$ and $d'$ are half of $n$, and so they are equal. But the two neighbours are different. So $d' = -d$.

The way therefore goes in steps of the same length $d$. It reaches every corner exactly if $d$ has an inverse modulo $n$. And $d$ and $-d$ give the same figure, walked in the other direction.

:::atom grp.portrait.star-polygons | Several polygons with one group
Let $n \ge 3$. There are exactly $\frac{\varphi(n)}2$ closed figures that pass through each of the $n$ corners once and are carried to themselves by the turn by one step. Two trips along the same lines count as one figure. They are the figures $P_d$ with steps of length $d$, where $d$ has an inverse modulo $n$, and $P_d = P_{-d}$. All of them have the same group of permutations of the corners, the maps $x \mapsto \pm x + b$. There is only one such figure exactly if $n$ is $3$, $4$ or $6$.
:::

That all have the same group needs no new calculation. The renaming $x \mapsto dx$ carries $P_1$ to $P_d$. So the group of $P_d$ is the list under the new names, and this is the same list.

For [eight points][^eight] the remainders with an inverse are $1, 3, 5, 7$. So there are two figures, with steps of one and of three.

[^eight]: ![eight]
  Eight corners, steps of length one and of length three. The two figures have the same sixteen motions.

:::note
*Three, four and six.* When is $\varphi(n) = 2$? The remainders $1$ and $n - 1$ always have an inverse, and for $n = 3, 4, 6$ there are no others. The same three numbers occur if one asks for which $n \ge 3$ the turn by the $n$-th part of a full turn can [carry a lattice in the plane to itself](/atom/grp.linear.crystallographic-restriction).

They also occur if one asks for which $n \ge 3$ the cosine of this angle is rational. Let $c = 2\cos\frac{2\pi}n$ and $c_k = 2\cos\frac{2\pi k}n$. Then $c_0 = 2$, $c_1 = c$ and $c_{k+1} = c\,c_k - c_{k-1}$. So $c_n$ is a polynomial in $c$ with integer coefficients that begins with $c^n$, and $c_n = 2$. A rational solution of such an equation is an integer. For let $c = \frac pq$ in lowest terms with $q > 0$, and multiply the equation by $q^n$. Then every term except $p^n$ is divisible by $q$, so $q$ divides $p^n$ as well. As $p$ and $q$ have no common prime factor, $q = 1$. As $n \ge 3$, we have $-1 \le c < 2$. So $c$ is $-1$, $0$ or $1$, and $n$ is $3$, $4$ or $6$.
:::

:::recall guess
No. The list does show that there are two families of pairs, and that each permutation of order five goes one step along the one and two steps along the other. But for some of them the one is the pentagon, and for the others it is the star. Doubling exchanges the two families and keeps the list. So the list cannot say which family is the pentagon.
:::

::drills count-stars

## All symmetries of the group

We can now count how many automorphisms the group $D_n$ has. We know the renamings, and we know [when an automorphism is one](/read/dev.grp.portrait.visible-automorphisms.new-names): if it carries the stabiliser of a corner to the stabiliser of a corner.

**Let $n$ be odd.** Then all elements of order two are reflections, and each has its mirror through exactly one corner. So the stabiliser of a corner consists of $e$ and a reflection, and every pair of $e$ and a reflection is such a stabiliser. An automorphism carries elements of order two to elements of order two. So *every* automorphism is a renaming. Different corners have different stabilisers, so each comes from only one. There are $n\varphi(n)$ automorphisms.

**Let $n$ be even.** Half of the mirrors go through two corners and half through none. The turn by one step has the order $n \ge 4$, so an automorphism carries it to a turn, and it carries turns to turns and reflections to reflections. It carries conjugate reflections to conjugate ones. So it leaves the two kinds of reflections as they are, or exchanges them.

:::pause
How many automorphisms leave the two kinds as they are?
+++
These are the ones that carry stabilisers of corners to stabilisers of corners, so they come from renamings. Opposite corners have the same stabiliser, so each comes from two renamings. That gives $\frac12 n\varphi(n)$.
:::

And how many exchange them? One of these is $T$, conjugation by the turn by *half a step*, as [for the square](/read/dev.grp.zoo.d4-automorphisms.corners-and-sides). If $\alpha$ leaves the two kinds as they are, then $T \circ \alpha$ exchanges them. If $\beta$ exchanges them, then $T^{-1} \circ \beta$ leaves them as they are. These two steps undo each other. So there are equally many of both sorts, and $\frac12 n\varphi(n)$ automorphisms exchange the two kinds.

So for every $n \ge 3$, odd or even, the group $D_n$ has $n\varphi(n)$ automorphisms. For the triangle these are $3 \cdot 2 = 6$, for the square $4 \cdot 2 = 8$, for the pentagon $5 \cdot 4 = 20$.

## What a figure is

"If I know all symmetries of a figure, I know the figure."

:::atom grp.portrait.false-same-group-same-figure | Does the group know the figure?
"If two figures with the same corners have the same group of permutations of the corners, then they are the same figure."

No. The pentagon and the five-pointed star have the same corners and the same ten permutations.
:::

One could try to do better. Perhaps there is a clever sentence about the ten permutations that says "$x$ and $y$ are neighbours in the pentagon". The renaming $x \mapsto 2x$ shows that there is none. It keeps everything that can be said about points with the help of the list, and it carries neighbours to points that are not neighbours. So no sentence of this kind is true for all neighbours and for no other two points. Here only the list as a whole may be used. If somebody marks one of the ten permutations, the turn by one step, or gives names to two points, it is another matter: then neighbours are easy to describe.

That is a method, and it goes far beyond figures. To show that something [cannot be defined](/atom/logic.sentences.definable), change it, and keep all that the definition would be allowed to use.

:::write whole-proof proof | The renamings from memory
Let $n \ge 3$, and let $D$ be the group of the maps $x \mapsto \pm x + b$ of the remainders modulo $n$. Show that a permutation $\pi$ of the remainders satisfies $\pi D\pi^{-1} = D$ exactly if $\pi(x) = ax + b$ for some $b$ and some $a$ that has an inverse modulo $n$.
+++ hint
One direction is a calculation. For the other, look at one element of $D$.
+++ hint
What is the order of $\pi\rho\pi^{-1}$ if $\rho(x) = x + 1$?
+++
Let $\pi(x) = ax + b$, and let $a'$ be the inverse of $a$. For $g(x) = \varepsilon x + c$ with $\varepsilon = \pm1$ we get $\pi g\pi^{-1}(x) = a(\varepsilon a'(x - b) + c) + b = \varepsilon x + ac + (1 - \varepsilon)b$. This lies in $D$. So $\pi D\pi^{-1}$ is contained in $D$, and it has as many elements. So the two are equal.

Conversely let $\pi D\pi^{-1} = D$, and let $\rho(x) = x + 1$. Then $\pi\rho\pi^{-1}$ lies in $D$ and has the order $n \ge 3$. A map $x \mapsto -x + c$ is its own inverse. So $\pi\rho\pi^{-1}(x) = x + a$ for some $a$. As the order is $n$, the multiples of $a$ are all remainders, so $a$ has an inverse. We have $\pi(x + 1) = \pi(\rho(x)) = \pi(x) + a$. With $b = \pi(0)$ it follows that $\pi(x) = ax + b$ for $x = 0, 1, 2, \dots, n - 1$.
:::

## What to take with you

- A group of permutations sorts the pairs of points into families. It need not say which family has the lines. For five corners a renaming that keeps the group exchanges the two families.
- To find all renamings that keep the group of a regular polygon, it is enough to ask where the turn by one step can go. Its order says that it becomes a turn that generates all turns. If one also knows where the corner $0$ goes, following this turn gives every new name.
- To show that something cannot be told, find a change that keeps all the data and alters the thing itself.
- Among the numbers $n \ge 3$, only for $3$, $4$ and $6$ do no remainders except $1$ and $-1$ have an inverse.

## Problems

:::write twelve-notes proof | Twelve notes
A piano has twelve notes in each octave. Number them $0$ to $11$ and calculate modulo $12$, so that a note counts as equal to the one an octave higher. A composer allows two changes of a melody: to shift all notes by the same amount, $x \mapsto x + b$, and to turn it upside down, $x \mapsto -x + b$.

(a) How many renamings of the twelve notes keep this group of $24$ changes? Show that the notes, taken in steps of seven, form a round trip through all twelve.

(b) A major chord consists of the notes $x$, $x + 4$, $x + 7$. Which sets of notes come from it by the $24$ changes? How many are there?

(c) Show that the renaming $x \mapsto 7x$ keeps the group, but does not carry major chords to major or minor chords. What does it carry them to?
+++ hint
For (b): turn $\lbrace 0, 4, 7 \rbrace$ upside down and look at the steps between the notes, going round the circle.
+++
(a) The renamings are $x \mapsto ax + b$ with $a = 1, 5, 7, 11$, so there are $12 \cdot 4 = 48$. Since $7$ has an inverse modulo $12$, namely $7$ itself, the multiples $0, 7, 2, 9, 4, 11, 6, 1, 8, 3, 10, 5$ are all twelve notes. Musicians call this round trip the circle of fifths.

(b) Going round the circle, the major chord has the steps $4, 3, 5$. A shift keeps the steps in this order. Turned upside down, $\lbrace 0, -4, -7 \rbrace = \lbrace 0, 5, 8 \rbrace$ has the steps $5, 3, 4$, or beginning with the note $5$: $3, 4, 5$. This is a minor chord. In both cases the three steps are different, so the twelve shifts of each chord are different sets, and the two orders of the steps are different. There are $24$ chords.

(c) It is a renaming of the kind in (a). It carries $\lbrace 0, 4, 7 \rbrace$ to $\lbrace 0, 28, 49 \rbrace = \lbrace 0, 4, 1 \rbrace$, with the steps $1, 3, 8$. This is neither a major nor a minor chord. In general the major chord $x, x + 4, x + 7$ goes to the notes $7x, 7x + 4, 7x + 1$. As $7$ has an inverse, $7x$ takes every value once. So the twelve major chords go to the twelve shifts of $\lbrace 0, 1, 4 \rbrace$, and all of these have the steps $1, 3, 8$. So the group of the changes alone cannot say which sets of three notes are the major and minor chords.
:::

::problem x.grp.portrait.how-many-stars
