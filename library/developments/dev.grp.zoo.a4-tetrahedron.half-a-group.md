---
id: dev.grp.zoo.a4-tetrahedron.half-a-group
title: Can one halve the group of the tetrahedron?
status: draft
commission: the reading "what-tetrahedron-show" of the inquiry "larger-specimens" in docs/proposals/levels
mathematics: dev.grp.zoo.a4-tetrahedron.half-a-group/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

A regular tetrahedron lies on the table. One can pick it up and lay it down again so that it covers its old place. Any of the four corners can be at the top, and then there are three ways to turn it about the upright axis. So there are twelve *turns*, if one counts the one that moves nothing.

Choose six of them, such that one after another they always give one of the six again.

For the twelve symmetries of a regular hexagon this is easy. Six of them are turns, the other six are reflections, and a turn after a turn is a turn. A cube has $24$ turns, and it will let us [choose twelve][^cube]. So try it with [the tetrahedron][^axes].

[^axes]: ![axes]
  The two kinds of axes. A line through a corner and the middle of the opposite face carries two turns by a third. A line through the middles of two opposite edges carries one half turn.

[^cube]: Any of the six faces of a cube can be on top, and then there are four positions. So there are $24$ turns. Now paint the corners in two colours, so that the ends of each edge have different colours. A turn keeps the colours or exchanges them everywhere, and a quarter turn $q$ exchanges them. So $g \mapsto qg$ pairs the turns that keep the colours with those that exchange them, and there are twelve of each. Two turns that keep the colours give such a turn again.

::live grp-solids/two-turns

:::write guess line
Which numbers of turns did you get? Can one get six, perhaps with a cleverer choice?
:::

## What a turn does to the corners

Number the corners $1, 2, 3, 4$. A turn about the axis through the corner $4$ leaves $4$ alone and sends the others round, for instance $1 \to 2 \to 3 \to 1$. We write it as [the cycle](/read/dev.grp.permutations.cycle-decomposition.eight-shuffles) $(1\,2\,3)$. A half turn about the line through the middles of the edges $12$ and $34$ exchanges the ends of both edges. It is $(1\,2)(3\,4)$.

:::pause
There are four axes of the first kind and three of the second. Do they carry all twelve turns?
+++
Yes. Four axes with two turns by a third make $8$, three axes with one half turn make $3$, and with the identity these are $12$.
:::

Who knows where the corners go knows the turn. For the corners are not in one plane, and a turn about the middle is a linear map.

:::atom grp.zoo.a4-tetrahedron | The turns as permutations
Send each turn of a regular tetrahedron to the permutation of the four corners that it makes. This is an isomorphism from the group of its turns onto $A_4$, the group of the twelve even permutations of four things.
:::

A cycle of three is [even](/read/dev.grp.permutations.sign.twenty-five-exchanges), and so are two exchanges at once. A single exchange $(1\,2)$ is odd, and no turn makes it. *A reflection* does, in the plane through the corners $3$ and $4$ and the middle of the edge $12$.

::drills corners

## What a half must contain

Let $G$ be a finite group. By a *half* of $G$ we mean a subgroup $H$ with half as many elements as $G$. What must it contain?

*Six turns as in the question would be such a half.* For if $g$ is one of them, then so are $g, g^2, g^3, \dots$. Since the group is finite, $e$ is among these powers, and so is $g^{-1}$. So the six turns form a subgroup.

Take an element $g$ that is not in $H$. The coset $gH$ has as many elements as $H$ and none in common with it. So $gH$ is everything outside $H$. Where is $g^2$? If it were outside, it would be in $gH$, that is $g^2 = gh$ with $h \in H$. Then $g = h$, but $g$ is not in $H$. *So $g^2$ is in $H$.* And if $g$ is in $H$, then $g^2$ is in $H$ as well.

So a half contains [the square of every element](/read/dev.grp.cosets.index-two.one-other-coset).

:::write no-half proof | No half
Show that the group of the turns of a regular tetrahedron has no half.
+++ hint
Which turns are squares of turns? Try a turn by a third.
+++ hint
Let $r$ be a turn by a third. What is $r^2$, and what is the square of $r^2$?
+++
Let $r$ be a turn by a third. Then $r^3 = e$, so $(r^2)^2 = r^4 = r$. So $r$ is a square. There are eight turns by a third, and a half would contain them all. But a half has only six elements.
:::

This is all. We need not look at the choices of six turns one by one, and there are $924$ of them.

:::atom grp.zoo.a4-has-no-subgroup-of-order-six | A divisor without a subgroup
The group $A_4$ has twelve elements and no subgroup with six elements.
:::

[Lagrange's theorem](/read/dev.grp.cosets.lagrange.equal-cosets) says that the number of elements of a subgroup divides the number of elements of the group. *It does not promise a subgroup for every divisor.* No [smaller group](/atom/grp.solvable.eg-a4-not-supersolvable) misses one, which we quote.

:::pause no
For the hexagon a half exists. Does the argument with squares say nothing there?
+++
It says something there, too. The squares are the turns by $0°$, $120°$ and $240°$, so every half contains these three. There is room for three more, and indeed the hexagon has three halves. Let $K$ be the set of these three turns. It is a normal subgroup, for each turn commutes with them and each reflection carries them to their inverses. So $K$ has four cosets: itself, the three other turns, and two of three reflections each. If a half contains an element $g$ outside $K$, it contains $gK$ too, and then it is $K$ together with $gK$. And each of these three choices is a subgroup, because $g^2$ is in $K$ and $gK = Kg$.
:::

::drills squares

## All groups inside

Now we can list all subgroups. The number of elements of a subgroup is $1$, $2$, $3$, $4$, $6$ or $12$. The numbers $1$ and $12$ belong to one subgroup each, and $6$ does not occur.

With *two* elements: the identity and a half turn. There are three.

With *three* elements: the turns about an axis through a corner. There are four.

With *four* elements: the number of times one must repeat an element until $e$ comes divides $4$, so it is no turn by a third. Only the identity and the three half turns remain, and these are just four. Are they a group? The half turn $(1\,2)(3\,4)$ after $(1\,3)(2\,4)$ sends $1 \to 3 \to 4$ and $2 \to 4 \to 3$. It is $(1\,4)(2\,3)$, the third half turn. So they are a group. It is called $V$, or the *Klein four-group*.

:::atom grp.zoo.a4-subgroup-lattice | The ten subgroups
$A_4$ has exactly ten subgroups: one with one element, three with two, four with three, one with four, none with six, and $A_4$ itself.
:::

There is a picture for [every one of them][^inside]. Without any mark all twelve turns are allowed. Now mark an axis with an arrow, and look at the turns that keep the arrow. If the axis goes through a corner, there are three. If it goes through the middles of two edges, there are two. The group $V$ consists of the turns that carry each of the three axes through the middles of edges to itself, if one draws them without arrows. And if one marks two axes with two different arrows, only the identity keeps each of them.

[^inside]: ![inside]
  The ten subgroups. A line goes up from a subgroup to the next larger ones that contain it.

The group $V$ is special. *Every turn $g$ keeps it*, that is, $gVg^{-1} = V$. One sees this without calculating. A turn carries opposite edges to opposite edges, so it carries an axis through the middles of two edges to another such axis. If $h$ is the half turn about the axis $a$, then $ghg^{-1}$ is the half turn about $ga$. So $V$ is a normal subgroup, and [its cosets form a group](/read/dev.grp.cosets.quotient-group.cosets-form-a-group), with $\frac{12}4 = 3$ elements.

What does this group of three do? Watch only the three axes through middles of edges. A half turn about one of them carries each of the three to itself, because they are at right angles to each other. A turn by a third sends them round.

:::atom grp.zoo.a4-derived-subgroup-and-quotient | A part of four and three positions
$V$ is normal in $A_4$, and $A_4/V$ is a group with three elements. If $r$ is a turn by a third, the elements $e, r, r^2$ represent the three cosets. $V$ is also the smallest normal subgroup with a commutative quotient.
:::

So there is a normal subgroup with $4$ elements, and its cosets form a group with $3$. With a half turn and the identity this does not work. This subgroup has six cosets, but it is not normal, so the cosets do not form a group in this way.

:::atom grp.zoo.false-a4-normality-is-transitive | Normal inside normal
"A normal subgroup of a normal subgroup is normal in the whole group."

No. Let $H$ consist of $e$ and one half turn. It is normal in $V$, because $V$ is commutative. And $V$ is normal in $A_4$. But a turn by a third carries the axis of the half turn to another axis. So $H$ is not normal in $A_4$.
:::

::drills inside

## Two kinds of thirds

Look at a corner from outside, straight along its axis, and turn the solid by a third *anticlockwise*. This gives four turns, one for each corner. Call them the *left* turns. Their inverses go clockwise, and we call them the *right* turns.

Are they really different? An axis has two ends. Seen from the other end, an anticlockwise turn goes clockwise. *But at the other end there is no corner.* There is the middle of a face. So each of the eight turns by a third is seen from exactly one corner, and it is a left turn or a right turn, not both.

:::write kinds proof | Two classes
Let $t$ be a left turn and $g$ any turn of the tetrahedron.

(a) Show that $gtg^{-1}$ is a left turn.

(b) Show that every left turn has the form $gtg^{-1}$.
+++ hint
If $t$ belongs to the corner $p$, which corner does $gtg^{-1}$ leave alone? What does somebody see who is carried along with the solid?
+++
(a) Let $p$ be the corner of $t$. Then $gtg^{-1}$ leaves $gp$ alone and is a turn by a third. Imagine an observer who looks at $p$ from outside. If we turn the observer and everything they see by $g$, they stand outside in front of $gp$, and what they see has not changed. So $gtg^{-1}$ goes anticlockwise there.

(b) Let $s$ be the left turn at the corner $q$. Some turn $g$ carries $p$ to $q$. By (a) $gtg^{-1}$ is a left turn at $q$. There is only one, so it is $s$.
:::

:::atom grp.zoo.a4-elements-and-classes | The classes
$A_4$ has four conjugacy classes. They consist of the identity, the three half turns, four cycles of three, and the inverses of these four. The numbers are $1 + 3 + 4 + 4 = 12$.
:::

This is a second reason why there is no half. [A half is normal](/read/dev.grp.cosets.index-two.one-other-coset), and [a normal subgroup is a union of classes](/read/dev.grp.actions.class-equation.conjugating-itself). But $6$ is not a sum of $1$ and some of the numbers $3, 4, 4$.

What exchanges left and right? *A mirror.* A reflection $s$ that carries the tetrahedron to itself is no turn. But for each turn $g$ the motion $sgs^{-1}$ is a turn, and what was anticlockwise becomes clockwise. So $g \mapsto sgs^{-1}$ is a symmetry of the group that no element of the group makes. There are no others of a new sort.

:::atom grp.zoo.a4-automorphisms | All symmetries of the group
Every automorphism of $A_4$ is a new numbering of the four corners, $g \mapsto sgs^{-1}$ with $s \in S_4$. There are $24$. The twelve with $s$ even keep the two classes of cycles of three, and the twelve with $s$ odd exchange them.
:::

::drills thirds

:::recall guess
One gets $2$, $3$, $4$ or $12$ turns, never six. One half turn and one turn by a third already give all twelve.
:::

## What to take with you

- The turns of the tetrahedron are the even permutations of its four corners.
- A half of a group contains all squares. Here nine elements are squares, the identity and the eight turns by a third, and a half would have room for six.
- The three half turns and the identity form a normal subgroup, because every turn permutes the axes of the half turns.
- A normal subgroup of a normal subgroup need not be normal in the whole group.
- Clockwise and anticlockwise are different at a corner, because at the other end of the axis there is no corner. No turn exchanges the two. That needs something like a mirror.

## Problems

:::write odd-order proof | What every half contains
Let $G$ be a finite group.

(a) Let $H$ be a half of $G$, and let $g$ be an element of odd order, that is, $g^m = e$ for some odd number $m$. Show that $g$ is in $H$.

(b) Show that $S_4$ has only one half.

(c) Show: if the elements of odd order generate $G$, then $G$ has no half. Is the converse true?
+++ hint
For (a) write $g$ as the square of a power of $g$.
+++ hint
For (b): how many elements do the cycles of three generate?
+++ hint
For the converse, look at $V$, and ask what the elements of odd order generate in a group of four elements that is a cycle. Do these groups have halves? Then look for a reason.
+++
(a) With $m = 2k - 1$ we have $g^{2k} = g^{m + 1} = g$. So $g = (g^k)^2$ is a square.

(b) By (a) a half contains the eight cycles of three. They lie in $A_4$, and the subgroup that they generate has more than six elements. So it is $A_4$, because no subgroup of $A_4$ except $A_4$ has more than four elements. So the half contains $A_4$. Both have twelve elements, so they are equal.

(c) By (a) a half would contain generators of $G$, and so all of $G$.

The converse is true, too. Let $N$ be the subgroup that the elements of odd order generate. It is normal, since $xgx^{-1}$ has the same order as $g$. Suppose that $N \ne G$. In $G/N$ every element has a power of two as its order. For let $g$ have the order $2^a m$ with $m$ odd. Then $g^{2^a}$ has the odd order $m$, so it is in $N$. By [Cauchy's theorem](/read/dev.grp.actions.cauchy.rotating-tuples) the number of elements of $G/N$ is a power of two and more than one. Such a group has a half, since [a group of prime power order has a subgroup for every divisor of its order](/atom/grp.pgroups.subgroups-of-every-order). The elements of $G$ whose cosets lie in this half form a half of $G$.
:::

:::write carbon proof | How chemists found the tetrahedron
A carbon atom in many substances is bound to four neighbours. Around 1870 nobody knew how these four are placed. Chemists did know how many different substances there were with the same neighbours.

(a) Suppose that the four neighbours are at the corners of a regular tetrahedron and that all four are different. There are $24$ ways to place them. Assume here and below that all placements at the four places occur, and that two of them are the same substance exactly if a turn carries one to the other. How many substances are there, and how are they related?

(b) Now two neighbours are of one sort and two of another, as in $\mathrm{CH_2Cl_2}$. How many substances does the tetrahedron predict?

(c) Suppose instead that the four neighbours were at the corners of a square with the carbon in the middle. How many substances $\mathrm{CH_2Cl_2}$ would there be then?

(d) Only one substance $\mathrm{CH_2Cl_2}$ has ever been found. What does this prove, and what not?
+++ hint
In (b) there are six ways to choose the two corners for hydrogen. How do the turns move the six edges?
+++
(a) A turn that is not the identity moves some corner, so it changes the picture. So each substance belongs to twelve of the $24$ placements, and there are $\frac{24}{12} = 2$ substances. A reflection makes an odd permutation of the corners, so it carries a placement to one of the other substance. The two are mirror images. In fact there are pairs of substances that differ only like a left and a right hand.

(b) The pair of corners with hydrogen is an edge. A turn carries any edge to any other, because a turn about a corner sends the three edges at this corner round, and any corner can be carried to any other. So there is one substance.

(c) The two hydrogens could be next to each other or opposite each other, and no motion carries the one arrangement to the other. So there would be two.

(d) It speaks against the square, since there one would expect two. Under the assumptions of (a) it also speaks against every other rigid arrangement of four places. If there is only one substance, each pair of places can be carried to each other pair. Then all six distances are equal, and that is the regular tetrahedron. It is still no proof. The assumptions could be wrong. A second substance might have been overlooked, or the neighbours might change places so quickly that two arrangements cannot be separated. Jacobus van 't Hoff argued in this way for the tetrahedron in 1874. The mirror images from (a) were a second and stronger reason.
:::

::problem x.grp.zoo.alternating-group-a4.14
