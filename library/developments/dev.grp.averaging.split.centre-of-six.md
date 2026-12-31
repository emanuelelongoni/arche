---
id: dev.grp.averaging.split.centre-of-six
title: Can what a group keeps always be split off?
status: draft
commission: the reading "what-averaging-buy" of the inquiry "complete-reducibility" in docs/proposals/levels (issue 3234)
mathematics: dev.grp.averaging.split.centre-of-six/mathematics.yaml
raised: 2026-12-30
mathematics-changed: yes
assumes: [dev.lin.invariant.blocks.deck-of-cards, dev.lin.bases.existence.always-a-basis, dev.grp.foundations.cayley-table-latin.each-once]
---

Take three numbers, for example $(5, 1, 0)$. Their average is $2$. So

$$(5, 1, 0) = (2, 2, 2) + (3, -1, -2) .$$

The first part is constant, and the second one has the sum zero. Now somebody mixes up the three places. Each part is mixed up by itself, and the parts stay what they are. *So two kinds of lists live side by side, and each exchange of places keeps both kinds.* Only the list $(0, 0, 0)$ is of both kinds, because a constant list $(a, a, a)$ has the sum $3a$.

Do the same with lists of two numbers, but calculate modulo $2$. Which lists have the sum zero? $(0, 0)$ and $(1, 1)$. Which are constant? $(0, 0)$ and $(1, 1)$. *Both parts are the same, and nothing has been split.*

Is there another way to split these four lists? And who decides?

::live grp-averaging/own-centre

:::write guess line | Write your guess
A group moves the vectors of a space and keeps a subspace. When is there a second subspace that it keeps, too, so that each vector is a sum of one vector of each, in only one way? What could go wrong modulo $2$?
:::

## A splitting is a point

Let $n \ge 2$, let $V$ be the space of all lists of $n$ numbers from a field, and let $S$ be the lists with the sum zero. All $n!$ exchanges of places act on $V$, and they keep $S$. We look for a complement of $S$ that they keep, too. The dimension of $S$ is $n - 1$, because one can choose the first $n - 1$ entries freely, and then the last one is known. So a complement is a line, spanned by a list whose sum is not zero.

:::pause
Choose a list on such a complement that is easy to recognise. Then find out which complements of $S$ are kept by all exchanges.
+++
Choose the list $u$ with the sum *one*. There is exactly one on each complement. An exchange of places does not change sums. So if it keeps the line, it carries $u$ to a list with the sum one on the same line, and this is $u$. *The complement is kept exactly if $u$ does not move.* This means that all entries of $u$ are equal, $u = (a, \dots, a)$ with $na = 1$. So there is a kept complement exactly if $n$ is not zero in the field, and then there is only one.
:::

So a complement of $S$ is the same as a list with the sum one. For three places and real numbers these lists form a plane in space, and it contains the three points $e_1 = (1, 0, 0)$, $e_2$, $e_3$. They form [a triangle][^six], and the exchanges of places are its six symmetries. A kept complement is a point that all six leave alone.

[^six]: ![six]
  Some complement, drawn as a point of the plane "sum $= 1$", and its six images. The centre of the six does not move.

With usual numbers there is such a point, the centre $\left(\frac13, \frac13, \frac13\right)$. Modulo $2$ there is one for three places, $(1, 1, 1)$, because $1 + 1 + 1 = 1$. For two places the entries of $u$ would have to be equal and have the sum one. But $a + a = 0$. *So the four lists of the riddle cannot be split.*

## The centre of six points

How does one find the centre without having seen it? Take real numbers and three places again, and any point $u$, as crooked as you like. Take its images under all six symmetries and calculate their average

$$\bar u = \tfrac16\,(u_1 + \dots + u_6) .$$

The sum of the entries of $\bar u$ is again one, as an average of ones. And a symmetry only changes the order of the six points. So $\bar u$ does not move.

:::pause
Begin with $u = (0, 0, 1)$. This is the complement that puts the whole sum into the third place. What comes out? And what would you calculate modulo $3$?
+++
The six images are $e_1, e_1, e_2, e_2, e_3, e_3$, and the average is $\left(\frac13, \frac13, \frac13\right)$. Modulo $3$ one would have to divide by $6$, which is $0$ there. One could divide by $3$ after leaving out the doubles, but $3$ is $0$, too.
:::

*This is the whole idea:* a choice that the group does not respect, its images, and their average. [No element of the group moves the average](/atom/tech.average-over-the-group), because it only changes the order of the terms. It remains to do this for any group and any subspace.

## The same for every group

A group $G$ acts on a space $V$ by linear maps, if each $g$ gives an invertible linear map $\rho(g)$ with $\rho(gh) = \rho(g)\rho(h)$. This is called a *representation* of $G$ on $V$. A subspace $W$ is *kept*, or invariant, if $\rho(g)W \subseteq W$ for all $g$.

The kept subspace had a point for each complement. What takes its place now? A complement $U$ of $W$ says how each vector is cut into two parts, $v = w + u$. So it gives a linear map $\pi$, the *projection* $v \mapsto w$. It is a map with

$$\pi(v) \in W \ \text{ for all } v, \qquad \pi(w) = w \ \text{ for all } w \in W .$$

Conversely each such map gives the complement $U = \ker \pi$.

:::pause
Show: if $\pi$ commutes with all $\rho(g)$, then $\ker \pi$ is kept. And why are the two conditions for $\pi$ made for averages, if one may divide by the number of terms?
+++
If $\pi(u) = 0$, then $\pi(\rho(g)u) = \rho(g)\pi(u) = 0$.

Let $\pi_1, \dots, \pi_m$ be projections onto the same $W$, and let $m$ be not zero in the field. The average of vectors of $W$ is in $W$. And the average of $m$ copies of $w$ is $w$. So the average of the $\pi_i$ is a projection onto $W$, too.
:::

Take any projection $\pi_0$ onto $W$, and let $U = \ker \pi_0$. There is one, for a basis of $W$ can be continued to a basis of $V$. How does an element $g$ move it? Go back with $g^{-1}$, project, and go forward: $\rho(g)\,\pi_0\,\rho(g)^{-1}$. This is the projection onto $W$ along [the moved complement][^skew] $\rho(g)U$.

[^skew]: ![skew]
  A plane and three complements that a group of order three carries into each other. Each of them belongs to a projection onto the plane. The thick line is the kernel of the average of these three projections, and the group keeps it.

:::atom grp.extensions.maschke | Maschke's theorem
Let $G$ be a finite group and $F$ a field in which $|G|$ is not zero. Let $G$ act linearly on a space $V$ over $F$ of finite dimension, and let $W$ be a kept subspace. Then there is a kept subspace $U$ with $V = W \oplus U$.
:::

Heinrich Maschke proved this in 1899 for complex matrices.

:::pause
Write down the average $\pi$ of all $\rho(g)\,\pi_0\,\rho(g)^{-1}$ and show that $\rho(h)\,\pi\,\rho(h)^{-1} = \pi$. In which places of the whole argument is the group finite? Where do you divide?
+++
$$\rho(h)\,\pi\,\rho(h)^{-1} = \frac1{|G|}\sum_{g \in G} \rho(hg)\,\pi_0\,\rho(hg)^{-1} = \pi ,$$
because with $g$ also $hg$ runs [once through the group](/read/dev.grp.foundations.cayley-table-latin.each-once). The group is finite in the sum, and one divides once, by $|G|$. Without the division the sum would send $w$ to $|G|\,w$. If $|G|$ is $0$ in the field, the sum sends all of $W$ to $0$. So for $W \ne 0$ it is not a projection onto $W$, and no number times it is one.
:::

::drills centre

## Down to the bottom

Under the conditions of the theorem one can go on splitting, because each kept subspace is again a space on which $G$ acts. A space on which $G$ acts is *irreducible*, if it is not zero and has no kept subspace besides zero and itself.

:::atom grp.extensions.complete-reducibility | Everything falls into pieces
Let $G$ be a finite group and $F$ a field in which $|G|$ is not zero. Then every space of finite dimension over $F$ on which $G$ acts linearly is a direct sum of kept irreducible subspaces.
:::

The space zero is the sum of no subspaces at all. Leave an irreducible subspace as it is. Any other one that is not zero has a kept subspace besides zero and itself, and it splits into two parts of smaller dimension. So this comes to an end. Let us call the irreducible subspaces the *pieces*.

:::pause
Every list of three numbers is the sum of a constant one and one with the sum zero. Is $S$ a piece, or does it contain a kept line? Use usual numbers, and look first at the exchange of the first two places.
+++
A kept line is spanned by a list that each exchange multiplies by a number. The exchange of the first two places does this in $S$ only with the multiples of $(1, 1, -2)$, which it leaves alone, and of $(1, -1, 0)$, whose sign it changes. Now exchange the last two places. One gets $(1, -2, 1)$ and $(1, 0, -1)$. These are not on the old lines. So [there is no kept line](/atom/grp.extensions.eg-standard-representation-of-s3), and $S$ is a piece.
:::

So the lists of three numbers have two pieces, of the dimensions one and two.

## If one may not divide

Is the condition on $|G|$ only a weakness of the proof? Look for a space with a kept subspace that has no kept complement whenever $|G|$ is zero in the field. For three places the group has six elements, and six is zero modulo $2$. But we *did* split, with $(1, 1, 1)$. So one has to choose the space and the subspace well.

Take lists with one place for each *element of the group*, and let the group exchange the places by multiplication. This is the *regular representation*. Again $S$ is the subspace of the lists with the sum zero.

:::atom grp.extensions.maschke-converse | Where division fails, splitting fails
Let $G$ be a finite group whose order is zero in the field $F$. In the regular representation of $G$ over $F$ the lists with the sum zero are a kept subspace without a kept complement.
:::

:::pause
Prove it. Which lists does the whole group leave alone? And why would a kept complement consist of such lists?
+++
A complement $U$ is a line, and it contains exactly one list $u$ with the sum one. The group does not change sums. So if it keeps $U$, it leaves $u$ alone. The group carries each place to each other place. So all entries of $u$ are equal, say to $a$, and the sum is $|G|\,a = 0$. This is not one.
:::

It is the argument for two places, word for word. So for a finite group every kept subspace of every space of finite dimension has a kept complement exactly if $|G|$ is not zero in the field.

*The theorem does not say that nothing can be split if one may not divide.* It says that one can no longer rely on it.

::drills fail

## Right angles instead of division

For real or complex numbers there is a second way. If the group kept lengths and angles, one would take the vectors at right angles to $W$. These are carried to vectors at right angles to $W$, and the complement is found.

But a group need not keep angles or lengths. Take the real plane and $M(x, y) = (-y, \, x - y)$. Then $M^3$ is the identity, and $M$ carries $(1, 0)$ to $(0, 1)$ and this to $(-1, -1)$. The first two are at right angles, but their images $(0, 1)$ and $(-1, -1)$ have the scalar product $-1$. And the third vector is longer than the first two.

:::pause
Average the square of the *length*: calculate the average of $|v|^2$, $|Mv|^2$ and $|M^2v|^2$ for a real $v = (x, y)$. Why does $M$ keep this number?
+++
$M^2(x, y) = (y - x, -x)$. The sum is $(x^2 + y^2) + (y^2 + (x - y)^2) + ((x - y)^2 + x^2) = 4\,(x^2 - xy + y^2)$, and the average is $\frac43\,(x^2 - xy + y^2)$. If one puts $Mv$ in place of $v$, the three terms change their places, for $M^3v = v$.
:::

So $M$ turns [this ellipse][^ellipse] in itself. The number $x^2 - xy + y^2$ is the square of the length for a new scalar product, the average of the usual one over the three maps $1, M, M^2$, up to a factor. For it the ellipse is a circle. The vectors $(1, 0)$ and $(0, 1)$ have the length one and the scalar product $-\frac12$, the cosine of $120^\circ$. As $M$ keeps the new product, has the determinant $1$ and carries the first vector to the second, it is a turn by $120^\circ$. The same can be done with any finite group of real matrices. Take a basis of vectors of length one at right angles to each other, for the new scalar product. In this basis the matrices of the group are orthogonal.

[^ellipse]: ![ellipse]
  The ellipse $x^2 - xy + y^2 = 1$. The map $M$ carries the three marked points around.

*Two averages, two gains.* The first proof needs only that one may divide, so it holds over many fields. The second needs real or complex numbers and a scalar product for which $\langle v, v\rangle$ is a positive number for each $v \ne 0$. An average of positive numbers is positive, so the new product is again of this kind. But it shows more: [every finite group of real matrices](/atom/grp.extensions.maschke.proof-average-an-inner-product) consists of orthogonal ones, if one chooses the basis well.

## Not the only one

Does the group decide which complement is taken? Let $G$ have two elements, and let the second one change the sign of every vector of the real plane. Then *each* line through $0$ is kept. A line has infinitely many kept complements, and [none of them is better](/atom/grp.extensions.false-invariant-complement-is-unique) than the others. The average depends on the $\pi_0$ with which one began.

For the lists of three numbers there was only one centre. *When is a kept complement the only one?* This is a question about the maps that commute with the group, and it leads to [the next page](/read/dev.grp.averaging.commute.two-numbers).

:::write whole-proof proof | Maschke's theorem, from memory
Let $G$ be a finite group that acts on $V$ by linear maps $\rho(g)$ over a field in which $|G|$ is not zero. Let $W$ be a kept subspace. Show without looking back that $W$ has a kept complement.
+++ hint
A complement is the kernel of a projection. Which projections have a kept kernel?
+++ hint
Take any projection, move it by all elements of the group and take the average.
+++
Let $\pi_0$ be a linear map with $\pi_0(V) \subseteq W$ and $\pi_0(w) = w$ for $w \in W$. Put $\pi = \frac1{|G|}\sum_g \rho(g)\,\pi_0\,\rho(g)^{-1}$.

*It is a projection onto $W$.* Each term maps $V$ into $W$, as $W$ is kept. For $w \in W$ also $\rho(g)^{-1}w \in W$, so each term sends $w$ to $\rho(g)\rho(g)^{-1}w = w$. There are $|G|$ terms, so $\pi(w) = w$.

*It commutes with the group.* $\rho(h)\,\pi\,\rho(h)^{-1}$ is the same sum with $hg$ in place of $g$, and $hg$ runs once through $G$.

*The kernel.* Let $U = \ker \pi$. If $\pi(u) = 0$, then $\pi(\rho(h)u) = \rho(h)\pi(u) = 0$. So $U$ is kept. A vector $w \in W \cap U$ is $w = \pi(w) = 0$. And $v = \pi(v) + (v - \pi(v))$, where $\pi(v) \in W$ and $\pi(v - \pi(v)) = \pi(v) - \pi(v) = 0$. So $V = W \oplus U$.
:::

:::recall guess
If one may divide by the number of elements of the group, there always is one: the centre of all the moved complements. Modulo $2$ a group with an even number of elements has no such centre in general. This was your guess:
:::

The mean over a finite group is a sum. [Over which infinite groups can one still average?](/read/dev.grp.averaging.mean.no-order-to-divide-by) And one can write down all finite sums of elements of the group with complex numbers in front, where different elements count as independent, and multiply them by multiplying out. [This gives a ring, and for a finite group it splits into blocks of matrices](/read/dev.grp.averaging.ring.one-one-four).

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Choose without looking at the group, move your choice by all elements, and take the average. The group only changes the order of the terms.
- One must average things for which averages of good ones are good. Projections onto the same subspace are such things.
- One divides once, by the order of the group. If this is zero in the field, then among the lists indexed by the group those with the sum zero have no kept complement.
- Over the real numbers one can average a scalar product. So a finite group of matrices is a group of orthogonal ones in a suitable basis.
:::

## Problems

::problem x.grp.extensions.representations-and-maschke.14

::problem x.grp.extensions.representations-and-maschke.18

:::write lift-fixed proof | Lifting what does not move
A finite group $G$ acts linearly on $V$ and on $V'$ over a field $F$, and $T : V \to V'$ is a linear map onto $V'$ with $T\rho(g) = \rho'(g)T$ for all $g$.

(a) Let $|G|$ be not zero in $F$, and let $v' \in V'$ be a vector that no element of $G$ moves. Show that there is a $v \in V$ with $Tv = v'$ that no element of $G$ moves.

(b) Now $|G|$ may be zero in $F$. Give an example with $F = \mathbb F_2$ where such a $v$ does not exist.
+++ hint
(a) Begin with any $v_0$ with $Tv_0 = v'$. What are its images good for?
+++
(a) Choose $v_0$ with $Tv_0 = v'$, and let $v = \frac1{|G|}\sum_g \rho(g)v_0$. Then $\rho(h)v = v$ for each $h$. And
$$Tv = \frac1{|G|}\sum_g T\rho(g)v_0 = \frac1{|G|}\sum_g \rho'(g)v' = \frac1{|G|}\,|G|\,v' = v' .$$

(b) Let $G$ have two elements and let the second one exchange the two places of $V = \mathbb F_2^2$. Let $V' = \mathbb F_2$ with $\rho'(g) = 1$, and $T(x, y) = x + y$. Then $T$ is onto and commutes with the group. The vector $1 \in V'$ does not move. It is the image of $(1, 0)$ and $(0, 1)$ only, and these are exchanged.
:::

:::write index-is-enough proof | An index instead of the order
Let $G$ be a finite group that acts linearly on $V$ over $F$, and $W$ a kept subspace. Let $H$ be a subgroup of $G$ whose index $m = [G : H]$ is not zero in $F$. Suppose that $W$ has a complement that is kept by $H$.

(a) Show that $W$ has a complement that is kept by $G$.

(b) Explain with this why the lists of three numbers modulo $2$ could be split, although the group has six elements.
+++ hint
(a) Let $\pi_0$ be a projection that commutes with $H$. Why are $\rho(g)\pi_0\rho(g)^{-1}$ and $\rho(g')\pi_0\rho(g')^{-1}$ equal if $g' = gh$ with $h \in H$?
+++
(a) Let $\pi_0$ be the projection onto $W$ along the complement that $H$ keeps. It commutes with $H$: for $w \in W$ and $u$ in the complement $\pi_0\rho(h)(w + u) = \rho(h)w = \rho(h)\pi_0(w + u)$. If $g' = gh$ with $h \in H$, then $\rho(g')\,\pi_0\,\rho(g')^{-1} = \rho(g)\,\rho(h)\pi_0\rho(h)^{-1}\,\rho(g)^{-1} = \rho(g)\,\pi_0\,\rho(g)^{-1}$. So this projection depends only on the coset $gH$. Let $\pi$ be the average over the $m$ cosets. It is a projection onto $W$, since one divides $m$ copies of $w$ by $m$. Multiplication by an element of $G$ from the left permutes the cosets. So $\pi$ commutes with $G$, and $\ker \pi$ is a kept complement.

(b) Let $H$ consist of the two elements that leave the third place alone. The line spanned by $(0, 0, 1)$ is a complement of $S$, and $H$ keeps it. The index is $3$, and this is $1$ modulo $2$.

*In general let $p$ be a prime number that is $0$ in the field, and let $|G| = p^km$, where $p$ does not divide $m$. There is [a subgroup of order $p^k$](/atom/grp.sylow.existence). Its index $m$ is not zero in the field, so it is enough to look for a complement that this subgroup keeps.*
:::
