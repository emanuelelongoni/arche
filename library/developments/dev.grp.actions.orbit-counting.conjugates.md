---
id: dev.grp.actions.orbit-counting.conjugates
title: How many conjugates has a subgroup or an element?
status: draft
commission: conjugates in docs/proposals/levels/designs/orbit-counting.yaml
purpose: >-
  For a reader who knows orbits and stabilisers: why an element has as many conjugates as its centraliser has cosets,
  why the conjugates of a proper subgroup never fill a finite group, and why a finite group that can carry every point to every other, where there are at least two points, has an element that moves them all.
raised: 2026-12-27
mathematics-changed: no
assumes:
  - {atom: grp.actions.orbit-stabiliser-bijection, capability: apply}
  - {atom: grp.actions.orbit-counting, capability: apply}
  - {atom: grp.cosets.centraliser, capability: state}
  - {atom: grp.cosets.conjugate-subgroup, capability: apply}
---

Hold a ball by its centre, and consider all its rotations. They form a group $G$. The rotations about the vertical axis form a subgroup $H$. The rotations about another axis form another subgroup. It is a conjugate of $H$: if $g$ carries the vertical axis to the new one, it is $gHg^{-1}$, which means: go back, turn about the vertical axis, and return.

It is known that every rotation of a ball has an axis. So each element of $G$ lies in some conjugate of $H$. The conjugates of a rather small subgroup fill the whole group.

Can this happen in a finite group?

:::write guess short | A guess
Let $H$ be a subgroup of a finite group $G$, but not all of $G$. Can the subgroups $gHg^{-1}$ together contain every element of $G$? Say what you expect, and what you would have to count to be sure.
:::

One way to answer this is to ask how many conjugates there can be.

## Conjugates of an element

The conjugates of an element $x$ are the elements $gxg^{-1}$, with $g$ in $G$. Together they form the *conjugacy class* of $x$. Different $g$ can give the same conjugate. So the class may be much smaller than $G$. How large is it?

Look at the symmetries of a square. There are [four reflections][^axes].

[^axes]: ![axes]
  The axes of the four reflections of a square.

:::pause
Is the reflection in a diagonal conjugate to the reflection in the other diagonal? And to the one in the vertical axis?
+++
If $s$ is the reflection in a line and $g$ is a symmetry, then $gsg^{-1}$ is the reflection in the line to which $g$ carries the first one. For it leaves each point of this line where it is, and only $e$ and the reflection in the line do that. It is not $e$, since $s$ is not. A quarter turn carries one diagonal to the other. So the first two are conjugate. No symmetry of the square carries a diagonal to the vertical axis, for a diagonal goes through corners and the axis does not. So the last one is not conjugate to them.
:::

So the class of $s$, the reflection in a diagonal, has two elements. The group has eight. Which $g$ satisfy $gsg^{-1} = s$? This says $gs = sg$. So these are the elements that commute with $s$. They form the *centraliser* $C_G(s)$. A symmetry $g$ does so exactly when it carries the diagonal to itself. There are four: $e$, the half turn, and the reflections in the two diagonals. And $8/4 = 2$.

:::note
![cosets]
The eight symmetries, where $r$ is a quarter turn. The four in the left box commute with $s$. The four in the right box, a left coset of them, turn $s$ into the other reflection $r^2s$.
:::

:::atom grp.cosets.class-size-is-index | As many conjugates as cosets
Let $x$ be an element of a group $G$. The map

$$g\,C_G(x) \mapsto gxg^{-1}$$

is a bijection from the left cosets of the centraliser of $x$ to the conjugacy class of $x$. So the class has $[G : C_G(x)]$ elements.
:::

:::aloud
$[G : C_G(x)]$ | the index of the centraliser of x in G
:::

:::atom grp.cosets.class-size-is-index.proof-orbit-stabiliser | It is an orbit
Let $G$ act on itself by $g \cdot y = gyg^{-1}$. This is an action, since $g(hyh^{-1})g^{-1} = (gh)y(gh)^{-1}$. The orbit of $x$ is its conjugacy class. The stabiliser of $x$ consists of the $g$ with $gxg^{-1} = x$, and this is $C_G(x)$. The points of an orbit correspond to the left cosets of the stabiliser.
:::

If $G$ is finite, the size of the class times the size of the centraliser is $|G|$. So each of the two numbers gives the other.

Here is how one uses this. In $S_n$, the group of all permutations of $1, \ldots, n$, the conjugate $g\,(a\ b \ldots)\,g^{-1}$ of a cycle is the cycle $(g(a)\ g(b) \ldots)$: one replaces each entry by its image under $g$. And the conjugate of a product is the product of the conjugates. So conjugate permutations have cycles of the same lengths. Conversely, if two permutations have cycles of the same lengths, write the cycles of the one under those of the other, together with the points that stay, and let $g$ carry each entry to the one below it. So two permutations are [conjugate in $S_n$](/read/dev.grp.permutations.conjugacy-is-cycle-type.other-names) exactly when their cycles have the same lengths.

:::pause
How many elements of $S_4$ commute with $(1\,2)(3\,4)$?
+++
The conjugates of $(1\,2)(3\,4)$ are the products of two disjoint transpositions. There are three. So $24/3 = 8$ elements commute with it.
:::

::drills class-and-centraliser

::live grp-actions/own-cosets show=element

The size of a class divides the order of a finite group. This is a strong condition. For instance, the group $A_4$ has twelve elements, and eight of them are three-cycles. In $S_4$ these eight form one class.

:::pause
Can the eight three-cycles be one class in $A_4$ too?
+++
No, since $8$ does not divide $12$. In fact they fall into two classes with four elements each. For in $S_4$ only $24/8 = 3$ elements commute with $(1\,2\,3)$, namely $e$, itself and its inverse. All three lie in $A_4$, and $12/3 = 4$.
:::

Which classes have only one element?

:::atom grp.cosets.class-of-central-element | Classes with one element
The class of $x$ is $\lbrace x \rbrace$ exactly when $x$ commutes with every element of $G$. So $G$ is abelian exactly when all its classes have only one element.
:::

:::atom grp.cosets.eg-classes-of-small-groups | Four small groups
Here $D_4$ is the group of the symmetries of a square, and $Q_8$ is the quaternion group with the elements $\pm 1$, $\pm i$, $\pm j$, $\pm k$, where $i^2 = j^2 = k^2 = ijk = -1$.

| group | sizes of the classes |
|---|---|
| $S_3$ | $1, 3, 2$ |
| $D_4$ | $1, 1, 2, 2, 2$ |
| $Q_8$ | $1, 1, 2, 2, 2$ |
| $A_4$ | $1, 3, 4, 4$ |

In $S_3$ they are the identity, the three transpositions and the two three-cycles. In $Q_8$ they are $\lbrace 1 \rbrace$, $\lbrace -1 \rbrace$, $\lbrace \pm i \rbrace$, $\lbrace \pm j \rbrace$ and $\lbrace \pm k \rbrace$.
:::

The groups $D_4$ and $Q_8$ have the same sizes, and yet they are not isomorphic: $D_4$ has five elements of order $2$, and $Q_8$ has only one. So the sizes of the classes do not determine the group.

## Conjugates of a subgroup

The conjugates of a subgroup $H$ are the subgroups $gHg^{-1}$. Here one asks which $g$ satisfy $gHg^{-1} = H$. These form a subgroup too, the *normaliser* $N_G(H)$. It contains $H$. Here $g$ need not commute with the elements of $H$. It may exchange them among themselves.

:::aloud
$gHg^{-1}$ | g H g inverse
$N_G(H)$ | the normaliser of H in G
:::

:::atom grp.cosets.conjugates-of-subgroup-count | The same count for subgroups
Let $H$ be a subgroup of a group $G$. The map $g\,N_G(H) \mapsto gHg^{-1}$ is a bijection from the left cosets of the normaliser to the conjugates of $H$. So $H$ has $[G : N_G(H)]$ conjugates. If $[G : H]$ is finite, their number divides it.
:::

The reason is the same: $G$ acts on its subgroups by conjugation, and $N_G(H)$ is the stabiliser of $H$. As $H \le N_G(H) \le G$, the index of $H$ is the product $[G : N_G(H)]\,[N_G(H) : H]$.

So $H$ has at most $[G : H]$ conjugates, if this index is finite. A large subgroup has few of them.

::drills normaliser

:::pause
Let $G$ be finite with $|G| = 60$, and let $H$ be a subgroup with $12$ elements. Can the conjugates of $H$ together contain all $60$ elements?
+++
No. There are at most five conjugates, with $12$ elements each. That would make $60$, just enough. But $e$ lies in all of them and has been counted five times. So there are at most $5 \cdot 11 + 1 = 56$ elements.
:::

:::atom grp.actions.union-of-conjugates | Too few to fill the group
Let $G$ be finite and $H$ a subgroup with $H \neq G$. All conjugates of $H$ together have at most $|G| - [G : H] + 1$ elements. So some element of $G$ lies in no conjugate of $H$.
:::

:::atom grp.actions.union-of-conjugates.proof-count-non-identity-elements | They share the identity
There are at most $[G : H]$ conjugates. Each has $|H|$ elements, and one of them is $e$. So besides $e$ they have together at most $[G : H](|H| - 1) = |G| - [G : H]$ elements. With $e$ this is $|G| - [G : H] + 1$. As $H \neq G$, the index is at least $2$, so this number is smaller than $|G|$.
:::

If there are as many as $[G : H]$ conjugates, it is [the one common element][^petals] that decides. If they had nothing in common, the count would not exclude that they fill the group.

[^petals]: ![petals]
  Conjugates of a subgroup $H$ of a finite group $G$. Each petal is one of them. All of them contain $e$, and two of them may have even more in common.

:::recall guess
What did you expect, and what did you want to count?
:::

::drills union

::live grp-actions/own-cosets show=union

## Without fixed points

There is a second way to say this. It is about actions.

Suppose that a finite group moves the points of a set, and that it can carry any point to any other. We then say that it acts *transitively*. Is there one element that moves all points at once?

:::pause
Take the rotations of a cube, acting on the four long diagonals. Find a rotation that carries no diagonal to itself.
+++
A quarter turn about the vertical axis does so. It carries each upper corner to the next one, and with it the diagonal that begins there. Each of the four diagonals has exactly one upper corner.
:::

:::atom grp.actions.derangement-exists | An element that moves every point
Let a finite group $G$ act transitively on a set $X$ with at least two points. Then some element of $G$ fixes no point of $X$.
:::

:::atom grp.actions.derangement-exists.proof-average-one-and-the-identity-fixes-more | Someone is below the average
The set $X$ is one orbit of a finite group, so it is finite. The number of orbits is [the average number of fixed points][^average]. There is one orbit, so the average is $1$. The identity fixes all points, and these are at least two. So it lies above the average. Then some other element must lie below it. The only number of points below $1$ is $0$.
:::

[^average]: ![average]
  The $24$ elements of $S_4$, sorted by the number of points among $1, 2, 3, 4$ that they fix. The lighter dot is the identity. The average is $1$.

What has this to do with conjugates? Let $H$ be the stabiliser of a point $x$. Then $gHg^{-1}$ is the stabiliser of $g \cdot x$, for $k$ fixes $g \cdot x$ exactly when $g^{-1}kg$ fixes $x$. As the action is transitive, the conjugates of $H$ are the stabilisers of all the points. So an element lies in some conjugate of $H$ exactly when it fixes some point. And $H \neq G$ says that there are at least two points.

One can go back too. Let $G$ act on the left cosets of any subgroup $H$ by $g \cdot aH = gaH$. This action is transitive, and $H$ is the stabiliser of the coset $H$. So the two theorems say the same.

So we have two proofs of one fact. The first counts elements of subgroups and uses that $e$ is common to all. The second takes an average and uses that $e$ fixes too much. In both, the identity uses up more than its share: it is counted once for every conjugate, or for every point.

::drills moves-everything

## Why the ball is different

The group of the rotations of a ball is filled by the conjugates of one subgroup. So something in the proof must fail for infinite groups. Here is another case, in which everything can be calculated.

:::atom grp.actions.false-no-group-is-a-union-of-conjugates | Without "finite"
*"No group is the union of the conjugates of a proper subgroup."*

Let $G$ be the group $GL_2(\mathbb{C})$ of the invertible $2 \times 2$ matrices with complex entries, and let $B$ be the subgroup of the upper triangular ones. This is not all of $G$, so it is a *proper* subgroup. Each matrix $M$ in $G$ has an eigenvector $v$. Choose a basis whose first vector is $v$. In this basis $M$ becomes an upper triangular matrix. So $M = PTP^{-1}$ with $T$ in $B$, where $P$ has the basis vectors as its columns. So $M$ lies in $PBP^{-1}$.
:::

For an infinite group the count does not give a number smaller than $|G|$, and so nothing can be concluded from it.

:::atom grp.actions.false-derangement-in-infinite-groups | The same for actions
*"If a group acts transitively on a set with at least two elements, some element of the group fixes no point."*

The same group acts on the lines through $0$ in $\mathbb{C}^2$. It can carry any line to any other. But each matrix has an eigenvector, and so it carries the line of this vector to itself.
:::

:::pause
Where do these examples break if one takes real numbers instead of complex ones?
+++
A real $2 \times 2$ matrix need not have a real eigenvector. A quarter turn of the plane carries no line through $0$ to itself. So it lies in no conjugate of the group of the upper triangular matrices.
:::

The conjugates of a proper subgroup can fill a group only if the index of the subgroup is infinite. It is not enough that the group is infinite. If $H \neq G$ has a finite index $n$, some element still lies in no conjugate of $H$, however large $G$ is. For $G$ permutes the $n$ cosets of $H$, and only finitely many different permutations occur. They form a finite group that acts transitively on at least two points. So some $g$ moves every coset, and such a $g$ lies in no conjugate of $H$. For the ball the index is infinite, since the vertical axis can be carried to infinitely many others.

## What to take with you

- If you want to know how many conjugates something has, ask what commutes with it, or what leaves it as a whole where it is. These elements form a subgroup, and its index is the answer.
- In a finite group, a small class means a large centraliser, and the other way round.
- If several finite sets share an element, their union has fewer elements than their sizes add up to.
- If finitely many of the numbers $0, 1, 2, \ldots$, repeated or not, have the average $1$, and one of them is larger than $1$, then another one is $0$.

:::write whole-proof proof | Too few, with nothing in front of you
Let $H$ be a subgroup of a finite group $G$ with $H \neq G$. Prove that some element of $G$ lies in no conjugate $gHg^{-1}$. Say where you use that $G$ is finite.
+++ hint
How many conjugates are there at most? Which element do they all contain?
+++
If $g' = gh$ with $h$ in $H$, then $g'Hg'^{-1} = ghHh^{-1}g^{-1} = gHg^{-1}$. So the conjugate depends only on the left coset $gH$, and there are at most $[G : H]$ conjugates.

Each has $|H|$ elements, and one of them is $e$. So together they have at most $[G : H](|H| - 1) + 1 = |G| - [G : H] + 1$ elements. As $H \neq G$, the index is at least $2$, and this number is smaller than $|G|$.

That $G$ is finite was used in the counting. For an infinite group such a count does not come out smaller than $|G|$.
:::

## Problems

In the second problem, to sort the given subgroups into classes means to say which of them are conjugate to each other. Here $\langle a \rangle$ is the subgroup of the powers of $a$.

::problem x.grp.cosets.centre-and-centralisers.21

::problem x.grp.cosets.conjugation.08

::problem x.grp.cosets.conjugation.10

::problem x.grp.actions.orbit-counting.16
