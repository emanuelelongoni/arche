---
id: dev.grp.actions.orbit-counting.conjugates
title: How many conjugates has a subgroup or an element?
status: draft
commission: conjugates in docs/proposals/levels/designs/orbit-counting.yaml
purpose: >-
  For a reader who knows orbits and stabilisers: why an element has as many conjugates as its centraliser has cosets,
  why the conjugates of a proper subgroup never fill a finite group, and why a group that moves every point to every
  other has an element that moves them all.
assumes:
  - {atom: grp.actions.orbit-stabiliser-bijection, capability: apply}
  - {atom: grp.actions.orbit-counting, capability: apply}
  - {atom: grp.cosets.centraliser, capability: state}
  - {atom: grp.cosets.conjugate-subgroup, capability: apply}
---

Hold a ball by its centre, and consider all its rotations. They form a group $G$. The rotations about the vertical axis form a subgroup $H$. The rotations about another axis form another subgroup. It is a conjugate of $H$: if $g$ carries the vertical axis to the new one, it is $gHg^{-1}$, which means: go back, turn about the vertical axis, and return.

It is known that every rotation of a ball has an axis. So each element of $G$ lies in some conjugate of $H$. The conjugates of a rather small subgroup fill the whole group.

Can this happen in a finite group? To answer this we have to know how many conjugates there are.

## Conjugates of an element

The conjugates of an element $x$ are the elements $gxg^{-1}$, with $g$ in $G$. Together they form the *conjugacy class* of $x$. Different $g$ can give the same conjugate. So the class is usually smaller than $G$. How much smaller?

Look at the symmetries of a square. Let $r$ be a quarter turn. There are [four reflections][^axes].

[^axes]: ![axes]
  The axes of the four reflections of a square.

:::pause
Is the reflection in a diagonal conjugate to the reflection in the other diagonal? And to the one in the vertical axis?
+++
If $s$ is the reflection in a line and $g$ is a symmetry, then $gsg^{-1}$ is the reflection in the line to which $g$ carries the first one. A quarter turn carries one diagonal to the other. So the first two are conjugate. No symmetry of the square carries a diagonal to the vertical axis, for a diagonal goes through corners and the axis does not. So the last one is not conjugate to them.
:::

So the class of $s$, the reflection in a diagonal, has two elements. The group has eight. Which $g$ satisfy $gsg^{-1} = s$? This says $gs = sg$. So these are the elements that commute with $s$. They form the *centraliser* $C_G(s)$. It consists of $e$, the half turn, and the reflections in the two diagonals. And $8/4 = 2$.

:::atom grp.cosets.class-size-is-index | As many conjugates as cosets
Let $x$ be an element of a group $G$. The map

$$g\,C_G(x) \mapsto gxg^{-1}$$

is a bijection from the left cosets of the centraliser of $x$ to the conjugacy class of $x$. So the class has $[G : C_G(x)]$ elements.
:::

:::atom grp.cosets.class-size-is-index.proof-orbit-stabiliser | It is an orbit
Let $G$ act on itself by $g \cdot y = gyg^{-1}$. This is an action, since $g(hyh^{-1})g^{-1} = (gh)y(gh)^{-1}$. The orbit of $x$ is its conjugacy class. The stabiliser of $x$ consists of the $g$ with $gxg^{-1} = x$, and this is $C_G(x)$. The points of an orbit correspond to the left cosets of the stabiliser.
:::

If $G$ is finite, the size of the class times the size of the centraliser is $|G|$. So each of the two numbers gives the other.

:::pause
How many elements of $S_4$ commute with $(1\,2)(3\,4)$?
+++
In $S_n$ two permutations are conjugate exactly when their cycles have the same lengths. So the conjugates of $(1\,2)(3\,4)$ are the products of two disjoint transpositions. There are three. So $24/3 = 8$ elements commute with it.
:::

The size of a class divides the order of a finite group. This is a strong condition. For instance, the group $A_4$ has twelve elements, and eight of them are three-cycles. In $S_4$ these eight form one class.

:::pause
Can the eight three-cycles be one class in $A_4$ too?
+++
No, since $8$ does not divide $12$. In fact they fall into two classes with four elements each.
:::

Which classes have only one element?

:::atom grp.cosets.class-of-central-element | Classes with one element
The class of $x$ is $\lbrace x \rbrace$ exactly when $x$ commutes with every element of $G$. So $G$ is abelian exactly when all its classes have only one element.
:::

:::atom grp.cosets.eg-classes-of-small-groups | Four small groups
Here $D_4$ is the group of the symmetries of a square, and $Q_8$ is the quaternion group with the elements $\pm 1$, $\pm i$, $\pm j$, $\pm k$.

| group | sizes of the classes |
|---|---|
| $S_3$ | $1, 3, 2$ |
| $D_4$ | $1, 1, 2, 2, 2$ |
| $Q_8$ | $1, 1, 2, 2, 2$ |
| $A_4$ | $1, 3, 4, 4$ |

In $S_3$ they are the identity, the three transpositions and the two three-cycles. In $Q_8$ they are $\lbrace 1 \rbrace$, $\lbrace -1 \rbrace$, $\lbrace \pm i \rbrace$, $\lbrace \pm j \rbrace$ and $\lbrace \pm k \rbrace$.
:::

The groups $D_4$ and $Q_8$ have the same sizes, and yet they are not isomorphic. So the sizes of the classes do not determine the group.

## Conjugates of a subgroup

For a subgroup $H$ one asks which $g$ satisfy $gHg^{-1} = H$. These form a subgroup too, the *normaliser* $N_G(H)$. It contains $H$. Here $g$ need not commute with the elements of $H$. It may exchange them among themselves.

:::atom grp.cosets.conjugates-of-subgroup-count | The same count for subgroups
The map $g\,N_G(H) \mapsto gHg^{-1}$ is a bijection from the left cosets of the normaliser to the conjugates of $H$. So $H$ has $[G : N_G(H)]$ conjugates. If $[G : H]$ is finite, their number divides it.
:::

The reason is the same: $G$ acts on its subgroups by conjugation, and $N_G(H)$ is the stabiliser of $H$. As $H \le N_G(H) \le G$, the index of $H$ is the product $[G : N_G(H)]\,[N_G(H) : H]$.

So $H$ has at most $[G : H]$ conjugates. A large subgroup has few of them.

:::pause
Let $G$ be finite with $|G| = 60$, and let $H$ be a subgroup with $12$ elements. How many elements can lie in the conjugates of $H$, all taken together?
+++
There are at most five conjugates, with $12$ elements each. That would make $60$, just enough. But $e$ lies in all of them and has been counted five times. So there are at most $5 \cdot 11 + 1 = 56$ elements.
:::

:::atom grp.actions.union-of-conjugates | Too few to fill the group
Let $G$ be finite and $H$ a subgroup with $H \neq G$. All conjugates of $H$ together have at most $|G| - [G : H] + 1$ elements. So some element of $G$ lies in no conjugate of $H$.
:::

:::atom grp.actions.union-of-conjugates.proof-count-non-identity-elements | They share the identity
There are at most $[G : H]$ conjugates. Each has $|H|$ elements, and one of them is $e$. So besides $e$ they have together at most $[G : H](|H| - 1) = |G| - [G : H]$ elements. With $e$ this is $|G| - [G : H] + 1$. As $H \neq G$, the index is at least $2$, so this number is smaller than $|G|$.
:::

So it is only [the one common element][^petals] that decides. If the conjugates had nothing in common, the count would not exclude that they fill the group.

[^petals]: ![petals]
  Conjugates of a subgroup $H$ of a finite group $G$. All of them contain $e$, and two of them may have even more in common.

## Without fixed points

There is a second way to say this. It is about actions.

Suppose that a finite group moves the points of a set, and that it can carry each point to each other one. Is there one element that moves all points at once?

:::pause
Take the rotations of a cube, acting on the four long diagonals. Find a rotation that carries no diagonal to itself.
+++
A quarter turn about the vertical axis does so. It carries each upper corner to the next one, and with it the diagonal that begins there.
:::

:::atom grp.actions.derangement-exists | An element that moves every point
Let a finite group $G$ act transitively on a set $X$ with at least two points. Then some element of $G$ fixes no point of $X$.
:::

:::atom grp.actions.derangement-exists.proof-average-one-and-the-identity-fixes-more | Someone is below the average
The number of orbits is [the average number of fixed points][^average]. There is one orbit, so the average is $1$. The identity fixes all points, and these are at least two. So it lies above the average. Then some other element must lie below it. The only number of points below $1$ is $0$.
:::

[^average]: ![average]
  The $24$ elements of $S_4$, sorted by the number of points among $1, 2, 3, 4$ that they fix. The average is $1$.

What has this to do with conjugates? Let $H$ be the stabiliser of a point $x$. Then $gHg^{-1}$ is the stabiliser of $g \cdot x$. As the action is transitive, the conjugates of $H$ are the stabilisers of all the points. So an element lies in some conjugate of $H$ exactly when it fixes some point. The two theorems say the same.

And one can go back too: each subgroup $H$ is the stabiliser of a point in a transitive action, namely of the coset $H$ among the left cosets of $H$.

So we have two proofs of one fact. The first counts elements of subgroups and uses that $e$ is common to all. The second takes an average and uses that $e$ fixes too much. In both it is the identity that is counted more often than others.

## Why the ball is different

The rotations of a ball fill the group with the conjugates of one subgroup. So something in the proof must fail for infinite groups. Here is another case, in which everything can be calculated.

:::atom grp.actions.false-no-group-is-a-union-of-conjugates | Without "finite"
*"No group is the union of the conjugates of a proper subgroup."*

Let $G$ be the group $GL_2(\mathbb{C})$ of the invertible $2 \times 2$ matrices with complex entries, and let $B$ be the subgroup of the upper triangular ones. Each matrix $M$ in $G$ has an eigenvector $v$. Choose a basis whose first vector is $v$. In this basis $M$ becomes an upper triangular matrix. So $M = PTP^{-1}$ with $T$ in $B$, where $P$ has the basis vectors as its columns. So $M$ lies in $PBP^{-1}$.
:::

The number $[G : H](|H| - 1) + 1$ has no meaning here, and so nothing can be concluded from it.

:::atom grp.actions.false-derangement-in-infinite-groups | The same for actions
*"If a group acts transitively on a set with at least two elements, some element of the group fixes no point."*

The same group acts on the lines through $0$ in $\mathbb{C}^2$. It can carry each line to each other one. But each matrix has an eigenvector, and so it carries the line of this vector to itself.
:::

:::pause
Where do these examples break if one takes real numbers instead of complex ones?
+++
A real $2 \times 2$ matrix need not have a real eigenvector. A quarter turn of the plane carries no line through $0$ to itself. So it lies in no conjugate of the group of the upper triangular matrices.
:::

What matters is that the index is infinite, not only the group. If $H \neq G$ has a finite index $n$, some element still lies in no conjugate of $H$, however large $G$ is. For $G$ permutes the $n$ cosets of $H$, and only finitely many different permutations occur. They form a finite group that acts transitively on at least two points.

## What to take with you

- If you want to know how many conjugates something has, ask what commutes with it, or what leaves it as a whole where it is. The index is the answer.
- In a finite group, a small class means a large centraliser, and the other way round.
- If sets of equal size share an element, they cannot fill as much as their sizes promise.
- If the average of some whole numbers is $1$ and one of them is larger, some other one is $0$.

## Problems

In the second problem $V$ is a subgroup with four elements, and to sort subgroups into classes means to put conjugate subgroups together.

::problem x.grp.cosets.centre-and-centralisers.21

::problem x.grp.cosets.conjugation.08

::problem x.grp.cosets.conjugation.10

::problem x.grp.actions.orbit-counting.16
