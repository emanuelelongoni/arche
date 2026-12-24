---
id: dev.grp.sylow.order-sixty.only-one-simple-group
title: Why is there only one simple group with sixty elements?
status: draft
commission: the entry "sixty" in docs/vision/maps/one-prime.md (inquiry "one prime at a time", the spine)
checks: dev.grp.sylow.order-sixty.only-one-simple-group/checks/
purpose: >-
  The rotations of an icosahedron and the even permutations of five things are both simple groups of order
  sixty, and they are the same group. The reader derives this from the word "simple" and the number alone:
  the Sylow counts come out as the numbers of axes, and among the Sylow subgroups there are five things to
  permute. A second proof starts from six things and pays with the simplicity of a larger group.
assumes:
  - {atom: grp.sylow.counting, capability: apply}
  - {atom: grp.sylow.sylow-count-factorial, capability: apply}
  - {atom: grp.sylow.elements-of-order-p, capability: apply}
  - {atom: grp.actions.coset-action, capability: apply}
  - {atom: grp.permutations.sign, capability: apply}
  - {atom: grp.pgroups.order-p-squared, capability: state}
---

An icosahedron has $12$ corners, $20$ faces and $30$ edges. How many rotations carry it to itself?

A rotation has an axis, and the axis passes through [two opposite corners, two opposite faces or two opposite edges][^axes]. So there are $6$ axes of the first kind, each with four rotations; $10$ of the second, each with two; and $15$ of the third, each with one, a half turn. With the identity that makes

$$1 + 6 \cdot 4 + 10 \cdot 2 + 15 \cdot 1 = 60 .$$

[^axes]: ![axes]
  An icosahedron from the front, with one axis through two corners. A fifth of a turn about it carries the solid to itself.

Now take something that has no shape at all, the even permutations of five things. There are $60$ of them, too. Besides the identity there are $24$ cycles of length five, $20$ of length three, and $15$ products of two transpositions, such as $(1\,2)(3\,4)$. The same numbers.

Is this an accident? The rotations have no five things in sight. But both groups are simple, and we shall see that for a group with sixty elements this one word decides everything.

## What the word gives

Let $G$ be a simple group with $60 = 4 \cdot 3 \cdot 5$ elements. We know nothing else. Then no Sylow subgroup is normal. And if $G$ has a subgroup of index $k > 1$, or $k > 1$ Sylow subgroups for some prime, it moves $k$ things about. The elements that move none of them form a normal subgroup, and it is not $G$, so it is $\lbrace e \rbrace$. Hence $G$ is a group of permutations of $k$ things, and $60$ divides $k!$. So $k$ is at least $5$. *$G$ cannot act on two, three or four things* without leaving them all in place.

- For the prime $5$ the allowed numbers are $1$ and $6$. So there are $6$ subgroups of order $5$.
- For the prime $3$ they are $1$, $4$ and $10$. So there are $10$ subgroups of order $3$.

These are the axes of the icosahedron, through the corners and through the faces. We had only a number and a word, and they have come back. The six subgroups hold $24$ elements and the ten hold $20$, so with $e$ there are $45$, and $15$ elements are left for everything else.

::check check-01

## Looking for five things

To show that $G$ is $A_5$ we have to find five things in $G$ for it to permute. If they are there, the rest is easy. $G$ becomes a group of permutations of five things. The even ones among its elements make up all of $G$ or a subgroup of index $2$, and we saw that there is no subgroup of index $2$. So $G$ is a subgroup of $A_5$, and [both have sixty elements][^full].

[^full]: The number $60$ comes in once more here: it is half of $5!$, so nothing is left over.

Where are the five things? There are six subgroups of order $5$ and ten of order $3$, so these will not do. The prime $2$ is left. The number of Sylow $2$-subgroups divides $15$ and is odd: $1$, $3$, $5$ or $15$. The first two are excluded. If it is $5$, we are done.

And if it is $15$? Then we have fifteen subgroups of order $4$, with three elements each besides $e$, and only fifteen elements for them all. They [cannot keep out of each other's way][^crowd]. So there are two different Sylow $2$-subgroups $S$ and $T$ that share an element $z$ other than $e$. A group of order $4$ is abelian, so everything in $S$ commutes with $z$, and everything in $T$ does.

Let $M$ be the subgroup of all elements that commute with $z$. It contains $S$, so its order is a multiple of $4$. It contains $T$ too, so it is larger than $4$. That leaves $12$, $20$ and $60$.

- If it is $60$, then $z$ commutes with everything, and the powers of $z$ form a normal subgroup.
- If it is $20$, then $M$ has index $3$, and $G$ cannot act on three things.
- So it is $12$, and $M$ has index $5$.

[^crowd]: ![crowd]
  Fifteen subgroups would need forty-five places, and there are fifteen.

And $G$ moves the five cosets of $M$. In either case there are five things.

:::atom grp.sylow.simple-of-order-60 | One group
Every simple group with $60$ elements is isomorphic to $A_5$.
:::

:::pause
We argued separately for $5$ and for $15$ Sylow $2$-subgroups. Now that the proof is finished, which of the two is it?
+++
It is $5$. We know now that $G$ is $A_5$, and there a Sylow $2$-subgroup consists of $e$ and the three products of two transpositions that keep one of the points. It belongs to that point, and there are five points. So the case of fifteen never happens. But we could not say so before we knew the group, and the proof had to be ready for it.
:::

::check check-02

## The five things in the icosahedron

So if the group of rotations of the icosahedron is simple, there must be five things in the icosahedron that it permutes. The proof says where to look. They belong to the Sylow $2$-subgroups, and these are made of half turns.

Take a half turn about an axis through two opposite edges. Among the other axes of this kind there are two that are perpendicular to it and to each other. [The three half turns][^triple] and the identity form a group of order $4$. The fifteen axes fall into five such triples, and each rotation carries triples to triples.

[^triple]: ![triple]
  Three perpendicular rectangles, whose twelve corners are the corners of the icosahedron. The three axes pass through the midpoints of their short sides.

:::atom grp.zoo.a5-icosahedron | The rotations of the icosahedron
The rotations of space that carry a regular icosahedron to itself form a group with $60$ elements. The $15$ axes through midpoints of opposite edges fall into five triples of perpendicular axes, the rotations permute the triples, and this is an isomorphism of the group of rotations with $A_5$.
:::

And is the group of rotations simple? One can find out by looking at two axes through corners.

:::atom grp.sylow.order-60-several-sylow-5 | How to recognise it
A group with $60$ elements that has more than one subgroup of order $5$ is simple.
:::

A fifth of a turn about one axis and a fifth of a turn about another generate different subgroups. So the group is simple, and it is $A_5$. For sixty elements the whole question comes down to one number: either $n_5$ is $1$, and there is a normal subgroup of order $5$, or it is $6$, and we know the group.

::check check-03

:::pause
There are other groups with $60$ elements, such as $C_{60}$ and the group $D_{30}$ of the symmetries of a polygon with thirty sides. Where does the proof use that $G$ is simple?
+++
At the start, and then again and again. It is why $n_5$ and $n_3$ are not $1$. It is why $G$ cannot act on two, three or four things. It is why the element $z$ does not commute with everything. And it is why different elements of $G$ move the five things differently. In $D_{30}$ the first of these already fails, because its rotations contain the only subgroup of order $5$.
:::

## Six things instead

We passed over the six subgroups of order $5$, because we wanted five things and not six. Suppose we are stubborn and take them.

$G$ permutes them, by even permutations as before, so $G$ is a subgroup $K$ of $A_6$. Since $A_6$ has $360$ elements, $K$ has index $6$. It does not look like $A_5$ sitting in $A_6$, for $A_5$ keeps one of the six points, and $K$ carries any of them to any other. But let us now forget $G$ and look at $A_6$. It acts on the six cosets of $K$. The group $A_6$ is simple, so this is again a homomorphism to the even permutations of six things in which nothing is lost: an isomorphism from $A_6$ to $A_6$. The elements that keep the coset $K$ are those of $K$. So the isomorphism carries $K$ to [the elements that keep one point of six][^outer], and these form $A_5$.

[^outer]: So $A_6$ has an isomorphism to itself that takes a subgroup keeping a point to one that keeps none. It cannot come from renumbering the six points.

::proofs two-ways

The first proof needs all three primes and some care with the overlap. The second needs one prime and no care, but it uses that $A_6$ is simple, and that is a larger fact than the one we are proving.

::check check-04

## What to take with you

- To show that an unknown group is a known group of permutations, find the right number of things in it. Sylow subgroups are the first place to look, and the cosets of a subgroup are the second.
- When a simple group acts and something moves, nothing is lost. So a simple group with $N$ elements never acts on $k$ things if $N$ does not divide $k!$, except by leaving them all in place.
- If there are more subgroups than their elements allow, two of them overlap. Take an element that they share, and look at everything that commutes with it.
- Do not be troubled by a case that turns out not to happen. Before the end of the proof you could not have known.

## Problems

The third contains a wrong step. The last leads further into $A_6$.

::problem x.grp.sylow.order-60-and-168.03

::problem x.grp.sylow.order-60-and-168.10

::problem x.grp.sylow.order-60-and-168.07

::problem x.grp.sylow.order-60-and-168.16
