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
raised: 2026-12-27
mathematics-changed: yes
assumes:
  - {atom: grp.sylow.counting, capability: apply}
  - {atom: grp.sylow.sylow-count-factorial, capability: apply}
  - {atom: grp.sylow.elements-of-order-p, capability: apply}
  - {atom: grp.actions.coset-action, capability: apply}
  - {atom: grp.permutations.sign, capability: apply}
  - {atom: grp.pgroups.order-p-squared, capability: state}
---

An icosahedron has $12$ corners, $20$ faces and $30$ edges. How many rotations carry it to itself?

A rotation other than the identity has an axis, and the axis passes through [two opposite corners, two opposite faces or two opposite edges][^axes]. So there are $6$ axes of the first kind, each with four rotations; $10$ of the second, each with two; and $15$ of the third, each with one, a half turn. With the identity that makes

$$1 + 6 \cdot 4 + 10 \cdot 2 + 15 \cdot 1 = 60 .$$

[^axes]: ![axes]
  An icosahedron from the front, with one axis through two corners. A fifth of a turn about it carries the solid to itself.

Now take something that has no shape at all, the even permutations of five things. There are $60$ of them, too. Besides the identity there are $24$ cycles of length five, $20$ of length three, and $15$ products of two transpositions, such as $(1\,2)(3\,4)$. [The same numbers][^sixty].

[^sixty]: ![sixty]
  Both groups, sorted by the orders of their elements: $1$, $2$, $3$ and $5$.

:::write guess short | A guess
Is this an accident? What would convince you that the two groups are the same? What would the rotations have to permute?
:::

The rotations have no five things in sight. But both groups are simple. For the even permutations this is known, and for the rotations we shall see it. And for a group with sixty elements this one word decides everything.

## What the word gives

Let $G$ be a simple group with $60 = 4 \cdot 3 \cdot 5$ elements. We know nothing else. Then no Sylow subgroup is normal. And if $G$ has a subgroup of index $k > 1$, or $k > 1$ Sylow subgroups for some prime, it moves $k$ things about. The elements that move none of them form a normal subgroup, and it is not $G$, so it is $\lbrace e \rbrace$. Hence $G$ is a group of permutations of $k$ things, and $60$ divides $k!$. So $k$ is at least $5$. *$G$ cannot act on two, three or four things* without leaving them all in place.

- For the prime $5$ the allowed numbers are $1$ and $6$. So there are $6$ subgroups of order $5$.
- For the prime $3$ they are $1$, $4$ and $10$. So there are $10$ subgroups of order $3$.

These are the numbers of axes of the icosahedron, through the corners and through the faces. We had only a number and a word, and they have come back. The six subgroups hold $24$ elements and the ten hold $20$, so with $e$ there are $45$, and $15$ elements are left for everything else.

::drills what-it-has

## Looking for five things

To show that $G$ is $A_5$ we have to find five things that $G$ really moves. If they are there, the rest is easy. $G$ becomes a group of permutations of five things. The even ones among its elements make up all of $G$ or a subgroup of index $2$, and we saw that there is no subgroup of index $2$. So $G$ is isomorphic to a subgroup of $A_5$, and [both have sixty elements][^full].

[^full]: The number $60$ comes in once more here: it is half of $5!$, so nothing is left over.

Where are the five things? There are six subgroups of order $5$ and ten of order $3$, so these will not do. The prime $2$ is left. The number of Sylow $2$-subgroups divides $15$ and is odd: $1$, $3$, $5$ or $15$. The first two are excluded. If it is $5$, we are done.

And if it is $15$? Then we have fifteen subgroups of order $4$, with three elements each besides $e$, and only fifteen elements for them all. They [cannot keep out of each other's way][^crowd]. So there are two different Sylow $2$-subgroups $S$ and $T$ that share an element $z$ other than $e$. A group of order $4$ is abelian, so everything in $S$ commutes with $z$, and everything in $T$ does.

Let $M$ be the subgroup of all elements that commute with $z$. It contains $S$, so its order is a multiple of $4$. It contains $T$ too, so it is larger than $4$. That leaves $12$, $20$ and $60$.

- If it is $60$, then $z$ commutes with everything, and the powers of $z$ form a normal subgroup.
- If it is $20$, then $M$ has index $3$, and $G$ cannot act on three things.
- So it is $12$, and $M$ has index $5$.

[^crowd]: ![crowd]
  The fifteen elements that are left. Fifteen subgroups would need forty-five places, three for each. $S$ and $T$ share $z$. The element $e$ is not drawn.

And $G$ moves the five cosets of $M$. In either case there are five things.

:::atom grp.sylow.simple-of-order-60 | One group
Every simple group with $60$ elements is isomorphic to $A_5$.
:::

:::pause
We argued separately for $5$ and for $15$ Sylow $2$-subgroups. Now that the proof is finished, which of the two is it?
+++
It is $5$. We know now that $G$ is $A_5$, and there a Sylow $2$-subgroup consists of $e$ and the three products of two transpositions that keep one of the points. It belongs to that point, and there are five points. So the case of fifteen never happens. With more work one can exclude it directly. The proof does not need this: it finds five things in this case too.
:::

::drills the-proof

::live grp-sylow/sixty show=hunt

## The five things in the icosahedron

So if the group of rotations of the icosahedron is simple, there must be five things in the icosahedron that it permutes. The proof says where to look. They belong to the Sylow $2$-subgroups, and these are made of half turns.

Take a half turn about an axis through two opposite edges. Among the other axes of this kind exactly two are perpendicular to it, and they are perpendicular to each other. [The three half turns][^triple] and the identity form a group of order $4$. So each axis lies in one such triple, the fifteen axes fall into five triples, and each rotation carries triples to triples.

[^triple]: ![triple]
  Three perpendicular rectangles, whose twelve corners are the corners of the icosahedron. The three axes are not drawn. Each passes through the midpoints of the short sides of one rectangle.

:::atom grp.zoo.a5-icosahedron | The rotations of the icosahedron
The rotations of space that carry a regular icosahedron to itself form a group with $60$ elements. The $15$ axes through midpoints of opposite edges fall into five triples of perpendicular axes, the rotations permute the triples, and this is an isomorphism of the group of rotations with $A_5$.
:::

And is the group of rotations simple? One can find out by looking at two axes through corners.

:::atom grp.sylow.order-60-several-sylow-5 | How to recognise it
A group with $60$ elements that has more than one subgroup of order $5$ is simple.
:::

Its proof looks at the order of a normal subgroup and shows that there would be only one subgroup of order $5$. Now a fifth of a turn about one axis and a fifth of a turn about another generate different subgroups. So the group is simple, and it is $A_5$. For sixty elements the whole question comes down to one number: either $n_5$ is $1$, and there is a normal subgroup of order $5$, or it is $6$, and we know the group.

::drills recognise

:::pause
There are other groups with $60$ elements, such as $C_{60}$ and the group $D_{30}$ of the symmetries of a polygon with thirty sides. Where does the proof use that $G$ is simple?
+++
At the start, and then again and again. It is why $n_5$ and $n_3$ are not $1$. It is why $G$ cannot act on two, three or four things. It is why the element $z$ does not commute with everything. And it is why different elements of $G$ move the five things differently. In $D_{30}$ the first of these already fails, because its rotations contain the only subgroup of order $5$. In $C_{60}$ every subgroup is normal.
:::

## Six things instead

We passed over the six subgroups of order $5$, because we wanted five things and not six. Suppose we are stubborn and take them.

$G$ permutes them, by even permutations as before, and different elements give different permutations. So $G$ is isomorphic to a subgroup $K$ of $A_6$. Since $A_6$ has $360$ elements, $K$ has index $6$. It does not look like $A_5$ sitting in $A_6$, for $A_5$ keeps one of the six points, and $K$ carries any of them to any other. But let us now forget $G$ and look at $A_6$. It acts on the six cosets of $K$. The group $A_6$ is simple, so this is again a homomorphism to the even permutations of six things and it is injective: an isomorphism from $A_6$ to $A_6$. The elements that keep the coset $K$ are those of $K$. So the isomorphism carries $K$ to [the elements that keep one point of six][^outer], and these form $A_5$. So $G$ is isomorphic to $A_5$ once more.

[^outer]: So $A_6$ has an isomorphism to itself that takes a subgroup keeping no point to one that keeps a point. It cannot come from renumbering the six points.

::proofs two-ways

The first proof needs all three primes and some care with the overlap. The second needs one prime and no care, but it uses that $A_6$ is simple, and that is a larger fact than the one we are proving.

::drills embed

::live grp-sylow/sixty show=six

:::recall guess
What did you want the rotations to permute? Compare it with the five triples of axes, and with the way in which the proof found five things without looking at a solid.
:::

## What to take with you

- Every simple group with $60$ elements is isomorphic to $A_5$, and a group with $60$ elements is simple as soon as it has more than one subgroup of order $5$.
- To show that an unknown group is a known group of permutations, find the right number of things in it. Sylow subgroups are the first place to look, and the cosets of a subgroup are the second.
- When a simple group acts and something moves, different elements move the things differently. So a finite simple group with $N$ elements never acts on $k$ things if $N$ does not divide $k!$, except by leaving them all in place.
- If there are more subgroups than their elements allow, two of them share an element other than $e$. Take such an element, and look at everything that commutes with it.
- A proof may treat a case that never happens. It need not know this.

:::write whole-proof proof | Fifteen would be too many, from memory
Let $G$ be a simple group with $60$ elements, and suppose that it has fifteen subgroups of order $4$. You may use that $G$ has six subgroups of order $5$ and ten of order $3$, and no subgroup of index $2$, $3$ or $4$. Prove that $G$ has a subgroup of index $5$.
+++ hint
How many elements are left for the subgroups of order $4$? What follows for two of them?
+++
There are $6 \cdot 4 = 24$ elements of order $5$ and $10 \cdot 2 = 20$ of order $3$. With $e$ these are $45$. So the fifteen subgroups of order $4$ have only $15$ elements besides $e$ to share. If every two of them had only $e$ in common, they would need $45$.

So there are two different ones, $S$ and $T$, with a common element $z \neq e$. Groups of order $4$ are abelian. So the subgroup $M$ of the elements that commute with $z$ contains $S$ and $T$. Its order is a multiple of $4$, it is greater than $4$, and it divides $60$. So it is $12$, $20$ or $60$.

It is not $60$, for then the powers of $z$ would form a normal subgroup with $2$ or $4$ elements. It is not $20$, for there is no subgroup of index $3$. So it is $12$, and $M$ has index $5$.
:::

## Problems

The third contains a wrong step. The last leads further into $A_6$.

::problem x.grp.sylow.order-60-and-168.03

::problem x.grp.sylow.order-60-and-168.10

::problem x.grp.sylow.order-60-and-168.07

::problem x.grp.sylow.order-60-and-168.16
