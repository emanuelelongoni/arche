---
id: grp.permutations.an-simple
status: draft
reading: dev.grp.renaming.three-cycle.hundred-cards
says: 'Let $n \ge 5$. The even permutations of $n$ points form a group $A_n$ that has no normal subgroups except $\lbrace e \rbrace$ and $A_n$. So if a normal subgroup of $A_n$ contains one element besides $e$, it contains all.'
needs: 'Permutations written in cycles, and when they are even. A subgroup $N$ of $G$ is *normal* if $gxg^{-1}$ lies in $N$ for all $x$ in $N$ and $g$ in $G$. Products are read from right to left, and $gxg^{-1}$ has the cycles of $x$ with every entry $a$ replaced by $g(a)$.'
techniques:
  - atom: tech.commutate-to-shrink-support
    name: Do it, and undo it a little differently
    says: If $g$ moves few points, then so does $gxg^{-1}x^{-1}$, whatever $x$ is. Reach for it when you have an element that moves too much and need one that moves little.
  - atom: tech.build-normal-subgroups-from-classes
    name: Add up the sizes of classes
    says: A normal subgroup is a union of conjugacy classes, one of them $\lbrace e \rbrace$, and its size divides that of the group. For a single small group this is often enough. It never shows that a normal subgroup exists.
  - atom: tech.act-on-cosets
    name: Let a simple group act
    says: A simple group that moves anything at all moves faithfully. So it fits into the permutations of the things it moves. Reach for it to exclude subgroups of small index.
neighbours:
  same:
    items:
      - name: Every homomorphism from $A_n$ is injective or trivial
        says: The kernels of homomorphisms are the normal subgroups. This is the form in which the theorem is mostly used.
  stronger:
    items:
      - atom: grp.permutations.normal-subgroups-of-sn
        name: The normal subgroups of $S_n$
        says: For $n \ge 5$ they are $\lbrace e \rbrace$, $A_n$ and $S_n$. One meets a normal subgroup with $A_n$ and uses the theorem.
      - atom: grp.permutations.finitary-alternating-group-simple
        name: Infinitely many points
        says: The even permutations of an infinite set that move only finitely many points form a simple group. Any two of them live among finitely many points, and there the theorem applies.
  weaker:
    items:
      - atom: grp.permutations.a5-simple
        name: Five points
        says: For one group one can count. The count does not carry over to all $n$.
  elsewhere:
    items:
      - atom: grp.linear.psl-simple
        name: Matrices of determinant $1$, up to scalars
        how: only alike
        says: Over a field with $q$ elements these form a simple group too, apart from two small cases. The part of the circles of three is played by the transvections, matrices that move as little as possible.
      - atom: grp.homs.simple-abelian
        name: Groups of prime order
        how: only alike
        says: They are the only commutative simple groups, and they are simple because they have no subgroups except $\lbrace e \rbrace$ and themselves. $A_n$ with $n \ge 5$ has very many.
  confused:
    items:
      - atom: grp.permutations.false-an-simple-iff-n-at-least-5
        name: “$A_n$ is simple exactly for $n \ge 5$”
        says: 'False: $A_3$ has three elements and is simple.'
      - atom: grp.permutations.false-a4-is-simple
        name: “$A_4$ is simple”
        says: 'False: $e$ and the three products of two disjoint exchanges form a normal subgroup.'
      - name: “$A_n$ has no subgroups except the two”
        says: 'False. The word *normal* is essential. The even permutations that leave one point alone form a subgroup with $(n-1)!/2$ elements.'
  next:
    items:
      - atom: grp.permutations.small-index-in-an
        name: No subgroups of small index
        says: For $n \ge 5$ a subgroup of $A_n$ other than $A_n$ has at least the index $n$.
      - atom: fld.parameter.abel-ruffini
        name: No formula with roots for degree five
        says: One needs that $A_5$ cannot be taken apart into commutative pieces. A simple group that is not commutative cannot.
---

## All or nothing

Somebody gives you a rule by which every even permutation of the numbers $1$ to $20$ gets a colour. The rule is a mystery. You only know that the colour of a product depends on nothing but the colours of the factors. One day you notice that two different permutations have the same colour.

Then all have the same colour. There are more than $10^{18}$ of them.

For such a rule is a homomorphism from $A_{20}$ to a group of colours. Its kernel is normal. If $x$ and $y$ are different and have the same colour, then $x^{-1}y$ lies in the kernel and is not $e$. So the kernel is everything.

:::pause
Is this also true if the rule gives colours to all permutations of the $20$ numbers, and not only to the even ones?
+++
No. "Even" and "odd" are two colours that obey the rule. But this is the only exception: if two different *even* permutations have the same colour, then all even ones have, and there are at most two colours.
:::

## The move it allows

The theorem is used in two ways.

**Something forgets, so it forgets everything.** If $A_n$ acts on fewer than $n$ things and $n \ge 5$, there is no room for all of $A_n$. So something is forgotten. So nothing moves.

**Something is described without names, so it makes everything.** Take any set of even permutations that does not change if the points are renamed, and that contains more than $e$. Its products form a normal subgroup. So every even permutation is a product of elements of the set.

| Every even permutation of $n \ge 5$ points is a product of | because |
| --- | --- |
| products of two disjoint exchanges | the shape does not change under renaming |
| cycles of length five | the same |
| squares | $gx^2g^{-1} = (gxg^{-1})^2$ |
| elements $aba^{-1}b^{-1}$ with $a, b$ in $A_n$ | $g(aba^{-1}b^{-1})g^{-1}$ has the same form |
| elements $x$ of $A_n$ with $x^p = e$, for a prime $p \le n$ that is not $2$ | a cycle of length $p$ is one of them, and it is even |

:::note
*What the second use does not give.* It does not say how many factors are needed.
:::

::drills use

## Three proofs for every $n$, and one for five

All proofs begin with a normal subgroup $N$ of $A_n$ and some $x \ne e$ in $N$, and all look for a cycle of length three in $N$. This is enough: [for $n \ge 5$ any two cycles of length three are conjugate in $A_n$](/atom/grp.permutations.three-cycles-conjugate-in-an), and [they generate $A_n$](/atom/grp.permutations.an-generated-by-3-cycles).

### Two commutators

This proof is on the bench. Take a condition away and see which line falls first.

::bench grp.permutations.an-simple

Line 7 needs a word. If $w = (p\,q)(r\,s)$, take a fifth point $f$ and $h = (p\,q\,f)$. Then $hwh^{-1}w^{-1} = (p\,f\,q)$. If $w = (p\,q\,r\,s\,t)$, take $h = (p\,q\,r)$, and it is $(p\,q\,s)$.

### By the shape of $x$

Here one looks at the longest cycles of $x$ and chooses $g$ to fit.

| If $x$ has | then take | and get |
| --- | --- | --- |
| a cycle $(a\,b\,c\,d\,\dots)$ with at least four points | the commutator with $(a\,b\,c)$ | $(a\,b\,d)$ |
| two cycles $(a\,b\,c)$ and $(d\,f\,k)$ | the commutator with $(a\,b\,d)$ | a cycle of length five, so go to the first row |
| one cycle $(a\,b\,c)$, otherwise only exchanges | $x^2$ | $(a\,c\,b)$ |
| only exchanges | the commutator with $(a\,b\,c)$, where $x$ exchanges $a, b$ and $c, d$ | $(a\,c)(b\,d)$, and then a commutator with a fifth point |

This is longer. In return it tells for a given $x$ exactly what to do.

### Down by one point

Suppose that the theorem is known for $n - 1$ points, where $n \ge 6$. The commutator $w$ of the first proof moves at most five points, so it leaves some point $i$ alone. The even permutations that leave $i$ alone form a copy $H$ of $A_{n-1}$. Now $N \cap H$ is a normal subgroup of $H$ and contains $w \ne e$. So it is all of $H$, and $H$ contains cycles of length three.

This proof has to begin somewhere, and it begins with $n = 5$.

### Counting, for five points

The classes of $A_5$ have $1$, $12$, $12$, $15$ and $20$ elements. The size of $N$ is a sum of some of these numbers, with the $1$, and it divides $60$. [Nothing fits][^nothing-fits]. The sums are $1$, $13$, $16$, $21$, $25$, $28$, $33$, $36$, $40$, $45$, $48$ and $60$. Only $1$ and $60$ divide $60$.

[^nothing-fits]: ![a5-class-sums]
  Above the possible sums, below the divisors of $60$. They meet only at the two ends.

### How they are related

::proofs three-ways

|  | Two commutators | By the shape | Down by one point | Counting |
| --- | --- | --- | --- | --- |
| It works for | every $n \ge 5$ | every $n \ge 5$ | $n \ge 6$, if $n - 1$ is known | $n = 5$, also $6, 7, 8$ |
| What must be known | the shapes on five points | how cycles multiply | the theorem for five points | the sizes of all classes |
| What else it gives | at most four copies of $x$ and $x^{-1}$ make a cycle of length three | a recipe for each $x$ | a pattern: find an element that leaves a point alone, and use what is known about the others | which sizes a normal subgroup can have at all |

The first three share the commutator with a cycle of length three. They differ in what they do with it. The fourth shares nothing with them. It uses the size of $N$, where the others use its elements.

:::note
*Which would you take along?* The third, if you want to prove that some other group is simple. In a group that moves things, look for an element that leaves something alone.
:::

## Why five

:::write four short | Where it fails
Let $N$ consist of $e$, $(1\,2)(3\,4)$, $(1\,3)(2\,4)$ and $(1\,4)(2\,3)$ in $A_4$. This is a normal subgroup. Go through the four proofs with it. Where does each of them stop?
+++
The first stops where a fifth point is taken into $h$. The commutator $w$ exists, and it is again one of the three. The second stops at the same place, in its last row. The third would need the theorem for three points, which is true, but $w$ moves all four points, so there is no $i$. The fourth finds the sizes $1, 3, 4, 4$, and $1 + 3 = 4$ divides $12$. The count does not exclude $N$, and it is right.
:::

For fewer points nothing is lost. $A_3$ has three elements and is simple, because $3$ is a prime. $A_2$ and $A_1$ have only the element $e$, and this is not called simple.

::drills five

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write maps proof | Homomorphisms between them
Let $m > n \ge 5$. Show that every homomorphism from $A_m$ to $A_n$ is trivial. Then show that there is an injective one from $A_n$ to $A_m$, and that its image is never normal.
+++ hint
Compare the sizes.
+++
The kernel of a homomorphism from $A_m$ is $\lbrace e \rbrace$ or $A_m$. In the first case it is injective, but $A_m$ has more elements than $A_n$. So the kernel is $A_m$.

If one lets a permutation of $1, \dots, n$ leave $n + 1, \dots, m$ alone, it stays even. This is an injective homomorphism from $A_n$ to $A_m$. The image of any injective homomorphism has $n!/2$ elements, which is more than $1$ and less than $m!/2$. A normal subgroup of $A_m$ has one of these two sizes.
:::

:::write two-factors proof | Side by side
Let $n \ge 5$, and let $G = A_n \times A_n$, the pairs of even permutations. Show that $G$ has exactly four normal subgroups.
+++ hint
Let $(x, y)$ lie in a normal subgroup $N$, with $x \ne e$. Take the commutator with $(g, e)$.
+++
Four are $\lbrace (e, e) \rbrace$, $A_n \times \lbrace e \rbrace$, $\lbrace e \rbrace \times A_n$ and $G$. Let $N$ be normal, and suppose that it contains some $(x, y)$ with $x \ne e$. Only $e$ commutes with every element of $A_n$, because the elements that do so form a normal subgroup, and $A_n$ is not commutative. So there is a $g$ in $A_n$ with $gxg^{-1}x^{-1} \ne e$. Then
$$(g, e)(x, y)(g, e)^{-1}(x, y)^{-1} = (gxg^{-1}x^{-1}, e)$$
lies in $N$. The $z$ with $(z, e)$ in $N$ form a normal subgroup of $A_n$ with more than one element. So $N$ contains $A_n \times \lbrace e \rbrace$. In the same way, if some $(x, y)$ in $N$ has $y \ne e$, then $N$ contains $\lbrace e \rbrace \times A_n$. So $N$ is one of the four, depending on which of the two happens.
:::

::problem x.grp.renaming.three-uses
