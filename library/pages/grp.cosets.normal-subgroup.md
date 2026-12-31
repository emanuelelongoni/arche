---
id: grp.cosets.normal-subgroup
status: draft
reading:
  - id: dev.grp.cosets.normal-subgroups.blocks-that-multiply
    says: How one meets the condition when one tries to multiply cosets, and why no other cut of a group will do.
  - id: dev.grp.homs.kernel.which-subgroups
    says: Which subgroups can be the kernel of a homomorphism.
  - id: dev.grp.cosets.normality-on-generators.few-checks
    says: How few conjugates one has to compute.
  - id: dev.grp.order.normal-subgroup-lattice.which-survive
    says: How the normal subgroups of one group lie among all its subgroups.
says: |-
  Let $H$ be a subgroup of a group $G$. It is *normal in $G$*, written $H \trianglelefteq G$, if
  $$ghg^{-1} \in H \quad\text{for all } g \in G \text{ and all } h \in H .$$
  The element $ghg^{-1}$ is called a *conjugate* of $h$, and $gHg^{-1}$ is the set of all $ghg^{-1}$ with $h \in H$.
needs: 'What a *group*, a *subgroup* and a *homomorphism* are, and later *cosets* $gH$ and the permutations of three things. In a product of moves the right factor is made first.'
techniques:
  - atom: tech.show-normal-as-a-kernel
    name: Find the map that forgets it
    says: 'If a homomorphism from $G$ sends exactly the elements of $H$ to $e$, then $H$ is normal, and no conjugate need be computed.
      Look for a determinant, a sign, a remainder, or something that the group moves about.'
  - atom: tech.show-normal-by-uniqueness
    name: Say that it has no rival
    says: 'Each $gHg^{-1}$ is a subgroup with the same order and the same index as $H$. So a subgroup that is alone in having its order, or its index, is normal.'
  - atom: tech.check-on-generators
    name: Check it on generators
    says: 'Reach for it when both groups are given by a few elements. If the large group is infinite, conjugate by the inverses
      of its generators too.'
neighbours:
  same:
    items:
      - atom: grp.homs.kernel-normal
        name: The kernel of a homomorphism that starts at $G$
        says: Every kernel is normal, and every normal subgroup $N$ is the kernel of the map $g \mapsto gN$.
      - atom: grp.cosets.normal-subgroup-equivalences
        name: $gH = Hg$ for every $g$
        says: 'As sets. The two cosets have the same elements, but $gh$ and $hg$ need not be equal. The link leads to five more forms.'
      - atom: grp.cosets.compatible-partition-is-normal-cosets
        name: The part that contains $e$, when $G$ is cut into parts that can be multiplied
        says: Such a cut consists of the cosets of a normal subgroup, and each normal subgroup gives one.
  stronger:
    items:
      - atom: grp.cosets.normaliser
        name: A subgroup and its normaliser
        says: 'The elements $g$ with $gHg^{-1} = H$ form a subgroup, the normaliser of $H$. Every subgroup is normal in its normaliser. It is
          normal in $G$ when that is all of $G$.'
  weaker:
    items:
      - atom: grp.homs.characteristic-subgroup
        name: A characteristic subgroup
        says: 'Every isomorphism from $G$ to itself maps it to itself, and not only the maps $x \mapsto gxg^{-1}$. If $K$ is characteristic in $N$, and $N$ in $G$, then $K$ is characteristic in $G$.'
      - atom: grp.cosets.centre
        name: A subgroup of the centre
        says: Its elements commute with everything, so each is its only conjugate.
      - atom: grp.cosets.normality-at-index-two
        name: A subgroup with two cosets
        says: The coset that is not $H$ holds all the rest, on the left as on the right.
  elsewhere:
    items:
      - atom: ring.ideals.kernel
        name: An ideal of a ring
        how: only alike, but with one theorem above both
        says: 'Ideals are the kernels of the homomorphisms of rings, as normal subgroups are for groups. Both are the class of the neutral element
          under an equivalence that the operations respect.'
      - atom: fld.galois.normal-subgroups
        name: A normal field between $K$ and $M$
        how: carried over by Galois theory, when M over K is finite and Galois
        says: 'A field $L$ between them belongs to the subgroup $H$ of all symmetries of $M$ over $K$ that leave each element of $L$ in place. All symmetries map $L$ to itself exactly when $H$
          is normal.'
  confused:
    note: |-
      ![onlyinside]
      *Normal in what?* The moves of the tile: $K = \lbrace e, s \rbrace$ is normal in $V$, and $V$ among all eight, but $K$ is not normal among all eight.
    items:
      - atom: grp.cosets.false-normal-means-elementwise-commuting
        name: A subgroup whose elements commute with everything
        says: 'Conjugation may move the elements of $H$ about, as long as they stay in $H$. In $S_3$ conjugation by $(1\,2)$ exchanges $(1\,2\,3)$ and $(1\,3\,2)$.'
      - atom: grp.cosets.false-normality-transitive
        name: A normal subgroup of a normal subgroup
        says: 'It need not be normal in the large group. Two moves of the tile, $e$ and the exchange of left and right, are an example.'
      - atom: grp.homs.image-of-normal-subgroup
        name: The image of a normal subgroup
        says: 'It is normal in the image of $G$. In the group where the map ends it need not be.'
  next:
    items:
      - atom: grp.cosets.quotient-group
        name: The quotient group
        says: What one gets when $N$ is set equal to $e$.
      - atom: grp.homs.simple-group
        name: A simple group
        says: One that has just two normal subgroups, $\lbrace e \rbrace$ and itself.
      - atom: grp.cosets.core
        name: The core of a subgroup
        says: The largest normal subgroup of $G$ inside a given one.
---

## Seen from another chair

:::note
![seats]
*The same words from two chairs.* I sit below. My left and my right change places when the tile turns over about the solid line. For you, on the right, those words mean the broken line.
:::

A square tile lies on a square table, and we sit at two neighbouring sides. I pick the tile up and put it back in its place. “What did you do?” you ask. “I turned it over, so that left and right changed places.” Then you do what I said, from your chair. The tile turns over about another line. We used the same words and made two different moves.

The tile has eight moves. Four are turns, by nothing, a quarter, a half and three quarters. The other four turn it over, about a line through the middles of two sides or about a diagonal. Which of them, or which sets of them, can be named without saying where one sits?

:::write same-words short | Do we mean the same?
Which of these words mean the same from both our chairs? “Half a turn.” “Left and right change places.” “Left and right change places, or near and far do.” “A quarter turn clockwise.” “A quarter turn, one way or the other.” The table is made of glass. Which of them also mean the same to someone who looks from below?
+++ hint
From the next chair, left and right are near and far. From below, a clock runs backwards.
+++
From both chairs: all but the second. From below “a quarter turn clockwise” is another move, but the first, the third and the last still mean the same. The third and the last do not say which move was made. They name a set of two moves, and everybody means the same set.
:::

Here is how to calculate it. Let $h$ be a move, described in my words, and let $g$ be the turn that carries my side of the table to yours. If you follow the same words, the tile makes the move $ghg^{-1}$: turn it so that what lies before you comes to lie before me, do $h$, and turn it back. The four chairs give the four turns as $g$, and those who look from below give the other four. So a set $H$ of moves has the same name for everyone exactly when it contains $ghg^{-1}$ for each $h$ in $H$ and each $g$ among the eight.

A subgroup with this property is called normal. The four turns are one: “the side that was up is still up”, says everybody. The same can be asked wherever a group moves something, and someone may stand elsewhere.

| The group | Someone else may have … | A normal subgroup | Not normal: elsewhere the words name another set |
| --- | --- | --- | --- |
| the moves of the tile | another chair | the four turns | nothing, or exchange *left and right* |
| the motions of the plane, which keep all distances | another place to stand | the shifts | the turns about *this* point |
| invertible real $n \times n$ matrices, $n \ge 2$ | other axes | determinant $1$ | the diagonal ones: they keep *these* axes |
| the permutations of $n \ge 3$ things | another numbering | the even ones | those that leave *thing $1$* alone |

In an abelian group $ghg^{-1} = h$. Nobody can see a difference, and every subgroup is normal.

::drills chairs

## The move it allows

:::note
![beads]
*Sorting.* Empty beads are any elements, dark beads lie in $N$. The empty ones keep their order. The dark ones may change on the way, but they stay dark.
:::

Let $N$ be normal in $G$. If $n \in N$ stands to the left of $g$ and one wants it on the right, one can carry it across:

$$ng = g\,(g^{-1}ng) .$$

The $n$ may come out as another element. But that one is again in $N$, and often that is all one wants to know.

:::claim collect | All of $N$ to one side
Let $N$ be normal in $G$, let $a_1, \dots, a_k$ be in $G$ and $n_1, \dots, n_k$ in $N$. Then there is an $n \in N$ with
$$a_1n_1\,a_2n_2 \cdots a_kn_k = a_1a_2 \cdots a_k\,n .$$
+++
For $k = 1$ take $n = n_1$. Suppose that the first $k - 1$ pairs have been sorted, so that their product is $a_1 \cdots a_{k-1}\,m$ with $m \in N$. Then
$$m\,a_kn_k = a_k\,(a_k^{-1}ma_k)\,n_k ,$$
and $n = (a_k^{-1}ma_k)\,n_k$ lies in $N$.
:::

Try it on the tile, with the turns as $N$. Let $s$ be one of the ways to turn it over. The others are $s$ times a turn. So a long sequence of moves, in which the tile is turned over $k$ times, comes to $s^k$ times a turn. If $k$ is even, the tile lies face up. We could have seen that with our eyes. But sorting works in every group and for every normal subgroup, also where there may be nothing to see.

Two things follow at once. If $H$ is any subgroup, then the products $hn$ form [a subgroup too](/atom/grp.cosets.subgroup-times-normal), since a product of two of them can be sorted, and so can the inverse $n^{-1}h^{-1}$. And one can calculate *up to elements of $N$*, for they never get in the way. This is what the [quotient group](/atom/grp.cosets.quotient-group) does.

::drills across

## Why this is the right definition

:::write find-it short
Let $f$ be a homomorphism from $G$ to some group, so $f(xy) = f(x)f(y)$. Let $H$ be the set of all $x$ with $f(x) = e$. That $H$ is a subgroup is quickly seen. What more can you say about it? Try to find something that a subgroup need not have.
+++ hint
You know nothing about $f(g)$. Is there a product with $g$ and $h$ in it in which $f(g)$ goes away?
+++
$f(ghg^{-1}) = f(g)\,f(h)\,f(g)^{-1}$. If $f(h) = e$, this is $e$. So with $h$ the set $H$ contains every $ghg^{-1}$.
:::

A homomorphism forgets some elements: it sends them to $e$. If it forgets $h$, it has to forget $ghg^{-1}$ too. So a subgroup that is not normal can never be exactly what a homomorphism from $G$ forgets. And nothing else stands in the way: for a normal subgroup $N$ there is always [a homomorphism that forgets just $N$](/atom/grp.homs.kernel-normal). This is why the condition is neither too weak nor too strong. The normal subgroups are the parts of a group that one can afford to forget.

Now change its words one at a time.

| What if one had said … | What one gets |
| --- | --- |
| “for all $g \in H$” | every subgroup, since products of elements of $H$ stay in $H$ |
| “for one given $g$” | too little. Let $G$ consist of the maps $q \mapsto \alpha q + \beta$ of $\mathbb{Q}$, with $\alpha \ne 0$. Let $H$ be the shifts by whole numbers, and let $g$ double each number. Then $gHg^{-1}$ consists of the shifts by *even* numbers. It lies in $H$, but $g^{-1}Hg$ does not |
| “$ghg^{-1} = h$” | too much: the subgroups whose elements commute with everything. The turns of the tile would be left out, though one can forget them and still see which side is up |
| “subset” in place of “subgroup” | also $\lbrace e \rbrace$ with the three swaps in $S_3$. It holds each conjugate of its elements, but not the product of two different swaps |
| “normal”, and not in which group | no clear question, see below |

Take two moves of the tile that turn it over: $s$ exchanges left and right, and $t$ exchanges near and far. Together, $st$ is half a turn. The three lie with $e$ in a subgroup $V = \lbrace e, s, t, st \rbrace$. It is abelian, so $K = \lbrace e, s \rbrace$ is normal in $V$. And $V$ is normal among all eight moves, since from each of the eight places $s$ and $t$ either stay as they are or change places, and $st$ stays as it is. But from the next chair $s$ becomes $t$. So $K$ is *not* normal among all eight. Whether a subgroup is normal depends on who is there to look.

::drills words

## How to see that it is normal

One seldom computes all the conjugates. What to do depends on what one knows.

| What you know | What is left to check |
| --- | --- |
| a homomorphism from $G$ that sends exactly the elements of $H$ to $e$ | nothing |
| $H$ is the only subgroup of its order, or the only one of its index | nothing |
| $H$ has only two left cosets | nothing |
| elements that generate $H$, and elements that generate $G$ | $tst^{-1}$ and $t^{-1}st$, for $s$ from the first list and $t$ from the second |
| which elements of $G$ are conjugate to which | that $H$ holds each of these classes whole or not at all |
| you suspect that $H$ is *not* normal | one $h$ and one $g$ with $ghg^{-1} \notin H$ |

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::note
![eightmoves]
Above, the four turns: the dot shows where one corner goes. Below, the four ways to turn the tile over, in two families.
:::

:::write tile proof | Everything that can be said without a chair
Find all normal subgroups of the group of the eight moves of the tile.

Show also that there are no others.
+++ hint
Suppose that a normal subgroup contains one move that turns the tile over. Which others must it contain?
+++ hint
There are two families: turning over about a line through the middles of two sides, and about a diagonal. What is the product of one from each?
+++
Let $r$ be a quarter turn, and let $N$ be a normal subgroup.

*No element of $N$ turns the tile over.* Then $N$ consists of turns. It is $\lbrace e \rbrace$, $\lbrace e, r^2 \rbrace$ or $\lbrace e, r, r^2, r^3 \rbrace$. All three are normal: a turn commutes with $r^k$, and if $s$ turns the tile over, then $sr^ks^{-1} = r^{-k}$, the same turn seen from below.

*Some element does.* If it is $s$, about a line through the middles of two sides, then $rsr^{-1}$ is the one about the other such line, and their product is $r^2$. So $N$ contains $\lbrace e, s, rsr^{-1}, r^2 \rbrace$. In the same way, with one diagonal it contains the other, and $r^2$. If it also contained a quarter turn, then the product of that turn and $s$ would be in $N$, and this belongs to the other family. So if $N$ contains only one family, it is one of these two subgroups of four elements. Both are normal, since $gxg^{-1}$ turns the tile over about the line to which $g$ carries the line of $x$, and this is in the same family; and $r^2$ is its own only conjugate. If $N$ contains both families, it has at least $1 + 2 + 2 + 1 = 6$ elements. Its order divides $8$, so it is everything.

This makes six: $\lbrace e \rbrace$, $\lbrace e, r^2 \rbrace$, the turns, one for each family, and the whole group. The four other subgroups are $\lbrace e, x \rbrace$ for the four moves $x$ that turn the tile over. Each singles out a line.
:::

:::write strangers proof | Two that have nothing in common
Let $M$ and $N$ be normal subgroups of $G$ with $M \cap N = \lbrace e \rbrace$. Show that $mn = nm$ for all $m \in M$ and $n \in N$. Is it enough that one of the two is normal?
+++ hint
Look at $mnm^{-1}n^{-1}$, and set brackets in two ways.
+++
Let $x = mnm^{-1}n^{-1}$. As $(mnm^{-1})\,n^{-1}$ it is a product of two elements of $N$. As $m\,(nm^{-1}n^{-1})$ it is a product of two elements of $M$. So $x$ lies in $M \cap N$, and $x = e$. That says $mn = nm$.

One is not enough. In $S_3$ let $N = \lbrace e, (1\,2\,3), (1\,3\,2) \rbrace$ and $M = \lbrace e, (1\,2) \rbrace$. Then $N$ is normal and $M \cap N = \lbrace e \rbrace$, but $(1\,2)$ and $(1\,2\,3)$ do not commute.
:::

::problem x.grp.cosets.normal-subgroups.10
