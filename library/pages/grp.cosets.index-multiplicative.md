---
id: grp.cosets.index-multiplicative
status: draft
reading: dev.grp.cosets.lagrange.equal-cosets
says: |-
  Let $K \le H \le G$ be subgroups. Then
  $$[G:K] = [G:H]\,[H:K] .$$
  Nothing has to be finite: if one of the numbers is infinite, this is an equation between cardinals.
needs: 'The *index* $[G:H]$ is the number of left cosets $gH$ of $H$ in $G$.'
techniques:
  - atom: tech.factor-an-index-through-a-subgroup
    name: Go through a subgroup in between
    says: Reach for it when $[G:K]$ is hard to find and some $H$ between $K$ and $G$ is well known. Two small counts
      take the place of a large one.
  - atom: tech.choose-a-transversal
    name: Choose representatives
    says: The second proof takes one element in each left coset of $H$. It then has names for all left cosets of $K$, and
      not only their number.
  - atom: tech.count-by-fibres
    name: Count by fibres
    says: The third proof sends each left coset of $K$ to the left coset of $H$ that contains it, and asks only how many
      go to the same place.
neighbours:
  stronger:
    items:
      - atom: grp.cosets.transversal-product
        name: Representatives multiply
        says: If $S$ has one element of each left coset of $H$ in $G$, and $T$ one of each left coset of $K$ in $H$, then the
          products $st$ are all different, and there is one of them in each left coset of $K$ in $G$. Count them, and you
          have the law.
      - atom: grp.cosets.double-coset-counting
        name: Counting by double cosets
        says: $H$ need not contain $K$. Then $[G:K]$ is a sum with one term for each double coset $HgK$, and the terms
          can be different.
  weaker:
    items:
      - atom: grp.cosets.lagrange
        name: Lagrange’s theorem
        says: 'This is the case $K = \lbrace e \rbrace$ in a finite group: the left cosets of $\lbrace e \rbrace$ are the
          single elements.'
  elsewhere:
    items:
      - atom: fld.tower.degree
        name: $[M:F] = [M:L]\,[L:F]$ for fields $F \subseteq L \subseteq M$
        how: carried over by Galois theory, when M over F is finite and Galois
        says: 'If $G$ is the Galois group of $M$ over $F$ and $H$ that of $M$ over $L$, then $[L:F] = [G:H]$ and $[M:L] =
          [H:\lbrace e \rbrace]$. Without Galois the formula is still true, and is proved with bases.'
      - atom: lin.dimension.quotient
        name: $\dim V/U = \dim V/W + \dim W/U$ for $U \subseteq W \subseteq V$
        how: carried over by counting vectors, over a finite field
        says: Let $V$ have finite dimension over a field with $q$ elements. Then $[V:U] = q^{\dim V/U}$, and a product
          of powers is a power of the sum. Over other fields it is only alike, and is proved with bases.
  confused:
    note: '*The word “tower” is a hypothesis.* The smaller subgroup must lie inside the larger one.'
    items:
      - atom: grp.cosets.false-tower-without-containment
        name: The same without $K \le H$
        says: 'False. Then one has to write $H \cap K$ for the smaller group: $[G:H \cap K] = [G:H]\,[H:H \cap K]$.'
      - atom: grp.cosets.false-index-of-intersection-is-product
        name: $[G:H \cap K] = [G:H]\,[G:K]$
        says: 'False in general. For $H = K$ the left side is $[G:H]$ and the right side its square.'
  next:
    items:
      - atom: grp.cosets.poincare
        name: Two subgroups of finite index
        says: Their intersection has finite index, at most $[G:H]\,[G:K]$. The first step is the tower $H \cap K \le H \le
          G$.
---

## A cut inside a cut

:::note
![remainders]
*Two questions in place of one.* Which large piece? Then: which small piece in it? Two cosets of $2\mathbb{Z}$ hold three cosets of $6\mathbb{Z}$ each.
:::

What is the remainder of a whole number when it is divided by $6$? One can find it in two steps. First ask whether the number is even or odd: two answers. Then, among the even numbers, ask which of $0, 2, 4$ is the remainder, or among the odd ones which of $1, 3, 5$: three answers each time. In all there are $2 \cdot 3 = 6$.

Here $G = \mathbb{Z}$, $H = 2\mathbb{Z}$ and $K = 6\mathbb{Z}$. All three groups are infinite, and there was nothing to divide. What made the product possible is that both halves are cut into *equally many* parts. That is what has to be proved.

::drills read

## Three proofs

### Divide the orders

If $G$ is finite, Lagrange’s theorem gives all three indices as quotients:

$$[G:H]\,[H:K] = \frac{|G|}{|H|} \cdot \frac{|H|}{|K|} = \frac{|G|}{|K|} = [G:K] .$$

### Choose representatives

Take one element $a$ in each left coset of $H$ in $G$, and one element $h$ in each left coset of $K$ in $H$.

*Every left coset of $K$ is one of the $ahK$.* Any $g$ lies in some $aH$, so $g = ah'$ with $h' \in H$. This $h'$ lies in some $hK$. So $g \in ahK$.

*They are all different.* If $ahK = bh_1K$, this set lies in $aH$ and in $bH$. Two left cosets of $H$ that share an element are equal, so $a = b$, because we took only one element in each. Multiply by $a^{-1}$: now $hK = h_1K$, and $h = h_1$ for the same reason.

### Look at the fibres

:::note
![chapters]
Each small coset lies in one large coset. Multiplication by $a$ carries what is inside $H$ to what is inside $aH$.
:::

Send $gK$ to $gH$. This is well defined, because $gH$ is the only left coset of $H$ that contains $gK$. Which small cosets go to $aH$? Those of the form $ahK$ with $h \in H$. Multiplication by $a$ carries the left cosets of $K$ in $H$ onto them, and multiplication by $a^{-1}$ carries them back. So each fibre has $[H:K]$ elements, there are $[G:H]$ of them, and [equal fibres multiply](/atom/grp.order.uniform-fibres).

|  | Divide the orders | Choose representatives | Look at the fibres |
| --- | --- | --- | --- |
| What must be finite | $G$ | nothing | nothing; but for infinitely many fibres one chooses an $a$ for each, as in the second proof |
| What one has to know | Lagrange’s theorem | when two left cosets are equal | the same, and how to count by fibres |
| What one gets besides the number | nothing | a list: the $ahK$ | the map $gK \mapsto gH$, for which nothing was chosen |

:::note
*One proof hides the other two.* Where did the first proof use that the pieces are alike? It did not say. Lagrange’s theorem had done it before.
:::

The first is the shortest because the work is done elsewhere: it uses Lagrange’s theorem, and that is the law for $K = \lbrace e \rbrace$. The second and the third are one idea. The third asks what the map *is*, and the second gives a name to each point of every fibre.

::drills proofs

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write nothing-between proof | Nothing in between
Let $K \le G$, and let $[G:K]$ be a prime number. Show that no subgroup lies strictly between $K$ and $G$. Is the converse true?
+++ hint
If $K \le H \le G$, what do you know about the two factors of $[G:K]$?
+++ hint
For the converse look at $A_4$, the group of the $12$ even permutations of four things. It has no subgroup with $6$ elements.
+++
If $K \le H \le G$ then $[G:K] = [G:H]\,[H:K]$ is a prime, so one factor is $1$. If $[G:H] = 1$ then $H = G$, and if $[H:K] = 1$ then $H = K$.

The converse is false. Let $K$ consist of $e$, $(1\,2\,3)$ and $(1\,3\,2)$ in $A_4$. Its index is $4$, not a prime. A subgroup strictly between would have a number of elements that is a multiple of $3$, divides $12$, and is neither $3$ nor $12$. That leaves $6$, and [there is no such subgroup](/atom/grp.permutations.a4-no-subgroup-of-order-6).
:::

::problem x.grp.cosets.index.14
