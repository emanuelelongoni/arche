---
id: grp.cosets.index-multiplicative
status: draft
reading: dev.grp.cosets.index.multiply-and-meet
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

The first is the shortest because the work is done elsewhere: it uses Lagrange’s theorem, and that is the law for $K = \lbrace e \rbrace$.

::drills proofs

## How the three are related

::proofs tower

All three rest on one fact about cosets, the room in the middle. After that they part. The first and the third both count equal pieces: the third openly, for the map $gK \mapsto gH$, and the first out of sight, inside Lagrange’s theorem. The second never counts. It gives each small coset a name, $ahK$, and this works as well when there are infinitely many.

### From one proof to the next

:::note
![forget]
*Each step forgets something.* Here $6\mathbb{Z} \subset 2\mathbb{Z} \subset \mathbb{Z}$. The dots are the six cosets of $6\mathbb{Z}$.
:::

Begin with the list, and forget step by step.

- *Forget $h$.* Send the coset with the name $ahK$ to $aH$. This is the map $gK \mapsto gH$ of the third proof. We used the names to write it down, but it does not depend on them.
- *Forget the map too*, and keep only how many small cosets go to each large one. This is the equation of numbers. If $G$ is finite, multiply both sides by $|K|$: $|G| = [G:H]\,|H|$ comes out, the equation on which the first proof rests.

And back? From the map to a list one must choose an $a$ in each coset of $H$. From the numbers to the map there is no way back at all. In $\mathbb{Z}/2 \times \mathbb{Z}/4$ let $H$ be generated by $(0, 1)$ and $K$ by $(1, 0)$. The group has $8$ elements, $H$ has $4$ and $K$ has $2$. The orders divide just as in a tower, $\tfrac{8}{4} \cdot \tfrac{4}{2} = \tfrac{8}{2}$, but $K$ does not lie in $H$, and no coset of $K$ lies in one of $H$. The numbers do not see this.

So the proofs stand in an order: the list knows more than the map, and the map knows more than the number. A proof that knows more needs more. The list had to be chosen.

### Where each one leads

Take the group away, and see which proof is still standing.

| Setting | What is true | Which proof it is |
| --- | --- | --- |
| fields $F \subseteq L \subseteq M$ | If the $x_i$ are a basis of $M$ over $L$ and the $y_j$ one of $L$ over $F$, then the products $x_i y_j$ are a basis of $M$ over $F$. | the second: a basis is a list of names |
| vector spaces $U \subseteq W \subseteq V$ | The map $v + U \mapsto v + W$ is onto, and its kernel is $W/U$. | the third: the map is there without a choice |

The first proof goes along only a little way. If $V$ has finite dimension, one can subtract dimensions as one divided orders: $(\dim V - \dim W) + (\dim W - \dim U) = \dim V - \dim U$. In infinite dimension there is nothing to subtract, as with infinite groups there was nothing to divide.

## Techniques

::techniques

## Its neighbours

::neighbours

## Proofs as objects

:::note
*For those who want more.* Nothing later rests on this. It asks a question that one seldom hears: when are two proofs the *same*?
:::

The answer depends on what a proof is taken to give. If the law only says that two numbers are equal, there is nothing to compare: each proof shows that it is so. But the second proof gives more than that. Let $\sigma$ choose an element $\sigma(C)$ in each left coset $C$ of $H$ in $G$. The names $ahK$ then form a bijection

$$\begin{aligned} \Phi_\sigma : G/H \times H/K &\to G/K , \\ (C, D) &\mapsto \sigma(C)D . \end{aligned}$$

Here $G/H$ is the set of left cosets. Now read the law as “there is a bijection between these sets”. Then every $\sigma$ gives a proof of it, and proofs have become things that one can count, compare and move.

:::claim choices | The choices form a torsor
Let $U$ be the group of all functions $u : G/H \to H$, multiplied value by value. For a choice $\sigma$ put $(\sigma u)(C) = \sigma(C)\,u(C)$. This is again a choice, and for any two choices $\sigma$ and $\tau$ there is exactly one $u \in U$ with $\tau = \sigma u$. Moreover:

1. $\Phi_{\sigma u}(C, D) = \Phi_\sigma(C, u(C)D)$.
2. $\sigma$ and $\sigma u$ give the same bijection exactly when $u(C)D = D$ for all $C$ and $D$.
3. If $H \ne \lbrace e \rbrace$, then no choice has $\sigma(gC) = g\,\sigma(C)$ for all $g$ and $C$.
+++
$\sigma(C)$ and $\tau(C)$ lie in the same left coset $C$ of $H$, so $u(C) = \sigma(C)^{-1}\tau(C)$ is in $H$, and it is the only element that will do.

Statement 1 says that $\sigma(C)u(C)D$ can be bracketed in two ways. Since $\Phi_\sigma$ is injective, statement 2 follows from it.

For statement 3 take $C = H$ and $g = h \in H$. Then $hH = H$, so $\sigma(H) = h\,\sigma(H)$, and $h = e$.
:::

So these choices are like moments in time: a group carries each of them to any other, in exactly one way, and none is singled out. That is a [torsor](/atom/grp.actions.torsor) (here the group acts on the right).

*In numbers.* For $6\mathbb{Z} \subset 2\mathbb{Z} \subset \mathbb{Z}$ both sides have six elements, and there are $720$ bijections between them. There are infinitely many choices $\sigma$. But by statement 2 only the coset $u(C) + 6\mathbb{Z}$ matters, which gives three possibilities for each of two cosets $C$. So exactly $3 \cdot 3 = 9$ of the $720$ bijections are proofs of our kind.

Where is the third proof in this picture? It is what all the choices have in common. Whatever $\sigma$ was, $\Phi_\sigma(C, D)$ lies in $C$. Statement 3 says why it is worth having: a choice always singles out places in $G$, and the map $gK \mapsto gH$ does not.

::drills objects

The question is an old one. In a notebook Hilbert wrote down a twenty-fourth problem, which he left out of his famous list of 1900: to find criteria for the simplest proof of a theorem. If there are two proofs, he adds, one should not rest until each has been derived from the other, or until it is clear which different means they use. (R. Thiele, *Hilbert’s twenty-fourth problem*, American Mathematical Monthly 110, 2003.) [Proof theory](https://en.wikipedia.org/wiki/Proof_theory) makes proofs into mathematical objects, with rules by which one can be transformed into another. In one of its forms a proof of “$A$ and $B$” is a pair of proofs, and a proof of “if $A$ then $B$” is a function, much as our proofs here are bijections. When two proofs should count as the same is still discussed.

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
