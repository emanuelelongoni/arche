---
id: grp.order.uniform-fibres
status: draft
reading: dev.grp.cosets.lagrange.equal-cosets
says: >-
  Let $f : X \to Y$ be a map from a finite set. The *fibre* over $y$ is the set of $x$ with $f(x) = y$. If every
  fibre that is not empty has $m$ elements, then

  $$|X| = m \cdot |f(X)| .$$
needs: Only the idea of a map between sets. No group is needed.
techniques:
  - atom: tech.count-by-fibres
    name: Count by fibres
    says: Reach for it when a set is hard to count and an easier one maps onto it; when a formula is a quotient; or
      when you hear yourself say “but then each is counted several times”. Then ask three questions. What is the
      map? What is one fibre? Why are the others like it?
neighbours:
  same:
    note: |-
      ![fibres]
      The map sends each leaf to one point. Forget the points, and the classes of a relation are left.
    items:
      - atom: grp.order.counting-by-classes
        name: Counting by classes of one size
        says: An equivalence relation in the place of the map. From a map, say that $x \sim x'$ when $f(x) = f(x')$.
          From a relation, send $x$ to its class.
  stronger:
    items:
      - name: $|X| = \sum_y |f^{-1}(y)|$ for every map
        says: 'It asks for nothing and says less that is useful: the sizes still have to be found one by one.'
      - name: The bijection $X \to f(X) \times F$
        says: holds for infinite sets too, once a bijection to $F$ is given for each fibre.
  weaker:
    note: |-
      ![half]
      Every fibre is a single point.
    items:
      - name: A bijection preserves the number of elements
        says: This is the case $m = 1$, with $f$ onto.
  elsewhere:
    items:
      - atom: grp.linear.rank-nullity
        name: $\dim V = \dim \ker f + \dim f(V)$ for a linear map
        how: carried over by counting vectors, over a finite field
        says: Let $V$ have finite dimension. If the field has $q$ elements, a space of dimension $d$ has $q^d$ vectors,
          because a vector is given by its $d$ coordinates in a basis. The product of numbers becomes a sum of
          exponents. Over an infinite field there is nothing to count, and the theorem needs a proof of its own.
      - atom: top.surfaces.coverings
        name: A covering of a closed surface with $n$ sheets
        how: only alike
        says: 'Every fibre has $n$ points, but there are infinitely many points, and no number of points to multiply.
          What is multiplied by $n$ is another number, the Euler characteristic: cut the surface below into
          small enough pieces, and above each corner, edge and face lie $n$ copies of it.'
  confused:
    items:
      - name: “$f$ is a homomorphism”
        says: is a sufficient reason for non-empty fibres of one size, not a necessary one. The non-empty fibres of $(h,
          k) \mapsto hk$, from $H \times K$ to $G$, all have the size of $H \cap K$. Yet this map is a
          homomorphism only if every element of $H$ commutes with every element of $K$. For $H = K = S_3$ it is
          not.
      - atom: comb.ramsey.pigeonhole
        name: The pigeonhole principle
        says: From $|X| > m\,|Y|$ it concludes that *some* fibre has more than $m$ elements. Here *all* fibres are
          known, and the sizes of the sets are concluded.
---

## In one case

:::note
![turns]
*No group needed.* Four people, four numbered chairs. The four ways to turn everyone give the same arrangement.
:::

How many ways are there to seat four people at a round table, if only the order around the table matters? There are $4! = 24$ ways to put them on four numbered chairs. Send each to what one sees without the numbers. Turning everyone by one chair changes nothing in what is seen, so each arrangement comes from exactly $4$ of the $24$. Hence there are $24/4 = 6$.

Here the rule was used from right to left. $X$ was easy to count, $f(X)$ was wanted, and $m$ was the number of times that each thing had been counted.

::drills practice

## Why each word is there

:::note
![missed]
$Y$ may have points that are not reached. The rule counts the others.
:::

| Leave out … | and this happens |
| --- | --- |
| “that is not empty” | The rule would hardly ever apply: a map that is not onto has empty fibres. |
| $f(X)$, and write $Y$ | False: the map from $\lbrace 1, 2 \rbrace$ to $\lbrace 1, 2, 3 \rbrace$ with $f(x) = x$ has $m = 1$, and $2 \ne 1 \cdot 3$. |
| “has $m$ elements”, the same $m$ for all | Only a sum is left: $|X|$ is the sum of the sizes of the fibres. This always holds. |
| “finite” | One can no longer divide to find the size of the image, but this survives: if every non-empty fibre is in bijection with one set $F$, choose a bijection for each, and $X$ is in bijection with $f(X) \times F$. |

## The proof, and how one would find it

Each $x$ is in one fibre, the one over $f(x)$. So $|X|$ is the sum of the sizes of the non-empty fibres. There are $|f(X)|$ of them, and each contributes $m$.

It is hardly a theorem. The skill lies elsewhere: in finding the map, and in proving that its fibres are alike. In practice the second part nearly always goes in the same way. One finds a move that carries each non-empty fibre onto any other and can be undone, or something that moves about inside a single fibre and reaches each of its points exactly once.

::techniques

## Where it is at work

These are not similar theorems. They are this one proposition, with different maps.

| Statement | Map | Fibre over a point of the image | $m$ |
| --- | --- | --- | --- |
| [[grp.cosets.lagrange]] | $G \to G/H$, $g \mapsto gH$ | a coset of $H$ | $|H|$ |
| [[grp.actions.orbit-stabiliser-finite-count]] | $G \to X$, $g \mapsto g \cdot x$ | a coset of the stabiliser of $x$ | $|G_x|$ |
| the image of a homomorphism | $f : G \to K$ | a coset of the kernel | $|\ker f|$ |
| [[grp.cosets.product-formula]] | $H \times K \to G$, $(h, k) \mapsto hk$ | over $ab$: the pairs $(ax, x^{-1}b)$ with $x \in H \cap K$ | $|H \cap K|$ |
| subsets with $k$ elements, $0 \le k \le n$ | orderings of $n$ things $\to$ the set of the first $k$ | the orderings that begin with these $k$ | $k!\,(n-k)!$ |

:::note
*The map is the whole difficulty.* Once it is there, the rest is arithmetic. So this is the question to answer in words.
:::

:::write choose short | Find the map
How many ways are there to split six people into three pairs, when the pairs have no names? Give the map, one fibre, and the answer.
+++ hint
Start from the orderings of the six people.
+++ hint
Pair the first with the second, the third with the fourth, the fifth with the sixth. Which orderings give the same split?
+++
Send each of the $6! = 720$ orderings to the split $\lbrace$first two, next two, last two$\rbrace$. Two orderings give the same split when they differ by exchanging people within pairs, in $2^3 = 8$ ways, and by reordering the three pairs, in $3! = 6$ ways. Every split is reached: write its three pairs one after the other, in any order. So every fibre has $48$ elements, and there are $720/48 = 15$ splits.

![pairs]
:::

## Its neighbours

::neighbours

## A problem

:::write necklaces proof | A quotient that counts nothing
A necklace has four beads, each black or white, and may be turned but not flipped. There are $2^4 = 16$ strings of four beads, and four turns. Why is the number of necklaces not $16/4$? How many are there, and what should be done in place of dividing by $4$?
+++ hint
List the strings that come from the necklace with all beads black, and from the one in which the colours alternate.
+++
The fibres of the map from strings to necklaces are not alike. The two necklaces of one colour come from $1$ string each, the alternating one comes from $2$, and the other three come from $4$ each: $1 + 1 + 2 + 4 + 4 + 4 = 16$. So there are $6$ necklaces, and $16/4 = 4$ counts nothing.

![necklaces]

A string with a symmetry of its own is met more than once when one runs through the four turns. Give each string the weight $1$ over the size of its fibre. Then every necklace has total weight $1$. Since the number of turns that leave a string alone is $4$ divided by the size of its fibre, the sum of weights becomes an average: a quarter of the total number of strings left alone by each of the four turns, $\tfrac14(16 + 2 + 4 + 2) = 6$.
:::
