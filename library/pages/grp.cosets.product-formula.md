---
id: grp.cosets.product-formula
status: draft
reading: dev.grp.cosets.product-formula.ambiguity
says: |-
  Let $H$ and $K$ be finite subgroups of a group $G$, and let $HK = \lbrace hk : h \in H,\ k \in K \rbrace$. Then
  $$|HK| = \frac{|H| \cdot |K|}{|H \cap K|} ,$$
  whether or not $HK$ is a subgroup. If the subgroups are infinite, this remains: $HK$ consists of $[H : H \cap K]$ left cosets
  of $K$.
needs: 'What a *subgroup* is. For the second proof also when two *left cosets* are equal: $aK = bK$ exactly when $a^{-1}b \in
  K$.'
techniques:
  - atom: tech.count-by-fibres
    name: Count by fibres
    says: The pairs $(h, k)$ are easy to count, and the products are wanted. So ask how many pairs give one product.
  - atom: tech.separate-the-subgroup-factors
    name: Bring each letter to its own side
    says: From $hk = h'k'$ make $h^{-1}h' = kk'^{-1}$. Now one element is written once in $H$ and once in $K$, so it lies
      in both.
  - atom: tech.product-set-too-big
    name: Too big not to meet
    says: $|HK|$ cannot be larger than $|G|$. So if $|H| \cdot |K| > |G|$, the two subgroups have more than $e$ in common.
neighbours:
  same:
    items:
      - atom: grp.cosets.product-fibres
        name: Every element of $HK$ is $hk$ in exactly $|H \cap K|$ ways
        says: Add this up over the elements of $HK$, and you have the formula.
  stronger:
    items:
      - atom: grp.cosets.index-of-intersection
        name: $h(H \cap K) \mapsto hK$ is injective
        says: >-
          This holds without anything finite, and it compares $[H : H \cap K]$ with the number of all
          left cosets of $K$.
      - atom: grp.cosets.double-coset-counting
        name: The size of $HgK$
        says: It is $|H| \cdot |K| / |H \cap gKg^{-1}|$. The formula is the case $g = e$. These sets cut up all of $G$.
  weaker:
    items:
      - name: $|HK| = |H| \cdot |K|$ when $H \cap K = \lbrace e \rbrace$
        says: Then every element of $HK$ is $hk$ in one way only. It happens whenever $|H|$ and $|K|$ have no common divisor
          except $1$.
  elsewhere:
    items:
      - atom: lin.dimension.grassmann
        name: $\dim(U + W) = \dim U + \dim W - \dim(U \cap W)$
        how: carried over by counting vectors, over a finite field
        says: Over a field with $q$ elements a space of dimension $d$ has $q^d$ vectors, so quotients become differences.
          Over other fields it is only alike, and is proved with bases.
      - name: $\operatorname{lcm}(a, b) = ab / \gcd(a, b)$ for positive integers
        how: a case of this
        says: In $\mathbb{Z}/ab$ let $H$ be the multiples of $a$ and $K$ those of $b$. They have $b$ and $a$ elements,
          $H + K$ consists of the multiples of $\gcd(a, b)$, and $H \cap K$ of those of $\operatorname{lcm}(a, b)$.
      - name: $|A \cup B| = |A| + |B| - |A \cap B|$
        how: only alike
        says: 'Both correct for what was counted twice. But a union collects elements and $HK$ collects products, and here
          one divides, because *every* product was counted equally often.'
  confused:
    items:
      - atom: grp.cosets.false-product-formula-for-subsets
        name: The same formula for any two subsets
        says: 'False. In $\mathbb{Z}$ take $S = T = \lbrace 0, 1 \rbrace$: there are three sums, and $2 \cdot 2 / 2 = 2$.'
      - atom: grp.cosets.false-product-is-subgroup
        name: “$HK$ is a subgroup”
        says: 'The formula does not say so. In $S_3$ two different subgroups with two elements have a product with $4$ elements, and
          $4$ does not divide $6$.'
  next:
    items:
      - atom: grp.homs.second-isomorphism
        name: $H/(H \cap N) \cong HN/N$ for a normal subgroup $N$
        says: The same matching of cosets, which now respects multiplication.
---

## Counting products

:::note
![sums]
*What is counted twice?* Here every sum occurs twice, because $H \cap K = \lbrace 0, 6 \rbrace$. The pairs with sum $5$ are marked.
:::

In $\mathbb{Z}/12$ let $H$ be the even residues, six of them, and $K$ the multiples of $3$, four of them. There are $6 \cdot 4 = 24$ sums $h + k$, and only $12$ residues. In fact every residue occurs, and each exactly twice.

Why always equally often? If $x$ lies in both subgroups, one can move it from one letter to the other:

$$hk = (hx)(x^{-1}k) .$$

So each element of $H \cap K$ gives another way to write the same product. The theorem says that there are no other ways.

::drills size

## Two proofs

### Sort the pairs

Suppose $hk = h'k'$. Then $h^{-1}h' = kk'^{-1}$. Call this element $x$. The left side shows $x \in H$ and the right side $x \in K$, and $h' = hx$, $k' = x^{-1}k$. Conversely, each $x \in H \cap K$ gives such a pair, and different $x$ give different pairs. So each product comes from exactly $|H \cap K|$ pairs, and $|H| \cdot |K| = |HK| \cdot |H \cap K|$.

### Sort the cosets

:::note
![crossing]
The vertical strips are left cosets of $K$, and the band is $H$. It reaches some strips and cuts a left coset of $H \cap K$ out of each.
:::

$HK$ is the union of the left cosets $hK$ with $h \in H$. When are two of them equal? For $h, h' \in H$,

$$\begin{aligned} hK = h'K &\iff h^{-1}h' \in K \\ &\iff h^{-1}h' \in H \cap K \\ &\iff h(H \cap K) = h'(H \cap K) . \end{aligned}$$

So there are as many different $hK$ as there are left cosets of $H \cap K$ in $H$, and each has $|K|$ elements. For finite $H$ their number is $|H| / |H \cap K|$, by Lagrange’s theorem.

|  | Sort the pairs | Sort the cosets |
| --- | --- | --- |
| Which map has equal fibres? | $(h, k) \mapsto hk$ | $h \mapsto hK$ |
| What must be known | nothing about cosets | cosets, and Lagrange’s theorem |
| What it shows besides | all ways to write one product | how $HK$ is built from left cosets of $K$ |
| If $H$ is infinite and $K$ is finite | each product is still written in $|H \cap K|$ ways | $HK$ still consists of $[H : H \cap K]$ left cosets of $K$ |

:::note
*A third proof that is not one.* Some proofs differ only in their words. Match them step by step, and see whether anything is left over.
:::

One can also let $H \times K$ move $G$ by $(h, k) \cdot g = hgk^{-1}$ and count the orbit of $e$. That is the first proof again. [Exchange $k$ and $k^{-1}$](/atom/grp.cosets.product-formula.proof-orbit-of-h-times-k.comparison), and the pairs with one product become a left coset of the stabiliser.

::proofs three-ways

In the picture the three stems grow from one root: an element $x$ of $H \cap K$. In each of them it does the same work. It is what two pairs with one product differ by, what two names of one coset differ by, and what leaves $e$ in its place.

::drills use

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write thirty-six proof | Two subgroups with nine elements
A group has $36$ elements, and $H$ and $K$ are two different subgroups with $9$ elements each. Show that $|H \cap K| = 3$.
+++ hint
How large can $HK$ be?
+++ hint
$H \cap K$ is a subgroup of $H$ too.
+++
$|HK| = 81 / |H \cap K|$ is at most $36$, so $|H \cap K| > 2$. By Lagrange’s theorem $|H \cap K|$ divides $9$, so it is $3$ or $9$. If it were $9$, then $H = H \cap K = K$.
:::

::problem x.grp.actions.orbit-stabiliser.08
