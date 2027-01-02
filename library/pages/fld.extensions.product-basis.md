---
id: fld.extensions.product-basis
status: draft
reading:
  - id: dev.fld.extensions.algebraic-elements.sum-of-two-roots
    says: Why sums and products of roots are again roots of polynomials, found by counting dimensions.
  - id: dev.fld.extensions.one-element.one-equation-or-none
    says: What the degree says about a single element.
  - id: dev.fld.embeddings.count.consistent-choices
    says: The same tower, climbed by maps in place of bases.
says: |-
  Let $K \subseteq M \subseteq L$ be fields.

  1. If $x_1, \dots, x_m$ is a basis of $M$ over $K$, and $y_1, \dots, y_n$ is a basis of $L$ over $M$, then the $mn$ products
     $x_i y_j$ are a basis of $L$ over $K$.
  2. So $[L : K] = [L : M] \cdot [M : K]$. The left side is finite exactly when both factors on the right are.
needs: 'What a basis of a vector space is. If $K \subseteq L$ are fields, $L$ is a vector space over $K$. Its dimension is the
  *degree* $[L:K]$. For an element $a$ of $L$ let $K(a)$ be the smallest field that contains $K$ and $a$. If $a$ is algebraic
  over $K$, then $[K(a) : K]$ is the degree $d$ of its minimal polynomial, and $1, a, \dots, a^{d-1}$ is a basis.'
techniques:
  - name: Ask only which degrees fit
    says: 'To show that one field does not lie in another, or that an element does not lie in a field, compare degrees over the
      same small field. If the degree of the field that should lie inside does not divide the finite degree of the other, you are done,
      and nothing was calculated. For an element $a$ take the field $K(a)$.'
  - name: Find the degree from below and from above
    says: 'Let $[L:K]$ be finite. If $L$ contains fields of the degrees $m$ and $n$ over $K$, both divide $[L:K]$, and so does their least common multiple. Elements that span $L$ as a vector space over $K$ give an upper bound. Often the two meet.'
  - name: Go up by single steps
    says: 'Adjoin one algebraic element after the other. Each step has the degree of a minimal polynomial over the field reached so
      far, and the degrees multiply.'
neighbours:
  stronger:
    items:
      - atom: fld.tower.arbitrary-bases
        name: Bases of any size
        says: 'The products are a basis also when the two bases are infinite. The degrees then multiply as cardinal numbers.'
      - name: A vector space over the larger field
        says: 'The top need not be a field. If $V$ is a vector space over $M$, then $\dim_K V = \dim_M V \cdot [M:K]$, by the same proof.'
  weaker:
    items:
      - atom: fld.tower.obstruction
        name: The degree of a part divides
        says: 'If $K \subseteq M \subseteq L$ and $[L:K]$ is finite, then $[M:K]$ divides it. The law also says what the quotient is.'
      - atom: fld.finite.divisors
        name: Finite fields
        says: 'A field with $p^n$ elements has a subfield with $p^d$ elements exactly when $d$ divides $n$. That $d$ must divide $n$ is
          our law.'
  elsewhere:
    items:
      - atom: grp.cosets.index-multiplicative
        name: '$[G:U] = [G:H]\,[H:U]$ for subgroups $U \le H \le G$'
        how: carried over by Galois theory, when the extension is finite and Galois
        says: 'The larger field belongs to the smaller group. Without this condition the two are only alike: representatives
          multiply there as bases do here.'
      - atom: lin.dimension.quotient
        name: '$\dim V = \dim W + \dim V/W$ for a subspace $W$ of $V$'
        how: only alike
        says: 'There both parts are measured with the same scalars, and the dimensions are *added*. Here the scalars change from one
          step to the next.'
  confused:
    items:
      - atom: fld.tower.converse
        name: If the degree divides, the field is contained
        says: 'False. $\mathbb{Q}(\sqrt2)$ and $\mathbb{Q}(\sqrt3)$ have the same degree over $\mathbb{Q}$, and neither lies in the other.'
      - name: '$[K(a, b) : K] = [K(a) : K] \cdot [K(b) : K]$'
        says: 'False in general: for $K = \mathbb{Q}$, $a = \sqrt2$ and $b = \sqrt8$ the left side is $2$ and the right side $4$. The law
          has $[K(a,b) : K(a)]$ in place of $[K(b) : K]$, and [this can be smaller](/atom/fld.extensions.larger-base).'
  next:
    items:
      - atom: fld.extensions.finite
        name: Every element of a finite extension is algebraic
        says: And its degree divides the degree of the extension.
      - atom: fld.extensions.transitive
        name: Algebraic over algebraic is algebraic
        says: An equation has finitely many coefficients. They generate a finite extension, and two finite steps make a finite step.
      - atom: fld.embeddings.count
        name: Counting embeddings
        says: Let $[L:K]$ be finite. An embedding of $K$ into some field extends to $M$ in at most $[M:K]$ ways, and each of these to $L$
          in at most $[L:M]$ ways. So it extends to $L$ in at most $[L:K]$ ways.
---

## A question that one does not want to calculate

Are there rational numbers $a, b, c$ with

$$\sqrt2 = a + b\sqrt[3]2 + c\sqrt[3]4 \; ?$$

Square both sides, sort, compare: one can do it, and it is no pleasure. With fifth roots or seventh roots it would be hopeless. But there is an answer that takes one line.

The numbers on the right are the field $L = \mathbb{Q}(\sqrt[3]2)$. It has degree $3$ over $\mathbb{Q}$, since $X^3 - 2$ has no rational root and so is irreducible. If it contained $\sqrt2$, it would contain the field $M = \mathbb{Q}(\sqrt2)$ of degree $2$, and then

$$3 = [L : \mathbb{Q}] = [L : M] \cdot 2 .$$

But $3$ is odd. So there are no such numbers, and we have not looked at a single one. The same line shows it for $\sqrt[5]2$ and $\sqrt[7]2$ (by [Eisenstein’s criterion](/atom/ring.reduction.eisenstein) $X^5 - 2$ and $X^7 - 2$ are irreducible), and for every field of odd degree.

What has happened? A question about numbers became a question about divisibility. For this it is not enough that the degree of the part is *smaller*. It has to *divide*, and that is what the law says.

| The fields | The degrees | What follows |
| --- | --- | --- |
| $\mathbb{R} \subseteq M \subseteq \mathbb{C}$ | $2$ is a prime number | $M = \mathbb{R}$ or $M = \mathbb{C}$ |
| $\mathbb{Q} \subseteq \mathbb{Q}(a) \subseteq L$ | $[L : \mathbb{Q}] = 12$ | the minimal polynomial of $a$ has degree $1, 2, 3, 4, 6$ or $12$ |
| a field with $32$ elements | $[L : \mathbb{F}_2] = 5$ | there is no field with $4$ elements in it |
| $\mathbb{Q} \subseteq M_1 \subseteq \dots \subseteq M_r$, where each step adjoins a square root of an element of the field before | the degree is a power of $2$ | $\sqrt[3]2$ is not in $M_r$: with ruler and compass one cannot double a cube |

In the last line one has to know that ruler and compass lead only to numbers in such towers.

::drills read

## Three proofs

### Multiply the bases

:::note
![six-products]
*Two coordinates, each made of three.* A basis of $\mathbb{Q}(\sqrt[3]2, \sqrt2)$ over $\mathbb{Q}$. The first row is a basis of $M = \mathbb{Q}(\sqrt[3]2)$, the second is $\sqrt2$ times it.
:::

*The products are enough.* Let $z \in L$. It is $\sum_j c_j y_j$ with coefficients $c_j$ in $M$. Each $c_j$ is $\sum_i a_{ij} x_i$ with coefficients in $K$. Put the one into the other: $z = \sum_{i,j} a_{ij}\, x_i y_j$.

*None is superfluous.* Suppose that $\sum_{i,j} a_{ij}\, x_i y_j = 0$ with $a_{ij} \in K$. Sort by the $y_j$:

$$\sum_j \Bigl( \sum_i a_{ij} x_i \Bigr) y_j = 0 .$$

The brackets lie in $M$, and the $y_j$ are independent over $M$. So each bracket is $0$. The $x_i$ are independent over $K$. So each $a_{ij}$ is $0$.

*Finite on the left, finite on the right.* Conversely, let $[L:K]$ be finite. Then $M$ is a subspace of $L$ over $K$, so $[M:K]$ is finite. And a finite basis of $L$ over $K$ spans $L$ over $M$ all the more, so $[L:M]$ is finite.

### Take copies

As a vector space over $M$, the field $L$ is a copy of $M^n$. As a vector space over $K$, the field $M$ is a copy of $K^m$. So over $K$

$$L \cong M^n \cong (K^m)^n \cong K^{mn} .$$

### Count the elements

If $K$ has only finitely many elements, say $q$, then $M$ has $q^m$, since each element of $M$ is given by $m$ coordinates in $K$. In the same way $L$ has $(q^m)^n = q^{mn}$ elements. And a space with $q^d$ elements over $K$ has dimension $d$.

|  | Multiply the bases | Take copies | Count |
| --- | --- | --- | --- |
| What must be finite | nothing, if one admits infinite bases | nothing, if one takes only the families with finitely many entries different from $0$ | $K$, $m$ and $n$ |
| What one gets besides the number | a list: the $x_i y_j$ | a map $L \to K^{mn}$ | nothing |
| Why the numbers are multiplied | pairs $(i, j)$ | $n$ blocks of $m$ coordinates | $(q^m)^n = q^{mn}$ |

::proofs degrees-three

These are one proof, told with less and less. If in the second proof one says which isomorphisms are meant, one has chosen the bases $x_i$ and $y_j$, and the vector of $K^{mn}$ with a single $1$ belongs to $x_i y_j$. If in turn one forgets the map and keeps only how large the sets are, the third is left. It works only where the size of a space knows its dimension. Over $\mathbb{Q}$ it does not: $\mathbb{Q}$, $\mathbb{Q}^2$ and $\mathbb{Q}^3$ have equally many elements.

::drills proofs

## What the proof did not need

:::note
*Ask what was used.* To show that the products are a basis we never divided. And in every product that we formed, at least one factor lay in $M$: also in $x_i y_j$.
:::

Go once more through the two parts of the first proof that show that the products are a basis. The elements of $L$ were added, and multiplied by elements of $M$. That $L$ is a field was not used. Nor was it used that one can divide in $K$ or $M$, or that $xy = yx$. What was used is only that there *are* bases. (The third part, on finiteness, is different. It uses that over a field a part of a space of finite dimension has finite dimension.)

:::claim rings | For rings as well
Let $A$ be a ring and $B$ a subring. Let $V$ be a left module over $A$. If $(x_i)$ is a basis of $A$ as a left module over $B$, and $(y_j)$ a basis of $V$ over $A$, then the $x_i y_j$ are a basis of $V$ over $B$. The two bases may be infinite.
+++
This is the first proof, with $B$ in place of $K$, $A$ in place of $M$ and $V$ in place of $L$. In every sum only finitely many coefficients are different from $0$.
:::

For example $\mathbb{C}^5$ has dimension $10$ over $\mathbb{R}$. And the space of $2 \times 2$ matrices with entries in $\mathbb{Q}(\sqrt2)$ has dimension $4 \cdot 2 = 8$ over $\mathbb{Q}$, though it is not a field.

What fields give is that the bases *exist*. Over a field every vector space has one. That is why the law can be used without looking at the fields in question.

:::pause
Let $L$ be a field, $K$ a subfield, and let $[L : K]$ be a prime number. Which fields lie between $K$ and $L$?
+++
Only $K$ and $L$. For $K \subseteq M \subseteq L$ the two factors $[L:M]$ and $[M:K]$ have a prime number as product, so one of them is $1$. A field of degree $1$ over another is equal to it.
:::

::drills use

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write odd-square proof | Odd degree
Let $K \subseteq L$ be fields, let $a \in L$, and let $[K(a) : K]$ be odd. Show that $K(a^2) = K(a)$.
+++ hint
$K(a^2)$ lies between $K$ and $K(a)$. How large can $[K(a) : K(a^2)]$ be?
+++
The element $a$ is a root of $X^2 - a^2$, a polynomial with coefficients in $K(a^2)$. So $[K(a) : K(a^2)]$ is $1$ or $2$. By the law it divides $[K(a) : K]$, which is odd. So it is $1$, and the two fields are equal.

For example, $\sqrt[3]2$ must be a rational expression in $\sqrt[3]4$. Indeed $\sqrt[3]2 = \tfrac12 \bigl(\sqrt[3]4\bigr)^2$.
:::

::problem x.fld.extensions.coprime
