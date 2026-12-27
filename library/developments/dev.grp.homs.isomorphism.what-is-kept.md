---
id: dev.grp.homs.isomorphism.what-is-kept
title: What does an isomorphism keep?
status: draft
commission: isomorphism in docs/proposals/levels/designs/homs.yaml
purpose: >-
  For a reader who knows a few groups by their elements: when two groups are the same up to names, how to show it by a
  map and refute it by one difference, and how a multiplication can be carried to another set.
raised: 2026-12-27
assumes:
  - {atom: grp.foundations.group, capability: apply}
  - {atom: grp.foundations.order-of-element, capability: apply}
  - {atom: grp.foundations.subgroup, capability: state}
---

Here are three groups with six elements.

The first consists of the symmetries of an equilateral triangle, three rotations and three reflections. The second is the group $S_3$ of the permutations of $1$, $2$ and $3$. The third consists of all invertible $2 \times 2$ matrices whose entries are $0$ and $1$, where one calculates with $1 + 1 = 0$:

$$\begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix}, \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}, \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}, \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}, \begin{pmatrix} 1 & 1 \\ 1 & 0 \end{pmatrix}, \begin{pmatrix} 0 & 1 \\ 1 & 1 \end{pmatrix}.$$

One is about motions, one about arrangements and one about matrices. As sets they have nothing in common. Could they still be one and the same group in three costumes? What would this mean, and how could one find out?

:::write guess short | A guess
Are these three groups the same, up to the names of their elements? What would convince you that two of them are, and what would convince you that they are not?
:::

## The same up to names

Suppose that we write down the multiplication table of the triangle group, and then replace each symmetry by one of the six permutations, a different one for each. If the result is the multiplication table of the permutations, perhaps with the rows and columns in another order, then the two groups [differ only in the names][^tables] of their elements.

[^tables]: ![tables]
  On the left $0, 1, 2, 3$ with addition modulo $4$. On the right $1, 2, 4, 3$ with multiplication modulo $5$. Each kind of mark stands for one element. The names differ, and the pattern is the same.

Call the replacement $f$. In the first table the product of $a$ and $b$ is $ab$, and after the replacement $f(ab)$ stands there. In the second table the product of $f(a)$ and $f(b)$ should stand there. So what we want is $f(ab) = f(a)f(b)$.

:::atom grp.homs.homomorphism | Homomorphism
Let $G$ and $H$ be groups. A map $f \colon G \to H$ is a *homomorphism* if $f(ab) = f(a)f(b)$ for all $a$ and $b$ in $G$.
:::

:::atom grp.homs.isomorphic-groups | Isomorphism
An *isomorphism* is a homomorphism that is a bijection. Two groups $G$ and $H$ are *isomorphic*, written $G \cong H$, if there is an isomorphism from $G$ to $H$.
:::

A group has more than products. It has a neutral element, which we write $e$ in every group, and inverses. Did we forget to ask that they are kept?

:::atom grp.homs.hom-preserves-structure | The rest comes by itself
Let $f \colon G \to H$ be a homomorphism. Then $f(e) = e$, $f(a^{-1}) = f(a)^{-1}$, and $f(a^k) = f(a)^k$ for every integer $k$.
:::

:::aloud
$f \colon G \to H$ | f from G to H
$G \cong H$ | G is isomorphic to H
:::

:::pause
Show the first two. How do the powers follow?
+++
From $ee = e$ we get $f(e)f(e) = f(e)$. In the group $H$ one can cancel $f(e)$, and $f(e) = e$ is left.

Then $f(a)f(a^{-1}) = f(aa^{-1}) = f(e) = e$. So $f(a^{-1})$ is the inverse of $f(a)$.

For positive $k$ apply $f(ab) = f(a)f(b)$ again and again to $a \cdots a$. For negative $k$ do the same with $a^{-1}$. For $k = 0$ it says $f(e) = e$.
:::

And if the names can be replaced in one direction, can they be replaced back?

:::atom grp.homs.inverse-of-isomorphism | The way back
If $f \colon G \to H$ is an isomorphism, then so is $f^{-1} \colon H \to G$.
:::

:::pause
What has to be checked? Write the two elements of $H$ as $f(a)$ and $f(b)$.
+++
We must check that $f^{-1}$ respects products. Let $x = f(a)$ and $y = f(b)$. Then $xy = f(a)f(b) = f(ab)$, and so $f^{-1}(xy) = ab = f^{-1}(x)f^{-1}(y)$.
:::

If one isomorphism follows another, the result is again one, for $g(f(ab)) = g(f(a)f(b)) = g(f(a))\,g(f(b))$. So "isomorphic" behaves as "the same" should.

::drills products

## Finding a map

There are $720$ ways to pair off six elements with six others. Nobody wants to try them. It is better to look for a map that is there for a reason.

A symmetry of the triangle moves the three corners. If we [number the corners][^triangle], each symmetry gives a permutation of $1$, $2$ and $3$. If one symmetry follows another, so do the permutations. So the rule is a homomorphism, and we did not have to calculate.

[^triangle]: ![triangle]
  The dashed line is the axis of a reflection. It leaves the corner $1$ where it is and exchanges $2$ and $3$.

Do different symmetries give different permutations? If two symmetries move the corners in the same way, then they move every point of the triangle in the same way, because a point is determined by its distances to the three corners. So different symmetries give different permutations. Six different permutations are all there are.

:::atom grp.homs.d3-is-s3 | The triangle
Sending each symmetry of an equilateral triangle to the permutation of its corners is an isomorphism from the group $D_3$ of these symmetries to $S_3$.

For $n \ge 4$, the $2n$ symmetries of a regular $n$-gon still give different permutations of the $n$ corners, but not all permutations, since $2n < n!$.
:::

:::pause
Now the matrices. Three things are needed that they permute. Which three?
+++
A matrix moves vectors. There are four vectors with entries $0$ and $1$. The zero vector always stays, and an invertible matrix sends different vectors to different ones. So it [permutes the three others][^vectors].

The product $AB$ moves a vector first by $B$ and then by $A$. So products of matrices go to products of permutations.
:::

[^vectors]: ![vectors]
  The four vectors with entries $0$ and $1$. The three dark ones, joined by dark lines, are permuted by each invertible matrix. If $1 + 1 = 0$, the sum of any two of them is the third.

:::atom grp.linear.eg-gl2-f2-is-s3 | The matrices
Let $GL_2(\mathbb{F}_2)$ be the group of the invertible $2 \times 2$ matrices over the field $\mathbb{F}_2 = \lbrace 0, 1 \rbrace$. Sending each matrix to the permutation of the three non-zero vectors that it causes is an isomorphism to $S_3$.
:::

The two columns of a matrix are the vectors to which it sends $(1, 0)$ and $(0, 1)$. So if we know the permutation, we know the matrix, and different matrices give different permutations. Again there are six on both sides.

So the three groups are isomorphic. Both times the plan was the same. Let the group move something, see that different elements move it differently, and count.

:::recall guess
This is what you wrote before you had a map. Did you think of one that is there for a reason?
:::

::drills moved

## One difference is enough

The integers modulo $6$ form a group with six elements too, under addition. It is not isomorphic to the three others. To see this, need we go through all $720$ maps?

No. Addition modulo $6$ does not care about the order of the two summands, and in $S_3$ the order matters. If there were an isomorphism, then $ab = ba$ would give $f(a)f(b) = f(b)f(a)$, and every two elements of $S_3$ are some $f(a)$ and $f(b)$.

In this way every statement that uses only the multiplication is carried from one group to the other.

:::atom grp.homs.isomorphism-invariants | What is kept
Let $f \colon G \to H$ be an isomorphism.

- $G$ and $H$ have the same number of elements.
- $a$ and $f(a)$ have the same order. So for each $n$ there are as many elements of order $n$ in $G$ as in $H$.
- If one of the groups is abelian, so is the other. If one is *cyclic*, so that all its elements are powers of one of them, so is the other.
- $f$ sends the centre of $G$, the elements that commute with all others, onto the centre of $H$.
- $f$ sends subgroups to subgroups of the same size, and *normal* ones, those with $gNg^{-1} = N$ for all $g$, to normal ones.
- $f$ sends the squares of $G$ onto the squares of $H$.
:::

:::pause
Show that $a$ and $f(a)$ have the same order. Which part of "isomorphism" do you use at which point?
+++
If $a^k = e$, then $f(a)^k = f(a^k) = f(e) = e$. For this $f$ need only be a homomorphism.

If $f(a)^k = e$, then $f(a^k) = e = f(e)$. As $f$ sends different elements to different ones, $a^k = e$.

So $a^k = e$ and $f(a)^k = e$ hold for the same numbers $k$. The smallest positive one is the order. If there is none, both orders are infinite.
:::

:::atom grp.homs.eg-telling-groups-apart | Told apart
In each row the two groups are [not isomorphic][^orders].

| | differ in | |
|---|---|---|
| $\mathbb{Z}/4$ and $V = \lbrace e, a, b, ab \rbrace$ | elements of order $2$ | $1$ and $3$ |
| $\mathbb{Z}/6$ and $S_3$ | abelian | yes and no |
| $\mathbb{Z}$ and $\mathbb{Q}$ | cyclic | yes and no |

Here $\mathbb{Z}/n$ stands for the residues modulo $n$ under addition. In $V$ the four elements are different, $a^2 = b^2 = e$ and $ab = ba$.
:::

[^orders]: ![orders]
  Each column is a group, and each dot an element, sorted by its order. An isomorphism would have to match the dots row by row.

The groups $\mathbb{Z}$ and $\mathbb{Q}$, with addition, are both infinite and abelian, and in both only $0$ has finite order. But $\mathbb{Z}$ consists of the multiples of $1$, while $\mathbb{Q}$ does not consist of the multiples of any $q$. If $q \neq 0$, then $\frac{q}{2}$ is not among them, and $q = 0$ has no multiple but $0$.

::drills apart

For the centre we need that $f$ reaches every element of $H$. Without this one might still believe: *A homomorphism sends the centre of $G$ into the centre of $H$.* This is false.

:::atom grp.homs.false-hom-carries-centre.witness | Too few partners
Let $G = \lbrace e, (1\,2) \rbrace$, and let $f$ send each element of $G$ to itself in $S_3$. In $G$ the element $(1\,2)$ commutes with everything. In $S_3$ it does not commute with $(1\,3)$.
:::

:::pause
Let $z$ commute with all elements of $G$. With which elements of $H$ does $f(z)$ commute for certain? What is enough to ask of $f$ to get all of them?
+++
From $zg = gz$ we get $f(z)f(g) = f(g)f(z)$. So $f(z)$ commutes with every $f(g)$. If $f$ reaches every element of $H$, these are all.
:::

## A list is not a map

One difference shows that two groups are not isomorphic. Does agreement show that they are? Suppose we even have a bijection that keeps the order of each element.

*A bijection between two groups that keeps the order of every element is an isomorphism.* This is false.

:::atom grp.foundations.false-order-preserving-bijection-is-isomorphism.witness | Order is not enough
In $\mathbb{Z}/5$ the four elements other than $0$ all have order $5$. Let $f$ exchange $1$ and $2$ and leave the others. Then $f$ keeps all orders. But $f(1 + 1) = f(2) = 1$, and $f(1) + f(1) = 2 + 2 = 4$.
:::

The order is a property of one element. A homomorphism must fit for every two of them. Here both groups are $\mathbb{Z}/5$, so of course they are isomorphic, only not by this $f$. There are also groups that agree in the number of elements of each order, and are not isomorphic at all. You will find some in the last problem. So agreement in a list is not enough. A map settles it.

::live grp-homs/own-match

::drills powers

## Carrying a group along

A price rises by $10$ percent and then by $20$ percent. Together this is not $30$ percent but $32$. In general a rise by the fraction $x$ and then by $y$ gives a rise by

$$x * y = x + y + xy .$$

Is this a group, if we allow all real numbers except $-1$? One can check the laws one after the other. Associativity takes some lines, and to find inverses one must solve an equation.

But a merchant would not calculate like this. A rise by $x$ multiplies the price by $1 + x$. And factors are simply multiplied:

$$1 + (x * y) = (1 + x)(1 + y) .$$

So the rule $f(t) = t - 1$ turns factors into rises, and turns the product of the factors into $*$. The new operation is the old multiplication under other names.

:::atom grp.foundations.transport-of-structure | A copy on another set
Let $G$ be a group and $f \colon G \to X$ a bijection to a set $X$. Then

$$x * y = f\bigl(f^{-1}(x)\,f^{-1}(y)\bigr)$$

makes $X$ a group, and $f$ an isomorphism from $G$ to it. It is the only operation on $X$ for which $f$ respects products.
:::

This way of making a group is called *transport of structure*. No law has to be checked, for each one holds in $G$ and is carried over.

:::atom grp.foundations.eg-circle-operation | Rises in price
The real numbers other than $-1$ form a group under $x * y = x + y + xy$. It is isomorphic to the group of the non-zero real numbers under multiplication.
:::

:::pause
Read off the neutral element, and the inverse of $x$. By how much must a price fall to undo a rise by one quarter?
+++
The neutral factor is $1$, so the neutral element is $f(1) = 0$. The rise $x$ belongs to the factor $1 + x$, and its inverse to $\frac{1}{1 + x}$. So the inverse of $x$ is $\frac{1}{1 + x} - 1 = \frac{-x}{1 + x}$.

For $x = \frac14$ this is $-\frac15$. The price must fall by one fifth.
:::

::live grp-homs/own-rise

::drills carry

The most famous example of this kind has been used for centuries. The [logarithm][^ruler] is a bijection from the positive real numbers to all real numbers, and $\log(xy) = \log x + \log y$. So multiplying positive numbers and adding real numbers are one group under two names, and to multiply one can look up, add and look back.

[^ruler]: ![ruler]
  Each number $x$ stands at the distance $\log x$ from $1$. To multiply by $2$, move the second scale until its $1$ lies under $2$. Then under $6$ lies $3$, as the red line shows, for $6 = 2 \cdot 3$.

:::pause no
Is the group of all non-zero real numbers under multiplication isomorphic to that of all real numbers under addition?
+++
We have $(-1)^2 = 1$, so $-1$ has order $2$. In the additive group $x + x = 0$ only holds for $x = 0$, so there is no element of order $2$.
:::

## What to take with you

- To show that two groups are the same, give a map. If one of them is a group of permutations of $n$ things, look for $n$ things that the other one permutes.
- To show that they are not, find one difference that can be said with the multiplication alone.
- A homomorphism keeps equations. If it is also injective, it keeps the order of every element. If it reaches every element of $H$, it sends the centre into the centre. Ask each time which of these you use.
- If an operation looks strange, look for a renaming that makes it familiar. Then all laws come for free.

:::write whole-proof proof | Two proofs from memory
Let $f \colon G \to H$ be an isomorphism.

(a) Prove that $f^{-1}$ is a homomorphism.

(b) Prove that $a$ and $f(a)$ have the same order, for each $a$ in $G$. The order may be infinite.
+++ hint
In (a) write two elements of $H$ as $f(a)$ and $f(b)$. In (b) compare the integers $k$ with $a^k = e$ and those with $f(a)^k = e$.
+++
(a) Let $x$ and $y$ be in $H$. Since $f$ reaches everything, $x = f(a)$ and $y = f(b)$ for some $a$ and $b$ in $G$. Then $xy = f(a)f(b) = f(ab)$. So $f^{-1}(xy) = ab = f^{-1}(x)f^{-1}(y)$.

(b) From $f(e)f(e) = f(e)$ we get $f(e) = e$. And $f(a^k) = f(a)^k$ for every positive integer $k$. If $a^k = e$, then $f(a)^k = f(e) = e$. If $f(a)^k = e$, then $f(a^k) = f(e)$, and so $a^k = e$, because $f$ is injective. So the same positive integers $k$ satisfy $a^k = e$ and $f(a)^k = e$. If there are any, the smallest one is the order of both. If there are none, both orders are infinite.
:::

## Problems

$C_n$ stands for a cyclic group with $n$ elements, as $\mathbb{Z}/n$ under addition, and $V_4$ for the group $V$ from above. In $D_3$ let $r$ be a rotation by a third of a full turn and $s$ a reflection. The group $Q_8$ has the elements $\pm 1, \pm i, \pm j, \pm k$, with $i^2 = j^2 = k^2 = -1$ and $ij = k = -ji$.

::problem x.grp.homs.isomorphisms.04

::problem x.grp.homs.isomorphisms.07

::problem x.grp.homs.isomorphisms.10

::problem x.grp.homs.isomorphisms.16
