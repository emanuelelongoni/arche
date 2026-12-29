---
id: alg.universal.birkhoff
status: draft
reading:
  - id: dev.alg.closure.models-laws.two-lists
    says: Which laws and which algebras answer each other, and why the proof goes through the free algebra.
  - id: dev.alg.corners.names.zero-inverse
    says: What happens if one may name more operations.
  - id: dev.alg.corners.lists.in-the-long-run
    says: What takes the place of the theorem if all algebras are finite.
says: |-
  Let $\mathcal K$ be a class of algebras with the same operations, which contains with an algebra all isomorphic ones. There is a set of laws such that $\mathcal K$ consists of all algebras in which they hold exactly if $\mathcal K$ is closed under images, parts and products. Products of any set of algebras are meant, also of none.
needs: '[Terms and laws](/atom/alg.universal.variety), homomorphisms, products, and [the free algebra of a class](/atom/alg.universal.free): terms in some letters, where two of them are equal exactly if this is a law of the class. A class that laws describe is called a *variety*.'
techniques:
  - name: Leave the class
    says: 'To show that no laws describe a class, find one part, one image or one product of members that is no member.'
  - name: Ask the free algebra
    says: 'It knows exactly the laws of the class in its letters. What is to hold in all members is tested on its letters.'
  - name: One letter for each element
    says: 'Every algebra with the laws of the class is an image of a free algebra whose letters are its own elements.'
neighbours:
  weaker:
    items:
      - atom: alg.laws.preserved
        name: Laws survive
        says: 'The easy direction. A law that holds in some algebras holds in their images, parts and products.'
      - atom: alg.corners.sizes
        name: Sizes multiply
        says: 'A consequence for finite members. With $m$ and $n$ also $mn$ is a size.'
  stronger:
    items:
      - atom: alg.closure.models-laws
        name: Laws and models
        says: 'The algebras with all laws of $\mathcal K$ are the images of parts of products of members. The order is always the same: first products, then parts, then images.'
  confused:
    items:
      - atom: alg.corners.finite-members
        name: Classes of finite algebras
        says: 'They are never closed under infinite products, unless all members have at most one element. Let there be finitely many operations and no empty algebra. If the class contains the algebras with one element and is closed under parts, images and products of two, an endless list describes it, of which finitely many laws may fail.'
      - atom: alg.corners.false-more-names
        name: Do names always help?
        says: 'Whether laws describe a class depends on its operations. But for the fields [no operations help](/atom/alg.corners.sizes).'
      - atom: alg.laws.false-implications
        name: Rules with "if"
        says: 'A rule such as "if $xz = yz$, then $x = y$" can hold in an algebra and fail in an image. It is no law.'
  next:
    items:
      - atom: alg.corners.rectangles
        name: Three corners force the fourth
        says: 'In a variety a property of all algebras of pairs is the same as the existence of one term.'
      - atom: alg.corners.small-pieces
        name: Laws and small pieces
        says: 'If a finite algebra has a majority term, the irreducible algebras with its laws are images of its parts. No product is needed.'
---

## Four classes, and a way out of three

| class | operations | laws? |
| --- | --- | --- |
| commutative groups | $+, 0, -$ | yes |
| groups in which only $e$ has finite order | $\cdot, e, {}^{-1}$ | no: an image of $\mathbb{Z}$ is $\mathbb{Z}/2$ |
| finite groups | $\cdot, e, {}^{-1}$ | no: a product of infinitely many |
| groups in which every element is a square | $\cdot, e, {}^{-1}$ | no: $\mathbb{Z}$ is a part of $\mathbb{Q}$ |

Each of the last three classes is closed under two of the three constructions, and not under the third. So none of the three conditions can be left out.

:::pause
Check this for the finite groups and for the groups in which every element is a square.
+++
Parts and images of finite groups are finite, and an infinite product of groups with two elements is infinite.

If every element of $G$ is a square, this holds in every image, since one lifts the element, takes a root, and comes back. In a product one takes a root in each place. In the group $\mathbb{Q}$ with addition every element is twice another one, and in its part $\mathbb{Z}$ the number $1$ is not.
:::

::drills ways

## The move it allows

In one direction one says *no* with a single example. In the other direction one gets laws without looking for them.

- *A class is no variety.* Leave it once. The product of two fields is no field.
- *A class is a variety.* Check the three constructions. Then there are laws, even if nobody can write them down.
- *Two algebras have the same laws* exactly if each is an image of a part of a product of copies of the other.

::drills use

The first move is the one that surprises most. Write any law that holds in all fields, with $0^{-1} = 0$. It cannot keep out the pairs with one entry modulo $2$ and one modulo $3$.

::live alg-corners/fields

## The proof

**Laws survive.** Let a law $t = t'$ hold in $A$, and let $f$ map $A$ onto $B$. Give the letters values in $B$. Each of them comes from a value in $A$. There $t$ and $t'$ have the same value, and $f$ respects terms. So they have the same value in $B$. In a part the law speaks of fewer elements, and in a product it holds in each place.

**From closure to laws.** Let $\mathcal K$ be closed under images, parts and products. Take all laws, in the letters $x_1, x_2, x_3, \dots$, that hold in every member of $\mathcal K$. Let $A$ be any algebra in which all of them hold. We must show that $A$ belongs to $\mathcal K$.

Take one letter $x_a$ for each element $a$ of $A$. Let $F$ be the free algebra of $\mathcal K$ on these letters. Its elements are the terms, and two terms are equal if they have the same value in every member of $\mathcal K$ for all choices of values.

*$F$ belongs to $\mathcal K$.* Let $t$ and $t'$ be two terms that are not equal in $F$. Then some member $K$ of $\mathcal K$ and some values in it tell them apart. Choose such a $K$ for each pair of terms of this kind, and take the product of all the chosen members. Sending a term to its values gives an isomorphism of $F$ with a part of this product.

*$A$ is an image of $F$.* Send a term to its value in $A$, where $x_a$ has the value $a$. If two terms are equal in $F$, this is a law of $\mathcal K$. It has only finitely many letters, so one can rename them to some of the $x_1, x_2, \dots$. So it holds in $A$, and the two values are equal. The map is onto, since $x_a$ goes to $a$.

So $A$ is an image of a part of a product of members, and it belongs to $\mathcal K$. $\blacksquare$

## No condition can be spared

These are the lines of the second half. Take one kind of closure away, and see which line falls.

::bench alg.universal.birkhoff

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

::problem x.alg.laws.which-classes

:::write smallest-variety proof | The smallest one around an algebra
Let $A$ be an algebra, and let $\mathcal V$ consist of all images of parts of products of copies of $A$.

1. Show that $\mathcal V$ is contained in every variety that contains $A$.
2. Show without the theorem that $\mathcal V$ is closed under parts.
3. Let $A$ be the group with two elements. Describe the finite members of $\mathcal V$.
+++ hint
For the second part look at everything that the map sends into the given part.
+++
1. A variety is closed under products, parts and images. So with $A$ it contains all members of $\mathcal V$.
2. Let $S$ be a part of a product $P$ of copies of $A$, let $f$ map $S$ onto $B$, and let $B'$ be a part of $B$. The set $S'$ of all $s$ in $S$ with $f(s)$ in $B'$ is closed under the operations, because $f$ respects them. So $S'$ is a part of $P$, and $f$ maps it onto $B'$.
3. In all members $x^2 = e$ holds. So they are commutative, since $xy = (xy)^{-1} = y^{-1}x^{-1} = yx$. A finite group of this kind is a vector space over the field with two elements, and so it is isomorphic to a product of $n$ copies of $A$. All these products are members. So up to isomorphism the finite members are $A^n$ with $n \ge 0$.
:::

:::write three-ways proof | Independent of each other
Find for each of the three constructions a class of *rings with $1$* that is closed under the other two and not under this one. The operations are $+$, $-$, $0$, $\cdot$, $1$.
+++ hint
Try "finite", "$2$ has an inverse", and "if $x^2 = 0$, then $x = 0$".
+++
*Products.* The finite rings: parts and images of a finite ring are finite, and an infinite product of copies of $\mathbb{Z}/2$ is not.

*Parts.* The rings in which $1 + 1$ has an inverse. An image of such a ring is one, since the image of the inverse is an inverse. In a product one takes the inverse in each place. But $\mathbb{Q}$ belongs to the class and its part $\mathbb{Z}$ does not.

*Images.* The rings in which $x^2 = 0$ only for $x = 0$. A part inherits this, and in a product one looks at each place. But $\mathbb{Z}$ belongs to the class and its image $\mathbb{Z}/4$ does not, since $2^2 = 0$ there.
:::
