---
id: fld.reach.galois-criterion
status: draft
reading:
  - id: dev.fld.reach.quartic-test.two-ladders
    says: Two ladders in an alley, and how one comes to ask for all the roots together.
  - id: dev.fld.draw.criterion.what-a-stroke-solves
    says: Why a drawing is a tower of real fields.
  - id: dev.geo.constructions.seventeen.which-corners-belong-together
    says: The criterion at work, for regular polygons.
says: |-
  Let $z$ be a real algebraic number, and let $N\subseteq\mathbb{C}$ be the field that all complex roots of its minimal polynomial over $\mathbb{Q}$ generate. The following say the same:

  1. The number $z$ can be drawn with ruler and compass.
  2. The degree $[N:\mathbb{Q}]$ is a power of $2$.
  3. There is a chain of fields from $\mathbb{Q}$ to $\mathbb{Q}(z)$ in which each step has degree $2$.
needs: 'A number can be drawn exactly if it lies in the last field of a tower of *real* fields that begins with $\mathbb{Q}$ and has steps of degree $2$. The field $N$ is Galois over $\mathbb{Q}$. Its group has $[N:\mathbb{Q}]$ elements, and the
  fields between $\mathbb{Q}$ and $N$ correspond to its subgroups.'
techniques:
  - name: Take all roots together
    atom: fld.embeddings.normal-closure
    says: 'A field that contains one root may hide its symmetry. One makes it larger until it contains all roots, and then a group can speak.'
  - name: Climb inside a group of prime power order
    atom: grp.pgroups.maximal-subgroups
    says: 'In a group whose order is a power of $2$, each subgroup other than the whole group lies in one of index $2$. So there is a chain from each subgroup up to the whole group.'
  - name: Stop at the right subgroup
    says: 'The chain ends at the group that fixes $z$ and not at the trivial one. So all fields lie in $\mathbb{Q}(z)$ and are real.'
neighbours:
  same:
    items:
      - atom: fld.draw.criterion
        name: The tower
        says: 'The number lies in the last field of a real tower with steps of degree $2$. This is close to the drawing, but one does not see from it how to exclude a number.'
  stronger:
    items:
      - name: Every subgroup
        says: 'If the criterion holds for $z$, it holds for every real number in $N$, and all of them can be drawn.'
  weaker:
    items:
      - atom: fld.draw.required
        name: The degree of the number alone
        says: 'If $z$ can be drawn, then $[\mathbb{Q}(z):\mathbb{Q}]$ is a power of $2$. The converse is false.'
      - atom: fld.reach.quartic-test
        name: A cubic for degree four
        says: 'For equations of degree $4$ one does not need $N$. One looks for a rational root of a cubic.'
  confused:
    items:
      - atom: fld.draw.shortcut
        name: The false short cut
        says: '"A power of $2$ as the degree of $z$ is enough." This fails for the height of a ladder in an alley, which has degree $4$, while $N$ has degree $24$.'
      - name: Any chain from $\mathbb{Q}$ to a field that contains $z$
        says: 'The rule for drawings asks for real fields. A chain through $\mathbb{Q}(i)$ is not a drawing yet. That it still implies one is a consequence of this theorem.'
  next:
    items:
      - atom: geo.constructions.gauss-wantzel
        name: Regular polygons
        says: 'For the cosines of the polygons $N$ is known, and the criterion becomes a condition on the number of corners.'
      - atom: fld.reach.fold-polygons
        name: Another tool
        says: 'With folds of paper steps of degree $3$ are added.'
---

## Degree four, and two answers

The numbers $\sqrt[4]2$ and $\sqrt{2+\sqrt2}$ have degree $4$ over $\mathbb{Q}$. Both can be drawn, by two square roots.

The largest real root of $X^4-4X+1$ has degree $4$ as well. But it *cannot* be drawn, neither with two square roots nor with a hundred. How could one know this? The three numbers look equally harmless.

One sees the difference as soon as one looks at *all* the roots of the minimal polynomial.

## The same thing in several places

| $z$ | Degree of $z$ | The field $N$ | Degree of $N$ | |
| --- | --- | --- | --- | --- |
| $\sqrt2$ | $2$ | $\mathbb{Q}(\sqrt2)$ | $2$ | can be drawn |
| $\sqrt[3]2$ | $3$ | $\mathbb{Q}(\sqrt[3]2,w)$ with $w^2+w+1=0$ | $6$ | cannot |
| $\sqrt[4]2$ | $4$ | $\mathbb{Q}(\sqrt[4]2,i)$ | $8$ | can be drawn |
| $\sqrt{2+\sqrt2}$ | $4$ | [$\mathbb{Q}(z)$ itself][^itself] | $4$ | can be drawn |
| the root of $X^4-4X+1$ | $4$ | four roots, all permutations | $24$ | cannot |
| $2\cos\frac{2\pi}{17}$ | $8$ | $\mathbb{Q}(z)$ itself | $8$ | can be drawn |

[^itself]: The other roots are $-z$ and $\pm\sqrt{2-\sqrt2}$. And $\sqrt{2+\sqrt2}\cdot\sqrt{2-\sqrt2}=\sqrt2=z^2-2$, so they lie in $\mathbb{Q}(z)$.

:::pause
In which rows does the degree of $z$ already give the right answer, and in which one does it mislead?
+++
For $\sqrt[3]2$ the degree $3$ excludes the drawing at once. In the row of $X^4-4X+1$ the degree $4$ makes no objection, although the number cannot be drawn. In the other rows it makes no objection either, and there the number can be drawn.
:::

::drills field

## What one can do with it

One can show that a number is out of reach although its degree is a power of $2$. And one gets for free that the roots of an irreducible polynomial share their fate.

:::claim together | Real roots share their fate
Let $f$ be an irreducible rational polynomial. Either all real roots of $f$ can be drawn, or none.
+++
All roots of $f$ have the same minimal polynomial, up to a rational factor. So they have the same field $N$, and the second condition speaks only about $N$.
:::

:::claim inside | Everything real in the field
If $z$ can be drawn, then so can every real number in $N$.
+++
Let $y\in N$ be real. As $N$ is Galois over $\mathbb{Q}$, it contains all roots of the minimal polynomial of $y$. So the field $N'$ that they generate lies in $N$, and $[N':\mathbb{Q}]$ divides $[N:\mathbb{Q}]$, a power of $2$. So $y$ can be drawn.
:::

:::pause no
Does every rational polynomial have this property, that all its real roots can be drawn or none?
+++
Only irreducible ones. $(X^2-2)(X^3-2)$ has the real roots $\pm\sqrt2$, which can be drawn, and $\sqrt[3]2$, which cannot.
:::

::drills use

## How the proof goes

*From the drawing to the degree.* The number lies in a tower of real fields with steps of degree $2$. This last field need not contain the other roots. So one climbs once more and takes with each $\sqrt a$ the square roots of all images of $a$. One gets a field that is Galois over $\mathbb{Q}$, contains $z$ and has a power of $2$ as its degree. It contains $N$.

*From the degree to the chain.* The group $G$ of $N$ has a power of $2$ as its order. Let $H$ be the subgroup that fixes $z$. There is a chain from $H$ up to $G$ with steps of index $2$. To it belongs a chain of fields from $\mathbb{Q}$ to $\mathbb{Q}(z)$.

*From the chain to the drawing.* All these fields lie in $\mathbb{Q}(z)$, and $z$ is real.

## Why these conditions?

| What if … | What happens |
| --- | --- |
| one asks only for the degree of $z$ | The root of $X^4-4X+1$ would pass the test, but it cannot be drawn. |
| $z$ is not algebraic | Then it cannot be drawn. There is no minimal polynomial and no field $N$. |
| $z$ is not real | Then "drawn" must mean that its real and imaginary part can be drawn. In this sense the first two conditions still say the same. |
| the chain in 3 may leave $\mathbb{Q}(z)$ | Then one must say that its fields are real, or show that this does not matter. |

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write complex-steps proof | Complex square roots do no harm
Let $\mathbb{Q}=E_0\subset E_1\subset\dots\subset E_r\subseteq\mathbb{C}$ be a chain of fields in which each step has degree $2$. The fields need not be real.

(a) Show that $E_r$ lies in a field that is Galois over $\mathbb{Q}$ and has a power of $2$ as its degree.

(b) Conclude that each real number in $E_r$ can be drawn.

(c) The real number $z=\sqrt{a+bi}+\sqrt{a-bi}$ with rational $a,b$ and conjugate roots is given. Write it with real square roots only.
+++ hint
For (a), climb as in the first part of the proof of the theorem. Where was it used there that the fields are real?
+++
(a) By induction. For $E_0$ take $P_0=\mathbb{Q}$. Let $P_i\supseteq E_i$ be Galois over $\mathbb{Q}$ with a power of $2$ as its degree. We have $E_{i+1}=E_i(\sqrt c)$ with $c\in E_i$, by completing the square. Let $P_{i+1}$ be generated over $P_i$ by the square roots of all images $\sigma(c)$, where $\sigma$ runs through the group of $P_i$. The polynomial $\prod_\sigma(X^2-\sigma(c))$ has coefficients that the group fixes, so they are rational. Multiply it by a rational polynomial of which $P_i$ is a splitting field. Then $P_{i+1}$ is a splitting field of the product, so it is Galois over $\mathbb{Q}$. It arises from $P_i$ by adjoining square roots one after the other, so its degree is a power of $2$. And it contains $E_{i+1}$. That the fields are real was never used.

(b) Let $z\in E_r$ be real. Then $z\in P_r$, and $P_r$ contains all roots of the minimal polynomial of $z$. So $N\subseteq P_r$, and $[N:\mathbb{Q}]$ divides a power of $2$. By the theorem $z$ can be drawn.

(c) Let $u=\sqrt{a+bi}$, and let $\bar u$ be the conjugate number. Then $z^2=u^2+\bar u^2+2u\bar u=2a+2\sqrt{a^2+b^2}$. So $z=\pm\sqrt{2a+2\sqrt{a^2+b^2}}$.
:::

::problem x.fld.reach.two-quartics
