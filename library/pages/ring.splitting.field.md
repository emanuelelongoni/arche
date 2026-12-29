---
id: ring.splitting.field
status: draft
reading:
  - id: dev.fld.embeddings.splitting-unique.no-preferred-root
    says: Why the choices on the way do not matter, and what remains a matter of choice.
  - id: dev.fld.adjoin.all-roots.numberings-that-obey
    says: What all roots cost, and why one numbering of them obeys more equations than another.
  - id: dev.fld.embeddings.normal.all-or-none
    says: Why a splitting field of one polynomial contains, with one root of any irreducible polynomial, all of its roots.
says: |-
  Let $f$ be a polynomial over a field $K$, of degree at least $1$. A *splitting field* of $f$ over $K$ is a field $L$ that contains $K$, with two properties:

  1. *It is large enough.* Over $L$ the polynomial $f$ is a product of factors of degree $1$.
  2. *It is no larger than needed.* No smaller field between $K$ and $L$ has the first property. This says the same as: $L$ is generated over $K$ by the roots of $f$ in $L$.

  For several polynomials at once the definition is the same, with all of them in the place of $f$.
needs: 'A polynomial *splits* over a field if it is a product of factors of degree $1$ there. $K(a_1,\dots,a_n)$ is the smallest field that contains $K$ and the elements $a_1,\dots,a_n$, and
  $[L:K]$ is the dimension of $L$ as a vector space over $K$. A polynomial of degree at least $1$ over a field has a root in some larger field.'
techniques:
  - name: Take all the roots
    says: 'If an argument needs one root of $f$ and may get stuck because another one is missing, begin with a splitting field. There no map is stuck.'
  - name: Permute the roots
    atom: fld.symmetry.relations
    says: 'An automorphism of $L$ over $K$ is known by what it does to the roots of $f$. So questions about the field become questions about permutations.'
  - name: Find a few generators
    says: 'Do not adjoin the roots one by one. Look for two or three elements from which all roots can be calculated, such as one root and one root of unity.'
neighbours:
  same:
    items:
      - atom: fld.embeddings.normal
        name: Normal extensions of finite degree
        says: 'An extension of finite degree is a splitting field of some polynomial exactly if each irreducible polynomial over $K$ that has one root in it splits there.'
      - atom: fld.adjoin.all-roots-field
        name: Quotients of the ring of all roots
        says: 'Impose only that $x_1,\dots,x_n$ are the roots of $f$. The splitting fields are what one gets if one divides this ring by a maximal ideal.'
  stronger:
    items:
      - atom: fld.galois.closure
        name: Algebraic closure
        says: 'All roots of all polynomials, and all that they generate.'
  weaker:
    items:
      - atom: ring.splitting.quotient
        name: The field of one root
        says: 'It is made by one step. Over it $f$ has a factor of degree $1$, and perhaps no other.'
  confused:
    items:
      - atom: fld.adjoin.false-full-price
        name: Its degree is $n!$
        says: 'The degree divides $n!$. For an irreducible $f$ of degree $n$ it is a multiple of $n$, and all kinds of values between can occur.'
      - name: The field of one root of $f$
        says: 'For $X^3-2$ over $\mathbb{Q}$ it has degree $3$, and the splitting field has degree $6$. For $X^3-3X+1$ they are the same.'
      - name: Any field over which $f$ splits
        says: 'Over $\mathbb{C}$ each rational polynomial splits. But $\mathbb{C}$ is a splitting field of none of them over $\mathbb{Q}$, since it is much too large.'
  next:
    items:
      - atom: fld.embeddings.splitting-unique
        name: Any two are isomorphic
        says: 'The isomorphisms that leave $K$ in its place are as many as the automorphisms of $L$ over $K$.'
      - atom: fld.galois.equivalent
        name: Galois extensions
        says: 'They are the splitting fields of polynomials without multiple roots.'
---

## The number that the calculator does not show

Ask a calculator for the solution of $x^3=2$. It shows $1.2599\ldots$, and nothing else. Is the equation solved?

With this number $c$ one can divide:

$$X^3-2=(X-c)(X^2+cX+c^2) .$$

The second factor has no real root. So something of the equation is left over, and no real number will ever take care of it. The equation is solved *completely* only when nothing is left but factors of degree $1$. Here one more number does it, [a number $\omega\ne1$ with $\omega^3=1$][^triangle]:

$$X^3-2=(X-c)(X-\omega c)(X-\omega^2c) .$$

How many new numbers does one need, until $f$ falls apart completely? And which numbers come along with them, whether one wants them or not? The definition gives this question an exact form. It asks for the smallest field in which $f$ is completely solved.

[^triangle]: ![splitting-triangle]
  The three cube roots of $2$. With the dark one alone the two others are out of reach. With the angle between them, that is, with $\omega$, one has all.

## The same thing in several places

| $f$ | $K$ | A splitting field | Its degree |
| --- | --- | --- | --- |
| $X^2-2$ | $\mathbb{Q}$ | $\mathbb{Q}(\sqrt2)$ | $2$ |
| $X^2-2$ | $\mathbb{R}$ | $\mathbb{R}$ | $1$ |
| $X^3-2$ | $\mathbb{Q}$ | $\mathbb{Q}(\sqrt[3]2,\omega)$ | $6$ |
| $X^4+1$ | $\mathbb{Q}$ | $\mathbb{Q}(i,\sqrt2)$ | $4$ |
| $(X^2-2)(X^2-3)$ | $\mathbb{Q}$ | $\mathbb{Q}(\sqrt2,\sqrt3)$ | $4$ |
| $X^2+X+1$ | $\{0,1\}$ | a field with $4$ elements | $2$ |
| $X^q-X$ | a field with $p$ elements | a field with $q$ elements, for a power $q=p^n$ | $n$ |

In the first two rows $f$ is the same and $K$ is not. So one always has to say over which field.

::drills find

## What one can do with it

In a splitting field all roots of $f$ are present. So [a map can always be continued][^stuck], and each root can be compared with each other one. This is why the group of symmetries is studied for splitting fields first.

[^stuck]: The field $\mathbb{Q}(\sqrt[4]2)$ of real numbers contains $\mathbb{Q}(\sqrt2)$. The automorphism $\sqrt2\mapsto-\sqrt2$ of the small field does not come from one of the large field, because the fourth roots of $2$ whose square is $-\sqrt2$ are missing. In the splitting field of $X^4-2$ they are there.

Inside a larger field there is nothing to choose:

:::claim inside | Only one inside a given field
Let $\Omega$ be a field that contains $K$, and let $f$ split over $\Omega$. Then exactly one field between $K$ and $\Omega$ is a splitting field of $f$ over $K$. Each embedding of a splitting field $L$ of $f$ into $\Omega$ that leaves $K$ in its place has this field as its image.
+++
Let $a_1,\dots,a_n$ be the roots of $f$ in $\Omega$, and $F=K(a_1,\dots,a_n)$. Over $F$ the polynomial splits. Let $M$ be a field with $K\subseteq M\subseteq\Omega$ over which $f$ splits. A factorisation over $M$ is also one over $\Omega$, and there it is unique. So $M$ contains all $a_i$, and $F\subseteq M$. So $F$ is a splitting field, and if $M$ is one too, then $M=F$, because $M$ is no larger than needed.

An embedding carries the factors of $f$ over $L$ to factors of degree $1$ over its image. So the image is a field between $K$ and $\Omega$ over which $f$ splits. It is generated by the images of the roots. So it is a splitting field of $f$, and it is $F$.
:::

:::pause yes
Let $L$ be a splitting field of $f$ over $K$, and $M$ a field with $K\subseteq M\subseteq L$. Is $L$ also a splitting field of $f$ over $M$?
+++
Yes. $f$ splits over $L$, and $L$ is generated over $K$ by the roots, so all the more over $M$. But $M$ need not be a splitting field of any polynomial over $K$. For example, $\mathbb{Q}(\sqrt[3]2)$ lies in the splitting field of $X^3-2$.
:::

::drills use

## Why two conditions?

| What if … | What one gets |
| --- | --- |
| one leaves out "no larger than needed" | Every field that is large enough, such as $\mathbb{C}$. Then two such fields need not be isomorphic. |
| one asks only for one root | The field $K(a)$ of one root. If $f$ is irreducible, any two of these are isomorphic. If not, they may even have different degrees. |
| one changes $K$ | Another question. Over a field that contains some roots already, less is to be added. |
| one asks for no new equations between the roots except those that say that they are the roots | A ring of dimension $n!$ over $K$, which in general is no field. |

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write sum-of-fields proof | One polynomial instead of two
Let $L$ be an extension of a field $K$, and let $L_1$ and $L_2$ be fields between $K$ and $L$. Suppose that $L_1$ is a splitting field over $K$ of $f_1$ and $L_2$ one of $f_2$.

(a) Show that the smallest field $M$ that contains $L_1$ and $L_2$ is a splitting field over $K$.

(b) Suppose that all degrees are finite and that $[L_1:K]$ and $[L_2:K]$ have no common divisor except $1$. Show that $[M:K]=[L_1:K]\,[L_2:K]$.

(c) Is the intersection $L_1\cap L_2$ always a splitting field over $K$ of some polynomial? You may use that an extension of finite degree is one exactly if every irreducible polynomial over $K$ with a root in it splits over it.
+++ hint
Which one polynomial has as roots exactly those of $f_1$ and those of $f_2$?
+++
(a) Take $f_1f_2$. It splits over $M$, because $f_1$ splits over $L_1$ and $f_2$ over $L_2$. The field that its roots generate over $K$ contains $L_1$ and $L_2$, so it is $M$.

(b) Both degrees divide $[M:K]$, and so does their product, as they have no common divisor except $1$. On the other hand $M$ is generated over $L_1$ by the roots of $f_2$. A basis $u_1,\dots,u_r$ of $L_2$ over $K$ spans $M$ over $L_1$: the sums $\sum l_iu_i$ with $l_i\in L_1$ form a ring of finite dimension over $L_1$ inside a field, so they form a field, and it contains $L_1$ and $L_2$. So $[M:L_1]\le[L_2:K]$, and $[M:K]\le[L_1:K]\,[L_2:K]$. Hence the two are equal.

(c) Yes. As splitting fields of one polynomial, $L_1$ and $L_2$ have finite degree. Let $h$ be irreducible over $K$ with a root in $L_1\cap L_2$. Then $h$ splits over $L_1$ and over $L_2$. In $L$ it has only one list of roots, so all its roots lie in both. So $h$ splits over $L_1\cap L_2$.
:::

::problem x.fld.adjoin.prices
