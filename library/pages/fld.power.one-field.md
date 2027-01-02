---
id: fld.power.one-field
status: draft
reading:
  - id: dev.fld.power.one-field.eight-elements
    says: How one comes to the equation of all elements, and why it leaves nothing to choose.
  - id: dev.fld.power.returning.steps-that-return
    says: Which of these fields lie in one another.
  - id: dev.fld.power.longest-sequence.five-cards
    says: What such a field is good for at a card table.
says: |-
  Let $p$ be a prime, $n\ge1$ and $q=p^n$.

  1. *There is one.* There is a field with $q$ elements.
  2. *There is only one.* Any two fields with $q$ elements are isomorphic.
  3. *One equation describes it.* The elements of such a field are the $q$ roots of $X^q-X$.

  If the number of elements is not a power of a prime, there is no field.

  One writes $\mathbb{F}_q$ for this field.
needs: 'In a field with finitely many elements a least sum of $p$ ones is $0$, and $p$ is a prime. The field is a vector space over the $p$ multiples of $1$. A polynomial of degree at least $1$ *splits* over some larger field: it is a product
  of factors of degree $1$ there.'
techniques:
  - name: Ask for the equation of all
    says: 'If a construction depends on a choice, look for an equation that all the elements satisfy. Then define the object as the set of all solutions.'
  - name: Take sums apart
    atom: ring.characteristic.additive-power
    says: 'In characteristic $p$ one has $(x+y)^q=x^q+y^q$ for each power $q$ of $p$. So $x\mapsto x^q$ is a map that respects sums and products.'
  - name: Look at the derivative
    atom: ring.multiple.test
    says: 'The derivative of $X^q-X$ is $-1$. So its roots are all different, and one can count them.'
neighbours:
  same:
    items:
      - name: Remainders modulo an irreducible polynomial
        says: 'If $f$ is irreducible of degree $n$ over $\mathbb{F}_p$, then $\mathbb{F}_p[X]/(f)$ is a field with $p^n$ elements. Every finite field arises in this way.'
      - name: A splitting field
        atom: ring.splitting.field
        says: '$\mathbb{F}_q$ is a splitting field of $X^q-X$ over $\mathbb{F}_p$.'
  stronger:
    items:
      - atom: fld.finite.divisors
        name: The subfields
        says: 'A field with $p^n$ elements contains exactly one with $p^d$ elements for each divisor $d$ of $n$, and no others.'
      - atom: fld.frobenius.finite
        name: The symmetries
        says: 'There are $n$ isomorphisms from a field with $p^n$ elements to itself, the powers of $x\mapsto x^p$.'
  weaker:
    items:
      - atom: ring.multiple.field-size
        name: Only powers of primes
        says: 'A finite field has $p^n$ elements. This alone does not say that each of these numbers occurs.'
      - atom: fld.finite.quoted-power-identity
        name: Everybody satisfies $x^q=x$
        says: 'This is half of the third part. It is true in each field with $q$ elements, however it was found.'
  confused:
    items:
      - name: The remainders modulo $q$
        says: 'For $n\ge2$ they are no field. In $\mathbb{Z}/8$ one has $2\cdot4=0$. As groups with addition the two are different too: in $\mathbb{F}_8$ every $x$ satisfies $x+x=0$.'
      - atom: fld.power.false-products-enough
        name: The solutions of $x^m=x$ always form a field
        says: 'They are closed under products. Under sums they are closed if $m$ is a power of the characteristic, and otherwise often not.'
      - name: One isomorphism
        says: 'Between two fields with $p^n$ elements there are $n$ isomorphisms. None of them is distinguished if $n\ge2$.'
  next:
    items:
      - atom: ring.witt.wedderburn
        name: Without $ab=ba$ nothing new
        says: 'A finite ring with $1\ne0$ in which one can divide by everything except $0$ is one of these fields.'
      - atom: nt.functions.irreducible-count
        name: Counting irreducible polynomials
        says: 'About one in $n$ of the monic polynomials of degree $n$ over $\mathbb{F}_q$ is irreducible, and there is an exact formula.'
---

## A clock on which one can divide

On a clock with $12$ hours one can add and multiply. But one cannot always divide: $3\cdot4=0$ there. On a clock with $7$ hours one can divide by everything except $0$. It is a field with $7$ elements.

A computer would like a clock with $256=2^8$ hours, because a byte has $256$ values. Dividing should be possible too. The usual clock fails: $2\cdot128=0$. Is there another way to add and multiply $256$ things?

There is, and it is used every day, in codes that repair scratches on a disc and in ciphers. The theorem says that nobody has to argue about which way is the best one. *There is only one,* up to the names of the elements.

## The same thing in several places

| $q$ | How one may write the field | |
| --- | --- | --- |
| $p$ | the remainders modulo $p$ | the only case in which remainders of numbers do it |
| $4$ | $0,1,w,w+1$ with $w^2=w+1$ | [the addition is that of pairs][^four] |
| $8$ | $x+ya+za^2$ with $a^3=a+1$ | also with $a^3=a^2+1$ |
| $9$ | $x+yi$ with $i^2=-1$, modulo $3$ | possible because $-1$ is not a square modulo $3$ |
| $25$ | $x+yr$ with $r^2=2$, modulo $5$ | here $-1=2^2$ is a square, so $i$ would bring nothing new |
| $6,10,12$ | not at all | |

[^four]: ![table-of-four]
  The multiplication of the field with $4$ elements, without $0$. Each step to the right or down multiplies by $w$.

:::pause
In the field with $4$ elements, what are $w\cdot(w+1)$ and $w+(w+1)$?
+++
$w(w+1)=w^2+w=w+1+w=1$, so the two are inverse to each other. And $w+(w+1)=1$, since $w+w=0$.
:::

::drills write

## What one can do with it

One can prove something about *all* fields with $q$ elements by proving it in one description, the one that is most convenient. And one can recognise the field without calculating: count.

:::claim extend | One polynomial brings all of its degree
Let $F$ be a finite field and $f$ an irreducible polynomial of degree $n$ over $F$. Let $K=F(a)$ with $f(a)=0$. Then *every* irreducible polynomial over $F$ whose degree divides $n$ splits over $K$ into factors of degree $1$.
+++
Let $F$ have $q$ elements. Then $K$ has $q^n$ elements, and $X^{q^n}-X$ is the product of all $X-c$ with $c\in K$. Let $g$ be irreducible over $F$ of degree $d$, where $d$ divides $n$. Let $t$ be a root of $g$ in some larger field of $F$. Then $F(t)$ has $q^d$ elements, so $t^{q^d}=t$, and repeating this $\frac nd$ times gives $t^{q^n}=t$. As $g$ is up to a factor from $F$ the minimal polynomial of $t$, it divides $X^{q^n}-X$. So over $K$ it is a product of factors of degree $1$.
:::

Over the rational numbers nothing like this is true. The field $\mathbb{Q}(\sqrt2)$ does not contain $\sqrt3$. Over a finite field all square roots are found at once.

:::pause no
Does every polynomial of degree $4$ over $\mathbb{F}_2$ split over the field with $16$ elements?
+++
Not if it is reducible with a factor of degree $3$, such as $X(X^3+X+1)$. The degree $3$ does not divide $4$. The *irreducible* ones of degree $1$, $2$ and $4$ do split.
:::

::drills use

## Two ways to make it

- *All roots of one polynomial.* Take a field that contains $\mathbb{F}_p$ and in which $X^q-X$ splits. Its $q$ roots are different, as the derivative is $-1$. They form a field, because $(x+y)^q=x^q+y^q$.
- *One root of one polynomial.* Show by counting that there is an irreducible polynomial of degree $n$ modulo $p$. Adjoin a root of it.

::proofs one-field-two-ways

The first way also shows that there is only one, because two splitting fields of the same polynomial are isomorphic. The second gives a field in which one can calculate. For large $n$ one needs both: the first to know, the second to work.

## Why these conditions?

| What if … | What one gets |
| --- | --- |
| $q$ is not a power of a prime | No field. A finite field is a vector space over the multiples of $1$. |
| one asks for a ring only | Many different ones. With $4$ elements there are already $\mathbb{Z}/4$, $\mathbb{F}_2\times\mathbb{F}_2$ and $\mathbb{F}_2[X]/(X^2)$ besides $\mathbb{F}_4$. |
| the field may be infinite | Equal size says little. $\mathbb{Q}$ and $\mathbb{Q}(\sqrt2)$ are both countable and not isomorphic. |
| one does not demand $ab=ba$ | Nothing changes, but this is a theorem of its own. |

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write squares proof | Squares in a finite field
Let $F$ be a field with $q$ elements.

(a) Let $q$ be even. Show that every element of $F$ is a square of exactly one element.

(b) Let $q$ be odd. Show that $c\ne0$ is a square if and only if $c^{(q-1)/2}=1$, and that otherwise $c^{(q-1)/2}=-1$.

(c) For which $q$ is $-1$ a square in a field with $q$ elements?
+++ hint
For (b), how many roots can $X^{(q-1)/2}-1$ have? How many squares other than $0$ are there?
+++
(a) The characteristic is $2$. The map $x\mapsto x^2$ respects sums, and $x^2=0$ only for $x=0$. So it is injective, and as $F$ is finite, it is bijective.

(b) Let $c\ne0$ and $u=c^{(q-1)/2}$. Then $u^2=c^{q-1}=1$, so $u=1$ or $u=-1$, and these are different because $q$ is odd. If $c=x^2$, then $u=x^{q-1}=1$. The squares other than $0$ are $\frac{q-1}2$ many, because $x$ and $-x$ have the same square, they are different, and $X^2-c$ has at most two roots. All of them are roots of $X^{(q-1)/2}-1$, and this has at most $\frac{q-1}2$ roots. So no other element is a root of it, and the others have $u=-1$.

(c) If $q$ is even, always, by (a). If $q$ is odd, exactly if $(-1)^{(q-1)/2}=1$, that is, if $\frac{q-1}2$ is even, that is, if $4$ divides $q-1$.
:::

::problem x.fld.power.nine
