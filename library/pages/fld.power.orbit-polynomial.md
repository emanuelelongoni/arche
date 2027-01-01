---
id: fld.power.orbit-polynomial
status: draft
reading:
  - id: dev.fld.power.orbit-polynomial.counted-by-orbits
    says: How one counts irreducible polynomials with it, and what happens over a larger field.
  - id: dev.fld.power.digits.beads-on-a-ring
    says: Why these rings look like necklaces.
says: |-
  Let $K$ be a finite field that contains a field $F$ with $q$ elements, and let $x\in K$. Raise $x$ to the power $q$ again and again, until it comes back:

  $$x,\quad x^q,\quad x^{q^2},\quad\dots,\quad x^{q^{d-1}},\quad x^{q^d}=x .$$

  Let $d\ge1$ be the least number for which this happens. Then the $d$ elements are different, and

  $$P=(X-x)(X-x^q)\cdots\bigl(X-x^{q^{d-1}}\bigr)$$

  has its coefficients in $F$. It is the *minimal polynomial* of $x$ over $F$: it is irreducible, and it divides every polynomial over $F$ with the root $x$.
needs: 'In $K$ one has $(y+z)^q=y^q+z^q$. The elements $c$ of $K$ with $c^q=c$ are exactly those of $F$. In a field with $q^n$ elements $y^{q^n}=y$ for all $y$.'
techniques:
  - name: Multiply over the ring
    says: 'To get something into the small field, take a product or a sum over all images. If the symmetry only permutes the factors, the result does not move.'
  - name: Push an equation forward
    says: 'If $A(x)=0$ and the coefficients of $A$ lie in $F$, raise the equation to the power $q$. This gives $A(x^q)=0$.'
  - name: Double the exponents
    says: 'If the elements are written as powers $a^k$ of one element of order $q^n-1$, one step multiplies $k$ by $q$ modulo $q^n-1$. So the ring can be found with whole numbers.'
neighbours:
  same:
    items:
      - atom: fld.extensions.minimal-polynomial
        name: The minimal polynomial
        says: 'Over any field it is the monic polynomial of least degree with the root $x$. Here one can write down its other roots.'
  stronger:
    items:
      - atom: fld.power.larger-base
        name: Over a larger finite field
        says: 'If the larger field has $q^m$ elements, one goes $m$ places at once. The ring falls into $\gcd(m,d)$ rings, and $P$ into as many factors.'
  weaker:
    items:
      - atom: fld.power.returning
        name: Who returns after $m$ steps
        says: 'The elements with $x^{q^m}=x$ form a field. This gives the number of rings, but not their polynomials.'
  confused:
    items:
      - name: The powers $x,x^2,x^3,\dots$
        says: 'One raises to the power $q$, and then again to the power $q$. The exponents are $1,q,q^2,\dots$ and not $1,2,3,\dots$. For $q=2$ the third element is $x^4$ and not $x^3$.'
      - name: The order of $x$
        says: 'The least $r$ with $x^r=1$ is something else. A generator of the group with $15$ elements has the order $15$ and the degree $4$ over $\mathbb{F}_2$. The degree is the least $d$ for which the order divides $q^d-1$.'
  next:
    items:
      - atom: nt.functions.irreducible-count
        name: Counting irreducible polynomials
        says: 'Each ring of length $d$ is one polynomial of degree $d$. So one counts elements and divides by $d$.'
      - atom: fld.power.normal-basis
        name: A ring that is a basis
        says: 'For some $x$ in a field with $q^n$ elements the ring has $n$ members and is a basis over $F$.'
---

## Roots that come together

Whoever has one root of $X^2+1$ in the complex numbers has the other one as well: $i$ and $-i$. One gets from the one to the other by the map $x+yi\mapsto x-yi$. It respects sums and products and leaves the real numbers in their place. So it cannot tell the two roots apart, and neither can a real polynomial.

In a finite field there is such a map too, and one does not have to look for it. It is $x\mapsto x^q$. It leaves the elements of $F$ in their place and moves all others. So the roots of a polynomial over $F$ come in rings. The theorem says that an irreducible polynomial is *one whole ring* and nothing more.

## A minimal polynomial without equations

Take the field with $16$ elements, with $a^4=a+1$, and ask for the minimal polynomial of $x=a^3$ over $\mathbb{F}_2$. Squaring doubles the exponent, modulo $15$:

$$3\mapsto6\mapsto12\mapsto24=9\mapsto18=3 .$$

So [the ring has four members][^fifteen], and the degree is $4$. The product $(X-a^3)(X-a^6)(X-a^{12})(X-a^9)$ must have the coefficients $0$ and $1$.

[^fifteen]: ![rings-of-sixteen]
  The exponents from $0$ to $14$ on a circle. A line leads from $k$ to $2k$ modulo $15$. The ring of $3$ is drawn dark.

:::pause
Which polynomial is it? Use that these four elements are the solutions of $y^5=1$ other than $1$.
+++
$(a^3)^5=a^{15}=1$, and the same is true for the other three. The equation $y^5=1$ has at most five solutions, and $1$ is the fifth. So $X^5-1=(X-1)P$, and $P=X^4+X^3+X^2+X+1$.
:::

::drills find

## What one can do with it

:::claim order | The degree from the order
Let $x\ne0$ have the order $r$, so $r\ge1$ is the least number with $x^r=1$. Then the degree of $x$ over $F$ is the least $d\ge1$ for which $r$ divides $q^d-1$.
+++
The degree is the least $d\ge1$ with $x^{q^d}=x$. As $x\ne0$, this equation says $x^{q^d-1}=1$, and this is true exactly if $r$ divides $q^d-1$.
:::

So the factors of $X^r-1$ over $F$ can be found with whole numbers only. If $p$ does not divide $r$, one takes the remainders modulo $r$ and multiplies by $q$. Each ring of remainders is a factor.

:::pause
Into how many factors, and of which degrees, does $X^7-1$ fall over $\mathbb{F}_2$? And over $\mathbb{F}_3$?
+++
Multiplying by $2$ modulo $7$ gives the rings $\{0\}$, $\{1,2,4\}$, $\{3,6,5\}$. So the degrees are $1,3,3$. Multiplying by $3$ gives $\{0\}$ and $\{1,3,2,6,4,5\}$. So the degrees are $1$ and $6$.
:::

:::claim trace | Sums and products over the ring
Let $x\in K$ have the degree $d$ over $F$. Then $x+x^q+\dots+x^{q^{d-1}}$ and $x\cdot x^q\cdots x^{q^{d-1}}$ lie in $F$.
+++
Up to the sign they are two of the coefficients of $P$: the one of $X^{d-1}$, and the constant one.
:::

::drills use

## The two halves of the proof

- *The coefficients do not move.* Raise all coefficients of $P$ to the power $q$. The factors only change places. So each coefficient satisfies $c^q=c$, and lies in $F$.
- *Nobody can be left out.* If a polynomial over $F$ has the root $x$, it has the root $x^q$ too, and so on. So it is divisible by $P$.

The first half shows that the ring is large enough, the second that it is not too large. Together they say that $P$ is the smallest polynomial over $F$ with the root $x$.

## Why these conditions?

| What if … | What one gets |
| --- | --- |
| one takes the power $m$ in the place of $q$, and $m$ is no power of the characteristic | In general nothing. The map does not respect sums, and the coefficients may move. |
| one takes $p$ in the place of $q=p^e$ | A polynomial over the smaller field $\mathbb{F}_p$. It may have a larger degree. |
| one takes a product over only a part of the ring | Coefficients that do not all lie in $F$. |
| $F$ is infinite | There is no map $x\mapsto x^q$ that leaves exactly $F$ in its place. If the extension has enough symmetries, one takes the product over all images under them. |

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write reciprocal proof | A polynomial that reads the same from both ends
Let $F$ be a field with $q$ elements, and let $P$ be monic and irreducible over $F$ of degree $d\ge2$. Suppose that with each root $x$ also $x^{-1}$ is a root of $P$, in a field $K$ over which $P$ splits.

(a) Show that $d$ is even.

(b) Show that every root $x$ satisfies $x^{q^{d/2}+1}=1$.

(c) Give all such polynomials for $q=2$ and $d=4$.
+++ hint
$x^{-1}$ lies in the ring of $x$, say $x^{-1}=x^{q^i}$. What does one get after $2i$ steps?
+++
(a) The roots form one ring of $d$ different elements. Let $x$ be a root. As $x^{-1}$ is a root, $x^{-1}=x^{q^i}$ for some $i$ with $0\le i<d$. If $i=0$, then $x^2=1$, so $(x-1)(x+1)=0$ and $x\in F$, and $P$ would have degree $1$. So $i\ge1$. After $i$ more steps $x^{q^{2i}}=(x^{-1})^{q^i}=(x^{q^i})^{-1}=x$. So $d$ divides $2i$. As $0<2i<2d$, we have $2i=d$, and $d$ is even.

(b) We have $x^{-1}=x^{q^{d/2}}$. Multiply by $x$.

(c) By (b) $x^{5}=1$, and $x\ne1$. So $x$ is a root of $X^4+X^3+X^2+X+1$. This polynomial is irreducible, because $4$ is the least $d$ for which $5$ divides $2^d-1$. Its roots are the solutions of $y^5=1$ other than $1$, and with $y$ also $y^{-1}$ is one. So it is the only one.
:::

::problem x.fld.power.words
