---
id: dev.fld.layers.equal-multiplicity.six-three-two
title: How often can a root of an irreducible polynomial be repeated?
status: draft
commission: the reading "how-often-repeated" of the inquiry "separable" in docs/proposals/levels
mathematics: dev.fld.layers.equal-multiplicity.six-three-two/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes:
  - {atom: ring.multiple.irreducible, capability: recall}
  - {atom: fld.symmetry.roots, capability: apply}
  - {atom: ring.content.gauss-ufd, capability: recall}
---

Take the polynomial $X^6-t$, where $t$ is a variable. It is [irreducible][^irreducible] over the field of the rational functions in $t$, whether their coefficients are rational numbers or remainders modulo a prime number. How many *different* roots does it have? We count them in a larger field over which the polynomial is a product of factors of degree $1$, here and in the whole text.

[^irreducible]: Let $F$ be the field of the coefficients. As a polynomial in $t$ it has the degree $1$ and the coefficients $X^6$ and $-1$. If it is a product of two polynomials in $X$ and $t$, one of them does not contain $t$. This one divides $X^6$ and $-1$, so it is a constant. Now suppose that $X^6-t=c\,UV$ with a rational function $c$ in $t$ and polynomials $U,V$ of positive degree in $X$, whose coefficients in $F[t]$ have no common factor. By [the lemma of Gauss](/atom/ring.content.gauss-ufd) the coefficients of $UV$ have no common factor either, and those of $X^6-t$ have none. So $c$ is a constant, and we would have a product in $X$ and $t$ again. The same proof works for $X^n+t(X^j+1)$ with $0<j<n$, because $X^n$ and $X^j+1$ have no common factor.

| Coefficients | Different roots |
|---|---|
| rational numbers | $6$ |
| modulo $5$ | $6$ |
| modulo $2$ | $3$ |
| modulo $3$ | $2$ |

Modulo $2$ for example let $c$ be a square root of $t$. Then $X^6-t=X^6-c^2=(X^3-c)^2$, since $2X^3c=0$. The polynomial $X^3-c$ has the derivative $3X^2=X^2$, and $c\ne0$. So the two have no common root, and $X^3-c$ has three simple roots. In the square each of them is there twice.

:::write guess line
Is there an irreducible polynomial of degree $6$, over any field, with exactly *five* different roots? Or with four? Guess.
:::

## What the derivative says, and what it does not

Let $f\ne0$. A root $a$ of $f$ is repeated exactly if it is also a root of the derivative $f'$. If $f$ is irreducible, there is only one way for this to happen: [the derivative is $0$ as a polynomial][^derivative]. In a field that contains the rational numbers (one says: of *characteristic $0$*) this is impossible. In a field in which $p$ ones add up to $0$, for a prime $p$ (of *characteristic $p$*), it says that every exponent in $f$ is a multiple of $p$. So $f(X)=g(X^p)$ with a smaller polynomial $g$.

[^derivative]: $f'$ has a smaller degree than $f$. If it is not $0$, the irreducible $f$ does not divide it, and the two have no common root. [When can two roots of an irreducible polynomial coincide?](/read/dev.fld.embeddings.perfect.roots-coincide)

A polynomial all of whose roots are simple, in every larger field, is called *separable*. An irreducible polynomial with repeated roots is called *inseparable*.

:::pause no
"So if $f'=0$, each root of $f$ is repeated exactly $p$ times." Test this with $X^9-t$ modulo $3$. Is it right?
+++
It is wrong. With $c^9=t$ we have $X^9-t=(X-c)^9$. So there is one root, and it is repeated *nine* times. The derivative only says *that* a root is repeated. After one has written $f(X)=g(X^3)$ with $g=Y^3-t$, one has to ask the same question about $g$ again.
:::

And the other way round: over the rational functions in $t$ modulo $3$ the polynomial $X^9+tX^3+t$ is also irreducible, by the note at the beginning. It has the derivative $0$. Here $g=Y^3+tY+t$ has the derivative $t\ne0$, so $g$ has three different roots. The polynomial of degree $9$ has three different roots, each three times.

So $9$ and $3$ can occur. Can an *irreducible* polynomial also have one root twice and another one five times?

## Two lines with a symmetry

Let $f$ be irreducible over $K$, and let $L$ be the field that all its roots generate over $K$. Let $a$ and $b$ be two roots. There is [a symmetry of $L$][^symmetry] that keeps all elements of $K$ in place and sends $a$ to $b$. Apply it to the equation

$$f=(X-a)^e\,u(X),\qquad u(a)\ne0 .$$

[^symmetry]: [Which permutations of the roots are symmetries?](/read/dev.fld.symmetry.relations.which-permutations) In general not every permutation of the roots comes from a symmetry. But an irreducible polynomial has enough of them to carry each root to each other one.

:::pause
What becomes of the left side? What becomes of the right side? What do you read off?
+++
The coefficients of $f$ lie in $K$, so $f$ does not change. On the right one gets $(X-b)^e\,u^\sigma(X)$, where $\sigma$ is applied to the coefficients of $u$, and $u^\sigma(b)=\sigma(u(a))\ne0$. So $b$ is repeated exactly $e$ times as well.
:::

That is the whole proof. *All roots of an irreducible polynomial are repeated equally often.* Nobody had to calculate, and the characteristic was not mentioned.

The argument is worth remembering. The multiplicity is a number that belongs to each root. The symmetries do not change it. And the symmetries lead from every root to every other one. [Such a number must be constant][^orbit].

[^orbit]: The same thought counts things in orbits. [How do you count orbits of different sizes?](/read/dev.grp.actions.burnside.counting-orbits)

So an irreducible polynomial of degree $6$ with $m$ different roots satisfies $6=m\cdot e$. The numbers five and four are excluded: they do not divide $6$. But what about a single root, repeated six times?

## Which number it is

In characteristic $p$ one takes out the $p$ from the exponents as often as possible. Suppose that all exponents of $f$ are divisible by $q=p^d$, and that $d$ is as large as possible:

$$f(X)=g(X^q).$$

Two things about $g$ are easily seen. It is irreducible, since a factorisation of $g$ would give one of $f$. And its exponents are *not* all divisible by $p$, otherwise $d$ could be made larger. So $g'\ne0$, and $g$ is separable.

:::pause
Let $a$ be a root of $f$. Show that $a$ is repeated exactly $q$ times. Use that $x\mapsto x^q$ respects sums in characteristic $p$.
+++
$b=a^q$ is a root of $g$, and a simple one. So $g=(Y-b)u(Y)$ with $u(b)\ne0$. Insert $Y=X^q$: we get $f=(X^q-a^q)\,u(X^q)=(X-a)^q\,u(X^q)$. The last factor has at $a$ the value $u(b)\ne0$. So $a$ is repeated $q$ times.
:::

:::atom fld.layers.equal-multiplicity | All roots are repeated equally often
Let $f$ be an irreducible polynomial over a field $K$, and let it be a product of factors of degree $1$ over a larger field. Then all its roots have the same multiplicity $e$, and there are $\frac{\deg f}e$ different roots.

In characteristic $0$ we have $e=1$. In characteristic $p$ we have $e=p^d$, where $d$ is as large as possible such that all exponents in $f$ are divisible by $p^d$.
:::

::proofs symmetry-or-exponents

The first proof explains why the multiplicities are equal. The second also finds the number. So a single root that is repeated six times is excluded as well, because $6$ is not a power of a prime number. For degree $6$ there remain $6$, $3$ and $2$ roots, and [the table at the beginning][^circle] shows all that can happen.

[^circle]: ![six]
  Six roots, three pairs or two triples. The picture shows how many there are, and not where they lie.

::live fld-layers/roots

::drills count

## Which fields never show this?

If an irreducible polynomial has a repeated root, the field has a characteristic $p>0$, and the polynomial has the form $g(X^p)$. This is only possible if some coefficients of $g$ are not $p$th powers. For if all are, say $g=\sum c_i^pY^i$, then $g(X^p)=\left(\sum c_iX^i\right)^p$, and this is not irreducible.

In characteristic $0$, and over finite fields, where [every element is a $p$th power][^finite], irreducible polynomials are therefore separable. Such fields are called *perfect*. A field that is not perfect [needs something like a variable][^variable]. An example is the field of the rational functions in $t$ modulo $p$, with the polynomial $X^p-t$.

[^finite]: In a finite field of characteristic $p$ the map $x\mapsto x^p$ respects sums and products and is injective. So it reaches every element.

[^variable]: Let $K$ have the characteristic $p>0$. If an element of $K$ satisfies an equation over the field with $p$ elements, other than $0=0$, it lies in a finite field inside $K$. So it is a $p$th power there. If this holds for all elements of $K$, then $K$ is perfect.

:::pause no
The derivative of $X^6+X^2+1$ modulo $2$ is $0$. Is this polynomial irreducible over the field with two elements?
+++
It cannot be, because this field is perfect. All coefficients are squares, and so the polynomial is a square itself: $X^6+X^2+1=(X^3+X+1)^2$.
:::

## A look at matrices

Let $a$ be algebraic over $K$. The multiplication by $a$ is a linear map on the space $K(a)$. In a basis it has a matrix $A$. For $a^2=t$ and the basis $1,a$ this is $A=\begin{pmatrix}0&t\\1&0\end{pmatrix}$.

When can one make $A$ diagonal, if one may use the elements of a larger field? The diagonal entries would be the roots of the minimal polynomial of $a$. And a diagonal matrix with repeated entries satisfies [an equation of smaller degree][^smaller]. So all roots must be different.

[^smaller]: If $c_1,\dots,c_m$ are the different entries of a diagonal matrix $D$, then $(D-c_1)\cdots(D-c_m)=0$. But the matrix $A$ satisfies no equation of a degree smaller than $n=[K(a):K]$, over no larger field, since $1,A,\dots,A^{n-1}$ are linearly independent.

:::atom fld.layers.matrix | Separable means diagonal in a larger field
Let $a$ be algebraic over $K$, and let $A$ be a matrix of the multiplication by $a$ on $K(a)$. The element $a$ is a root of a separable irreducible polynomial over $K$ if and only if $A$ becomes diagonal over some larger field.
:::

Modulo $2$ the matrix above has an irreducible characteristic polynomial $X^2-t$, and nevertheless no larger field makes it diagonal. Over the rational functions with rational coefficients the same matrix becomes diagonal as soon as $\sqrt t$ is there.

::drills matrix

:::recall guess
This was your guess about five different roots. Which of the two proofs answers it?
:::

:::write whole-proof proof | Equally often, with nothing in front of you
Let $f$ be an irreducible polynomial over a field $K$ of characteristic $p>0$. Prove that all roots of $f$ in a larger field have the same multiplicity, and that it is a power of $p$. Do not use symmetries. You may use: an irreducible polynomial has a repeated root in some larger field only if its derivative is $0$.
+++ hint
Write $f=g(X^q)$, where $q$ is the largest power of $p$ that divides all exponents.
+++
Let $q=p^d$ be the largest power of $p$ that divides all exponents of $f$. It exists, since $f$ is not constant. Let $f(X)=g(X^q)$ with $g\in K[Y]$.

*$g$ is irreducible.* If $g=uv$ with factors of positive degree, then $f=u(X^q)v(X^q)$ would also be a product of factors of positive degree.

*$g$ has only simple roots.* Not all exponents of $g$ are divisible by $p$, because $q$ is the largest. So $g'\ne0$, and by the fact given $g$ has no repeated root in any larger field.

*The multiplicity is $q$.* Let $a$ be a root of $f$ in a larger field, and $b=a^q$. Then $g(b)=0$, so $g=(Y-b)u(Y)$ with $u(b)\ne0$. In characteristic $p$ we have $X^q-a^q=(X-a)^q$. So $f(X)=(X^q-a^q)u(X^q)=(X-a)^qu(X^q)$, and $u(a^q)=u(b)\ne0$. So $a$ has the multiplicity $q$. This number does not depend on $a$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- All roots of an irreducible polynomial are repeated equally often, because a symmetry carries each to each.
- The common number is $1$ in characteristic $0$ and a power of $p$ in characteristic $p$. One reads it off from the exponents.
- If $f$ is not constant, $f'=0$ says that all roots are repeated, but not how often.
- Over a perfect field no irreducible polynomial has a repeated root. For one that has, one needs a characteristic $p>0$ and an element that is not a $p$th power.
- What the symmetries do not change is the same everywhere on an orbit.
:::

## Problems

::problem x.fld.layers.degree-twelve

:::write pth-root proof | When is $X^p-c$ irreducible?
Let $K$ be a field of characteristic $p>0$ and $c\in K$.

(a) Show that $X^p-c$ is either irreducible or the $p$th power of a polynomial of degree $1$ over $K$.

(b) Let $c$ be no $p$th power in $K$. Show that $X^{p^n}-c$ is irreducible for every $n\ge1$.

(c) How many different roots has $X^{p^n}-c$ in a larger field over which it is a product of factors of degree $1$, and how often is each repeated?
+++ hint
Over a larger field $X^p-c=(X-a)^p$. How does a factor over $K$ look?
+++ hint
For (b), let $f$ be the minimal polynomial of a root $a$, and look at a power $a^{p^k}$ that satisfies an equation of degree $1$.
+++
(a) Let $a$ be a root in a larger field, so $c=a^p$ and $X^p-c=(X-a)^p$. Let $f$ be an irreducible factor over $K$ with leading coefficient $1$. Then $f=(X-a)^j$ with $1\le j\le p$. If $j<p$, the coefficient $-ja$ at $X^{j-1}$ lies in $K$, and $j$ is invertible, so $a\in K$, and $X^p-c=(X-a)^p$ is a power of a polynomial over $K$. If $j=p$, then $X^p-c=f$ is irreducible.

(b) Let $a$ be a root in a larger field. Then $X^{p^n}-c=(X-a)^{p^n}$. The minimal polynomial $f$ of $a$ over $K$ has only the root $a$, and its multiplicity is a power of $p$. So $f=(X-a)^{p^k}=X^{p^k}-a^{p^k}$ with $k\le n$, and $e=a^{p^k}\in K$. If $k<n$, then $c=a^{p^n}=\left(e^{p^{n-k-1}}\right)^p$ would be a $p$th power in $K$. So $k=n$ and $X^{p^n}-c=f$ is irreducible.

(c) One root, repeated $p^n$ times.
:::

:::write count-together proof | A polynomial that is not irreducible
Let $f=X^4+X^2+t^2$ and $g=X^4+tX^2+t^2$ over the rational functions in $t$ modulo $2$.

(a) Both have the derivative $0$. Which of them is a square, and is the other one irreducible?

(b) How many different roots does each of them have in a larger field over which it is a product of factors of degree $1$, and how often are they repeated?

(c) Give a polynomial over the same field with a simple root and a double root whose irreducible factors are separable. Why does it not contradict the theorem?
+++ hint
For $g$ find a quadratic equation for $X^2$, and use that $w^2+w+1$ is irreducible modulo $2$.
+++
(a) $f=(X^2+X+t)^2$ is a square. For $g$ let $h=Y^2+tY+t^2$. Its roots are $tw$ and $t(w+1)$ with $w^2+w+1=0$. These do not lie in the field $K$, because $w\notin K$. For suppose that $w=\frac PQ$ in lowest terms. Then $P^2+PQ+Q^2=0$. So $Q$ divides $P^2$, and $Q$ is constant. If $P$ were not constant, $P^2$ would be the only term of the highest degree. So $w$ would be $0$ or $1$, and these do not satisfy $w^2+w+1=0$. So $h$ is irreducible over $K$. Is $g=h(X^2)$ irreducible? Let $a$ be a root of $g$ with $a^2=tw$. Then $K(a)$ contains $w=\frac{a^2}t$, so $K(a)\supseteq K(w)$. The element $a$ lies in $K(w)$ only if $tw$ is a square there. As $w=(w^2)^2$ is a square, $t$ would have to be a square in $K(w)$, the rational functions in $t$ over the field with four elements. But $t$ has odd degree. So $K(a)$ has the degree $4$, and $g$ is irreducible.

(b) $X^2+X+t$ has the derivative $1$, so it has two different roots, and $f$ has two roots, each twice. $h$ has the derivative $t\ne0$, so $g$ has two different roots, each twice.

(c) For example $X(X+1)^2$. The theorem speaks about irreducible polynomials only. There is no symmetry that sends $0$ to $1$.
:::
