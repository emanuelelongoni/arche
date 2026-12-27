---
id: dev.fld.extensions.one-element.one-equation-or-none
title: What can one new element satisfy?
status: draft
commission: the reading "one-equation-or-none" of the inquiry "seen-from-below" in docs/proposals/levels, for issue 1294 (docs/commissions/first-readings/README.md)
checks: dev.fld.extensions.one-element.one-equation-or-none/checks/
mathematics: dev.fld.extensions.one-element.one-equation-or-none/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes:
  - {atom: fld.extensions.finite-domain, capability: apply}
  - {atom: fld.extensions.product-basis, capability: apply}
  - {atom: ring.poly.evaluation, capability: apply}
  - {atom: ring.poly.division, capability: apply}
---

I am thinking of a complex number $a$. All I tell you is that $a^3=2$. Which of these are true?

$$\begin{gathered}a^4=2a,\qquad a^5=2a^2,\\ (a-1)(a^2+a+1)=1,\qquad a^2+a=3\end{gathered}$$

The first three are, and you can check them in a moment. For the third, multiply out: it says $a^3-1=1$. The fourth is false. But how can you know? You have not asked which number I have in mind, and there are [three of them][^three]. One is real, about $1.26$. The two others are not even real.

[^three]: ![three]
  The three complex numbers with the cube $2$: $c=\sqrt[3]2$, and $c$ turned by a third of a circle, once and twice. They lie on the circle around $0$ with radius $c$.

You need not ask. *Any* equation between powers of $a$ with rational coefficients is true for all three numbers or for none.

:::write guess line
Which equations with rational coefficients are true for $a$? Try to describe all of them in one line.
:::

## All equations at once

Let us be more general. Let $L$ be a field, $K$ a field inside it, in short an extension $L/K$, and $a$ an element of $L$. In the example $K=\mathbb{Q}$ and $L=\mathbb{C}$. An equation for $a$ over $K$ says that $f(a)=0$ for some [polynomial][^poly] $f$ with coefficients in $K$. So we collect these polynomials:

$$I=\lbrace f\in K[X] : f(a)=0\rbrace .$$

:::aloud
$K[X]$ | K X
$K[a]$ | K, with a in square brackets
$K(a)$ | K of a
:::

[^poly]: A polynomial is a list of coefficients, and any element may be put in the place of $X$. To calculate first and then put in $a$ is the same as the other way round. [What a polynomial ring is for](/read/dev.ring.quotient.kill.polynomial-ring).

The polynomial $0$ is always in $I$, but it says nothing about $a$. Is there anything else?

:::atom fld.indets.algebraic | Algebraic and transcendental
The element $a$ is *algebraic* over $K$ if $f(a)=0$ for some polynomial $f\ne0$ with coefficients in $K$. Otherwise it is *transcendental* over $K$.
:::

Suppose that $a$ is algebraic. If $f$ and $g$ vanish at $a$, so does $f+g$, and so does every multiple $hf$. So with one equation we have at once infinitely many. To find order in them, look for the shortest, which means one of the least degree. Among the polynomials in $I$ other than $0$, take a shortest one, and divide it by its leading coefficient. Call it $m$. It is *monic*: its leading coefficient is $1$.

Now let $f$ be any polynomial in $I$. Divide it by $m$:

$$f=qm+r,\qquad r=0\ \text{ or }\ \deg r<\deg m .$$

Put in $a$. Since $f(a)=0$ and $m(a)=0$, also $r(a)=0$. But $m$ had the least degree. So $r=0$, and $f$ is a multiple of $m$.

So all equations for $a$ are consequences of one. There is only one such $m$: the difference of two of them vanishes at $a$ and has a smaller degree, so it is $0$. It is called the [*minimal polynomial*][^order] of $a$ over $K$.

[^order]: *You have seen this proof.* The integers $k$ with $g^k=e$, for an element $g$ of a group, are the multiples of the smallest positive one, if there is one, and this is [the order of $g$](/read/dev.grp.foundations.order-of-power.come-back). There too one takes the least and divides with remainder. And there too it may happen that there is none.

:::pause
Can the minimal polynomial be a product $m=gh$ of two polynomials over $K$ of smaller degree?
+++
Put in $a$: then $g(a)h(a)=0$. This is a product in a field, so $g(a)=0$ or $h(a)=0$. But neither $g$ nor $h$ is $0$, their coefficients lie in $K$, and their degrees are smaller than that of $m$. So this is impossible.
:::

A polynomial over $K$ that is not constant and is not the product of two polynomials over $K$ of smaller degree is called *irreducible* over $K$. And $m$ is not constant, for a constant other than $0$ does not vanish at $a$. So minimal polynomials are irreducible, and this helps to find them. For our $a$ we know that $m$ divides $X^3-2$. If $X^3-2$ were a product over $\mathbb{Q}$, one factor would have degree $1$, and there would be a rational number with the cube $2$. There is none: from $p^3=2q^3$ in lowest terms it follows that $p$ is even, then $8$ divides $2q^3$, and $q$ is even too. So $m=X^3-2$.

This is the answer to the riddle. An equation is true for $a$ exactly when its polynomial is a multiple of $X^3-2$. The polynomial $X^2+X-3$ is not. And it does not matter which of the three numbers I had in mind.

::live fld-extensions/own-equation

:::recall guess
Is this what you described?
:::

::drills recognise

## What does it generate?

We know the equations. What about the numbers? Everything that can be made from $a$ and the elements of $K$ by adding and multiplying is $f(a)$ for some polynomial $f$. Let $K[a]$ be the ring of these values.

Again we divide by $m$. From $f=qm+r$ we get $f(a)=r(a)$. If $m$ has degree $n$, only the powers $1,a,\dots,a^{n-1}$ are left. All higher powers [fold back][^fold] onto these. And no combination of these is $0$ except the trivial one, for any other would be an equation of smaller degree. So they are a basis of $K[a]$ over $K$.

[^fold]: ![fold]
  Multiplication by $a$, when $a^3=2$. The step that would leave the row leads back to twice the first place.

Now $K[a]$ is a ring inside a field, with finitely many coordinates. [Such a ring has room to divide][^room]: it is a field. We did not plan this. We only added and multiplied, and division came with it.

[^room]: In a ring that contains a field $K$ and has finite dimension over it, multiplication by $u$ reaches everything, and in particular $1$, if it sends only $0$ to $0$. Inside a field every $u\ne0$ does that. [What does a small field see in a larger one?](/read/dev.fld.extensions.finite-domain.room-to-divide)

:::atom fld.extensions.one-element | One algebraic element
Let $a$ in $L$ be algebraic over $K$. There is exactly one monic polynomial $m$ over $K$ such that the polynomials $f$ over $K$ with $f(a)=0$ are the multiples of $m$. It is irreducible.

If $m$ has degree $n$, then $1,a,\dots,a^{n-1}$ is a basis of $K[a]$ over $K$. The ring $K[a]$ is a field, so it is the smallest field $K(a)$ that contains $K$ and $a$, and $[K(a):K]=n$. One also says that $a$ has *degree* $n$ over $K$.
:::

::live fld-extensions/own-equation show=fold

The equation even shows us the inverse of $a$. From $a^3=2$ we get $a\cdot a^2=2$, so $\frac1a=\frac12a^2$. In general, let $m=X^n+\dots+c_1X+c_0$. If $a\ne0$, then $c_0\ne0$, for otherwise $m$ would be a multiple of $X$, and it is irreducible and not $X$ itself, which does not vanish at $a$. Put in $a$, bring $c_0$ to the other side and divide by $-c_0$. The left side is then $a$ times something, and the right side is $1$.

:::note
*Two ways to an inverse.* The first argument looks at a whole space, and gives an inverse to every element of $K[a]$ except $0$. The second looks at one equation. It speaks only of $a$, but it writes the inverse down. It is the same as for $a\cdot a^2=2$: whatever stands beside $a$ does the work.
:::

There is another way to look at $K[a]$. Two polynomials have the same value at $a$ exactly when they differ by a multiple of $m$. So $K[a]$ is a copy of the quotient ring $K[X]/(m)$. That was the ring in which one [adjoins a root](/read/dev.ring.quotient.kill.adjoin-root) when there is none yet. Here the root was there from the beginning, and what it generates is the same thing.

::drills fold

## Four ways to be the shortest

The minimal polynomial tells us how to calculate in $K(a)$. Usually one has *some* equation for $a$ and must decide whether it is the shortest. There are four tests, and they always agree.

:::atom fld.extensions.minimal-polynomial | Four tests
Let $a$ be an element of an extension of $K$, and let $p$ be a monic polynomial over $K$ with $p(a)=0$. The following are equivalent:

- no polynomial over $K$ other than $0$ of smaller degree vanishes at $a$;
- $p$ divides every polynomial over $K$ that vanishes at $a$;
- $p$ is irreducible over $K$;
- the degree of $p$ is $[K(a):K]$.
:::

The reason is short. Let $m$ be the minimal polynomial. It passes all four tests, as we have seen. And $p=mh$ for some monic $h$. Each test forces $h$ to be $1$: in the first, second and fourth the degree of $p$ is at most that of $m$, and in the third $p$ cannot be split.

Often the third is the easiest. But take care. In degree $2$ and $3$ a polynomial without a root in $K$ is irreducible, because one of two factors would have degree $1$. In degree $4$ this is no longer true: $(X^2-2)(X^2-3)$ has no rational root.

Sometimes the fourth is the easiest, and it turns the question round. Let $s=\sqrt2+\sqrt3$. Then $s^2=5+2\sqrt6$ and $(s^2-5)^2=24$, so $s$ is a root of

$$X^4-10X^2+1 .$$

Is it irreducible? This is not easy to see from the coefficients. But $s^3=11\sqrt2+9\sqrt3$. So $\sqrt2=\frac12(s^3-9s)$ lies in $\mathbb{Q}(s)$, and so does $\sqrt3=s-\sqrt2$. Hence $\mathbb{Q}(s)$ contains all $w+x\sqrt2+y\sqrt3+z\sqrt6$ with rational coefficients, and these form a space of [dimension $4$ over $\mathbb{Q}$][^four]. So the degree of $s$ is at least $4$. It is also at most $4$, because of the equation. By the fourth test the polynomial is irreducible. The degree of a field has told us something about factors.

[^four]: The numbers $1,\sqrt2,\sqrt3,\sqrt6$ are independent over $\mathbb{Q}$, because $\sqrt3$ is not in $\mathbb{Q}(\sqrt2)$: [coordinates of coordinates](/read/dev.fld.extensions.finite-domain.room-to-divide).

::drills tests

## It depends on who is looking

A minimal polynomial belongs to $a$ *and* $K$. If $K$ is replaced by a larger field, more equations are available, and there may be a shorter one. For $a=\sqrt2$ and $K=\mathbb{R}$ it is $X-\sqrt2$.

Let us go back to the three cube roots of $2$. Let $c$ be the real one, and $b$ one of the others. Over $\mathbb{Q}$ both have the minimal polynomial $X^3-2$. No equation with rational coefficients distinguishes them.

:::pause no
Two elements $a$ and $b$ of one extension of $K$ have the same minimal polynomial over $K$. Must $K(a)$ and $K(b)$ be the same set?
+++
No. All elements of $\mathbb{Q}(c)$ are real, and $b$ is not. So $\mathbb{Q}(b)$ and $\mathbb{Q}(c)$ are different. But both are copies of $\mathbb{Q}[X]/(X^3-2)$, and so they are *isomorphic*: sending $f(c)$ to $f(b)$ respects sums and products. From $\mathbb{Q}$ they look the same, and still they are not the same.
:::

Now take $M=\mathbb{Q}(c)$ for the small field. From there the three roots no longer look the same. One of them is in $M$, and the polynomial [breaks][^breaks]:

$$X^3-2=(X-c)(X^2+cX+c^2) .$$

The number $b$ is a root of the second factor. It is not in $M$, because $M$ is contained in $\mathbb{R}$. So this factor is the minimal polynomial of $b$ over $M$. Its degree is $2$, where it was $3$ before.

[^breaks]: ![breaks]
  A line is drawn around roots with the same minimal polynomial. From $\mathbb{Q}$ the three belong together. From $\mathbb{Q}(c)$, $c$ stands alone.

:::atom fld.extensions.larger-base | A larger base
Let $K\subseteq M\subseteq L$ be fields, and let $a$ in $L$ be algebraic over $K$. Then $a$ is algebraic over $M$, and its minimal polynomial over $M$ divides, with coefficients in $M$, the one over $K$. So

$$[M(a):M]\le[K(a):K] .$$
:::

There is nothing to prove but this: the old equation is also an equation over $M$, so it is a multiple of the new shortest one. The new degree need not divide the old one, as $2$ and $3$ show. And since in [a tower][^towers] the degrees multiply, the field $\mathbb{Q}(c,b)$ that both generate has degree $2\cdot3=6$ over $\mathbb{Q}$.

[^towers]: ![diamond]
  Both ways up from $\mathbb{Q}$ give $3\cdot2$. [Why degrees multiply](/read/dev.fld.extensions.finite-domain.room-to-divide).

::drills base

## When nothing folds back

What if $a$ satisfies no equation at all, except $0=0$? Then no power of $a$ is a combination of the smaller ones. The powers $1,a,a^2,\dots$ [go on forever][^never], all independent. Different polynomials have different values at $a$. So to calculate with $a$ is to calculate with a letter.

[^never]: ![never]
  The powers of a transcendental element.

:::atom fld.extensions.one-element | One transcendental element
Let $a$ in $L$ be transcendental over $K$. Then $f\mapsto f(a)$ is an isomorphism from $K[X]$ to $K[a]$. The ring $K[a]$ is not a field, and $[K(a):K]$ is infinite. The field $K(a)$ is a copy of $K(X)$, the field of all fractions of polynomials, by $\frac fg\mapsto\frac{f(a)}{g(a)}$.
:::

It is not a field because $\frac1a$ is not in $K[a]$. Otherwise $a\,g(a)=1$ for some polynomial $g$, and so $Xg=1$, which is impossible. In $K(a)$ there is an inverse. The quotient $\frac{f(a)}{g(a)}$ makes sense for every $g\ne0$, because then $g(a)\ne0$.

Are there such numbers? It is often hard to show that a given number is one. For $e$ and $\pi$ it was proved in the nineteenth century. But one can see without any example that most real numbers are transcendental over $\mathbb{Q}$. The polynomials with rational coefficients can be put into a list, first, second, third and so on. Each except $0$ has finitely many roots. So the algebraic numbers can be put into a list too, and [the real numbers cannot](/atom/set.size.algebraic).

So for one element there are two cases, with nothing in between. Either all of these are true, or none is: $a$ is algebraic over $K$; the ring $K[a]$ is a field; $[K(a):K]$ is finite.

The last one is often the easiest to see. If $a$ lies in any extension of $K$ of finite degree, its powers have no room to be independent, and so $a$ is algebraic.

::drills cases

## Rings on the way

An extension $L/K$ is called *algebraic* if every element of $L$ is algebraic over $K$. We can now recognise these extensions without mentioning a polynomial.

:::atom fld.extensions.rings-between | Every ring in between is a field
An extension $L/K$ is algebraic if and only if every ring $A$ with $K\subseteq A\subseteq L$ is a field.
:::

:::pause
Prove it. In each direction look at $K[a]$.
+++
Let $L/K$ be algebraic, $A$ such a ring, and $a\ne0$ in $A$. The ring $A$ contains $K$ and $a$, and so all of $K[a]$. As $a$ is algebraic, $K[a]$ is a field. So $\frac1a$ is in $K[a]$, and in $A$.

Conversely, let every such ring be a field, and let $a$ be in $L$. Then $K[a]$ is one of these rings, so it is a field. If $a$ were transcendental, it would not be.
:::

The dimension of $A$ may be infinite here. We looked at one element at a time.

:::write whole-proof proof | The shortest equation, with nothing in front of you
Let $K\subseteq L$ be fields, and let $a$ in $L$ be algebraic over $K$. Prove that there is exactly one monic polynomial $m$ over $K$ such that the polynomials over $K$ that vanish at $a$ are exactly the multiples of $m$. Then prove that $m$ is irreducible over $K$.
+++ hint
Take one of the least degree, and divide.
+++ hint
For the second part, put $a$ into $m=gh$.
+++
Since $a$ is algebraic, some polynomial other than $0$ vanishes at $a$. Among these take one of least degree, and divide it by its leading coefficient. The result $m$ is monic, and $m(a)=0$. So all multiples of $m$ vanish at $a$.

Let $f(a)=0$, and write $f=qm+r$ with $r=0$ or $\deg r<\deg m$. Then $r(a)=f(a)-q(a)m(a)=0$. As $m$ has the least degree, $r=0$, and $f$ is a multiple of $m$.

If $m'$ is another monic polynomial with this property, then $m$ and $m'$ are multiples of each other. So they have the same degree, one is a constant times the other, and as both are monic, they are equal.

A constant other than $0$ does not vanish at $a$, so $m$ is not constant. If $m=gh$ with $g$ and $h$ over $K$ and of smaller degree, then $g(a)h(a)=0$ in the field $L$, so one of them vanishes at $a$, say $g$. But $g\ne0$, and its degree is smaller than that of $m$. This is a contradiction.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To survey infinitely many equations, take the shortest and divide by it.
- Every equation over the small field that an algebraic element satisfies follows from one irreducible polynomial.
- "Irreducible" and "minimal" mean nothing without the field of coefficients.
- A degree can be found from a field or from a polynomial. If one is hard, try the other.
- Elements that look the same from below may still be different, and may generate different fields.
:::

## Problems

::problem x.fld.extensions.square

:::write matrix proof | The shortest equation of a matrix
Let $T$ be a square matrix with entries in a field $K$. Polynomials over $K$ can be evaluated at $T$: for $f=c_0+c_1X+\dots+c_kX^k$ let $f(T)=c_0I+c_1T+\dots+c_kT^k$, where $I$ is the identity matrix.

(a) Show that some $f\ne0$ has $f(T)=0$, and that the polynomials with $f(T)=0$ are the multiples of exactly one monic polynomial.

(b) Find this polynomial for $T=\begin{pmatrix}0&0\\0&1\end{pmatrix}$. Is it irreducible? Which step of the proof for elements of a field fails?
+++ hint
The square matrices with $n$ rows are a vector space of dimension $n^2$.
+++
(a) Let $T$ have $n$ rows. The matrices $I,T,T^2,\dots,T^{n^2}$ are $n^2+1$ vectors in a space of dimension $n^2$, so they are dependent. This gives an $f\ne0$ with $f(T)=0$. Take one of the least degree, make it monic, and call it $m$. All multiples of $m$ vanish at $T$. If $f(T)=0$ and $f=qm+r$ with $r=0$ or $\deg r<\deg m$, then $r(T)=f(T)-q(T)m(T)=0$, so $r=0$. Two monic polynomials with this property divide each other, so they are equal. The proof is the same word for word, for polynomials in $T$ are added and multiplied like polynomials.

(b) $T^2=T$, so $X^2-X$ vanishes at $T$. No polynomial of degree at most $1$ other than $0$ does, for $c_0I+c_1T=0$ gives $c_0=0$ and $c_0+c_1=0$. So the polynomial is $X^2-X=X(X-1)$, and it is not irreducible. For a field one says: if $g(a)h(a)=0$, then $g(a)=0$ or $h(a)=0$. For matrices this fails, since $T(T-I)=0$ although $T\ne0$ and $T\ne I$.
:::
