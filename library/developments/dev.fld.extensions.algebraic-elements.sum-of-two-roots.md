---
id: dev.fld.extensions.algebraic-elements.sum-of-two-roots
title: Why does the sum of two roots satisfy an equation too?
status: draft
commission: the reading "why-sums-stay-algebraic" of the inquiry "seen-from-below" in docs/proposals/levels, for issue 1294 (docs/commissions/first-readings/README.md)
checks: dev.fld.extensions.algebraic-elements.sum-of-two-roots/checks/
mathematics: dev.fld.extensions.algebraic-elements.sum-of-two-roots/mathematics.yaml
assumes:
  - {atom: fld.extensions.one-element, capability: apply}
  - {atom: fld.extensions.minimal-polynomial, capability: apply}
  - {atom: fld.extensions.product-basis, capability: apply}
---

The number $\sqrt2$ is a root of $X^2-2$, and $\sqrt[3]3$ is a root of $X^3-3$. Is their sum $s=\sqrt2+\sqrt[3]3$ a root of a polynomial with rational coefficients, other than $0$?

With some skill one finds it. Since $(s-\sqrt2)^3=3$, expanding gives $s^3+6s-3=\sqrt2\,(3s^2+2)$. Now square both sides, and the last root is gone:

$$s^6-6s^4-6s^3+12s^2-36s+1=0 .$$

Now let $a$ be a complex root of $X^5-X-1$ and $b$ one of $X^7+X+1$. For neither is there a formula with roots that one could cube or square away. Is $a+b$ a root of a polynomial with rational coefficients? And $\frac{a+b}{1+ab}$?

Both are, of a polynomial of degree at most $35$. We shall be certain of this without having seen it.

:::write guess line
Where could the number $35$ come from? And why must there be an equation at all? Guess in one line.
:::

## No room to be independent

Let $L$ be a field and $K$ a field inside it. Let $a$ in $L$ be a root of a polynomial of degree $m\geq1$ over $K$, and $b$ of one of degree $n\geq1$. The two equations allow us to replace $a^m$ and all higher powers of $a$ by lower ones, and $b^n$ and all higher powers of $b$ too. So every polynomial expression in $a$ and $b$ is a combination of [the $mn$ products][^grid]

$$a^ib^j,\qquad 0\leq i<m,\quad 0\leq j<n .$$

[^grid]: ![grid]
  For $a=\sqrt2$ and $b=\sqrt[3]3$. Times $a$ is a step to the right, times $b$ a step up. A step out of the grid leads back into it, with a factor.

All these expressions form a ring inside the field $L$. It is spanned by finitely many elements over $K$. [So it is a field][^room], and its dimension over $K$ is at most $mn$. It is the smallest field that contains $K$, $a$ and $b$, and it is written $K(a,b)$.

[^room]: A ring inside a field that contains $K$ and has finite dimension over $K$ is itself a field: multiplication by $u\ne0$ loses nothing, so it reaches everything, also $1$. [What does a small field see in a larger one?](/read/dev.fld.extensions.finite-domain.room-to-divide)

Now take *any* element $c$ of this field: the sum, the product, or $\frac{a+b}{1+ab}$. Look at its powers

$$1,\ c,\ c^2,\ \dots,\ c^{mn} .$$

These are $mn+1$ vectors in a space of dimension at most $mn$. They have no room to be independent. So some combination of them, with coefficients in $K$ that are not all $0$, is $0$. And this is what we were looking for: a polynomial of degree at most $mn$ over $K$ that vanishes at $c$.

:::atom fld.extensions.algebraic-elements | Sums and products stay algebraic
Let $L/K$ be an extension, and let $a$ and $b$ in $L$ be roots of polynomials over $K$ of the degrees $m\geq1$ and $n\geq1$. Then $a+b$, $a-b$, $ab$ and, if $b\ne0$, $\frac ab$ are roots of polynomials over $K$ other than $0$, of degree at most $mn$.

So the elements of $L$ that are [algebraic][^algebraic] over $K$ form a field that contains $K$.
:::

[^algebraic]: An element is *algebraic* over $K$ if some polynomial over $K$ other than $0$ vanishes at it, and *transcendental* otherwise. Among the polynomials that vanish at it there is a shortest one, the *minimal polynomial*. [What can one new element satisfy?](/read/dev.fld.extensions.one-element.one-equation-or-none)

For $K=\mathbb{Q}$ and $L=\mathbb{C}$ this field consists of the *algebraic numbers*.

The argument did not mention sums. We asked where $a+b$ lives, and found a space that is too small for its powers.

:::recall guess
This was your guess. Did it see the space, or the number of products, or something else?
:::

::drills room

## Where every element has an equation

What did we use of $K(a,b)$? Only that it has finite dimension over $K$. So let us say it in general.

:::atom fld.extensions.finite | Finite extensions
Let $L/K$ be a finite extension, of degree $n$. Every element of $L$ is algebraic over $K$, and the degree of its minimal polynomial divides $n$.

And an extension $L/K$ is finite if and only if $L$ is generated over $K$ by finitely many elements that are algebraic over $K$.
:::

Why does the degree divide $n$? For $c$ in $L$ we have $K\subseteq K(c)\subseteq L$, and [in a tower the degrees multiply][^tower]. The degree of the minimal polynomial is $[K(c):K]$. The second part is what we did with $a$ and $b$, with any finite number of elements. Conversely, a basis of a finite extension generates it.

[^tower]: If $K\subseteq M\subseteq L$ are fields, then $[L:K]=[L:M]\cdot[M:K]$. This is because [bases multiply](/read/dev.fld.extensions.finite-domain.room-to-divide).

So a degree can be caught from two sides. The number of products bounds it from above. Divisibility bounds it from below.

:::pause
Show that $\mathbb{Q}(\sqrt2,\sqrt[3]3)$ has degree $6$ over $\mathbb{Q}$. Why does it follow that $\sqrt2$ is not in $\mathbb{Q}(\sqrt[3]3)$?
+++
The degree is at most $2\cdot3$. It is divisible by $2$, the degree of $\sqrt2$, and by $3$, the degree of $\sqrt[3]3$, whose minimal polynomial is $X^3-3$. So it is $6$.

If $\sqrt2$ were in $\mathbb{Q}(\sqrt[3]3)$, its degree $2$ would divide $3$.
:::

And our $s=\sqrt2+\sqrt[3]3$? From $s^3+6s-3=\sqrt2\,(3s^2+2)$ we see that $\sqrt2$ lies in $\mathbb{Q}(s)$, since $3s^2+2$ is not $0$. Then $\sqrt[3]3=s-\sqrt2$ does too. So $\mathbb{Q}(s)$ is the whole field, and $s$ has degree $6$. The equation of degree $6$ at the beginning was the shortest one.

::drills divides

## Finding the equation

If you want to see the equation, the proof tells you what to do. Write the powers of $c$ in coordinates, and look for a combination that is $0$. Take $c=\sqrt2+\sqrt3$, with the basis $1,\sqrt2,\sqrt3,\sqrt6$:

$$\begin{array}{c|rrrr}
 & 1 & \sqrt2 & \sqrt3 & \sqrt6\\\hline
c^0 & 1 & 0 & 0 & 0\\
c^1 & 0 & 1 & 1 & 0\\
c^2 & 5 & 0 & 0 & 2\\
c^3 & 0 & 11 & 9 & 0\\
c^4 & 49 & 0 & 0 & 20
\end{array}$$

The last row is ten times the third minus the first. So $c^4=10c^2-1$.

There is also a way to write down an equation at once. It needs determinants. If you do not know them, go on to the next section.

Multiplication by $c$ is a linear map from $L=K(a,b)$ to itself. In a basis it has a [matrix][^matrix] $M_c$ with entries in $K$. Its columns are the coordinates of $c$ times the basis elements. Every square matrix is a root of its own characteristic polynomial $\chi(X)=\det(XI-M_c)$, [by the theorem of Cayley and Hamilton](/atom/lin.charpoly.cayley-hamilton). So multiplication by $\chi(c)$ is the zero map. It sends $1$ to $\chi(c)$, and so $\chi(c)=0$.

[^matrix]: For $c=\sqrt2+\sqrt3$ and the basis $1,\sqrt2,\sqrt3,\sqrt6$ it is

  $$\begin{pmatrix}0&2&3&0\\1&0&0&3\\1&0&0&2\\0&1&1&0\end{pmatrix}$$

  and its characteristic polynomial is $X^4-10X^2+1$.

:::atom fld.extensions.multiplication | A number as a matrix
Let $L/K$ have finite degree $n$, and fix a basis. For $a$ in $L$ let $M_a$ be the matrix of $v\mapsto av$. Then $a\mapsto M_a$ respects sums and products, and only $a=0$ gives the zero matrix.

The minimal polynomial of the matrix $M_a$ is the minimal polynomial $m$ of $a$. Its characteristic polynomial is $m^{n/d}$, where $d$ is the degree of $m$.
:::

:::note
*Reading the exponent.* Split $L$ into $\frac nd$ copies of $K(a)$, one for each element of a basis of $L$ over $K(a)$. Multiplication by $a$ does the same in each copy, and each contributes one factor $m$.
:::

So this recipe always gives an equation, but not always the shortest. For a rational number $q$ in a field of degree $4$ it gives $(X-q)^4$.

::drills equation

## Two proofs of one theorem

We have two reasons why $a+b$ is algebraic. One says that there is no room for its powers. The other writes down a determinant.

The second reason can even do without a basis. Let $v$ be the column of the $mn$ products $a^ib^j$, independent or not. Folding back shows that $(a+b)v=Rv$ for some matrix $R$ with entries in $K$. One entry of $v$ is $1$, so $v\ne0$. Hence [$\det((a+b)I-R)=0$][^adjugate], and this is an equation for $a+b$.

[^adjugate]: The square matrix $(a+b)I-R$ with entries in the field $L$ sends the column $v\ne0$ to $0$. So it is not invertible, and its determinant is $0$.

::proofs two-proofs

What does each one know that the other does not?

- The proof by room treats all elements of $K(a,b)$ alike, the sum no better than $\frac{a+b}{1+ab}$. But it never shows an equation.
- The proof by a matrix looks at the coefficients. If the equations of $a$ and $b$ have leading coefficient $1$ and all other coefficients are *integers*, then only integers occur in $R$, and the equation for $a+b$ is of this kind too. About this the first proof says nothing, because it divides.

Such numbers are called algebraic integers. That they form a ring is [this second proof, read once more](/atom/ring.comm.integral-closure).

## Twice gives nothing new

The number $\sqrt2$ is algebraic, and so is $\sqrt[3]3$. Let $a$ be a complex root of

$$X^5-\sqrt2\,X+\sqrt[3]3 .$$

It satisfies an equation whose coefficients are not rational, but are algebraic. Is there also one with rational coefficients? If we collect all numbers that are algebraic over the algebraic numbers, do we get new ones?

:::pause yes
Is $a$ a root of a polynomial with rational coefficients, other than $0$?
+++
Let $M=\mathbb{Q}(\sqrt2,\sqrt[3]3)$, a finite extension of $\mathbb{Q}$. Then $a$ is algebraic over $M$, so $M(a)$ is a finite extension of $M$. The degrees multiply, so $M(a)$ is finite over $\mathbb{Q}$. And there every element has an equation. Its degree is at most $5\cdot6=30$.
:::

This works in general, because one equation has only finitely many coefficients.

:::atom fld.extensions.transitive | Algebraic over algebraic
Let $K\subseteq M\subseteq L$ be fields. Then $L/K$ is algebraic if and only if both $M/K$ and $L/M$ are.

In particular, let $L_0$ be the field of all elements of $L$ that are algebraic over $K$. An element of $L$ that is algebraic over $L_0$ already lies in $L_0$.
:::

The passage from a subfield $K$ of $L$ to $L_0$ is an example of a *closure*. The result contains what one began with. If one begins with more, one does not get less. And [doing it twice gives nothing new][^closure].

[^closure]: *Where have you seen this?* The subgroup generated by a set, the span of a family of vectors, the smallest closed set that contains a given one. Each time the same three rules hold.

::drills closure

## Finite and not finite

In a finite extension every element is algebraic. Is the converse true?

:::pause no
Let every element of $L$ be algebraic over $K$. Must $[L:K]$ be finite?
+++
No. Take [the real numbers][^halving] $\sqrt2,\ \sqrt[4]2,\ \sqrt[8]2,\dots$, each the square root of the one before. Each field $\mathbb{Q}(\sqrt[2^n]2)$ contains the previous one. Let $L$ be the union of all these fields. Two elements of $L$ lie together in one of them, so $L$ is a field, and each of its elements is algebraic.

But $X^{2^n}-2$ is [irreducible over $\mathbb{Q}$](/atom/fld.extensions.false-finite.witness). So $L$ contains an element of degree $2^n$ for every $n$. If $[L:\mathbb{Q}]$ were finite, all these numbers would divide it.
:::

[^halving]: ![halving]
  A tower without a top. Each step has degree $2$.

Each element lies in some finite extension. But there is no single one that contains them all. So "each" and "all together" are different here, and the word *algebraic* is about each.

:::write whole-proof proof | Sums stay algebraic, with nothing in front of you
Let $K\subseteq L$ be fields, and let $a$ and $b$ in $L$ be algebraic over $K$. Prove that $a+b$ is algebraic over $K$. You may use that in a tower the degrees multiply, and that an algebraic element generates an extension of finite degree.
+++ hint
Do not look for the equation. Look for a space of finite dimension that contains all powers of $a+b$.
+++
Since $a$ is algebraic over $K$, the degree $[K(a):K]$ is finite. The equation of $b$ over $K$ is also an equation over $K(a)$. So $b$ is algebraic over $K(a)$, and $[K(a,b):K(a)]$ is finite. The degrees multiply, so $N=[K(a,b):K]$ is finite.

The powers $1,a+b,\dots,(a+b)^N$ are $N+1$ vectors in a space of dimension $N$. So they are dependent: there are $c_0,\dots,c_N$ in $K$, not all $0$, with $c_0+c_1(a+b)+\dots+c_N(a+b)^N=0$. This is an equation for $a+b$ over $K$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To show that something satisfies an equation, show that it lives where there is little room.
- Bound a degree from above by counting what spans, and from below by what must divide it.
- If two proofs reach the same end, ask what each one could prove besides.
- When something is built from infinitely many things, look whether each single question touches only finitely many of them.
- "Each lies in a finite one" does not say "all lie in one finite one".
:::

## Problems

::problem x.fld.extensions.coprime

::problem x.fld.extensions.sum-and-product

:::write one-degree proof | One degree
(a) Show that $\cos1^\circ$, $\sin1^\circ$ and $\tan1^\circ$ are algebraic numbers.

(b) Let $z$ be a complex number that is a root of a polynomial with rational coefficients other than $0$. Show that its real part and its absolute value are algebraic too.
+++ hint
Let $z=\cos1^\circ+i\sin1^\circ$. What is $z^{360}$?
+++ hint
In (b), use the number $\bar z$ with the opposite imaginary part. Which equation does it satisfy?
+++
(a) To multiply numbers of absolute value $1$ is to add their angles. So $z=\cos1^\circ+i\sin1^\circ$ has $z^{360}=1$, and it is algebraic. So is its inverse, $z^{-1}=\cos1^\circ-i\sin1^\circ$. The algebraic numbers form a field, and it contains $i$. So it contains

$$\cos1^\circ=\frac{z+z^{-1}}2,\qquad \sin1^\circ=\frac{z-z^{-1}}{2i},$$

and their quotient $\tan1^\circ$, since $\cos1^\circ\ne0$.

(b) If $f(z)=0$ and $f$ has rational coefficients, then $f(\bar z)=\overline{f(z)}=0$, because $z\mapsto\bar z$ respects sums and products and fixes the rational numbers. So $\bar z$ is algebraic. Then so are $\frac{z+\bar z}2$, the real part, and $z\bar z=|z|^2$. The absolute value is a root of $X^2-|z|^2$. It is algebraic over the field of the algebraic numbers, and so it is an algebraic number.
:::
