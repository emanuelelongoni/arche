---
id: dev.fld.embeddings.perfect.roots-coincide
title: When can two roots of an irreducible polynomial coincide?
status: draft
commission: the reading "when-do-roots-coincide" of the inquiry "places-for-a-field" in docs/proposals/levels, for issue 1294 (docs/commissions/first-readings/README.md)
checks: dev.fld.embeddings.perfect.roots-coincide/checks/
mathematics: dev.fld.embeddings.perfect.roots-coincide/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes:
  - {atom: fld.embeddings.count, capability: apply}
  - {atom: fld.embeddings.separable, capability: apply}
  - {atom: fld.extensions.minimal-polynomial, capability: apply}
  - {atom: ring.poly.division, capability: apply}
---

Choose two different integers $r$ and $s$, multiply out $(X-r)^2(X-s)$, and show me only the result. Say it is

$$X^3-X^2-8X+12 .$$

I shall tell you your $r$, the root that you took twice, without solving an equation of degree $3$.

I write the derivative, $3X^2-2X-8$, and look for a number at which both vanish. The derivative is $(X-2)(3X+4)$, and at $2$ the first polynomial vanishes too. Your $r$ was $2$.

Why does it work? Draw [the graph][^touch]. At a root that is taken once the graph crosses the axis with a slope. At a root that is taken twice it only touches, and there its slope is $0$.

[^touch]: ![touch]
  The graph of $(X-2)^2(X+3)$, pressed together vertically.

::drills double

But graphs and slopes belong to the real numbers. We want to know about roots in *any* field, also in one where $1+1=0$, and where nothing is near to anything else. Does the trick survive?

:::write guess line
What of the trick could still work in a field in which there are no graphs? Guess in one line.
:::

## A derivative without limits

The *formula* survives. No limit is needed to write it down.

:::atom ring.multiple.derivative | The derivative of a polynomial
Let $f=c_0+c_1X+\dots+c_nX^n$ be a polynomial over a field $K$. Its *derivative* is

$$f'=c_1+2c_2X+\dots+nc_nX^{n-1},$$

where $kc$ means $c+c+\dots+c$ with $k$ summands.
:::

:::aloud
$f'$ | f prime
$f'(r)$ | f prime of r
:::

The rules $(f+g)'=f'+g'$ and $(fg)'=f'g+fg'$ hold too. For powers of $X$ one [checks them][^product] by counting. Every polynomial is a sum of such powers with constant factors, and both sides of the rules respect this.

[^product]: $X^iX^j=X^{i+j}$, and $(i+j)X^{i+j-1}=iX^{i-1}X^j+X^i\,jX^{j-1}$.

:::pause
Let $f\ne0$, and let $r$ be a root of $f$, so $f=(X-r)h$. Show that $f'(r)=h(r)$. The root $r$ is called *multiple* if $(X-r)^2$ divides $f$. How can $f'$ tell us whether $r$ is multiple?
+++
By the product rule $f'=h+(X-r)h'$, and so $f'(r)=h(r)$.

The square $(X-r)^2$ divides $f$ exactly if $X-r$ divides $h$, that is, if $h(r)=0$. So a root of $f$ is multiple exactly if it is also a root of $f'$.
:::

So the multiple roots of a polynomial $f\ne0$ are the common roots of $f$ and $f'$, in every field. And this has a consequence that no graph shows. There is a common root in some larger field exactly if $f$ and $f'$ have a common factor over $K$ that is not constant. And [common factors][^common] can be found by division, without leaving $K$. So one can find out whether $f$ has a multiple root *anywhere*, in any extension, and never see a root.

::live fld-embeddings/shared-factor

[^common]: If $f'=0$, then $f$ itself is the common factor. Otherwise divide $f$ by $f'$, then $f'$ by the remainder, and so on, as with whole numbers. If the last divisor is a constant, one can write $uf+vf'=1$ with polynomials $u,v$ over $K$, and then no field contains a common root. If it is not constant, it has a root in [some extension](/atom/ring.splitting.root). [The statement](/atom/ring.multiple.coprime)

## Nothing to share

Now let $f$ be irreducible over $K$. What factor can it have in common with $f'$? Only a constant, or all of $f$, up to a constant. But no term of $f'$ has a degree as high as that of $f$. How could $f$ divide $f'$? Among the multiples of $f$ just one has no such term, and this is $0$. If $f'=0$, on the other hand, then every root of $f$ is multiple, and in some extension there is one.

:::atom ring.multiple.irreducible | The test for irreducible polynomials
Let $f$ be an irreducible polynomial over a field $K$. Then $f$ has a multiple root in some extension of $K$ if and only if $f'=0$.
:::

:::pause no
Can the derivative of a polynomial that is not constant be $0$, over the rational numbers?
+++
No. If $f$ has degree $n\ge1$ and leading coefficient $c$, then $f'$ has the leading coefficient $nc$, and this is not $0$.
:::

This settles the case of [characteristic][^characteristic] $0$. There $nc\ne0$ for $n\ge1$ and $c\ne0$, and so no irreducible polynomial has a multiple root.

[^characteristic]: The smallest number of ones with the sum $0$. It is a prime number $p$, or we say that it is $0$ if there is none.

In characteristic $p$ it is different. The derivative of $X^p$ is $pX^{p-1}=0$. In general $kc_k=0$ for all $k$ means that $c_k=0$ unless $p$ divides $k$. So $f'=0$ exactly if [only the exponents $0,p,2p,\dots$][^support] occur:

$$f=a_0+a_1X^p+a_2X^{2p}+\dots+a_mX^{mp} .$$

These are the only suspects.

[^support]: [The derivative that vanishes](/atom/ring.multiple.support)

::drills irreducible

## Are the suspects irreducible?

In characteristic $p$ we have $(x+y)^p=x^p+y^p$, since the other binomial coefficients are multiples of $p$. Suppose that the coefficients of our $f$ are $p$th powers in $K$, say $a_i=d_i^p$. Then

$$\begin{aligned}f&=d_0^p+d_1^pX^p+\dots+d_m^pX^{mp}\\&=(d_0+d_1X+\dots+d_mX^m)^p .\end{aligned}$$

So $f$ is not irreducible at all. An irreducible polynomial with a multiple root can exist only if some element of $K$ has no $p$th root in $K$.

And if some $c$ has none, there is such a polynomial. In an extension let $b^p=c$. Then $X^p-c=(X-b)^p$. The minimal polynomial of $b$ over $K$ divides this, so it is a power of $X-b$. It is not $X-b$ itself, because $b$ is not in $K$. So $b$ is a multiple root of it.

:::atom fld.embeddings.perfect | Perfect fields
A field $K$ is *perfect* if no irreducible polynomial over $K$ has a multiple root in an extension of $K$. This means that every algebraic extension of $K$ is [separable][^separable].

- Every field of characteristic $0$ is perfect.
- A field of characteristic $p$ is perfect if and only if each of its elements is a $p$th power in it.
- Every finite field is perfect.
:::

[^separable]: An element that is algebraic over $K$ is separable over $K$ if its minimal polynomial has no multiple root in any extension. An extension is separable if all its elements are. If it is also finite, it has as many embeddings over $K$ into a large enough field as its degree. [In how many ways does a field embed?](/read/dev.fld.embeddings.count.consistent-choices)

:::pause
Let $K$ be a finite field of characteristic $p$. Why has every element a $p$th root in $K$? Do not look for a formula. Count.
+++
The map $x\mapsto x^p$ from $K$ to $K$ sends different elements to different ones: if $x^p=y^p$, then $(x-y)^p=0$, and $x=y$. A map from a finite set to itself that never takes a value twice [takes every value][^four].
:::

[^four]: ![four]
  An example with $p=2$: squaring in the field with four elements, $0$, $1$, $a$ and $a+1$, where $a^2=a+1$. Every element is a square.

You may have seen this step before. A linear map from a space of finite dimension to itself that sends only $0$ to $0$ [reaches everything](/read/dev.fld.extensions.finite-domain.room-to-divide). There, finitely many coordinates were enough. Here it is finitely many elements.

So the trouble needs a field that is infinite, and in which $p=0$. The standard example is the field of fractions of polynomials in $t$ with coefficients modulo $p$, where $t$ [has no $p$th root][^noroot].

[^noroot]: If $\bigl(\frac gh\bigr)^p=t$, then $g^p=t\,h^p$. On the left the degree is a multiple of $p$, on the right it is one more than a multiple of $p$.

::drills perfect

Among the integers modulo a prime $p$ nothing has to be looked for: each element is its own $p$th root, since $a^p\equiv a$. [When does a power return to 1?](/read/dev.grp.cosets.fermat-euler.what-powers-do) In a larger finite field the root is there too, but for an element that is not an integer modulo $p$ it is another element.

:::recall guess
How much of the trick has survived?
:::

## The good elements form a field

What if $K$ is not perfect? Then an extension may contain separable elements and others. Is a sum or a product of separable elements separable again?

:::atom fld.embeddings.separable-tower | Separable elements
Let $L/K$ be an extension of fields. The elements of $L$ that are separable over $K$ form a field that contains $K$.

Let $K\subseteq M\subseteq L$ be fields. Then $L/K$ is separable if and only if both $M/K$ and $L/M$ are.
:::

You have seen the same two sentences with the word *algebraic* in the place of *separable*, and the proofs [run in the same way][^same]. To show that a sum of two algebraic elements is algebraic, one does not look for its equation. One finds a single finite extension that contains it. To show that a sum of two separable elements $a$ and $b$ is separable, one looks at $K(a,b)$. It is generated by separable elements, so it has the full number of embeddings, and so all its elements are separable.

[^same]: [Why does the sum of two roots satisfy an equation too?](/read/dev.fld.extensions.algebraic-elements.sum-of-two-roots) Both times a property of single elements becomes a property of an extension: to be finite, or to be finite with the full number of embeddings.

:::pause
Let $M/K$ and $L/M$ be finite and separable. Show that $L/K$ is separable, by counting the embeddings into a field $\Omega$ that is so large that all minimal polynomials that occur split over it.
+++
There are $[M:K]$ embeddings of $M$ over $K$. Each of them has $[L:M]$ extensions to $L$, because $L/M$ is separable. For this look at $\Omega$ as an extension of $M$, by means of the embedding. So $L$ has $[L:M]\cdot[M:K]=[L:K]$ embeddings over $K$, the full number. So every element of $L$ is separable over $K$.
:::

The converse is easier. The elements of $M$ are elements of $L$. And the minimal polynomial over $M$ divides the one over $K$, so it has no multiple root if the other has none.

If the extensions are not finite, take an element $a$ of $L$. Its minimal polynomial over $M$ has only finitely many coefficients. Replace $M$ by the field that they generate over $K$, and $L$ by the field that $a$ generates over this one. Both steps are finite and separable now, for $a$ has kept its minimal polynomial. So $a$ is separable over $K$.

::drills separable

:::write whole-proof proof | No multiple root, without looking back
Let $K$ be a field of characteristic $0$ and $f$ an irreducible polynomial over $K$. Prove that $f$ has no multiple root in any extension of $K$. You may use the product rule for derivatives.
+++ hint
Suppose that $r$ is a multiple root. Which other polynomial over $K$ vanishes at $r$?
+++ hint
Compare the degrees of the minimal polynomial of $r$ and of $f'$.
+++
Suppose that $f=(X-r)^2h$ over some extension of $K$ that contains $r$. By the product rule $f'=2(X-r)h+(X-r)^2h'$, so $f'(r)=0$.

The polynomial $f$ is irreducible over $K$ and vanishes at $r$. So, up to a constant, it is the minimal polynomial of $r$ over $K$. The polynomial $f'$ has coefficients in $K$ and vanishes at $r$ too, so $f$ divides $f'$.

Let $n$ be the degree of $f$ and $c$ its leading coefficient. Then $n\ge1$, and the coefficient of $f'$ at $X^{n-1}$ is $nc$. This is not $0$, because $K$ has characteristic $0$. So $f'$ is not $0$ and has degree $n-1$. But a multiple of $f$ other than $0$ has degree at least $n$. This is a contradiction.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A multiple root is a common root of $f$ and $f'$, in every field.
- A question on roots in all larger fields can sometimes be answered by dividing in the small one.
- An irreducible polynomial either divides another one or has only constant factors in common with it. Then compare degrees.
- A formula that comes from analysis may hold where there is no analysis. But check the old conclusions: a derivative can be $0$ without the polynomial being constant.
- If a map from a finite set to itself takes no value twice, it takes every value.
:::

## Problems

::problem x.fld.embeddings.perfect-up

:::write infinitesimal proof | A very small number
Let $K$ be a field. Take the numbers $u+v\varepsilon$ with $u,v$ in $K$, and calculate with them as usual, but with $\varepsilon^2=0$. So $(u+v\varepsilon)(w+z\varepsilon)=uw+(uz+vw)\varepsilon$. They form a ring.

(a) Show that $f(r+\varepsilon)=f(r)+f'(r)\,\varepsilon$ for every polynomial $f$ over $K$ and every $r$ in $K$.

(b) Deduce the product rule $(fg)'(r)=f'(r)g(r)+f(r)g'(r)$ without calculating with coefficients.

(c) When is $r+\varepsilon$ a root of $f$? Say it in words. Why can this ring not be a field?
+++ hint
In (a), begin with $f=X^k$.
+++
(a) For $f=X^k$ with $k\ge1$ multiply out $(r+\varepsilon)^k$. All products with two or more factors $\varepsilon$ are $0$, and there are $k$ products with exactly one. So $(r+\varepsilon)^k=r^k+kr^{k-1}\varepsilon$. For $k=0$ both sides are $1$. Every polynomial is a combination of these powers with coefficients in $K$, and both sides of the claim respect such combinations.

(b) To put $r+\varepsilon$ into $fg$ is to put it into $f$ and into $g$ and to multiply:

$$\begin{aligned}(fg)(r&+\varepsilon)=f(r)g(r)\\&+\bigl(f'(r)g(r)+f(r)g'(r)\bigr)\varepsilon .\end{aligned}$$

By (a) the coefficient of $\varepsilon$ on the left is $(fg)'(r)$.

(c) Exactly if $f(r)=0$ and $f'(r)=0$, that is, if $r$ is a multiple root of $f$, or $f=0$. In words: for $f\ne0$ a root $r$ is multiple exactly if $r+\varepsilon$ is a root too. In a field $\varepsilon^2=0$ would give $\varepsilon=0$. Here $\varepsilon\ne0$, so $\varepsilon$ has no inverse.
:::
