---
id: dev.fld.embeddings.count.consistent-choices
title: In how many ways does a field embed?
status: draft
commission: the reading "how-many-places" of the inquiry "places-for-a-field" in docs/proposals/levels, for issue 1294 (docs/commissions/first-readings/README.md)
checks: dev.fld.embeddings.count.consistent-choices/checks/
mathematics: dev.fld.embeddings.count.consistent-choices/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes:
  - {atom: fld.embeddings.one-root, capability: apply}
  - {atom: fld.embeddings.extend, capability: apply}
  - {atom: fld.extensions.product-basis, capability: apply}
---

Every positive number has two square roots, and somebody has to decide which one is meant by the sign $\sqrt{\phantom{2}}$. Suppose that a mischievous printer decides anew. Wherever a book has $\sqrt2$, $\sqrt3$ or $\sqrt6$, the printer puts the root or its negative, as they like, but the same everywhere.

Three roots, two choices for each: there are eight ways to print the book. Look at the equations that are made from these three roots and from rational numbers by adding and multiplying. In how many of the eight ways do all the true ones stay true?

Not in all. The book says $\sqrt2\cdot\sqrt3=\sqrt6$. If the printer changes the sign of $\sqrt2$ and of $\sqrt3$, then $\sqrt6$ must stay as it is. The signs of the first two decide the third. So [at most four][^signs] of the eight ways are good.

::live fld-embeddings/printer

[^signs]: ![signs]
  The eight choices of signs for $\sqrt2,\sqrt3,\sqrt6$. In the filled ones the product of the first two signs is the third.

All four are good, as we shall see. And four is also the degree of the field $\mathbb{Q}(\sqrt2,\sqrt3)$ over $\mathbb{Q}$. Is this an accident?

::drills signs

:::write guess line
Does a field of degree $n$ over a smaller one always have $n$ such good choices? Guess in one line, with a reason.
:::

## A tree of choices

A good choice is an [embedding][^embedding]: a map $\tau$ from the field into $\mathbb{C}$ that respects sums and products and sends $1$ to $1$. For an embedding keeps every such equation true. And a choice that keeps them all true gives an embedding: each element of the field is made from the roots and rational numbers by adding and multiplying, and two ways to make the same element have the same image. To count the embeddings of $\mathbb{Q}(\sqrt2,\sqrt3)$, let us make them in two steps.

[^embedding]: Since $\tau(1)=1$, the map fixes every rational number. If $a$ is algebraic over $K$ and $K$ has been placed, then to place $K(a)$ is to choose a root of the minimal polynomial of $a$, after its coefficients have been carried along. [Why is there no preferred square root of minus one?](/read/dev.fld.embeddings.splitting-unique.no-preferred-root)

First place $\mathbb{Q}(\sqrt2)$. The minimal polynomial is $X^2-2$, and it has two roots. Then place $\sqrt3$. Its minimal polynomial over $\mathbb{Q}(\sqrt2)$ is still $X^2-3$, because $\sqrt3$ is [not in][^notin] $\mathbb{Q}(\sqrt2)$. The coefficients are rational, so carrying them changes nothing, and again there are two roots. So [each branch][^tree] divides into two, and there are $2\cdot2=4$ embeddings.

[^notin]: Suppose that $\sqrt3=u+v\sqrt2$ with rational $u,v$. Then $3=u^2+2v^2+2uv\sqrt2$, so $uv=0$. But neither $3$ nor $\frac32$ is the square of a rational number.

[^tree]: ![tree]
  Each embedding of a field branches into its extensions to the next one.

The same can be done with any finite extension $L=K(a_1,\dots,a_r)$ and any embedding $\sigma$ of $K$ into a field $\Omega$. At each step take the minimal polynomial over the field that we have reached, and [carry its coefficients along][^carry]. The number of branches is the number of its roots in $\Omega$, and this is at most its degree, which is the degree of the step. And in a tower the degrees multiply.

[^carry]: If $\tau$ is an embedding and $m$ a polynomial, $m^\tau$ is the polynomial whose coefficients are the images of those of $m$ under $\tau$. On the branch $\sqrt2\mapsto-\sqrt2$ the polynomial $X^2-\sqrt2$ becomes $X^2+\sqrt2$.

:::atom fld.embeddings.count | At most the degree
Let $L/K$ be a finite extension, and let $\sigma:K\to\Omega$ be an embedding. Then at most $[L:K]$ embeddings $L\to\Omega$ extend $\sigma$.
:::

:::pause
Find two reasons why at some step there may be fewer branches than the degree.
+++
A polynomial of degree $n$ has at most $n$ roots in $\Omega$. It may have fewer because some are missing: $X^2+1$ has none in $\mathbb{R}$. Or it may split into $n$ factors of degree $1$, but some of the factors are equal. Then several roots have fallen together.
:::

The first reason is a fault of $\Omega$. A larger field cures it. The second one is a property of $L$ and $K$, and no choice of $\Omega$ helps. But does it ever happen, for a minimal polynomial?

::drills tree

## When roots fall together

Over the rational numbers one will not find an example. Let us go to a field where $1+1+1+1+1=0$. The numbers $0,1,2,3,4$ with addition and multiplication modulo $5$ are such a field, and there are larger ones.

:::pause
In such a field, multiply out $(x-y)^5$. What remains?
+++
The coefficients are $1,-5,10,-10,5,-1$. Those in the middle are multiples of $5$, so they are $0$. Hence

$$(x-y)^5=x^5-y^5 .$$
:::

So if $x^5=y^5$, then $(x-y)^5=0$, and $x=y$. In such a field a number has *at most one* fifth root. The complex numbers, where each number other than $0$ has five, are not a good guide here.

The same holds for every prime number $p$ in the place of $5$, if a sum of $p$ ones is $0$. For the [binomial coefficients][^binomial] $\binom p1,\dots,\binom p{p-1}$ are multiples of $p$. If $p$ is the smallest number of ones with the sum $0$, one says that the field has *characteristic* $p$. If no such sum is $0$, the characteristic is $0$.

[^binomial]: $p!=\binom pk\,k!\,(p-k)!$. For $0<k<p$ the prime $p$ divides the left side, but neither $k!$ nor $(p-k)!$. For $p=2$ the last sign is $+$, but there $1=-1$.

Now we need a number without a $p$th root, to have an equation of degree $p$. In a finite field of characteristic $p$ [there is none](/atom/fld.embeddings.perfect). So take a variable. Let $K$ be the field of all [fractions][^fractions] of polynomials in $t$ with coefficients modulo $p$, and adjoin an element $b$ with $b^p=t$.

[^fractions]: $t$ has no $p$th root in $K$. If $\bigl(\frac fg\bigr)^p=t$, then $f^p=t\,g^p$. On the left the degree is a multiple of $p$, on the right it is one more than a multiple of $p$.

The minimal polynomial of $b$ over $K$ is [$X^p-t$][^minimal]. And in every field that contains $K(b)$

$$X^p-t=X^p-b^p=(X-b)^p .$$

There is one root, $p$ times. So the extension $K(b)/K$ has degree $p$, and it has [exactly one embedding][^line] over $K$ into any field that contains $K(b)$. It fixes every element of $K$, and $b$ has nowhere else to go. No larger field will ever show more.

[^minimal]: A factor over $K$ of degree $k$ would be $(X-b)^k$, up to a constant, so $b^k$ would lie in $K$. For $0<k<p$ there are integers $u,v$ with $uk+vp=1$, and $b=(b^k)^u(b^p)^v$ would lie in $K$. [The whole argument](/atom/fld.embeddings.false-count.witness)

[^line]: ![line]
  For $p=5$. On the left the tree for five different fifth roots, as over the rational numbers. On the right the five branches are one. The dot and its four rings count how often the root is taken.

:::atom fld.embeddings.separable | Separable
An element $a$ of an extension of $K$ is *separable* over $K$ if it is algebraic over $K$ and its minimal polynomial over $K$ has no multiple root in any extension of $K$, that is, no $b$ such that $(X-b)^2$ divides it. An extension is separable if all its elements are.
:::

The word says what is meant: the roots can be separated. In characteristic $0$ every algebraic element is separable. We use this here, and [prove it with the derivative](/atom/fld.embeddings.perfect) another time.

::drills coincide

:::recall guess
Which of the two reasons had you seen?
:::

## The full number

Suppose now that nothing goes wrong for the generators. Is everything well for the whole field?

:::atom fld.embeddings.count | The full number
Let $L=K(a_1,\dots,a_r)$ be a finite extension, let $\sigma:K\to\Omega$ be an embedding, and let $N$ be the number of embeddings $L\to\Omega$ that extend $\sigma$.

If every $a_i$ is separable over $K$, and the carried minimal polynomials of the $a_i$ split over $\Omega$, then $N=[L:K]$.

If $N=[L:K]$, then *every* element of $L$ is separable over $K$.
:::

For the first part climb the tree again. At the step of $a_i$ we need the minimal polynomial of $a_i$ over the field that we have reached. It divides the one over $K$. The larger polynomial splits over $\Omega$ after carrying, and $a_i$ is separable. So it is a product of different factors $X-b$. Its divisor is such a product too, and it has as many roots in $\Omega$ as its degree. No branch is lost at any step.

:::pause
Prove the second part. Let $N=[L:K]$, and let $a$ be any element of $L$. How many embeddings must $K(a)$ have?
+++
Each embedding of $L$ is an extension of its restriction to $K(a)$. Let $s$ be the number of embeddings of $K(a)$ that extend $\sigma$. Each has at most $[L:K(a)]$ extensions to $L$. So

$$\begin{gathered}[L:K(a)]\cdot[K(a):K]\\=N\le s\cdot[L:K(a)],\end{gathered}$$

and $s\ge[K(a):K]$. So the minimal polynomial of $a$, after carrying, has as many different roots in $\Omega$ as its degree. Then it is a product of different factors over $\Omega$, and it has no multiple root there. [One field over which it splits is enough](/atom/ring.multiple.split-test): then it has none in any other field.
:::

The two parts together are more than each alone. Take for $\Omega$ an extension of $K$ over which the minimal polynomials of the generators split. Then we see: if the *generators* are separable, *all* elements are. Nobody had to find their equations. We only counted.

:::note
*Count, and compare with a bound.* If a product of positive numbers reaches the product of their upper bounds, each has reached its own. The proof of the second part uses this: the total is full, so the count for $K(a)$ is full.
:::

For a finite extension of $\mathbb{Q}$ all is well. Every polynomial that is not constant splits over $\mathbb{C}$, by [a theorem from analysis][^fundamental], and all elements are separable. So a field of degree $n$ over $\mathbb{Q}$ has exactly $n$ embeddings into $\mathbb{C}$. The four of the opening were no accident.

[^fundamental]: The fundamental theorem of algebra: a polynomial over $\mathbb{C}$ that is not constant has a root in $\mathbb{C}$. We use it here without proof.

::drills generators

## One number and its values

Let $L/K$ have the full number $n=[L:K]$ of embeddings $\sigma_1,\dots,\sigma_n$ into $\Omega$ over $K$. A single element $a$ of $L$ now has $n$ values $\sigma_1(a),\dots,\sigma_n(a)$. What can one read off?

Take $L=\mathbb{Q}(\sqrt2,\sqrt3)$. The four values of $\sqrt2+2\sqrt3$ are $\pm\sqrt2\pm2\sqrt3$, all different. The four values of $\sqrt6$ are $\sqrt6$, $-\sqrt6$, $-\sqrt6$, $\sqrt6$. Two different values, [each taken twice][^values].

[^values]: ![values]
  The four embeddings above, named by the signs that $\sqrt2$ and $\sqrt3$ get, and below them the two values of $\sqrt6$. Each value has two embeddings over it.

This is a law. The values are the roots of the minimal polynomial of $a$, and *each root is taken equally often*, namely $[L:K(a)]$ times. For a root belongs to an embedding of $K(a)$, and this embedding has this number of extensions to $L$, no more by the bound and no fewer because the total is full.

So the number of different values is the degree of $a$. If you know groups, you have met this pattern: the [fibres of the map $g\mapsto gH$ all have the same size](/read/dev.grp.cosets.lagrange.equal-cosets).

And what of the sum of all values, or their product? They lie in $K$. Up to sign, the sum and the product of the roots of the minimal polynomial are coefficients of it, and each root is taken equally often. One of the problems uses this to find an inverse without solving any equation.

::drills values

::live fld-embeddings/own-values

:::write whole-proof proof | At most the degree, without looking back
Let $L/K$ be a finite extension and $\sigma:K\to\Omega$ an embedding. Prove that at most $[L:K]$ embeddings of $L$ into $\Omega$ extend $\sigma$. You may use that the embeddings of $E(a)$ that extend $\tau:E\to\Omega$ correspond to the roots in $\Omega$ of the carried minimal polynomial of $a$ over $E$, and that in a tower the degrees multiply.
+++ hint
Take generators, one after the other.
+++
Let $L=K(a_1,\dots,a_r)$, for example with a basis of $L$ over $K$, and let $K_i=K(a_1,\dots,a_i)$. So $K_0=K$ and $K_r=L$. Let $N_i$ be the number of embeddings of $K_i$ into $\Omega$ that extend $\sigma$. We have $N_0=1$.

Each embedding of $K_i$ extends its restriction to $K_{i-1}$. Let $\tau$ be an embedding of $K_{i-1}$, and $m$ the minimal polynomial of $a_i$ over $K_{i-1}$. The extensions of $\tau$ to $K_i=K_{i-1}(a_i)$ correspond to the roots of $m^\tau$ in $\Omega$. There are at most $\deg m=[K_i:K_{i-1}]$ of them. So $N_i\le N_{i-1}\,[K_i:K_{i-1}]$.

Hence $N_r\le[K_r:K_{r-1}]\cdots[K_1:K_0]=[L:K]$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To count maps out of something that is generated step by step, count the choices at each step.
- When a count is smaller than its bound, ask whether the target is too small or whether choices have fallen together.
- If the full number is reached, it is reached at every step. So one count says something about every element.
- To understand an element, look at all its values together. If the number of embeddings is full, the number of different values is the degree of the element.
- What holds in $\mathbb{C}$ need not hold where $1+1+\dots+1=0$.
:::

## Problems

::problem x.fld.embeddings.generator

:::write inverse proof | An inverse from the other values
Let $a=1+\sqrt2+\sqrt3$.

(a) Find the four values of $a$ under the embeddings of $\mathbb{Q}(\sqrt2,\sqrt3)$ into $\mathbb{C}$, and multiply them.

(b) Use the result to write $\frac1a$ in the form $w+x\sqrt2+y\sqrt3+z\sqrt6$ with rational numbers.

(c) Let $L/K$ have the full number of embeddings into $\Omega$ over $K$, and let $K\subseteq L\subseteq\Omega$. For $a\ne0$ in $L$ let $P$ be the product $\sigma_1(a)\cdots\sigma_n(a)$ over all embeddings, with repetitions. Let $Q$ be the same product without the factor $a$ that belongs to the inclusion of $L$ in $\Omega$. Show that $P$ is an element of $K$ other than $0$, and that $\frac1a=\frac QP$. Why does $Q$ lie in $L$, although the single values need not?
+++ hint
In (a), multiply first the two values that differ in the sign of $\sqrt3$.
+++
(a) The values are $1\pm\sqrt2\pm\sqrt3$. We have $(1+\sqrt2+\sqrt3)(1+\sqrt2-\sqrt3)=(1+\sqrt2)^2-3=2\sqrt2$. The other two are obtained by changing the sign of $\sqrt2$, so their product is $-2\sqrt2$. All four together give $-8$.

(b) The product of the three others is $Q=(1+\sqrt2-\sqrt3)\cdot(-2\sqrt2)=-2\sqrt2-4+2\sqrt6$. So

$$\frac1a=\frac{Q}{-8}=\frac12+\frac{\sqrt2}4-\frac{\sqrt6}4 .$$

(c) Let $m$ be the minimal polynomial of $a$ over $K$, of degree $d$. The values are the roots of $m$ in $\Omega$, each taken $[L:K(a)]$ times, and $m$ is the product of the factors $X-b$ for these $d$ roots $b$. The product of the roots is $\pm m(0)$, which lies in $K$, and $P$ is a power of it. No value is $0$, since embeddings are injective. So $P\ne0$. As $P=aQ$, we get $\frac1a=\frac QP$. And $Q=\frac Pa$ is a quotient of two elements of $L$.
:::
