---
id: dev.fld.layers.no-derivations.a-step-without-length
title: What can move when there is only one embedding?
status: draft
commission: the reading "what-replaces-symmetry-when-there" of the inquiry "separable" in docs/proposals/levels
mathematics: dev.fld.layers.no-derivations.a-step-without-length/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes:
  - {atom: fld.layers.two-layers, capability: apply}
  - {atom: fld.extensions.one-element, capability: apply}
  - {atom: fld.extensions.product-basis, capability: recall}
---

We calculate modulo $3$, with a variable $x$. Hold only the cube $x^3$ fast. Where could $x$ go, if its cube must stay the same?

Nowhere. Let $y^3=x^3$ in some larger field. Then $(y-x)^3=y^3-x^3=0$, because $3$ is $0$. So $y=x$. In other words: the field of the rational functions in $x$ has only one embedding over the field of the rational functions in $x^3$. Every element is nailed to its place.

Now allow one more number $\varepsilon$. It is not $0$, but its square is: $\varepsilon^2=0$. Then

$$(x+\varepsilon)^3=x^3+3x^2\varepsilon+3x\varepsilon^2+\varepsilon^3=x^3 .$$

So $x$ *can* move after all: to $x+\varepsilon$, by an amount that is so small that its square is $0$.

:::write guess line
If $x$ moves to $x+\varepsilon$, then $x^2$ moves to $x^2+2x\varepsilon$. Where does $\frac1{1+x}$ go? Guess or calculate.
:::

## Numbers with a small part

Let $L$ be a field. We calculate with expressions $a+b\varepsilon$, where $a,b\in L$ and $\varepsilon^2=0$. A sum is taken term by term, and

$$(a+b\varepsilon)(c+d\varepsilon)=ac+(ad+bc)\varepsilon .$$

This is [a ring and not a field][^ring], since $\varepsilon\cdot\varepsilon=0$. And this is just what we want. In a field a cube is $0$ only for $0$. So in our example $y^3=x^3$ gives $(y-x)^3=0$ and $y=x$, and $x$ cannot move.

[^ring]: One can divide by $a+b\varepsilon$ if $a\ne0$: $\frac1{a+b\varepsilon}=\frac1a-\frac b{a^2}\varepsilon$. Multiply out to check it.

:::pause
Calculate $\frac1{1+x+\varepsilon}$. What stands at $\varepsilon$?
+++
$\frac1{1+x}-\frac1{(1+x)^2}\varepsilon$. At $\varepsilon$ stands the derivative of $\frac1{1+x}$. No limit was taken, and we are calculating modulo $3$.
:::

Let us look at this in general. Suppose that every element $a$ of $L$ moves to $a+D(a)\varepsilon$, where $D$ is some map from $L$ to $L$. Which maps $D$ are allowed, if the motion is to respect sums and products, as an embedding does?

For sums it must be $D(a+b)=D(a)+D(b)$. For products we compare
$$(a+D(a)\varepsilon)(b+D(b)\varepsilon)=ab+\bigl(D(a)b+aD(b)\bigr)\varepsilon$$
with $ab+D(ab)\varepsilon$. So it must be $D(ab)=D(a)b+aD(b)$. This is [the product rule][^product], and it stands here for a reason that has nothing to do with slopes.

[^product]: For functions of a real variable it comes from limits. [How does one calculate with slopes, and what do they force?](/read/dev.ana.deriv.mean-value.two-cameras)

:::atom fld.layers.first-order | Derivations are maps infinitely near the identity
Let $L$ be a field and $M$ a subfield. A map $D\colon L\to L$ is called a *derivation of $L$ over $M$* if it is linear over $M$ and $D(ab)=D(a)b+aD(b)$.

(a) The map $a\mapsto a+D(a)\varepsilon$ respects sums and products and keeps the elements of $M$ in place if and only if $D$ is a derivation of $L$ over $M$.

(b) If $a$ is separable over $M$, then $D(a)=0$ for every derivation of $L$ over $M$.
:::

Part (b) is the first surprise. Let $f$ be the minimal polynomial of $a$. From $f(a)=0$ and the product rule we get [$0=D(f(a))=f'(a)D(a)$][^chain]. For a separable $a$ we have $f'(a)\ne0$, so $D(a)=0$.

[^chain]: From $D(1)=D(1\cdot1)=2D(1)$ we get $D(1)=0$. For $i\ge1$ the product rule gives $D(a^i)=ia^{i-1}D(a)$, step by step. And $D$ is linear over $M$, where the coefficients of $f$ lie.

:::pause
Test this for $\sqrt[3]2$ over the rational numbers. An embedding may send it to two other places in the complex numbers. By which amount $u\varepsilon$ may it move?
+++
$(\sqrt[3]2+u\varepsilon)^3=2+3\sqrt[3]4\,u\varepsilon$. This is $2$ only for $u=0$. So $\sqrt[3]2$ can jump far, but it cannot move by an infinitely small amount. For $x$ over the field of $x^3$ modulo $3$ it is exactly the other way round.
:::

[Jumps and small steps][^jumps]: the embeddings see the one, the derivations the other.

[^jumps]: ![jumps]
  On the left the three places of $\sqrt[3]2$, and jumps between them. On the right a single place, and a step that has a direction, but no end.

::drills steps

## How many directions are there?

Let now $L$ be a field of characteristic $p>0$. We assume that *all* $p$th powers of elements of $L$ lie in $M$, and that $[L:M]$ is finite. Then no embedding over $M$ moves anything. Which derivations are there?

Begin with $L=M(x)$ and $x\notin M$. The minimal polynomial of $x$ is $X^p-x^p$, and the degree is $p$. So every element is $g(x)$ with a polynomial $g$ over $M$. If $D(x)=y$, then the rules give $D(g(x))=g'(x)\,y$. So $D$ is known if one knows $y$. But may $y$ be *any* element?

:::pause
One must check that the rule $D(g(x))=g'(x)y$ is not a contradiction in itself: if $g(x)=h(x)$, then $g'(x)=h'(x)$ must hold. Do this.
+++
If $g(x)=h(x)$, then $g-h$ is a multiple of the minimal polynomial: $g=h+(X^p-x^p)u$. The derivative of $X^p-x^p$ is $pX^{p-1}=0$. So $g'=h'+(X^p-x^p)u'$, and at $x$ the last term is $0$.
:::

So everything hangs on the derivative of $X^p-x^p$ being $0$. It is the same fact that has destroyed the separability. *What nails the element to its place for the embeddings sets it free for the derivations.*

If one element is not enough to generate $L$, one adjoins several, one after the other: $x_1$ from outside $M$, then $x_2$ from outside $M(x_1)$, and so on. Each step has the degree $p$. The $p^n$ products $x_1^{k_1}\cdots x_n^{k_n}$ with exponents $k_i<p$ form a basis of $L$ over $M$.

:::atom fld.inseparable.derivations | As many directions as steps
Let $L$ be a field of characteristic $p>0$. Let all $p$th powers of elements of $L$ lie in the subfield $M$, and let $[L:M]$ be finite.

(a) Then $[L:M]=p^n$, and there are $x_1,\dots,x_n\in L$ such that the products $x_1^{k_1}\cdots x_n^{k_n}$ with $0\le k_i<p$ are a basis of $L$ over $M$.

(b) For arbitrary $y_1,\dots,y_n\in L$ there is exactly one derivation $D$ of $L$ over $M$ with $D(x_i)=y_i$ for all $i$. So the derivations form [a vector space over $L$][^space] of the dimension $n$.

(c) The elements that all these derivations send to $0$ are exactly the elements of $M$.
:::

[^space]: One can multiply a derivation by an element of the *large* field: $(aD)(x)=a\,D(x)$ satisfies the product rule again.

:::pause
Prove (c) with the help of (b). Let $x\in L$ lie outside $M$. Find a derivation that moves it.
+++
Begin the choice of the generators with $x_1=x$. This is allowed, as $x\notin M$. Then by (b) there is a derivation with $D(x)=1$.
:::

So under this assumption every element outside $M$ can be moved. The embeddings saw nothing at all. The derivations see everything.

## A Taylor formula that ends

Modulo $3$ again, every rational function $f$ in $x$ can be written in exactly one way as

$$f=u+vx+wx^2,$$

where $u,v,w$ are rational functions in $x^3$. For the powers $1,x,x^2$ [are a basis][^variables]. How does one find $u,v,w$? By differentiating! The functions of $x^3$ behave like constants, since the derivative of $x^3$ is $3x^2=0$. So

$$f'=v+2wx,\qquad f''=2w .$$

Modulo $3$ one gets from this $w=-f''$, then $v=f'-2wx$, and at last $u$.

[^variables]: The same proof works for each prime $p$ and any number of variables $x_1,\dots,x_d$. Let $M=\mathbb{F}_p(x_1^p,\dots,x_d^p)$. The $p^d$ products $x_1^{k_1}\cdots x_d^{k_d}$ with $0\le k_i<p$ are linearly independent over $M$. For in a relation one can multiply by a common denominator, and then the coefficients are polynomials in the $x_i^p$. The terms that belong to different products have different exponents modulo $p$, so nothing cancels, and all coefficients are $0$. And the degree of $\mathbb{F}_p(x_1,\dots,x_d)$ over $M$ is at most $p^d$, since each $x_i$ is a root of $X^p-x_i^p$. So the products are a basis. In particular one can take $x_1,\dots,x_d$ as the generators in the statement on derivations, and their values are free.

::live fld-layers/taylor

:::pause
Take $f=x^7+x^5+2x^3+x$. Calculate $f'$ and $f''$ modulo $3$, and find $u,v,w$.
+++
$f'=x^6+2x^4+1$ and $f''=2x^3$. So $w=x^3$, $v=f'-2x^4=x^6+1$ and $u=f-vx-wx^2=2x^3$. All three are functions of $x^3$.
:::

::drills coordinates

## Do the derivations see everything?

Let now $L$ be any finite extension of $K$ in characteristic $p$. A derivation over $K$ sends every $p$th power to $0$, because $D(x^p)=px^{p-1}D(x)=0$. So it vanishes on the whole field $KL^p$ that $K$ and all $p$th powers generate. And over $M=KL^p$ we know all derivations. So: *there is a derivation other than $0$ exactly if $KL^p\ne L$*.

:::pause no
"So the derivations see exactly what the embeddings do not see." Test it with $K=\mathbb{F}_p(t)$ and $L=K(a)$, where $a^{p^2}=t$. What do the derivations do with $a^p$? Is the sentence right?
+++
They send it to $0$, as every $p$th power. But $a^p$ is not separable over $K$ either. It is a root of $X^p-t$, and this polynomial is irreducible over $K$ by Eisenstein's criterion with $t$. So $a^p$ does not lie in $K$, and it is its own only conjugate. So the derivations miss it. They see only the *top step* of the hidden layer.
:::

But this one step is enough for a test. For if there is a hidden layer, it has a top step.

:::atom fld.layers.no-derivations | Separable means that nothing moves infinitely little
Let $L$ be a finite extension of a field $K$ of characteristic $p>0$. The following say the same:

1. $L$ is separable over $K$.
2. The only derivation of $L$ over $K$ is $0$.
3. $KL^p=L$.
:::

That 1 implies 2 we have seen, and that 2 implies 3 as well. From 3 back to 1 one repeats the equation. If $L=KL^p$, then the $p$th powers are themselves made of elements of $K$ and of $p^2$th powers. So $L=KL^{p^2}$, and so on: $L=KL^q$ for every power $q$ of $p$. But for a large $q$ [all $q$th powers are separable][^qth]. So $L$ is generated by separable elements.

[^qth]: For each element of a basis some power $a^{p^k}$ lies in the field $S$ of the separable elements. Take the largest $k$ that occurs. The $q$th power of a sum is the sum of the $q$th powers. [Can one separate the part of an extension that the embeddings do not see?](/read/dev.fld.layers.two-layers.the-hidden-half)

:::pause yes
Let $K=\mathbb{F}_3(t)$ and $L=K(b,i)$ with $b^3=t$ and $i^2=-1$. Does the third condition show that $L$ is *not* separable over $K$? Calculate $KL^3$.
+++
Yes. 
$KL^3$ is generated by $K$, $b^3=t$ and $i^3=-i$. So it is $K(i)$. In $K$ there is no square root of $-1$. Suppose that $\left(\frac uv\right)^2=-1$ with polynomials $u$ and $v\ne0$. Then $u^2=-v^2$, so $u\ne0$ too. Modulo $3$ the leading coefficient of $u^2$ is $1$ and the one of $-v^2$ is $-1$, a contradiction. So $K(i)=\mathbb{F}_9(t)$ has the degree $2$. Over it $X^3-t$ is irreducible by Eisenstein with $t$, so $L$ has the degree $6$, and $K(i)\ne L$. So $L$ is not separable over $K$. And over $K(i)$ the derivation with $D(b)=1$ moves $b$.
:::

In characteristic $0$ there is nothing to be seen here. Every finite extension $L$ of $K$ is separable, and by part (b) of the first statement every derivation of $L$ over $K$ is $0$. But if one adjoins a *variable*, there are derivations in characteristic $0$ too. The usual derivative of rational functions is one.

::drills test

:::recall guess
This was your answer for $\frac1{1+x}$. Where do you see the derivative in it?
:::

:::write whole-proof proof | One element that can move, with nothing in front of you
Let $K(a)$ be a finite extension of $K$, and let $f$ be the minimal polynomial of $a$. Prove: there is a derivation $D\ne0$ of $K(a)$ over $K$ if and only if $f'=0$.
+++ hint
For one direction apply $D$ to $f(a)=0$. For the other define $D(g(a))=g'(a)$.
+++ hint
In the first direction: why is $f'(a)\ne0$ if $f'\ne0$?
+++
*Let $f'\ne0$.* The degree of $f'$ is smaller than that of $f$, and $f$ is the polynomial of the smallest degree with the root $a$. So $f'(a)\ne0$. Let $D$ be a derivation over $K$. From $D(1)=2D(1)$ we get $D(1)=0$, and by the product rule $D(a^i)=ia^{i-1}D(a)$ for $i\ge1$. So $0=D(f(a))=f'(a)D(a)$, and $D(a)=0$. Every element is a polynomial in $a$ over $K$, so $D=0$.

*Let $f'=0$.* Every element of $K(a)$ is $g(a)$ with $g\in K[X]$. We put $D(g(a))=g'(a)$. This is well defined: if $g(a)=h(a)$, then $g=h+fu$, and $g'=h'+f'u+fu'=h'+fu'$. So $g'(a)=h'(a)$. The map $D$ is linear over $K$ and satisfies the product rule, since this is true for polynomials. And $D(a)=1\ne0$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- With a number $\varepsilon$ whose square is $0$ one can move an element that no embedding moves.
- A motion $a\mapsto a+D(a)\varepsilon$ respects sums and products exactly if $D$ respects sums and satisfies the product rule.
- We speak of motions that keep the elements of $K$. A separable element $a$ outside $K$ can jump to other places in an algebraic closure, but in $K(a)$ it cannot move by a small step. Let $K$ have characteristic $p>0$, and let $a\notin K$ but $a^p\in K$. Then it is the other way round. Whether the small step is possible depends on whether the derivative of the minimal polynomial is $0$.
- Let $L$ be a finite extension of $M$ in characteristic $p$, and let all $p$th powers of elements of $L$ lie in $M$. If $[L:M]=p^n$, the derivations of $L$ over $M$ have $n$ independent directions.
- A finite extension $L$ of $K$ is separable exactly if every derivation of $L$ *over $K$* is $0$. The derivations see only the top step of the hidden layer.
:::

## Problems

::problem x.fld.layers.derivations-of-one-root

:::write logarithm proof | When is a logarithmic derivative zero, and what is no derivative?
Let $L=\mathbb{F}_p(x)$, and let $f\mapsto f'$ be the usual derivative.

(a) Show that $f'=0$ exactly if $f$ is a rational function in $x^p$. Is $f$ then a $p$th power?

(b) For $f\ne0$ let $\ell(f)=\frac{f'}f$. Show that $\ell(fg)=\ell(f)+\ell(g)$, and find all $f$ with $\ell(f)=0$.

(c) Show that $\frac1x$ is not the derivative of any $f\in L$, and that neither is $x^{p-1}$.
+++ hint
In (c), write $f=\sum_{i<p}c_ix^i$ with functions $c_i$ of $x^p$.
+++
(a) The powers $1,x,\dots,x^{p-1}$ are a basis of $L$ over $M=\mathbb{F}_p(x^p)$, by the note at the Taylor formula. For $f=\sum c_ix^i$ with $c_i\in M$ we get $f'=\sum_{i\ge1}ic_ix^{i-1}$. As $1\le i<p$ is not $0$ modulo $p$, this is $0$ only if $c_i=0$ for all $i\ge1$. So $f=c_0\in M$. It is a $p$th power: $c^p=c$ for the coefficients $c\in\mathbb{F}_p$, so $h(x^p)=h(x)^p$ for polynomials $h$, and then for quotients.

(b) $\frac{(fg)'}{fg}=\frac{f'g+fg'}{fg}=\ell(f)+\ell(g)$. And $\ell(f)=0$ says $f'=0$. So these are the $p$th powers other than $0$.

(c) In the formula for $f'$ only the powers $x^0,\dots,x^{p-2}$ occur, with coefficients in $M$. But $x^{p-1}$ is the missing basis element, and $\frac1x=\frac1{x^p}\,x^{p-1}$ is a multiple of it by an element of $M$. So neither is a derivative.
:::

:::write iterate proof | Derivatives that end
Let $D$ be a derivation of a field $L$ of characteristic $p$ over a subfield $M$.

(a) Show that $D^n(ab)=\sum_{k=0}^n\binom nkD^k(a)D^{n-k}(b)$ for all $n\ge1$, where $D^k$ means that $D$ is applied $k$ times.

(b) Show that $D^p$ is a derivation again.

(c) What is $D^p$ for the usual derivative on $\mathbb{F}_p(x)$? And for the derivation $E$ with $E(x)=x$?
+++ hint
For (b), which binomial coefficients $\binom pk$ are not $0$ modulo $p$?
+++
(a) By induction on $n$. For $n=1$ it is the product rule. Apply $D$ to the formula for $n$. The term with $D^k(a)D^{n+1-k}(b)$ gets the coefficient $\binom nk+\binom n{k-1}=\binom{n+1}k$.

(b) For $0<k<p$ the number $\binom pk$ is divisible by $p$. So $D^p(ab)=aD^p(b)+D^p(a)b$. And $D^p$ is linear over $M$.

(c) A derivation over $\mathbb{F}_p$ of $\mathbb{F}_p(x)$ is determined by its value at $x$. For the usual derivative $D(x)=1$ and $D^2(x)=0$, so $D^p(x)=0$ and $D^p=0$. For $E$ we have $E^p(x)=x=E(x)$, so $E^p=E$.
:::
