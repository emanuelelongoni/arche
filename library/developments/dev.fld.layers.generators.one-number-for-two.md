---
id: dev.fld.layers.generators.one-number-for-two
title: How many elements does one need to generate a finite extension?
status: draft
commission: the reading "how-many-generators" of the inquiry "separable" in docs/proposals/levels
mathematics: dev.fld.layers.generators.one-number-for-two/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes:
  - {atom: fld.inseparable.derivations, capability: apply}
  - {atom: fld.galois.primitive, capability: apply}
  - {atom: fld.layers.two-layers, capability: apply}
---

We calculate modulo $3$, with a variable $t$. Adjoin two numbers to the rational functions in $t$: a number $i$ with $i^2=-1$ and a number $b$ with $b^3=t$. The degree is $2\cdot3=6$.

Now throw both away and keep only their sum $\gamma=b+i$. Take the cube:

$$\gamma^3=b^3+i^3=t-i .$$

So $i=t-\gamma^3$, and then $b=\gamma-i$. Both are back. *One* number was enough for two.

:::write guess line
Now let $K=\mathbb{F}_3(s_1,s_2,s_3)$ be the rational functions in three variables modulo $3$. Adjoin cube roots of $s_1,s_2,s_3$ and ten square roots of elements of $K$. How many numbers does one need to generate all of them over $K$? Guess.
:::

## Two cube roots

Let $K=\mathbb{F}_3(s,t)$ with two variables, and let $b^3=s$ and $c^3=t$. Can one pack $b$ and $c$ into one number?

:::pause
Take any element $\gamma$ of $L=K(b,c)$. What is $\gamma^3$? What follows for the degree of $\gamma$?
+++
$\gamma$ is a sum of terms $kb^jc^l$ with $k\in K$. Modulo $3$ the cube is the sum of the cubes $k^3s^jt^l$, and this lies in $K$. So $\gamma$ satisfies the equation $X^3-\gamma^3=0$ and has at most the degree $3$. But [$[L:K]=9$][^degree]. So one number is never enough.
:::

[^degree]: The nine products $b^jc^l$ with $0\le j,l<3$ generate $L$ as a space over $K$. They are linearly independent. For take a relation and multiply it by a common denominator. Then the coefficients are polynomials in $s=b^3$ and $t=c^3$. In the terms for different $(j,l)$ the exponents of $b$ or those of $c$ differ modulo $3$, so nothing can cancel. The same proof works for more variables.

The space $L$ has [nine dimensions][^nine]. The powers of an element outside $K$ span only three of them.

[^nine]: ![nine]
  The nine products of two cube roots are a basis. For $b$ the powers span the lower row. For other elements, such as $b+c$, the three dimensions need not be a part of this grid.

Compare: for a finite extension in characteristic $0$ one element [always suffices][^primitive]. And for $b$ and $i$ it was enough as well. So what is it that counts?

[^primitive]: [When is one element enough to generate an extension?](/read/dev.fld.galois.primitive.three-digits)

:::pause no
"One needs one generator for each layer: one for the separable part and as many as necessary for the hidden part." Is this right?
+++
No. In the opening this gives two, one for $i$ and one for $b$. But one is enough. The separable part can ride along.
:::

:::pause no
"One needs as many as there are generators that are not separable." What does this give for $K(b,\,b+i)$?
+++
Neither $b$ nor $b+i$ is separable, so this gives two. But the field is the same as before, and one is enough. The number of the bad ones in *some* list may be too large. We need a number that belongs to the extension and not to the list.
:::

## Independent over the $p$th powers

Let $L$ be a finite extension of $K$ in characteristic $p$. Let $KL^p$ be the field that $K$ and all $p$th powers of elements of $L$ generate. Everything in it is free, in the following sense. If $y_1,\dots,y_r$ generate $L$ over $K$, they certainly generate it over $KL^p$.

And over $M=KL^p$ things are simple, since all $p$th powers lie in $M$. Each new element makes [a step of the degree $p$][^step], or none at all. So $[L:M]=p^n$, and at least $n$ elements are necessary.

[^step]: If $x\notin M'$ and $x^p\in M'$, then $X^p-x^p=(X-x)^p$ is irreducible over $M'$. [What can move when there is only one embedding?](/read/dev.fld.layers.no-derivations.a-step-without-length)

In such a field there is a notion of independence, as for vectors. Call elements of $L$ *independent over $M$* if none of them lies in the field that the others generate over $M$. For vectors one proves that all bases have the same length by exchanging one vector after the other. Here one can exchange too:

:::atom fld.layers.exchange | Exchange
Let $L$ be a field of characteristic $p>0$, let the subfield $M\subseteq L$ contain all $p$th powers of elements of $L$, and let $T\subseteq L$ and $x,y\in L$. If $y$ lies in $M(T\cup\{x\})$ but not in $M(T)$, then $x$ lies in $M(T\cup\{y\})$.
:::

:::pause
Prove it. Put $M_1=M(T)$. Which degree has $M_1(x)$ over $M_1$, and where does $M_1(y)$ lie?
+++
$x\notin M_1$, since otherwise $y\in M_1$. So $[M_1(x):M_1]=p$. The field $M_1(y)$ lies between $M_1$ and $M_1(x)$ and is not $M_1$. Its degree divides the prime number $p$, so it is $p$, and $M_1(y)=M_1(x)$. So $x\in M_1(y)$.
:::

A prime number leaves no room for anything between. That is the whole reason. In our example modulo $3$ with $M=K(i)$ the elements $b$ and $b+i$ are *not* independent: each lies in the field of the other.

::live fld-layers/packing

::drills independent

## One number for the rest

At least $n$ elements are necessary, where $[L:KL^p]=p^n$. Now the surprising half: *$n$ elements are enough*, if $n\ge1$. It brings together all that we know about the hidden layer.

*First step: the hidden part.* Choose $x_1,\dots,x_n$ that generate $L$ over $M=KL^p$. Let $F=K(x_1,\dots,x_n)$. We do not know whether this is already $L$, for $M$ may contain more than $K$. But we know that $L$ is generated by $F$ and the $p$th powers.

*Second step: repeat.* The $p$th powers of elements of $L$ are built from $p$th powers of elements of $F$ and from $p^2$th powers. So $L$ is also generated by $F$ and the $p^2$th powers. And so on: by $F$ and all $q$th powers, for each power $q$ of $p$.

:::pause
For a large $q$ all $q$th powers have a property that helps us. Which one? What does $L$ look like, then?
+++
For a large $q$ all $q$th powers of elements of $L$ [are separable][^separable] over $K$. So they lie in the field $S$ of the separable elements. So $L$ is generated by $F$ and $S$. And $S=K(\beta)$ for a single $\beta$, by the theorem on one element. So $L=K(x_1,\dots,x_n,\beta)$.
:::

[^separable]: Of each element some power $a^{p^k}$ is separable. As $[L:K]$ is finite, one $k$ serves for a whole basis, and then for all elements. [The hidden half](/read/dev.fld.layers.two-layers.the-hidden-half)

*Third step: hide $\beta$ in $x_1$.* So far these are $n+1$ elements. Now recall the second proof of the theorem on one element: $K(x_1,\beta)=K(x_1+c\beta)$ for all $c\in K$ with finitely many exceptions, and for this *only $\beta$ has to be separable*. So for a suitable $c$ the single element $x_1+c\beta$ replaces both.

:::pause
For the third step one needs infinitely many elements in $K$. Why is $K$ infinite, if $n\ge1$?
+++
A finite field is perfect: all its algebraic extensions are separable. Then $L$ is separable over $K$, so $KL^p=L$ and $n=0$.
:::

:::atom fld.layers.generators | How many elements generate a finite extension
Let $L\ne K$ be a finite extension of $K$ in characteristic $p>0$, and let $p^n=[L:KL^p]$. Then $n$ is the dimension over $L$ of the space of the derivations of $L$ over $K$. The least number of elements that generate $L$ over $K$ is $\max(1,n)$.
:::

So the separable part costs *nothing*, if a hidden part is there. In this case the number of generators is a number of directions: into how many independent directions can the elements of $L$ move, by infinitely small amounts?

One understands from this why one element cannot generate the field of two cube roots. A derivation over $K$ is known if one knows its value at the generators. With one generator $\gamma$ there is at most one direction, $D(\gamma)=1$, and its multiples. But $b$ and $c$ can move independently of each other.

:::pause
Answer the question at the beginning: cube roots of three independent variables $s_1,s_2,s_3$, and ten square roots of elements of $K=\mathbb{F}_3(s_1,s_2,s_3)$. Find $KL^3$ and its degree below $L$.
+++
Let $R$ be the field that the square roots generate over $K$. The cube of a square root $r$ of $d$ is $dr$, so $KL^3$ contains $R$. The cubes of the cube roots lie in $K$. So $KL^3=R$. The degree of $R$ over $K$ is a power of $2$. The three cube roots alone generate a field of the degree $27$ over $K$, for the same reason as the two at the beginning. So $27$ divides $[L:K]=[L:R][R:K]$. So $27$ divides $[L:R]$, and this is at most $27$. So $n=3$. Three numbers are necessary and sufficient, and the ten square roots cost nothing.
:::

::drills count

## Two words that are alike

The exchange works for vectors, for elements over the $p$th powers, and once more for [*free parameters*][^free]. In all these cases all bases have the same number of elements. This number is the dimension of the space, the $n$ of this page, and the number of parameters. One can study [the exchange itself][^matroid] and forget what the elements are.

[^free]: Fix a field $K$. Elements $x_1,\dots,x_r$ of a larger field are free parameters over $K$ if they satisfy *together* no polynomial equation over $K$ except $0=0$. So $t$ and $t^2$ are not. In the exchange one says "algebraic over the field" in the place of "in the field": if $y$ is algebraic over $K(T\cup\{x\})$ but not over $K(T)$, then $x$ is algebraic over $K(T\cup\{y\})$. A basis is a family of free parameters to which one can add no further element. This says that the larger field is algebraic over the field that $K$ and the family generate. (Such a [transcendence basis](/atom/fld.transcendental.system) may be infinite: a set is free if each finite part of it is.) [All bases have the same size](/atom/fld.transcendental.basis), and the reason is [the exchange](/atom/fld.indets.exchange).

[^matroid]: A finite set with a notion of independence is called a *matroid* if the empty set is independent, each part of an independent set is independent, and this holds: if $I$ and $J$ are independent and $J$ has more elements, one can add some element of $J$ that is not in $I$ to $I$, and the result is independent.

:::recall guess
This was your guess about thirteen roots. What had you counted?
:::

:::write whole-proof proof | At least so many, with nothing in front of you
Let $K$ be a field of characteristic $p>0$, and let $L=K(x_1,\dots,x_m)$ with $x_i^p\in K$ for all $i$ and $[L:K]=p^m$, $m\ge1$. Prove that $L$ is not generated over $K$ by fewer than $m$ elements.
+++ hint
What is the $p$th power of an arbitrary element of $L$?
+++
*All $p$th powers lie in $K$.* Each element of $L$ is a sum of terms $k\,x_1^{j_1}\cdots x_m^{j_m}$ with $k\in K$, because the $x_i$ are algebraic. In characteristic $p$ the $p$th power of a sum is the sum of the $p$th powers. And $\left(kx_1^{j_1}\cdots x_m^{j_m}\right)^p=k^p(x_1^p)^{j_1}\cdots(x_m^p)^{j_m}\in K$.

*Each generator makes at most a step of degree $p$.* Let $L=K(y_1,\dots,y_r)$. Put $K_0=K$ and $K_i=K_{i-1}(y_i)$. The element $y_i$ is a root of $X^p-y_i^p$, and this has coefficients in $K\subseteq K_{i-1}$. So $[K_i:K_{i-1}]\le p$.

By multiplying the degrees we get $p^m=[L:K]\le p^r$. So $r\ge m$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- In characteristic $p$ a finite extension $L\ne K$ needs as many generators as it has independent infinitely small directions, if there are any. If there is none, it needs one generator.
- The number of directions is $n$ with $[L:KL^p]=p^n$. It does not depend on a list of generators. For $L\ne K$ one needs $\max(1,n)$ generators.
- Independence over the $p$th powers behaves as for vectors, because a step of a prime degree leaves no room between.
- If $n\ge1$, the separable part can be hidden in one of the other generators, and it costs nothing. If $n=0$, everything is separable, and one generator is enough.
- When you count generators, look for a number that belongs to the extension of $K$ and not to the list. The same field may need another number over another small field.
:::

## Problems

::problem x.fld.layers.exactly-m

:::write pack-it proof | Pack and unpack
Let $K=\mathbb{F}_3(t)$, $b^3=t$, and let $r$ be a square root of an element $d\in K$ that is not a square in $K$.

(a) Show that $\gamma=b+cr$ generates $K(b,r)$ for *every* $c\in K$ with $c\ne0$. Give formulas for $r$ and $b$.

(b) Does $br$ generate the same field?

(c) Does $b+r$ still generate everything, if $b$ is a ninth root of $t$, so $b^9=t$?
+++ hint
Take cubes, or ninth powers. $r^3=dr$.
+++
(a) $\gamma^3=t+c^3r^3=t+c^3d\,r$. As $c\ne0$ and $d\ne0$, $r=\frac{\gamma^3-t}{c^3d}$, and $b=\gamma-cr$.

(b) Yes. $(br)^3=t\,d\,r$, so $r=\frac{(br)^3}{td}$, and $b=\frac{br}r$.

(c) Yes. $\gamma^9=t+r^9$ and $r^9=d^4r$. So $r=\frac{\gamma^9-t}{d^4}$ and $b=\gamma-r$.
:::

:::write chain-of-numbers proof | Fields in between need not be simpler
Let $K$ be a field of characteristic $p$ and $L$ a finite extension that needs exactly $n\geq1$ generators, where $L$ is not separable over $K$.

(a) Suppose that all $p$th powers of elements of $L$ lie in $K$. Show that a field $M$ between $K$ and $L$ needs at most $n$ generators.

(b) Show for such $L$ that for every $r$ with $0\le r\le n$ there is a field between that has the degree $p^r$ over $K$.

(c) Let $n\ge2$ in the situation of (a). Show that there are infinitely many fields between $K$ and $L$.
+++ hint
For (c), use the theorem on finitely many fields.
+++
(a) Here $KL^p=K$, so $[L:K]=p^n$. The $p$th powers of elements of $M$ lie in $K$ as well, so $KM^p=K$ and $[M:K]=p^m$. As $M\subseteq L$, $m\le n$. By the theorem $M$ needs $\max(1,m)\le n$ generators, or none if $M=K$.

(b) Choose $x_1,\dots,x_n$ as in the theorem on derivations. The field $K(x_1,\dots,x_r)$ has the degree $p^r$.

(c) $L$ is not generated by one element, as $n\ge2$. A finite extension with only finitely many fields in between is generated by one element. So there are infinitely many.
:::
