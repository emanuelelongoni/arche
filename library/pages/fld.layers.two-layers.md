---
id: fld.layers.two-layers
status: draft
reading:
  - id: dev.fld.layers.two-layers.the-hidden-half
    says: Half of a degree is hidden, and yet no single element hides.
  - id: dev.fld.layers.equal-multiplicity.six-three-two
    says: The same split for a single polynomial, seen in its roots.
  - id: dev.fld.layers.no-derivations.a-step-without-length
    says: What one can still see of the hidden layer.
says: |-
  Let $L$ be a finite extension of a field $K$ of characteristic $p>0$, and let $S$ be the set of all elements of $L$ that are separable over $K$. It is a field.

  1. For every $a\in L$ some power $a^{p^k}$ lies in $S$.
  2. Over $S$ there is no choice: each embedding of $S$ over $K$ into a large enough field $\Omega$ has exactly one continuation to $L$. So $L$ has exactly $[S:K]$ embeddings over $K$ into $\Omega$.
  3. The degree $[L:S]$ is a power of $p$.
needs: 'An element is *separable* over $K$ if its minimal polynomial over $K$ has only simple roots. "Large enough" means: over $\Omega$ the minimal polynomials of some generators of $L$ split into factors of degree $1$. In characteristic $0$ one always has $S=L$.'
techniques:
  - name: Take powers until something is visible
    atom: fld.layers.equal-multiplicity
    says: 'The minimal polynomial is $g(X^q)$ with a separable $g$. So $a^q$ is separable.'
  - name: Roots with exponent p are unique
    says: 'In characteristic $p$ we have $x^q-y^q=(x-y)^q$. So two embeddings that agree at $a^q$ agree at $a$.'
  - name: Climb in steps of the degree p
    says: 'Of $a,a^p,a^{p^2},\dots$ the last one outside a field $M$ makes a step of exactly the degree $p$.'
neighbours:
  same:
    items:
      - name: The number of embeddings
        says: '$[S:K]$ is called the *separable degree*, and $[L:S]$ the *inseparable degree*. Their product is $[L:K]$.'
  stronger:
    items:
      - atom: fld.layers.normal-layers
        name: Normal extensions
        says: 'There the hidden layer can also be put below. The elements that the group fixes form a field $P$ with $[P:K]=[L:S]$, and $L$ is Galois over $P$.'
  confused:
    items:
      - atom: fld.layers.false-below
        name: The hidden layer below
        says: 'That $L$ is always separable over the field of the elements with some power $x^{p^k}$ in $K$ is false.'
      - name: Not separable and nothing separable
        says: 'If $L$ is not separable over $K$, many elements outside $K$ may still be separable. In the other extreme $S=K$, and then $L$ is called *purely inseparable*.'
  next:
    items:
      - atom: fld.layers.no-derivations
        name: Derivations
        says: 'They see what embeddings do not see, at least the top step of the hidden layer.'
      - atom: fld.layers.generators
        name: Generators
        says: 'If $L$ is not separable over $K$, the separable layer can be hidden in one of the other generators.'
---

## Six, and only three places

Modulo $2$ let $a^6=t$. The field $K(a)$ over $K=\mathbb{F}_2(t)$ has the degree $6$. But $X^6-t=(X^3-a^3)^2$ has only three different roots. So there are three embeddings, and half of the degree is invisible.

The square $b=a^2$ shows what is visible. It satisfies $b^3=t$, and $X^3-t$ has three simple roots. So $S=K(b)$ has the degree $3$. From $b$ to $a$ it is a square root, and modulo $2$ a square root has only one place.

## The same thing in several places

| $L=K(a)$ | $p$ | $S$ | $[S:K]\cdot[L:S]$ |
| --- | --- | --- | --- |
| $a^6=t$ | $2$ | $K(a^2)$ | $3\cdot2$ |
| $a^6=t$ | $3$ | $K(a^3)$ | $2\cdot3$ |
| $a^6=t$ | $5$ | $L$ | $6\cdot1$ |
| $a^9=t$ | $3$ | $K$ | $1\cdot9$ |
| $a^9+ta^3+t=0$ | $3$ | $K(a^3)$ | $3\cdot3$ |
| $a^4+sa^2+t=0$ | $2$ | $K(a^2)$ | $2\cdot2$ |

:::pause
How does one read off $S$ from the exponents of the minimal polynomial?
+++
Let $q$ be the largest power of $p$ that divides all exponents. Then $S=K(a^q)$. For $a^q$ is separable, and over $K(a^q)$ the element $a$ is a $q$th root. If there were a separable element outside $K(a^q)$, there would be more embeddings than different roots.
:::

::drills split

## What one can do with it

One can count embeddings without calculating roots. And one can show that something is separable by counting degrees.

:::claim coprime | A degree that p does not divide
Let $[L:K]$ not be divisible by $p$. Then $L$ is separable over $K$.
+++
$[L:S]$ is a power of $p$ and divides $[L:K]$. So it is $1$, and $L=S$.
:::

:::claim tower | Separable degrees multiply
Let $M$ be a field between $K$ and $L$. Write $[L:K]_s$ for the degree over $K$ of the field of the separable elements of $L$. Then $[L:K]_s=[L:M]_s\cdot[M:K]_s$.
+++
Let $\Omega$ be a field over which the minimal polynomials over $K$ of generators of $L$ split. Each of the $[M:K]_s$ embeddings of $M$ over $K$ into $\Omega$ makes $\Omega$ [an extension of $M$][^image]. There the minimal polynomials over $M$ split as well, since they are factors of those over $K$. So by the theorem, for $L$ over $M$, each has exactly $[L:M]_s$ continuations to $L$. Counting all embeddings of $L$ over $K$ in this way gives the product.
:::

[^image]: One lets $M$ act on $\Omega$ through its embedding. The factors of a polynomial over $K$ stay factors, because the coefficients in $K$ do not move.

:::pause no
"If $L$ is not separable over $K$, then $L$ contains a $p$th root of an element of $K$ that is not in $K$." Is this so?
+++
No. For $a^4+sa^2+t=0$ over $\mathbb{F}_2(s,t)$ there is no such element, although $[L:S]=2$. The theorem gives $p$th roots of elements of $S$, and not of $K$.
:::

::drills use

## How the proof goes

*A power is visible.* The minimal polynomial of $a$ is $g(X^{q})$, where $q$ is a power of $p$ and $g$ has only simple roots. So $a^q\in S$.

*No choice.* If two embeddings agree on $S$, they agree at $a^q$, so also at $a$. That a continuation exists one sees as always, by sending one generator after the other to a root.

*The number.* $S$ is separable, so it has exactly $[S:K]$ embeddings.

*The degree above.* One climbs from $S$ to $L$ by steps $M(c)$ with $c\notin M$ and $c^p\in M$. Each has the degree $p$.

## Why these conditions?

| What if … | What happens |
| --- | --- |
| the characteristic is $0$ | Then $S=L$, and there is nothing to separate. |
| $L$ is algebraic but not finite | Part 1 stays true, and so does the unique continuation in part 2, if one says "a field over which all minimal polynomials split". The number in part 2 need not be $[S:K]$ if this degree is infinite: an algebraic closure of $\mathbb{F}_p$ has countable degree over $\mathbb{F}_p$, but uncountably many automorphisms. The third part loses its meaning if $[L:S]$ is infinite. |
| one wants the hidden layer first | It works for normal extensions, and in general not. |
| $\Omega$ is too small | There may be fewer embeddings. $\mathbb{F}_p(\sqrt[3]t)$ has only one into itself over $\mathbb{F}_p(t)$ for $p=5$. |

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write simple-hidden proof | Layers of one generator
Let $K$ have characteristic $p$, and let $a$ be algebraic over $K$. Its minimal polynomial is $f=g(X^q)$, with a power $q$ of $p$ and a separable polynomial $g$.

(a) Show that $S=K(a^q)$ is the field of all separable elements of $K(a)$, and find both degrees.

(b) Show that $K(a)=K(a^p)$ if and only if $a$ is separable over $K$.
+++ hint
For (a), compare $[K(a):K(a^q)]$ with the number of different roots of $f$.
+++ hint
For (b), what is the minimal polynomial of $a$ over $K(a^p)$, if $a$ does not lie there?
+++
(a) As $f$ is irreducible, so is $g$, and $g$ is the minimal polynomial of $a^q$. So $a^q\in S$ and $[K(a^q):K]=\deg g$. The polynomial $f=g(X^q)$ has as many different roots as $g$, because each root of $g$ has exactly one $q$th root in a large field. So $K(a)$ has $\deg g$ embeddings, and by the theorem $[S:K]=\deg g$. As $K(a^q)\subseteq S$, the two are equal. And $[K(a):S]=\frac{q\deg g}{\deg g}=q$.

(b) If $a$ is separable over $K$, it is separable over $K(a^p)$ too. Its minimal polynomial over $K(a^p)$ divides $X^p-a^p=(X-a)^p$ and has simple roots, so it is $X-a$, and $a\in K(a^p)$. If $a$ is not separable, then $f=h(X^p)$ for some polynomial $h$, and $a^p$ is a root of $h$. So $[K(a^p):K]\le\deg h=\frac{\deg f}p<[K(a):K]$, and the fields are different.
:::

:::write perfect-below proof | When the small field is perfect
A field $K$ of characteristic $p$ is called perfect if each element is a $p$th power.

(a) Show that every finite extension of a perfect field is separable. You may use that a minimal polynomial has the form $g(X^q)$ with a separable $g$ and a power $q$ of $p$.

(b) Show that a finite extension of a perfect field is perfect.

(c) Let $L$ be a finite extension of $K$ and let $L$ be perfect. Show that $K$ is perfect.
+++ hint
For (c), compare $[L:K]$ with $[L^p:K^p]$.
+++
(a) Let $a\in L$, and let $f=g(X^q)$ be its minimal polynomial over $K$ with a separable $g$. The coefficients of $g$ are $q$th powers, so $f=h^q$ for a polynomial $h$ over $K$. As $f$ is irreducible, $q=1$, and $a$ is separable.

(b) The map $x\mapsto x^p$ is an isomorphism of $L$ with $L^p$ and of $K$ with $K^p=K$. So $[L:K]=[L^p:K^p]=[L^p:K]$. As $L^p\subseteq L$, $L^p=L$.

(c) In the same way $[L:K]=[L^p:K^p]=[L:K^p]=[L:K]\,[K:K^p]$. As the degree is finite, $[K:K^p]=1$.
:::

::problem x.fld.layers.sixth-root
