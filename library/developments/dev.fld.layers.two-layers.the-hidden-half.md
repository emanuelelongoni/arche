---
id: dev.fld.layers.two-layers.the-hidden-half
title: Can one separate the part of an extension that the embeddings do not see?
status: draft
commission: the reading "two-layers" of the inquiry "separable" in docs/proposals/levels
mathematics: dev.fld.layers.two-layers.the-hidden-half/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes:
  - {atom: fld.layers.equal-multiplicity, capability: apply}
  - {atom: fld.embeddings.count, capability: apply}
  - {atom: fld.embeddings.normal, capability: recall}
---

We calculate modulo $2$. Let $t$ be a variable, and let $a$ be a root of $X^6-t$ over the rational functions in $t$. The field of $a$ has the degree $6$. But it has only *three* embeddings, because the polynomial has only three different roots. ([How we count][^count] is said in the note.)

[^count]: Let $L$ be a finite extension of $K$. If nothing else is said, we count the embeddings of $L$ *over $K$*, that is, those that keep the elements of $K$. And they go into an algebraic closure of $K$ that contains $L$. In this field every polynomial of positive degree has a root.

Something hides from the embeddings. The culprit is easily found. The element $a^3$ is a square root of $t$, and it is new. Usually a new square root has two places to go to, plus and minus. But modulo $2$ we have $-a^3=a^3$. So there is only one place, and half of the degree is invisible.

Now take two variables $s$ and $t$ and [a root $a$][^irreducible] of

$$X^4+sX^2+t .$$

[^irreducible]: The polynomial has the degree $1$ in $t$ with the coefficient $1$, so it is irreducible. In what follows $K$ is the field of the rational functions in $s$ and $t$ modulo $2$.

The field $K(a)$ has the degree $4$ and only two embeddings. Again half of the degree is hidden. So again there should be a new square root of an element of the small field.

:::write guess line
Is there an element of $K(a)$ that is a new square root of an element of $K$? Which one? Try $a$, $a^2$, $a^3$ and some sums. Write down what you find, or what you suspect.
:::

## What can be seen

Let us first collect what the embeddings do see. Let $L$ be a finite extension of a field $K$ of characteristic $p$. The elements of $L$ that are *separable* over $K$, so those whose minimal polynomial has only simple roots, form [a field][^field] $S$, the *separable closure* of $K$ in $L$. This field is seen completely: a finite separable extension has as many embeddings as its degree.

[^field]: If $a$ and $b$ are separable, then so is every element of $K(a,b)$. [When can two roots of an irreducible polynomial coincide?](/read/dev.fld.embeddings.perfect.roots-coincide)

And the rest? Let $a$ be any element of $L$, with the minimal polynomial $f$. We know that $f(X)=g(X^q)$, where $q$ is a power of $p$ and $g$ is irreducible with [simple roots only][^multiplicity]. So $a^q$ is a root of $g$.

[^multiplicity]: [How often can a root of an irreducible polynomial be repeated?](/read/dev.fld.layers.equal-multiplicity.six-three-two)

:::pause
What does this say about $a^q$? In which field does it lie?
+++
It is separable, so $a^q\in S$. So of every element of $L$ some power with the exponent $1,p,p^2,\dots$ lies in the visible field.
:::

Now follow an embedding $\sigma$ of $S$ into a large field $\Omega$. How many ways are there to continue it to $L$?

:::pause
Suppose that $\sigma$ and $\tau$ are embeddings of $L$ that agree on $S$. Show that they agree on every $a\in L$.
+++
Let $a^q\in S$. Then $\sigma(a)^q=\sigma(a^q)=\tau(a^q)=\tau(a)^q$. In characteristic $p$ it follows that $(\sigma(a)-\tau(a))^q=0$, and so $\sigma(a)=\tau(a)$.
:::

So over $S$ there is *no choice at all*, however large the degree is. And [one can always continue][^continue], if $\Omega$ is large enough. The field $S$ is the last one that the embeddings see.

[^continue]: Suppose that the minimal polynomials of some generators of $L$ are products of factors of degree $1$ over $\Omega$. Then every embedding of $S$ over $K$ can be continued to $L$. And $S$ itself has all its $[S:K]$ embeddings into $\Omega$: the roots of these polynomials generate a field $N\subseteq\Omega$ that is normal over $K$. $L$ can be embedded in it, so the minimal polynomial of each element of $S$ has a root in $N$ and therefore all its roots. [The proof in full](/atom/fld.layers.two-layers.proof)

:::atom fld.layers.two-layers | A visible layer and a layer without choice
Let $L$ be a finite extension of a field $K$ of characteristic $p>0$, and let $S$ be the field of the elements that are separable over $K$.

(a) For every $a\in L$ some power $a^{p^k}$ lies in $S$.

(b) Let $\Omega$ be an extension of $K$ over which the minimal polynomials of some generators of $L$ split into factors of degree $1$. Then each embedding of $S$ into $\Omega$ over $K$ has exactly one continuation to $L$. So $L$ has exactly $[S:K]$ embeddings into $\Omega$ over $K$.

(c) The degree $[L:S]$ is a power of $p$.
:::

For part (c) one climbs from $S$ to $L$ by steps of the degree $p$. If $M$ is a field between $S$ and $L$ and $a\in L$ does not lie in $M$, take its powers $a,a^p,a^{p^2},\dots$ The last one that is not in $M$ is an element $c$ with $c^p\in M$. Its minimal polynomial over $M$ divides $X^p-c^p=(X-c)^p$, and [it is this polynomial][^step].

[^step]: If it were $(X-c)^j$ with $j<p$, the coefficient $-jc$ would lie in $M$. As $j$ is invertible modulo $p$, $c$ would lie in $M$.

*Finding $S$ is easy if $L=K(a)$.* Write the minimal polynomial as $g(X^q)$, where $q$ is the largest *power of $p$* that divides all its exponents. Then $S=K(a^q)$. For $K(a^q)\subseteq S$ has the degree $\deg g$, and $[S:K]$ is the number of embeddings, so the number of different roots of $g(X^q)$. This is $\deg g$ too. For $X^6-t$ modulo $2$ we have $q=2$ and $S=K(a^2)$, of the degree $3$. For $X^4+sX^2+t$ we have $q=2$ again, and $a^2$ is a root of $Y^2+sY+t$. Its derivative is $s\ne0$. So $S=K(a^2)$ has the degree $2$.

::live fld-layers/powers

::drills layers

## Turn it over

So the hidden part lies *on top*, above $S$. Can one also put it *at the bottom*?

Let $P$ be the set of all $x\in L$ for which some power $x^{p^k}$ lies already in the small field $K$. These are the elements that [every embedding of $L$ over $K$ leaves in its place][^place]. They are called *purely inseparable* over $K$. They form a field too. It is natural to expect that $P$ takes the hidden part, and that above $P$ everything is separable. [The tower would only be turned over][^towers].

[^place]: We mean the embeddings into an algebraic closure that contains $L$. It is not enough to look at the automorphisms of $L$. If $x^{p^k}\in K$, then $x$ and its image have the same power, so they are equal. Conversely let every embedding keep $x$. Each root of the minimal polynomial of $x$ is the image of $x$ under an embedding of $K(x)$, and this can be continued to $L$. So $x$ is the only root. All roots are repeated equally often, a power of $p$ times. So the minimal polynomial is $(X-x)^{p^k}=X^{p^k}-x^{p^k}$, and $x^{p^k}\in K$.

[^towers]: ![towers]
  On the left the visible layer below and the hidden one on top. This always exists. On the right the attempt to exchange the layers.

For $X^6-t$ modulo $2$ this is right. The field $K(a^3)$ has the degree $2$ and lies in $P$, since $(a^3)^2=t$. Over it $a$ is a root of $X^3-a^3$, a separable polynomial. So $K(a^3)$ is [all of $P$][^all].

[^all]: Let $E$ be a field with $K\subseteq E\subseteq P$ over which $L$ is separable. Let $x\in P$, say $x^{p^k}\in K$. Then the minimal polynomial of $x$ over $E$ divides $X^{p^k}-x^{p^k}=(X-x)^{p^k}$, and it has only simple roots. So it is $X-x$, and $x\in E$.

And now the second example. Have you found a new square root of an element of $K$? Suppose that there is one: $b\in L$ with $b\notin K$ and $b^2\in K$. Then $K(b)$ has the degree $2$, and $a$ satisfies a quadratic equation over it,

$$a^2+s'a+t'=0,\qquad s',t'\in K(b) .$$

:::pause
Square this equation. Note that the square of every element $u+vb$ of $K(b)$ lies in $K$. Compare with the equation that you know.
+++
$a^4+s'^2a^2+t'^2=0$, and $s'^2,t'^2\in K$. So this is an equation of the degree $4$ over $K$ with leading coefficient $1$. The minimal polynomial of $a$ is the only one of this kind. So $s'^2=s$ and $t'^2=t$. The field $K(b)$ contains a square root of $s$ *and* a square root of $t$.
:::

But $K(b)$ has only the degree $2$, and the square roots of two independent variables generate [a field of the degree $4$][^four]. This is a contradiction. So there is no such $b$. Then there is also no $x\notin K$ with a power $x^{2^k}$ in $K$: the last of $x,x^2,x^4,\dots$ outside $K$ would be such a $b$.

[^four]: $K(\sqrt s)$ is the field of the rational functions in $\sqrt s$ and $t$, and $t$ is not a square in it.

You could not find it, because it does not exist. Half of the degree is hidden, and nevertheless there is *not a single element* in $L$, outside $K$, that hides completely. The hidden part cannot be taken out and put below.

:::atom fld.layers.false-below | Always below?
"Let $P$ be the field of the elements $x\in L$ with $x^{p^k}\in K$ for some $k\ge0$. Then $L$ is separable over $P$." This is false. For a root $a$ of $X^4+sX^2+t$ modulo $2$ the field $P$ is $K$ itself, and $a$ is not separable over it.
:::

:::pause yes
For $X^6-t$ modulo $3$ the hidden layer on top has the degree $3$. Can it be put below in this case?
+++
Yes. $a^2$ is a cube root of $t$, so $a^2\in P$, and $K(a^2)$ has the degree $3$. Over it $a$ is a root of $X^2-a^2$, which is separable modulo $3$. So $P=K(a^2)$, for the same reason as before. In the other order: $S=K(a^3)$ with $(a^3)^2=t$.
:::

This is similar to something in the theory of groups. A group with a normal subgroup $N$ need not contain a second subgroup that takes the part of the quotient. [Such a complement may be missing][^complement], although the numbers would allow it. The two situations are only alike. One does not follow from the other.

[^complement]: [How does one show that a normal subgroup has no complement?](/read/dev.grp.products.complements.no-copy-inside)

## Where the turn succeeds

Where did our second example fail? The two roots of the equation are $a$ and $a'$, each double. But $a'$ does not lie in $K(a)$. Let us take it in as well. Then

$$(a+a')^2=a^2+a'^2=s,\qquad(aa')^2=a^2a'^2=t ,$$

because $a^2$ and $a'^2$ are the two roots of $Y^2+sY+t$. So the larger field suddenly *does* contain the missing square roots.

The reason is that it is [normal][^normal]: with one root of an irreducible polynomial over $K$ it contains all the others. (An extension that is normal and separable is called *Galois*. The degree $[S:K]$ is called the *separable degree* of $L$ over $K$.)

[^normal]: [When does a field have only one place in every larger one?](/read/dev.fld.embeddings.normal.all-or-none)

:::atom fld.layers.normal-layers | In a normal extension the layers can be exchanged
Let $L$ be a finite normal extension of $K$ in characteristic $p>0$, and let $G$ be the group of its automorphisms over $K$. Let $S$ be the field of the separable elements and $P$ the field of the elements that $G$ fixes.

(a) $P$ consists of the $x\in L$ with $x^{p^k}\in K$ for some $k\ge0$.

(b) $L$ is separable over $P$, and even Galois with the group $G$.

(c) $S\cap P=K$, and $S$ and $P$ together generate $L$.

(d) $[S:K]=[L:P]=|G|$.
:::

The proof is short, because the group does the work. An element of $P$ stays in place under all automorphisms. In a normal extension [each root of its minimal polynomial][^carry] is an image under $G$. So there is only one root, and therefore some power $x^{p^k}$ lies in $K$. And $L$ is Galois over the field that the finite group $G$ fixes. This follows from [Artin's theorem][^artin].

[^carry]: [Which permutations of the roots are symmetries?](/read/dev.fld.symmetry.relations.which-permutations)

[^artin]: The theorem says $[L:P]=|G|$. So $L$ has as many embeddings over $P$ as its degree, and it is separable over $P$. It is also normal over $P$: it is generated over $K$ by all roots of a polynomial over $K$, and so also over $P$. [What remains of the symmetry when the base grows?](/read/dev.fld.symmetry.larger-base.what-is-left)

:::pause
Prove the first half of (c): why is an element of $S\cap P$ in $K$?
+++
Let $x\in S\cap P$. Its minimal polynomial has only simple roots, as $x\in S$. And it has only one root, as $x\in P$. So it has the degree $1$, and $x\in K$.
:::

And why do $S$ and $P$ together generate $L$? Let $E$ be the field that they generate, and let $a\in L$. By (b) $a$ is separable over $P$, so also over the larger field $E$. But some $a^q$ lies in $S\subseteq E$, with a power $q$ of $p$. So the minimal polynomial of $a$ over $E$ divides $X^q-a^q=(X-a)^q$ and has only simple roots. It is $X-a$, and $a\in E$.

For (d) count the embeddings of $L$ over $K$. By the first theorem there are $[S:K]$. As $L$ is normal, they all lead into $L$, so they are the $|G|$ automorphisms. And $[L:P]=|G|$ is Artin's theorem.

So one can always turn the tower over if the field contains with one root of any irreducible polynomial over $K$ all its roots. That is enough, but it is not necessary: the field of $X^6-t$ modulo $2$ from the beginning contains only one of the three roots, as [there is no cube root of $1$ other than $1$][^cube] in it, and still its tower can be turned over.

[^cube]: As $t=a^6$, the field is $\mathbb{F}_2(a)$, the rational functions in $a$. Let $\frac uv$ be a fraction in lowest terms with $u^3=v^3$. Then $u$ divides $v^3$ and $v$ divides $u^3$. So both are constants other than $0$, and the only one is $1$.

::drills turn

:::recall guess
This was your answer to the search for a square root. What was the right answer, and could you have found it by trying?
:::

:::write whole-proof proof | No hidden element, with nothing in front of you
Let $K$ be the field of the rational functions in $s$ and $t$ over the field with two elements, and let $a$ be a root of $X^4+sX^2+t$, which is irreducible over $K$. Prove: $K(a)$ contains no element $x\notin K$ with $x^{2^k}\in K$ for some $k$. You may use that $K(\sqrt s,\sqrt t)$ has the degree $4$ over $K$.
+++ hint
First pass from $x$ to an element $b\notin K$ with $b^2\in K$.
+++ hint
$a$ satisfies a quadratic equation over $K(b)$. Square it.
+++
Suppose there is such an $x$. Among $x,x^2,x^4,\dots$ let $b$ be the last one that does not lie in $K$. Then $b^2\in K$ and $b\notin K$, so $[K(b):K]=2$. As $[K(a):K]=4$, $a$ has the degree $2$ over $K(b)$: $a^2+s'a+t'=0$ with $s',t'\in K(b)$. By squaring, $a^4+s'^2a^2+t'^2=0$.

Each element of $K(b)$ is $u+vb$ with $u,v\in K$, and its square $u^2+v^2b^2$ lies in $K$. So $X^4+s'^2X^2+t'^2$ has coefficients in $K$, the degree $4$, the leading coefficient $1$ and the root $a$. So it is the minimal polynomial $X^4+sX^2+t$. Comparing coefficients gives $s'^2=s$ and $t'^2=t$. So $K(\sqrt s,\sqrt t)=K(s',t')\subseteq K(b)$. The degree on the left is $4$, on the right $2$. This is a contradiction.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Every finite extension in characteristic $p$ has a separable layer below, which the embeddings see completely, and above it a layer without any choice.
- The reason is one line: $\sigma(a)^q=\tau(a)^q$ implies $\sigma(a)=\tau(a)$.
- The number of embeddings over $K$ into an algebraic closure is the degree of the lower layer.
- The hidden layer cannot always be put below. Outside $K$ there may be no completely hidden element, even if there is a hidden layer on top.
- In a normal extension the layers can be exchanged, and the group shows how.
:::

## Problems

::problem x.fld.layers.sixth-root

::problem x.fld.layers.two-sextics

:::write multiply-degrees proof | Two numbers for every extension
For a finite extension $L/K$ of characteristic $p$ let $[L:K]_s$ be the number of its embeddings over $K$ into a field $\Omega$ that contains $K$ and in which every polynomial over $\Omega$ of positive degree has a root. Let $[L:K]_i=\frac{[L:K]}{[L:K]_s}$.

(a) Show that $[L:K]_i$ is a power of $p$.

(b) Let $M$ be a field between $K$ and $L$. Show that $[L:K]_s=[L:M]_s\,[M:K]_s$ and the same for $i$.

(c) Conclude: $L$ is separable over $K$ if and only if $L$ is separable over $M$ and $M$ is separable over $K$.
+++ hint
In (b), continue each embedding of $M$ to $L$. Why does the number of continuations not depend on the embedding?
+++
(a) By the theorem $[L:K]_s=[S:K]$, so $[L:K]_i=[L:S]$, a power of $p$.

(b) Let $\tau$ be an embedding of $M$ into $\Omega$ over $K$. We count its continuations to $L$. Regard $\Omega$ as an extension of $M$ by means of $\tau$. It still has the property that polynomials of positive degree have roots. So the continuations are the embeddings of $L$ over $M$ into this field, and by the theorem there are $[S':M]$ of them, where $S'$ is the field of the elements of $L$ that are separable over $M$. This number does not depend on $\tau$, and it is $[L:M]_s$. So each of the $[M:K]_s$ embeddings of $M$ has $[L:M]_s$ continuations, and each embedding of $L$ is counted exactly once. For $i$ divide $[L:K]=[L:M][M:K]$ by this equation.

(c) $L$ is separable over $K$ exactly if $S=L$, so exactly if $[L:K]_i=1$. The product of the two powers of $p$ in (b) is $1$ exactly if both are $1$.
:::
