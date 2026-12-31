---
id: dev.fld.adjoin.all-roots.numberings-that-obey
title: What do all the roots cost together?
status: draft
commission: the reading "what-all-roots-cost" of the inquiry "adjoin" in docs/proposals/levels
mathematics: dev.fld.adjoin.all-roots.numberings-that-obey/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes:
  - {atom: fld.extensions.one-element, capability: apply}
  - {atom: fld.extensions.product-basis, capability: apply}
  - {atom: fld.embeddings.count, capability: apply}
  - {atom: ring.crt.family-product, capability: apply}
  - {atom: ring.poly.division, capability: apply}
---

Take the number $x=1.68250\ldots$, the largest root of

$$f=X^5+X^4-4X^3-3X^2+3X+1 .$$

Square it and subtract $2$. Do the same with the result, and again. If one calculates with the exact root and rounds each value to five decimal places, one gets

$$\begin{aligned}1.68251&\mapsto0.83083\mapsto-1.30972\\&\mapsto-0.28463\mapsto-1.91899\mapsto1.68251 .\end{aligned}$$

After five steps you are back, and [not only up to rounding][^eleven]. The five numbers that you have met are [all five roots][^five] of $f$. So whoever has one root has all of them.

[^eleven]: Let $\zeta=e^{2\pi i/11}$. Multiplying out gives $Z^5f(Z+Z^{-1})=1+Z+\dots+Z^{10}$. So the roots of $f$ are the five different numbers $r_k=\zeta^k+\zeta^{-k}=2\cos\frac{2k\pi}{11}$ with $1\le k\le5$. As $r_k^2-2=r_{2k}$ and $r_k=r_{11-k}$, the step takes $k$ through $1,2,4,3,5$ and back to $1$.

[^five]: ![five]
  The graph of $f$ and its five roots. A dashed line leads from each root to the next one: square and subtract $2$.

Let us count the cost of a root as a degree. Adjoining one root of $f$ to $\mathbb{Q}$ gives a field of degree $5$, because $f$ is [irreducible][^irreducible]. The other four roots cost nothing more.

[^irreducible]: The polynomial $1+Z+\dots+Z^{10}$ is irreducible over $\mathbb{Q}$, by Eisenstein's criterion for $11$ after $Z\mapsto Z+1$. So $\zeta=e^{2\pi i/11}$ has degree $10$. Over $\mathbb{Q}(r_1)$, a field of real numbers, $\zeta$ is a root of $T^2-r_1T+1$ and is not real, so it has degree $2$. Hence $r_1$ has degree $\frac{10}2=5$.

For $X^5-2$ one root costs $5$ as well. But the field with all its roots has degree $20=5\cdot4$. So the second root multiplies the price by $4$, and then the last three are free.

:::write guess line
Both polynomials are irreducible of degree $5$. What could decide about the discount? Guess in one line.
:::

## A calculation that ought to be right

Here is how one would calculate the price. Let $f$ be monic of degree $n$. One root costs $n$. Divide $f$ by $X-x_1$. What is left has degree $n-1$, so the next root costs $n-1$. Go on in this way. Together the roots cost

$$n(n-1)(n-2)\cdots1=n!$$

For $n=5$ this is $120$, and not $20$ and not $5$. Where is the mistake?

:::pause
Look at the first step and at the second. What is known about $f$, and what about the polynomial that is left?
+++
A root of a polynomial of degree $n$ costs $n$ if the polynomial is *irreducible*. For a general monic $f$ we do not know this even at the first step. Our two quintics are irreducible. But this alone does not decide whether the quotient $\frac{f}{X-x_1}$ is irreducible over the field $\mathbb{Q}(x_1)$. For the polynomial at the beginning it has all its four roots in $\mathbb{Q}(x_1)$, and falls into four factors of degree $1$. For $X^5-2$ it is irreducible over $\mathbb{Q}(x_1)$, but then the polynomial of degree $3$ that is left falls apart.
:::

So the calculation gives an upper bound: [all roots together cost at most $n!$][^bound]. For equality one would have to be lucky at every step.

[^bound]: For a field $L$ generated over $K$ by all roots of $f$ one even knows that $[L:K]$ divides $n!$. [Why is there no preferred square root of minus one?](/read/dev.fld.embeddings.splitting-unique.no-preferred-root)

But let us not throw the calculation away so soon. It is so simple that it should be right *about something*. What goes wrong is that a field may tell us more than we have asked for. In the field of the first example $x_2=x_1^2-2$ is true for a certain numbering of the roots. We did not demand this. It just happens, because we insisted on having a field.

So let us not insist.

## Roots, and nothing else

Let $K$ be a field, or more generally any commutative ring that is not $0$, and let $f$ be a monic polynomial of degree $n$ over $K$. We want $n$ letters $x_1,\dots,x_n$ of which we know only one thing: they are the roots of $f$. That is,

$$f=(X-x_1)(X-x_2)\cdots(X-x_n) .$$

Multiply out and compare the coefficients. This gives $n$ equations between the $x_i$. For $n=2$ and $f=X^2+pX+q$ they are

$$x_1+x_2=-p,\qquad x_1x_2=q .$$

Take the ring of polynomials in $x_1,\dots,x_n$ over $K$, and [make these equations true][^impose]. What comes out is the ring $A$ of all roots of $f$, as we shall call it.

[^impose]: Divide by the ideal that the differences of the coefficients generate. [What else becomes zero?](/read/dev.ring.quotient.kill.what-else-is-zero)

How large is it? For $n=2$ the first equation gives $x_2=-p-x_1$. Put into the second, it says $x_1^2+px_1+q=0$, that is, $f(x_1)=0$. So $A=K[x_1]/(f(x_1))$, with the basis $1,x_1$ over $K$. This basis has $2=2!$ elements. If $K$ is a field, this number is the dimension of $A$ over $K$.

For $n=3$ do the same step by step. First demand a root $x_1$, which gives the ring $K_1=K[x_1]/(f(x_1))$ with the basis $1,x_1,x_1^2$. In it we can [divide][^divide] $f$ by $X-x_1$, and we get a monic polynomial $f_1$ of degree $2$ over $K_1$. Then demand a root $x_2$ of $f_1$. This gives $K_1[x_2]/(f_1(x_2))$, with the basis $1,x_2$ *over $K_1$*. The last root is what is left, $x_3=-p-x_1-x_2$, where $p$ is the coefficient of $X^2$.

[^divide]: Dividing by a *monic* polynomial works over every commutative ring, for one never divides by a coefficient. The remainder of $f$ after division by $X-x_1$ is $f(x_1)=0$. [How does one adjoin a root?](/read/dev.ring.quotient.kill.adjoin-root)

:::pause
$K_1$ need not be a field. Did we use anywhere that $f_1$ is irreducible? And what is a basis of $A$ over $K$?
+++
No. A root of a monic polynomial $h$ of degree $k\ge1$ can be adjoined to every commutative ring $S\ne0$, as $S[Y]/(h(Y))$. The classes of $1,Y,\dots,Y^{k-1}$ are a basis over $S$, by division with remainder. Whether $h$ is irreducible does not matter.

The products of the two bases are a basis: $1,\ x_1,\ x_1^2,\ x_2,\ x_1x_2,\ x_1^2x_2$. For every element of $A$ has exactly one form $u+vx_2$ with $u,v$ in $K_1$, and $u$ and $v$ have exactly one form each in $1,x_1,x_1^2$ over $K$. Nobody has to divide in $K_1$. These are $3\cdot2=6$ elements.
:::

In a ring the simple calculation is right, for every monic polynomial of degree $n\ge1$ and at every step: the first root costs $n$, the next one $n-1$, and so on.

:::atom fld.adjoin.all-roots | All roots at once
Let $f$ be a monic polynomial of degree $n\ge1$ over a commutative ring $K\ne0$, and let $A$ be the ring of all roots of $f$ over $K$.

(a) If $S$ is a commutative ring that contains $K$, the ring maps $A\to S$ that leave the elements of $K$ fixed correspond to the [lists][^lists] $s_1,\dots,s_n$ in $S$ with $f=(X-s_1)\cdots(X-s_n)$, by $x_i\mapsto s_i$.

(b) The $n!$ products $x_1^{k_1}x_2^{k_2}\cdots x_n^{k_n}$ with $0\le k_i\le n-i$ are a basis of $A$ over $K$.
:::

[^lists]: A map out of the ring of polynomials is a free choice of the images $s_i$ of the letters. It survives the division exactly if the imposed equations are true for the $s_i$. [Which maps leave a quotient, and which ideals does it have?](/read/dev.ring.quotient.kill.maps-out)

So $A$ knows all ways to have the roots of $f$ in a list. It is, in this sense, the most general place for the roots. In particular $A\ne0$.

::drills basis

## Back to a field

Now let $K$ be a field, and let us look for a field $L\supseteq K$ over which $f$ falls into factors of degree $1$, and which is generated by the roots. This is a *splitting field* of $f$ over $K$. We know [that there is one][^known], and that any two are isomorphic. But that proof took one root after the other. It had to choose a factor at each step, and extend a map at each step. With the ring $A$ both facts can be seen in a few lines.

[^known]: [Why is there no preferred square root of minus one?](/read/dev.fld.embeddings.splitting-unique.no-preferred-root)

*There is one.* The ring $A$ has finite dimension over $K$, and it is not $0$. Among the ideals different from $A$ take one of the largest possible dimension. It is a maximal ideal $M$, and $A/M$ is a field. In this field $f=(X-\bar x_1)\cdots(X-\bar x_n)$ is still true, and the $\bar x_i$ generate it. So $A/M$ is a splitting field.

This is what a field costs: one must accept further equations between the roots, until none can be added without $1=0$. The ideal $M$ is this list of additional equations. If $A$ is already a field, then $M=0$ and nothing is added. Otherwise there may be several such lists. For $X^2-1$ over $\mathbb{Q}$ one can add $x_1=1$ or $x_1=-1$, but not both.

*Each one arises so.* Let $L$ be a splitting field. Write its roots in a list. This gives a map $A\to L$. Its image contains $K$ and all roots, and it is a field, because it has no zero divisors and finite dimension over $K$. So the image is $L$, and $L\cong A/M$, where $M$ is the kernel.

*Any two are isomorphic.* Let $M$ and $M'$ be maximal ideals of $A$. We put $A/M$ and $A/M'$ into [one common field][^common] $E$, by maps that are the identity on $K$. In $E$ there are now two lists, the roots $s_1,\dots,s_n$ that come from $A/M$, and $s_1',\dots,s_n'$ from $A/M'$. And in $E[X]$

$$(X-s_1)\cdots(X-s_n)=f=(X-s_1')\cdots(X-s_n') .$$

[^common]: The tensor product $A/M\otimes_KA/M'$ is a ring that contains both. It is not $0$, so it has a maximal ideal. Divide by it. Fields are mapped injectively. [What does an extension look like from inside itself?](/read/dev.fld.symmetry.tensor.one-coordinate-each)

:::pause
What follows for the two lists? And for the two fields?
+++
Over a field a polynomial has only one factorisation into factors $X-s$, up to the order. So the second list is the first one [in another order][^eight]. The subfield of $E$ that is generated by $K$ and the $s_i$ is a copy of $A/M$, and the one that is generated by $K$ and the $s_i'$ is a copy of $A/M'$. As both lists contain the same elements, it is one and the same subfield. So $A/M\cong A/M'$ over $K$.
:::

[^eight]: *Here we use that a product in $E$ is $0$ only if a factor is.* Over an arbitrary ring the two lists can differ. Among the remainders modulo $8$ we have $X^2-1=(X-1)(X+1)=(X-3)(X+3)$. So $1,-1$ and $3,-3$ are two quite different lists of roots of the same polynomial.

No map was extended, and no root was placed. The two fields differ only in the numbering of the roots. A renumbering acts on the ring $A$ itself, since the product $(X-x_1)\cdots(X-x_n)$ does not care about the order. If $\pi$ is a permutation of $1,\dots,n$, then $x_i\mapsto x_{\pi(i)}$ is an automorphism of $A$.

:::atom fld.adjoin.all-roots-field | What is left if one insists on a field
Let $f$ be a monic polynomial of degree $n\ge1$ over a field $K$, and let $A$ be the ring of all its roots.

(a) For every maximal ideal $M$ of $A$ the field $A/M$ is a splitting field of $f$ over $K$, and every splitting field is isomorphic over $K$ to one of these.

(b) Any two maximal ideals of $A$ are carried into each other by a renumbering of the roots. So any two splitting fields of $f$ over $K$ are isomorphic over $K$.
:::

One can also prove this by placing one root after the other. How do the two proofs hang together?

::proofs place-or-compare

::drills lists

## Islands of numberings

Now the discount. Let $L$ be a splitting field, and let the $n$ roots of $f$ in $L$ be *different*. (One can even find [one field for all polynomials][^all-at-once].) Then there are $n!$ ways to number them, and each gives a map $A\to L$. Say that two numberings [belong together][^islands] if they have the same kernel, that is, if in both of them the roots satisfy exactly the same equations with coefficients in $K$.

[^all-at-once]: [Is there a field where nothing is missing?](/read/dev.fld.adjoin.one-root-each.one-round)

[^islands]: ![islands]
  The six numberings of three roots, compared by equations with rational coefficients. For $X^3-2$ all belong together. For $X^3-3X+1$ there are two islands: on one of them $x_2=x_1^2-2$ is true, on the other $x_3=x_1^2-2$.

Take $f=X^3-3X+1$ over $\mathbb{Q}$. With a root $x$ also $x^2-2$ is a root, and three steps of this kind lead back to $x$. So after $x_1$ has been named, there are two cases: $x_2=x_1^2-2$, or $x_3=x_1^2-2$. No numbering satisfies both, since the roots are different. So there are at least two islands, and three numberings obey each rule. And [no other equation separates these three][^three]. So the six numberings fall into two islands of three.

[^three]: *The step.* Put $T(X)=X^2-2$. Then $f(T(X))=f(X)\,(X^3-3X-1)$, so $T$ sends roots to roots. Two different roots $x$ and $-x$ would have the same image, but then the third root would be $0$, because the sum is $0$. So $T$ permutes the three roots. It fixes only $2$ and $-1$, which are not roots, so it is a cycle. *The numberings.* $f$ has no rational root, so it is irreducible. For any two roots $x,y$ there is an isomorphism $\mathbb{Q}(x)\to\mathbb{Q}(y)$ over $\mathbb{Q}$ with $x\mapsto y$. Both fields contain all three roots, so both are $L$, and this is an automorphism of $L$. It carries the numbering $x,T(x),T(T(x))$ to $y,T(y),T(T(y))$. So these obey the same equations. The other rule goes in the same way.

For $X^3-2$ there is only one island. All six numberings obey the same rational equations, and these are only the ones that follow from being the roots. Here the ring $A$ is already a field. Nothing had to be added.

How large is an island?

:::pause
Let two numberings of the roots satisfy the same equations. Find an automorphism of $L$ over $K$ that carries one to the other. Why does this show that every island has $|\operatorname{Aut}(L/K)|$ members?
+++
Let $\varphi,\varphi':A\to L$ be the two maps, with the same kernel $M$. Both are onto. So both give isomorphisms $A/M\to L$, and one of these after the inverse of the other is an automorphism $\sigma$ of $L$ over $K$ with $\varphi'=\sigma\circ\varphi$. It is the only one, as $\varphi$ is onto.

Conversely $\sigma\circ\varphi$ has the same kernel as $\varphi$ for every automorphism $\sigma$ over $K$. So the members of the island of $\varphi$ are the $\sigma\circ\varphi$, one for each $\sigma$.
:::

Every maximal ideal $M$ is the kernel of such a map, since $A/M\cong L$. So if there are $r$ maximal ideals, there are $r$ islands, and

$$r\cdot|\operatorname{Aut}(L/K)|=n! .$$

This counts numberings. We can also count dimensions. The [map from $A$ to the product of the $r$ fields][^crt] $A/M$ is onto. Each of these fields has the dimension $[L:K]$, and $A$ has the dimension $n!$. So

$$r\cdot[L:K]\le n!=r\cdot|\operatorname{Aut}(L/K)| .$$

[^crt]: Different maximal ideals are coprime, so the values in the fields $A/M$ can be prescribed independently. [What do many coprime ideals give?](/read/dev.ring.crt.family.many-ideals)

So $L$ has at least as many automorphisms as its degree. But [it cannot have more][^most]. So the two numbers are equal, and everything fits without a gap.

[^most]: A finite extension of $K$ of degree $d$ has at most $d$ embeddings over $K$ into any field that contains $K$, and so at most $d$ automorphisms over $K$. [In how many ways does a field embed?](/read/dev.fld.embeddings.count.consistent-choices)

:::atom fld.adjoin.all-roots-field | The price is the size of an island
Let $L$ be a splitting field of $f$ over $K$, and let $f$ have $n$ different roots in $L$. Then $L$ has exactly $[L:K]$ automorphisms over $K$. The ring $A$ has exactly $\frac{n!}{[L:K]}$ maximal ideals, and it is isomorphic to a product of so many copies of $L$.
:::

So this decides about the discount: *the price of all roots is the number of numberings that satisfy the same equations as a given one.* Begin with all $n!$ numberings. As long as one is left that does not lie on the island of the given one, choose an equation that the given one satisfies and this one does not. It leaves fewer numberings, so this ends after finitely many steps. An equation that all numberings satisfy, such as the one for the sum of the roots, changes nothing. What is left at the end is the island, and the smaller it is, the cheaper is the field.

::live fld-adjoin/islands

Look at the two quintics again. The roots of the first can be numbered so that $x_2=x_1^2-2$, $x_3=x_2^2-2$, and so on. In such an island a numbering is known as soon as $x_1$ is known. There are five members, and $\frac{120}5=24$ islands.

The roots of $X^5-2$ are the corners of a [regular pentagon][^pentagon]. Number them in the order around the circle. Each is the last one multiplied by the same number, so

$$x_1x_3=x_2^2,\qquad x_2x_4=x_3^2,\qquad x_3x_5=x_4^2 .$$

[^pentagon]: ![pentagon]
  Two roots of $X^5-2$ fix the three others. Every numbering that obeys the three equations goes around the pentagon in steps of equal length. A step may lead one, two, three or four corners further.

Here too we compare by equations with rational coefficients. In every numbering that obeys these three the first two roots fix the third, then the fourth, then the fifth. For $x_1$ there are $5$ choices, and then $4$ for $x_2$. So the island has at most $20$ members. And it has at least $20$, because [$5$ and $4$ both divide the degree][^twenty]. This is what the price list said at the beginning: $5$, then $4$, then nothing.

[^twenty]: One root of $X^5-2$ has degree $5$. The quotient $\zeta$ of two neighbours is a root of $X^4+X^3+X^2+X+1$, which is irreducible over $\mathbb{Q}$, so $\zeta$ has degree $4$.

::drills islands

:::pause yes
Take $f=X^3$, whose three roots are all $0$. The ring $A$ still has the dimension $6$. Is there only one maximal ideal?
+++
Yes. In the only splitting field, $K$ itself, all roots are $0$. So the only map $A\to K$ over $K$ sends every $x_i$ to $0$, and its kernel is the only maximal ideal. But $\frac{6}{1}$ is not $1$. All six numberings are one and the same list $0,0,0$. So the count breaks at its first line, "there are $n!$ ways to number them", and [the ring is not a product of fields][^cube].
:::

[^cube]: In $A$ we have $x_1\ne0$, because $x_1$ belongs to the basis, and $x_1^3=0$. In a product of fields only $0$ has the cube $0$.

:::recall guess
Compare your guess with the islands.
:::

:::write whole-proof proof | Uniqueness, without placing a root
Let $f$ be a monic polynomial over a field $K$, and let $L$ and $L'$ be two splitting fields of $f$ over $K$. Suppose that there are a field $E\supseteq K$ and embeddings of $L$ and of $L'$ into $E$ over $K$. Prove that the two images are the same subfield of $E$, and conclude that $L$ and $L'$ are isomorphic over $K$. Then say in one sentence where the common field $E$ comes from.
+++ hint
Write $f$ as a product of factors of degree $1$ in $E[X]$, in two ways.
+++
Call the embeddings $\iota$ and $\iota'$. Over $L$ we have $f=(X-a_1)\cdots(X-a_n)$ and over $L'$ we have $f=(X-b_1)\cdots(X-b_n)$. As $\iota$ and $\iota'$ do not change the coefficients of $f$, in $E[X]$

$$\prod_i(X-\iota(a_i))=f=\prod_i(X-\iota'(b_i)) .$$

Over the field $E$ a factorisation into monic irreducible polynomials is unique up to the order. So the $\iota(a_i)$ and the $\iota'(b_i)$ are the same elements.

$L$ is generated over $K$ by the $a_i$, so $\iota(L)$ is the subfield of $E$ that is generated by $K$ and the $\iota(a_i)$. In the same way $\iota'(L')$ is generated by $K$ and the $\iota'(b_i)$. These are the same elements, so $\iota(L)=\iota'(L')$. As $\iota'$ is injective, it has an inverse on its image, and $\iota'^{-1}\circ\iota:L\to L'$ is an isomorphism over $K$.

For $E$ one can take the quotient of the ring $L\otimes_KL'$, which is not $0$, by a maximal ideal.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If a simple calculation gives the wrong answer, ask what it would be the right answer to.
- First collect everything that is demanded, in a ring, and ask about dimensions there. Insist on a field afterwards.
- To make a field out of the ring of all roots is to accept further equations, until none can be added without $1=0$.
- To compare two things, bring both into one place. There it may be plain that they are equal.
- Let the roots be different. An equation over the small field that is true in one numbering and false in another is a discount.
:::

## Problems

::problem x.fld.adjoin.prices

:::write letters proof | Letters for the coefficients
Let $F$ be a field, and let $P=F[x_1,x_2,x_3]$ be the ring of polynomials in three letters. Let

$$\begin{aligned}s_1&=x_1+x_2+x_3,\\s_2&=x_1x_2+x_1x_3+x_2x_3,\\s_3&=x_1x_2x_3 .\end{aligned}$$

(a) Let $K=F[c_1,c_2,c_3]$ be the ring of polynomials in three other letters, and $f=X^3-c_1X^2+c_2X-c_3$ over $K$. Show that the ring $A$ of all roots of $f$ over $K$ is isomorphic to $P$, where $c_i$ corresponds to $s_i$.

(b) Conclude that every polynomial in $x_1,x_2,x_3$ can be written in exactly one way as

$$u_0+u_1x_1+u_2x_1^2+u_3x_2+u_4x_1x_2+u_5x_1^2x_2 ,$$

where each $u_i$ is a polynomial in $s_1,s_2,s_3$ over $F$.

(c) Write $x_3$ and $x_3^2$ in this form.
+++ hint
In $A$ the imposed equations say what $c_1,c_2,c_3$ are. Are these letters still needed?
+++ hint
For (c), first find $x_2^2$. Divide $f$ by $X-x_1$, with $s_i$ for $c_i$. Which quadratic equation does $x_2$ satisfy, if its coefficients may contain $s_1,s_2,s_3$ and $x_1$?
+++
(a) The ring $A$ is generated over $F$ by the letters $c_1,c_2,c_3,x_1,x_2,x_3$, with the equations that come from $f=(X-x_1)(X-x_2)(X-x_3)$. These are $c_1=x_1+x_2+x_3$, $c_2=x_1x_2+x_1x_3+x_2x_3$ and $c_3=x_1x_2x_3$. Each says that one of the letters $c_i$ is a certain polynomial in the $x_j$. So one can leave the $c_i$ out. In detail: the map $K[x_1,x_2,x_3]\to P$ over $F$ with $x_j\mapsto x_j$ and $c_i\mapsto s_i$ sends the imposed equations to true ones, so it gives a map $A\to P$. The map $P\to A$ with $x_j\mapsto x_j$ is its inverse, because in $A$ the class of $c_i$ is the class of $s_i$.

(b) By the theorem, $A$ has over $K$ the basis $x_1^{k_1}x_2^{k_2}x_3^{k_3}$ with $k_1\le2$, $k_2\le1$, $k_3\le0$. These are the six products above. Carried to $P$ by the isomorphism, the coefficients from $K=F[c_1,c_2,c_3]$ become polynomials in $s_1,s_2,s_3$. The basis says that every element has exactly one such form. The coefficients $u_i$ are determined as elements of $P$. (They are even determined as polynomials in three letters, since $K\to A\cong P$ is injective: $1$ belongs to a basis of $A$ over $K$.)

(c) $x_3=s_1-x_1-x_2$. The root $x_2$ satisfies the equation that is left after division of $f$ by $X-x_1$, which is

$$X^2+(x_1-s_1)X+(x_1^2-s_1x_1+s_2)=0 .$$

$x_3$ is the other root, so $x_3^2=(s_1-x_1)x_3-(x_1^2-s_1x_1+s_2)$. With $x_3=s_1-x_1-x_2$ we get

$$\begin{aligned}x_3^2&=(s_1-x_1)^2-(s_1-x_1)x_2-x_1^2+s_1x_1-s_2\\&=(s_1^2-s_2)-s_1x_1-s_1x_2+x_1x_2 .\end{aligned}$$
:::

:::write discount proof | A discount without a formula
Let $f$ be a monic polynomial of degree $n$ over $\mathbb{Q}$ with $n$ different complex roots, and let $L\subseteq\mathbb{C}$ be the field that they generate.

(a) Suppose that $n\ge2$ and that the product $\delta=\prod_{i<j}(x_i-x_j)$ of all differences of the roots, in some numbering, is a rational number. Show that $[L:\mathbb{Q}]\le\frac{n!}2$.

(b) For $n=3$ and an irreducible $f$ show that $[L:\mathbb{Q}]$ is $3$ if $\delta$ is rational, and $6$ if it is not.

(c) For $f=X^3+pX+q$ one has $\delta^2=-4p^3-27q^2$. What do $X^3-3X+1$ and $X^3-2$ cost?
+++ hint
What happens to $\delta$ if two roots are renumbered? Do the two numberings lie on the same island?
+++
(a) Exchange the numbers of two roots that stand next to each other in the list. Then one factor of $\delta$ changes its sign, and the others are only put in another order. So $\delta$ becomes $-\delta$. The roots are different, so $\delta\ne0$ and $-\delta\ne\delta$. If $\delta=c$ is rational, then "$\prod_{i<j}(x_i-x_j)=c$" is an equation with rational coefficients. It is true for the first numbering and false for the second. So there are at least two islands. All islands have the same size $[L:\mathbb{Q}]$, so $2\,[L:\mathbb{Q}]\le n!$.

(b) The degree $[L:\mathbb{Q}]$ is the size of an island, a divisor of $3!=6$. It is a multiple of $3$, because $L$ contains a root of $f$, which has degree $3$. So it is $3$ or $6$. If $\delta$ is rational, it is at most $3$ by (a). If $\delta$ is not rational, there is an automorphism of $L$ that moves $\delta$: the island of a numbering has $|\operatorname{Aut}(L/\mathbb{Q})|=[L:\mathbb{Q}]$ members, so $L$ is Galois, and [only rational numbers are fixed by all automorphisms](/read/dev.fld.symmetry.torsor.as-many-as-the-degree). An automorphism permutes the roots, so it sends $\delta$ to $\delta$ or to $-\delta$. So one of them, $\sigma$, sends $\delta$ to $-\delta$. If there were only three automorphisms, then $\sigma^3$ would be the identity. But $\sigma^3$ sends $\delta$ to $-\delta\ne\delta$. So there are six.

(c) First the formula. We have $f'(x_i)=\prod_{j\ne i}(x_i-x_j)$. In the product of these three numbers each difference occurs twice, with opposite signs, so $-\delta^2=\prod_i(3x_i^2+p)$. From $x_1+x_2+x_3=0$, $x_1x_2+x_1x_3+x_2x_3=p$ and $x_1x_2x_3=-q$ one gets $\sum_ix_i^2=-2p$, $\sum_{i<j}x_i^2x_j^2=p^2$ and $\prod_ix_i^2=q^2$. So

$$-\delta^2=27q^2+9p\cdot p^2+3p^2\cdot(-2p)+p^3=27q^2+4p^3 .$$

For $X^3-3X+1$ we get $\delta^2=108-27=81$, so $\delta=\pm9$ is rational. The polynomial is irreducible, as neither $1$ nor $-1$ is a root. So all roots cost $3$. For $X^3-2$ we get $\delta^2=-108$, so $\delta$ is not even real. All roots cost $6$.
:::
