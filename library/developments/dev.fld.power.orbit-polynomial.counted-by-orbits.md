---
id: dev.fld.power.orbit-polynomial.counted-by-orbits
title: How many polynomials do not factor?
status: draft
commission: the reading "what-orbits-frobenius-count" of the inquiry "finite-fields" in docs/proposals/levels
mathematics: dev.fld.power.orbit-polynomial.counted-by-orbits/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes:
  - {atom: fld.power.one-field, capability: apply}
  - {atom: fld.power.returning, capability: apply}
  - {atom: fld.frobenius.finite, capability: apply}
  - {atom: ring.splitting.quotient, capability: apply}
---

Modulo $2$ one can calculate

$$X^8-X=X\,(X+1)\,(X^3+X+1)\,(X^3+X^2+1) .$$

On the right stand all the irreducible polynomials of degree $1$ and $3$, and each stands there once. The same thing happens with $X^{64}-X$. It is the product of all irreducible polynomials of degree $1$, $2$, $3$ and $6$ modulo $2$, each once.

We know the small ones: $X$ and $X+1$, then $X^2+X+1$, and the two of degree $3$. Together they use up the degree $1+1+2+3+3=10$. So the ones of degree $6$ must have the total degree $54$. There are nine of them.

We have not written down a single one, and we know how many there are.

:::write guess line
There are $2^{20}$, about a million, polynomials of degree $20$ modulo $2$. What part of them is irreducible: about a half, a twentieth, a thousandth, or almost none? Guess.
:::

## Where the roots of a polynomial live

Take a [field $K$ with $64$ elements][^exists]. Its elements are the roots of $X^{64}-X$. So the factors of this polynomial must have something to do with the elements of $K$. Which element belongs to which factor?

[^exists]: There is one, and up to isomorphism only one. [Is there a field with $8$ elements, and is there only one?](/read/dev.fld.power.one-field.eight-elements)

Let $x\in K$ and let $f$ be a polynomial over $\mathbb{F}_2$ with $f(x)=0$. Squaring is a [symmetry of $K$][^symmetry]: it respects sums and products and leaves $0$ and $1$ in their place. So it does not touch the coefficients of $f$. If one squares the whole equation $f(x)=0$, one gets $f(x^2)=0$.

[^symmetry]: In a field where $1+1=0$ one has $(x+y)^2=x^2+y^2$. [Which finite field lies in which?](/read/dev.fld.power.returning.steps-that-return)

So with $x$ also $x^2$ is a root, and $x^4$, and $x^8$, and so on. One comes back at last, because after six steps everything in $K$ is back. *The roots come in rings.*

:::pause
A polynomial over $\mathbb{F}_2$ with the root $x$ must have the whole ring of $x$ as roots. Must it have others too? Try $(X-x)(X-x^2)(X-x^4)$ if $x$ is back after three steps, and not sooner.
+++
Multiply out. The coefficients are elements of $K$, and we want them to be $0$ or $1$. Square all coefficients. This replaces the product by $(X-x^2)(X-x^4)(X-x^8)$, and $x^8=x$. So it is the same product, with the factors in another order. The coefficients did not change when they were squared. An element with $c^2=c$ is $0$ or $1$. So all coefficients lie in $\mathbb{F}_2$, and no other roots are needed. (For $x=0$ and $x=1$ the ring has one member, and the polynomial is $X-x$.)
:::

This is a beautiful way to calculate a minimal polynomial. One need not look for an equation. One multiplies over the ring, and the coefficients fall into the small field by themselves.

Let us say it for any finite field $F$ with $q$ elements in the place of $\mathbb{F}_2$, and for a field $K$ with $q^n$ elements that contains $F$. A step is now $\varphi(x)=x^q$, and $c^q=c$ is true exactly for the $q$ elements $c$ of $F$.

:::atom fld.power.orbit-polynomial | The polynomial of a ring
Let $K$ be a field with $q^n$ elements that contains a field $F$ with $q$ elements. Let $x\in K$, and let $d\ge1$ be the smallest number of steps after which $x$ is back, so $x^{q^d}=x$.

(a) $d$ divides $n$, and $x,x^q,\dots,x^{q^{d-1}}$ are different.

(b) The minimal polynomial of $x$ over $F$ is $(X-x)(X-x^q)\cdots(X-x^{q^{d-1}})$.

(c) So the rings of $\varphi$ in $K$ are the sets of roots of the monic irreducible polynomials over $F$ whose degree divides $n$. The degree is the length of the ring, and different polynomials belong to different rings.
:::

For (a): who is back after $n$ steps and after $d$ is back after $\gcd(n,d)$, and this is not smaller than $d$. For (b) we have just seen that the product has coefficients in $F$ and that every polynomial over $F$ with the root $x$ has all these roots.

:::pause
In (c) one thing is not yet proved. Let $f$ be monic and irreducible over $F$, of degree $d$, where $d$ divides $n$. Why has $f$ a root in $K$ at all?
+++
Adjoin a root $t$ of $f$ to $F$, as the class of $X$ in $F[X]/(f)$. By division with remainder each class contains exactly one polynomial $c_0+c_1X+\dots+c_{d-1}X^{d-1}$. So this field has $q^d$ elements, and $t^{q^d}=t$. As $d$ divides $n$, also $t^{q^n}=t$. So $t$ is a root of $X^{q^n}-X$. The irreducible polynomial $f$ is the minimal polynomial of $t$, so it divides $X^{q^n}-X$. But this is the product of all $X-c$ with $c\in K$. So $f$ is a product of some of these factors.
:::

::drills ring

## Counting rings

Now polynomials can be counted by counting elements. For our field with $64$ elements the steps are squarings. An element is back after $1$, $2$, $3$ or $6$ steps, not sooner, or in other words, its ring has this length.

- $2$ elements are back after $1$ step: $0$ and $1$. These are two rings of length $1$.
- $2^2=4$ elements are back after $2$ steps. Two of them we have counted. The other $2$ form one ring.
- $2^3=8$ elements are back after $3$ steps. Two of them we have counted. The other $6$ form two rings.
- All $64$ are back after $6$ steps. We have counted $2+2+6=10$. The other $54$ form [nine rings of length $6$][^rings].

[^rings]: ![rings]
  The $64$ elements of the field, joined by squaring. Each ring is an irreducible polynomial modulo $2$, and the number of its dots is the degree.

:::pause no
"Every element of $K$ lies in a ring of six, so there are $\frac{64}6$ polynomials." The number $\frac{64}6$ is not a whole one. Does one get the number of irreducible polynomials of degree $6$ if one rounds it up or down?
+++
$\frac{64}6=10\frac23$, so one would get $10$ or $11$, and there are $9$. The mistake is that the elements of smaller subfields have shorter rings. One must take them away first: $\frac{64-10}6=9$.
:::

In general let $N_d$ be the number of monic irreducible polynomials of degree $d$ over a field with $q$ elements. In $K$ they account for $dN_d$ elements, if $d$ divides $n$. Every element of $K$ lies in exactly one ring. (The number $N_d$ also counts the [necklaces][^beads] with $d$ beads in $q$ colours whose $d$ positions, turned by $0,1,\dots,d-1$ places, are all different.) So:

[^beads]: [Why are there as many irreducible polynomials as necklaces?](/read/dev.fld.power.digits.beads-on-a-ring)

:::atom nt.functions.irreducible-count | Counting without finding
Let $F$ be a field with $q$ elements, and $N_d$ the number of monic irreducible polynomials of degree $d$ in $F[X]$. For every $n\ge1$

$$\sum_{d\mid n}d\,N_d=q^n .$$
:::

The equations for $n=1,2,3,\dots$ give the numbers one after the other. For $q=2$:

$$\begin{array}{c|ccccccc}n&1&2&3&4&5&6&12\\\hline N_n&2&1&2&3&6&9&335\end{array}$$

:::pause
Check the last one. Which rings are to be taken away from the $4096$ elements?
+++
The divisors of $12$ are $1,2,3,4,6,12$. The rings with the smaller lengths have $1\cdot2+2\cdot1+3\cdot2+4\cdot3+6\cdot9=76$ elements. So $4096-76=4020$ remain, and $\frac{4020}{12}=335$.
:::

There is also a formula that gives $N_n$ at once. Look at the fields with $q^{n/r}$ elements in $K$, one for each prime divisor $r$ of $n$. They contain $F$. And every field $E\ne K$ with $F\subseteq E\subseteq K$ lies in one of them: it has $q^d$ elements with a divisor $d<n$ of $n$, and if the prime number $r$ divides $\frac nd$, then $d$ divides $\frac nr$. One takes away the elements of all of these, puts back what has been taken away twice, and so on. For $q=2$ and $n=12$ they have $2^6$ and $2^4$ elements, and $2^2$ are in both:

$$N_{12}=\frac{2^{12}-2^6-2^4+2^2}{12}=335 .$$

In general one has [$N_n=\frac1n\sum_{d\mid n}\mu(d)\,q^{n/d}$][^mobius], with the function $\mu$ of Möbius.

[^mobius]: $\mu(d)$ is $0$ if a square larger than $1$ divides $d$. Otherwise it is $1$ or $-1$, depending on whether $d$ has an even or an odd number of prime divisors. [Taking a sum over divisors apart](/atom/nt.functions.mobius)

What does this say about the guess? Let $n\ge2$. The elements of $K$ that lie in a field $E\ne K$ with $F\subseteq E\subseteq K$ are [at most $2q^{n/2}$][^few]. So

$$\frac{q^n-2q^{n/2}}n\le N_n\le\frac{q^n}n .$$

There are $q^n$ monic polynomials of degree $n$. So about *one in $n$* is irreducible. For degree $20$ modulo $2$ it is a little less than one in twenty. The exact number is $52\,377$, and $\frac{2^{20}}{20}=52\,428.8$. The prime numbers behave in a similar way. Among the integers from $M$ to $2M$ the part of the primes, multiplied by $\ln M$, tends to $1$ as $M$ grows. This is the prime number theorem, and it is hard to prove.

[^few]: Such a field $E$ has $q^d$ elements with a divisor $d\le\frac n2$ of $n$, and $K$ contains exactly one for each such $d$. If $m$ is the largest whole number with $m\le\frac n2$, they have together at most $q+q^2+\dots+q^m\le2q^m$ elements.

::drills count

## A count that needs no field

We have counted polynomials by looking at a large field in which they have their roots. Is this necessary? The question is only about polynomials with coefficients in $F$. Here is a proof that never leaves $F[X]$.

Each monic polynomial is in one way a product of monic irreducible ones. Let us count all the irreducible factors of all monic polynomials of degree $n$, and let a factor of degree $d$ count $d$ times.

Seen from one polynomial, this gives its degree $n$. There are $q^n$ polynomials, so the total is $nq^n$.

Now look at it from the side of an irreducible $P$ of degree $d$. If $P$ stands $e$ times in $f$, then $f$ is divisible by $P$, by $P^2$, …, by $P^e$. So we may count the pairs of $f$ and $k\ge1$ for which $P^k$ divides $f$. The polynomials $f=P^kg$ of degree $n$ are as many as the monic $g$ of degree $n-kd$. There are $q^{n-kd}$ of them if $kd\le n$. So

$$nq^n=\sum_{kd\le n}d\,N_d\,q^{n-kd}=\sum_{m=1}^n q^{n-m}\,S_m ,$$

where $S_m=\sum_{d\mid m}d\,N_d$.

:::pause
We want to know that $S_n=q^n$. Write down the same equation for $n-1$, multiply it by $q$, and subtract.
+++
For $n-1$ it says $(n-1)q^{n-1}=\sum_{m=1}^{n-1}q^{n-1-m}S_m$. Multiplied by $q$ it is $(n-1)q^n=\sum_{m=1}^{n-1}q^{n-m}S_m$. The difference is $q^n=q^0S_n=S_n$. For $n=1$ the first equation is already $q=S_1$.
:::

::proofs rings-or-products

This proof has a gift for us. It shows that $N_n\ge1$ for every $n$, because $S_n=q^n$ is more than [all the smaller degrees can give][^smaller]. It does not use that a field with $q^n$ elements exists. So it *produces* such a field: divide $F[X]$ by an irreducible polynomial of degree $n$. The $q^n$ remainders are its elements. This is the way that we could not go before, when we had no polynomial of degree $100$ in our hands. And [the same count shows][^same] that two such polynomials give the same field, up to isomorphism.

[^same]: Let $K=F[X]/(P)$ with an irreducible $P$ of degree $n$. The minimal polynomial of each element of $K$ over $F$ is monic and irreducible, and its degree $d$ divides $n$, [because degrees multiply](/read/dev.fld.extensions.finite-domain.room-to-divide). There are $N_d$ such polynomials of degree $d$, and each has at most $d$ roots in $K$. So all together they have at most $\sum_{d\mid n}dN_d=q^n$ roots in $K$. But every one of the $q^n$ elements is a root of one of them. So none has fewer roots in $K$ than its degree. In particular every other monic irreducible $Q$ of degree $n$ has a root $u$ in $K$. The map $F[X]/(Q)\to K$ with $X\mapsto u$ is injective, and both fields have $q^n$ elements. So it is an isomorphism.

[^smaller]: For each $d$ we have $dN_d\le S_d=q^d$. So the divisors $d<n$ of $n$ give together at most $q+q^2+\dots+q^{n-1}$, and this is less than $q^n$. For $n=1$ there are none.

## The same ring in larger steps

An irreducible polynomial over $F$ may fall apart over a larger field. We know that $X^2+X+1$ has roots in the field with $4$ elements. What does an irreducible polynomial of degree $6$ modulo $2$ do over this field?

Its six roots form a ring, with one place for each squaring. Over the field $F'$ with $4$ elements a step is no longer $x\mapsto x^2$. It is $x\mapsto x^4$, that is, *two places at once*. Walk round a ring with six places in steps of two. You meet three places, and then you are back. So the ring falls into two rings of length $3$. The polynomial falls into two factors of degree $3$.

::live fld-finite/cut

:::pause
For which number of steps $m$ does a ring of length $n$ stay whole? In general, into how many rings does it fall?
+++
Number the places by the remainders modulo $n$. Steps of $m$ lead from $0$ to the multiples of $m$ modulo $n$. These are the multiples of $g=\gcd(m,n)$, and there are $\frac ng$ of them. So there are $g$ rings of length $\frac ng$. The ring stays whole exactly if $g=1$.
:::

:::atom fld.power.larger-base | How a polynomial falls apart
Let $F\subseteq F'$ be fields with $q$ and with $q^m$ elements, and let $f$ be monic and irreducible over $F$, of degree $n$. Let $g=\gcd(m,n)$. Over $F'$ the polynomial $f$ is a product of $g$ different monic irreducible polynomials of degree $\frac ng$.
:::

To see it, take [a field $K'$ with $(q^m)^n$ elements that contains $F'$][^above]. It has $q^{mn}$ elements and contains $F$, and $n$ divides $mn$. So all roots of $f$ lie in $K'$ and form one ring of length $n$ for $x\mapsto x^q$. Now use the same theorem for $F'$. The monic irreducible factors of $f$ over $F'$ belong to the rings of $x\mapsto x^{q^m}$ on these roots.

[^above]: By the last section there is an irreducible polynomial of degree $n$ over $F'$. Divide $F'[X]$ by it.

So for an irreducible polynomial over a finite field the degrees alone decide how it falls apart over a larger one. For the rational numbers this was not so. There, over a field of degree $m$, the degree of each factor is a multiple of $\frac ng$. So a common divisor $g>1$ is needed if $f$ is to fall apart, [but it does not promise it][^mutual]. Over a finite field all the help that the degrees allow is really given.

[^mutual]: $X^2-3$ stays irreducible over $\mathbb{Q}(\sqrt2)$. [Does a root of one equation help with another?](/read/dev.fld.adjoin.reciprocity.three-and-three)

::drills apart

:::recall guess
This was your guess about degree $20$. Why is the fraction that you know now not exactly $\frac1{20}$?
:::

:::write whole-proof proof | The polynomial of a ring, with nothing in front of you
Let $K$ be a finite field that contains a field $F$ with $q$ elements. Let $x\in K$, and let $d\ge1$ be the smallest number with $x^{q^d}=x$. Prove that $P=(X-x)(X-x^q)\cdots(X-x^{q^{d-1}})$ is the minimal polynomial of $x$ over $F$.
+++ hint
Why do the coefficients of $P$ not change if one raises them to the power $q$?
+++ hint
Which other roots has a polynomial over $F$ if it has the root $x$? Are they different?
+++
Let $\varphi(y)=y^q$. It respects sums and products in $K$, is injective, and leaves the elements of $F$ in their place.

*The coefficients of $P$ lie in $F$.* Apply $\varphi$ to all coefficients of $P$. As $\varphi$ respects sums and products, the result is $(X-x^q)(X-x^{q^2})\cdots(X-x^{q^d})$. The last factor is $X-x$, so this is $P$ again. So each coefficient $c$ satisfies $c^q=c$. The polynomial $X^q-X$ has at most $q$ roots in $K$, and the $q$ elements of $F$ are roots. So $c\in F$.

*$P$ divides every polynomial over $F$ with the root $x$.* Let $A\in F[X]$ and $A(x)=0$. Applying $\varphi$ to this equation gives $A(x^q)=0$, and so on. So all $x^{q^i}$ are roots of $A$. They are different for $0\le i<d$: if $\varphi^i(x)=\varphi^j(x)$ with $0\le i<j<d$, then $\varphi^{j-i}(x)=x$ because $\varphi$ is injective, against the choice of $d$. So the product $P$ of the different factors $X-x^{q^i}$ divides $A$.

So $P$ is monic, has coefficients in $F$ and the root $x$, and divides all others with this root. It is the minimal polynomial.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Over a field with $q$ elements the roots of an irreducible polynomial form one ring under $x\mapsto x^q$. Multiply over the ring, and the coefficients fall into the small field.
- So polynomials can be counted by counting elements: $\sum_{d\mid n}dN_d=q^n$. About one monic polynomial of degree $n$ in $n$ is irreducible.
- Over a field with $q^m$ elements one walks round the same ring in steps of $m$. It falls into $\gcd(m,n)$ equal parts.
- One can know how many there are, and that there is one, without seeing any.
:::

## Problems

::problem x.fld.power.degree-six

:::write test proof | How to test a polynomial
Let $F$ be a field with $q$ elements, and let $f\in F[X]$ be monic of degree $n\ge1$.

(a) Show that $f$ is irreducible if and only if $f$ divides $X^{q^n}-X$ and, for every prime divisor $r$ of $n$, $f$ and $X^{q^{n/r}}-X$ have no common factor of degree at least $1$.

(b) Test $X^4+X+1$ and $X^4+X^2+1$ over $\mathbb{F}_2$ in this way.

(c) The polynomial $X^{q^n}-X$ is enormous. How can one find its remainder modulo $f$ without writing it down?
+++ hint
For (a), which degrees can an irreducible factor of $X^{q^m}-X$ have?
+++
(a) By the theorem, the monic irreducible factors of $X^{q^m}-X$ are exactly those whose degree divides $m$, each once.

Let $f$ be irreducible. Then it divides $X^{q^n}-X$. For a prime divisor $r$ of $n$ the degree $n$ does not divide $\frac nr$. So $f$ does not divide $X^{q^{n/r}}-X$, and as $f$ is irreducible, there is no common factor.

Conversely suppose that both conditions hold. Let $P$ be a monic irreducible factor of $f$, of degree $d$. By the first condition $d$ divides $n$. If $d<n$, then $\frac nd$ has a prime divisor $r$, and $d$ divides $\frac nr$. Then $P$ divides $X^{q^{n/r}}-X$, against the second condition. So $d=n$, and $f=P$, as both are monic.

(b) Here $n=4$, and the only prime divisor is $2$. So one looks at $X^{16}-X$ and $X^4-X=X(X+1)(X^2+X+1)$.

For $f=X^4+X+1$: modulo $f$ we have $X^4=X+1$, $X^8=X^2+1$ and $X^{16}=X^4+1=X$. So $f$ divides $X^{16}-X$. And $X^4-X$ has the remainder $1$, so there is no common factor. $f$ is irreducible.

For $f=X^4+X^2+1$: modulo $f$ we have $X^4=X^2+1$, $X^6=X^4+X^2=1$, so $X^{16}=X^4\ne X$ modulo $f$. The first condition fails, and $f$ is not irreducible. In fact $f=(X^2+X+1)^2$.

(c) Let $r_0$ be the remainder of $X$ modulo $f$. Raise it to the power $q$, $n$ times, and after each multiplication replace the result by its remainder modulo $f$. So one never needs a polynomial of degree larger than $2n$. The result $r_n$ is the remainder of $X^{q^n}$, and $r_n-r_0$ is the remainder of $X^{q^n}-X$.
:::

:::write random proof | How many tries?
Let $F$ be a field with $q$ elements and $n\ge2$.

(a) Prove that $N_n\ge\frac{q^n}{2n}$. You may use the estimate $nN_n\ge q^n-2q^{n/2}$ from the text.

(b) Somebody chooses monic polynomials of degree $n$ at random, all with the same chance and each time anew, until one is irreducible. Show that the expected number of tries is at most $2n$.

(c) For which $q$ and $n\ge1$ is $N_n=1$?
+++ hint
In (a), for which $q^n$ is $2q^{n/2}\le\frac{q^n}2$? The few other cases can be done by hand.
+++
(a) We want $2q^{n/2}\le\frac{q^n}2$, that is, $q^{n/2}\ge4$, that is, $q^n\ge16$. Then $nN_n\ge\frac{q^n}2$. With $n\ge2$ and $q^n<16$ there remain $q^n=4$, $8$ and $9$, that is $(q,n)=(2,2),(2,3),(3,2)$. There $N_n$ is $1$, $2$ and $3$, and $\frac{q^n}{2n}$ is $1$, $\frac43$ and $\frac94$.

(b) The chance of success in one try is $w=\frac{N_n}{q^n}\ge\frac1{2n}$. Let $T$ be the number of tries. The tries are independent, so $T>k$ has the chance $(1-w)^k$. The expected value of $T$ is the sum of these chances for $k=0,1,2,\dots$, and this is $\frac1{1-(1-w)}=\frac1w\le2n$.

(c) For $n=1$ we have $N_1=q\ge2$. For $n\ge2$, (a) shows that $N_n=1$ needs $q^n\le2n$. For $q\ge2$ this is true only if $q=2$ and $n=2$: we have $2^2=4$, while $2^n>2n$ for $n\ge3$, and $q^n\ge3^n>2n$ for $q\ge3$. And in fact $N_2=1$ for $q=2$. So $X^2+X+1$ over $\mathbb{F}_2$ is the only irreducible polynomial that is alone in its degree, among the monic ones over all finite fields.
:::
