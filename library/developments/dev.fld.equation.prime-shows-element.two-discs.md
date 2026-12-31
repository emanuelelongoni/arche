---
id: dev.fld.equation.prime-shows-element.two-discs
title: What does an equation modulo $2$ know about its complex roots?
status: draft
commission: the reading "how-can-group-found-without" of the inquiry "group-of-equation" in docs/proposals/levels
mathematics: dev.fld.equation.prime-shows-element.two-discs/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes:
  - {atom: fld.equation.values, capability: apply}
  - {atom: fld.power.orbit-polynomial, capability: apply}
  - {atom: fld.inverse-galois.discriminant, capability: apply}
  - {atom: ring.characteristic.additive-power, capability: apply}
---

The equation $x^5-x-1=0$ has [one real root][^one], $1.1673\ldots$, and four other complex ones. Now calculate with $0$ and $1$ only, where $1+1=0$. There

$$x^5-x-1=(x^2+x+1)(x^3+x^2+1) .$$

Calculate with the remainders modulo $3$, and the polynomial [does not factor at all][^three-test].

[^one]: The derivative $5x^4-1$ is $0$ at $\pm a$ with $a=5^{-1/4}$. The local maximum at $-a$ has the value $\frac45a-1<0$. So the function is negative up to $a$, and from there it increases. At $1.1673$ it is negative and at $1.1674$ positive. And the roots are different, since at $\pm a$ the value is not $0$, and a complex root with $x^4=\frac15$ would give $-\frac45x=1$, so $x$ would be real.

[^three-test]: Modulo $3$ we have $x^3=x$ for every remainder $x$, so $x^5-x=0$ and $x^5-x\pm1$ has no root. The irreducible polynomials of degree $2$ with leading coefficient $1$ are $x^2+1$, $x^2+x+2$ and $x^2-x+2$. Dividing $x^5-x\pm1$ by them leaves $\pm1$, $x\pm1$ and $x\pm1$. So there is no factor of degree $1$ or $2$, and both polynomials are irreducible. We shall need the second one later. Modulo $2$ the two factors above have no root, so they are irreducible too.

These two facts are enough to know that *each* of the $120$ permutations of the five complex roots is a symmetry.

:::write guess line
How can remainders say anything about complex numbers? What would you like to know first?
:::

## A number without a remainder

One wants to say: "take the five roots modulo $2$". But what is the remainder of $1.1673\ldots$ modulo $2$? Neither $0$ nor $1$ will do. The number $\alpha=1.1673\ldots$ satisfies $\alpha^5-\alpha-1=0$. A remainder that respects sums and products would satisfy this equation modulo $2$, but $0$ and $1$ both give the value $1$ there.

Let us look at an easier case. Which remainder modulo $5$ has $i$? In the remainders modulo $5$ there are two numbers with the square $-1$, namely $2$ and $3$. So one can send $i$ to $2$, and $a+bi$ to $a+2b$. Or one can send $i$ to $3$. Both maps respect sums and products of the numbers $a+bi$ with whole $a$ and $b$. Neither of them is better than the other. And they differ by the complex conjugation.

:::pause
What happens with $i$ modulo $3$, and what modulo $2$?
+++
Modulo $3$ no remainder has the square $-1$. But there is a field with nine elements in which $-1$ has two square roots $j$ and $-j$. So $i$ can go to $j$ or to $-j$. Modulo $2$ we have $-1=1$, and $x^2+1=(x+1)^2$. There $i$ can go only to $1$, and so can $-i$. The two roots have become one.
:::

So we do not reduce numbers. *We map a ring into a field of characteristic $p$*, and we get used to having several such maps.

## The ring of the roots

Let $f$ be a polynomial with whole coefficients, leading coefficient $1$ and different complex roots $\alpha_1,\dots,\alpha_n$. Let $R=\mathbb{Z}[\alpha_1,\dots,\alpha_n]$ be the ring of all numbers that one gets from the roots and the whole numbers by adding, subtracting and multiplying. There are no denominators in it. Let $p$ be a prime for which $f$ has no multiple root modulo $p$. And let $\Omega$ be an algebraically closed field of characteristic $p$, a place large enough for everything.

*There is a ring homomorphism $\varphi\colon R\to\Omega$.* For this we need that $1$ is not a multiple of $p$ in $R$.

:::pause
Let $r\in R$ be rational. Why is $r$ a whole number? (Think of an equation for $r$.)
+++
$r=P(\alpha_1,\dots,\alpha_n)$ with whole coefficients. The product of all $T-P(\alpha_{\pi(1)},\dots,\alpha_{\pi(n)})$ has [whole coefficients][^values], begins with a power of $T$, and has the root $r$. A rational root of such a polynomial is whole.
:::

[^values]: The permutations only exchange the factors. [What can one know about the roots of an equation without finding them?](/read/dev.fld.equation.symmetric.whole-sums)

So $\frac1p$ does not lie in $R$, and $pR$ is not all of $R$. Every element of $R$ is a sum of whole multiples of the finitely many products $\alpha_1^{k_1}\cdots\alpha_n^{k_n}$ with $k_i<n$. So $R/pR$ is a *finite* ring with $1\ne0$. Take a proper ideal with as many elements as possible. No proper ideal contains it without being equal to it. So if one divides by it, the result is a finite field of characteristic $p$, and it has a copy in $\Omega$.

*Each such map $\varphi$ sends the $n$ complex roots to the $n$ roots modulo $p$, one to one.* For $f=\prod(x-\alpha_i)$ becomes $\bar f=\prod(x-\varphi(\alpha_i))$, and $\bar f$ has no multiple root by our choice of $p$.

So [each map is a set of $n$ threads][^discs] from the disc of the complex roots to the disc of the roots modulo $p$.

[^discs]: ![discs]
  On the left the five complex roots of $x^5-x-1$. On the right its five roots in characteristic $2$. The arrows on the right lead from each root to its square. The threads are one of the maps $\varphi$. (Which root belongs to which is only an example.)

## How much do two maps differ?

One could try all $n!$ ways to put the threads. How many of them come from a map $\varphi$? As many as the group has elements.

:::atom fld.equation.places-modulo-p | The roots in characteristic $p$
Let $f$, $R$, $p$ and $\Omega$ be as above, and let $G$ be the group of $f$ over $\mathbb{Q}$.

(a) There is a ring homomorphism $\varphi\colon R\to\Omega$. Each one maps the $n$ roots of $f$ one to one onto the roots of $f$ modulo $p$.

(b) If $\varphi$ and $\psi$ are two such homomorphisms, there is exactly one $\sigma\in G$ with $\psi=\varphi\circ\sigma$.
:::

The first idea for (b) is this. Take one root $\alpha$ and the polynomial $\prod_{\sigma\in G}(T-\sigma(\alpha))$. Its coefficients are fixed by $G$, so they are rational, so they are whole. Both maps send it to the same polynomial. So $\psi(\alpha)$ is one of the numbers $\varphi(\sigma(\alpha))$.

:::pause no
Is (b) proved with this?
+++
Not yet. One gets a $\sigma$ for this root $\alpha$. For the next root one may get another $\sigma$. What we need is *one* symmetry for all roots at once.
:::

The way out is to treat all roots at once, with the help of letters. Let $u_1,\dots,u_n$ and $T$ be letters and

$$N=\prod_{\sigma\in G}\bigl(T-u_1\sigma(\alpha_1)-\dots-u_n\sigma(\alpha_n)\bigr) .$$

Again its coefficients are fixed by $G$ and lie in $R$, so they are whole. So $\varphi$ and $\psi$ send $N$ to the same polynomial $\bar N$. Look at $\bar N$ through $\psi$: the factor for the identity shows that $\bar N$ becomes $0$ if one puts $T=\sum u_i\psi(\alpha_i)$. Look at it through $\varphi$: then this says

$$\prod_{\sigma\in G}\Bigl(\sum_iu_i\bigl(\psi(\alpha_i)-\varphi(\sigma(\alpha_i))\bigr)\Bigr)=0 .$$

These are polynomials in the letters over a field. A product of them is $0$ only if one factor is. So for one $\sigma$ all coefficients of the letters are $0$: $\psi(\alpha_i)=\varphi(\sigma(\alpha_i))$ for *all* $i$. As the roots generate $R$, $\psi=\varphi\circ\sigma$. And there is only one such $\sigma$, because $\varphi$ is one to one on the roots.

::drills maps

## The $p$th power is another map

In characteristic $p$ we have $(x+y)^p=x^p+y^p$. So with $\varphi$ also $a\mapsto\varphi(a)^p$ is a ring homomorphism from $R$ to $\Omega$. By the theorem it is $\varphi\circ\sigma$ for exactly one symmetry $\sigma$. This is all:

:::atom fld.equation.prime-shows-element | A prime shows an element of the group
There is exactly one $\sigma\in G$ with $\varphi(\sigma(a))=\varphi(a)^p$ for all $a\in R$. If $f$ modulo $p$ is a product of irreducible polynomials of the degrees $n_1,\dots,n_r$, then $\sigma$ moves the complex roots of $f$ in cycles of the lengths $n_1,\dots,n_r$. If one takes another $\varphi$, one gets a conjugate of $\sigma$ in $G$.
:::

Why these lengths? The threads turn $\sigma$ into the map $x\mapsto x^p$ on the roots modulo $p$. These lie in $\varphi(R)$, which is a finite field: $\varphi$ sends $pR$ to $0$, so the image is finite, and a finite ring inside a field is a field. And there this map moves [the roots of each irreducible factor of $f$ modulo $p$ in one cycle][^orbits].

[^orbits]: [How many polynomials do not factor?](/read/dev.fld.power.orbit-polynomial.counted-by-orbits) In the finite field $\varphi(R)$ the orbits of $x\mapsto x^p$ are the sets of roots of those irreducible polynomials over $\mathbb{F}_p$ that have a root there. The irreducible factors of $\bar f$ are among them, since all roots of $\bar f$ lie in $\varphi(R)$.

::live fld-ask/primes

:::pause
Now solve the riddle of the opening. What do the primes $3$ and $2$ show for $x^5-x-1$? What does the third power of the second symmetry do?
+++
Modulo $3$ the polynomial is irreducible. So there is a symmetry that moves all five roots in one cycle. Modulo $2$ the degrees are $2$ and $3$. So there is a symmetry $\sigma$ with a cycle of length $2$ and one of length $3$. Its third power exchanges two roots and fixes the other three.
:::

[A cycle of five points and an exchange of two of them][^chairs] generate all $120$ permutations. So the group is as large as it can be.

[^chairs]: [Which few permutations give all of them?](/read/dev.grp.permutations.transposition-graph.five-chairs) Some power of the cycle sends one of the two exchanged points to the other. As $5$ is a prime, this power is a cycle of all five points too. Conjugating the exchange with its powers gives the exchanges of all neighbours in this cycle, and these generate everything. (With four points it can fail: $1\to2\to3\to4\to1$ and the exchange of $1$ and $3$ generate only the $8$ symmetries of a square.)

It was lucky that we did not need more. For the two primes show the *cycles* of two symmetries, and not how these lie to each other. If one changes the threads for the prime $2$, one gets a conjugate of $\sigma$. But whichever cycle of length five and whichever exchange one takes, together they generate everything.

::drills cycles

## What no prime can show

:::pause
The group of $x^4+1$ consists of the identity and the three double exchanges of the roots. What follows for the factors of $x^4+1$ modulo a prime $p$?
+++
Modulo $2$ it is $(x+1)^4$. For every other prime it has no multiple root, and the degrees of its factors are the lengths of the cycles of one of these four permutations: $1,1,1,1$ or $2,2$. So it factors modulo *every* prime, although it is irreducible over $\mathbb{Q}$.
:::

:::atom fld.equation.everywhere-reducible | Why some irreducible polynomials factor modulo every prime
Let $f$ be irreducible over $\mathbb{Q}$ of degree $n\ge2$, with whole coefficients and leading coefficient $1$. If no element of its group moves the $n$ roots in one cycle, then $f$ is reducible modulo every prime.
:::

What does one learn from *all* primes? A theorem of Chebotarev says that every element of the group appears for infinitely many primes, and it even says how often. We only report this here.

## From below and from above

A prime gives an element. So primes show that the group is *at least* so large. By this theorem alone they never show that it is not larger, no matter how many of them one tries. For this one needs a bound from above.

Take $f=x^5+20x+16$.

*From above.* Its discriminant is [$1024000000=32000^2$][^disc], a square. So [all symmetries are even][^even], and there are at most $60$.

[^disc]: For different roots the square of the product of all differences is, for the degree $5$, the product of the five numbers $f'(\alpha)$, because each difference occurs there with both signs and there are ten of them. For a root $\alpha$ we have $\alpha f'(\alpha)=5\alpha^5+20\alpha=5(-20\alpha-16)+20\alpha=-80(\alpha+1)$. The product of all $\alpha$ is $-16$, and that of all $\alpha+1$ is $-f(-1)=5$. So $D=\frac{(-80)^5\cdot5}{-16}=1024000000$.

[^even]: [If you know one root of a cubic equation, do you know the others?](/read/dev.fld.equation.other-roots.a-formula-for-two) There one finds the theorem on the discriminant for every degree.

*From below.* Modulo $3$ it is $x^5-x+1$, and this is irreducible, as we saw in the note at the beginning. Modulo $7$ it is $(x+2)(x+3)(x^3+2x^2+5x+5)$. The last factor has the values $5,6,3,2,2,2,1$ at $0,\dots,6$, so it has no root and is irreducible. So the group contains a cycle of length five and one of length three.

:::pause
Put the five roots on a circle in the order of the five-cycle, with the numbers $0,\dots,4$. The other cycle moves three of them. Show that these three follow each other in steps of one or in steps of two.
+++
Look at the two points that it fixes. If they are neighbours, the other three follow each other in steps of one. If not, one may turn the circle so that they are $0$ and $2$. Then the other three are $4,1,3$, and they follow each other in steps of two.
:::

In the second case we number the points in steps of two. This is allowed, since the square of the five-cycle is a five-cycle in the group too. So we may assume that the group contains a cycle on the points $0,1,2$, and the five-cycle turns it into cycles on $1,2,3$ and on $2,3,4$. These three cycles generate [all even permutations][^three]. So the group has exactly $60$ elements.

[^three]: Every even permutation is a product of cycles of length three, and those with three neighbouring numbers are enough. This is a known theorem, and quoted here.

The two bounds have met. This is how one finds a group: from below with primes, which cost little, and from above, here with an expression that the group keeps. (Another bound from above is the degree of the field of all roots, if one knows that it cannot be larger than some number.)

:::pause no
"For $x^5+20x+16$ I have tried the first hundred primes, and every pattern was even. So the group contains only even permutations." Is this a proof?
+++
No. It is a good reason for a guess, and it tells one which expression to ask. (Chebotarev's theorem on the frequencies does not say after how many primes one may stop. There are sharper forms that name a bound for a given polynomial. With such a bound a finite search becomes a proof. We only report this here.) Here the discriminant gives the proof in one line.
:::

## An equation of your own

The primes can speak about [your equation][^own] as well. The list shows the degrees of its irreducible factors modulo each prime below $100$ at which the four roots stay different. The other primes below $100$ are named after it.

[^own]: The equation $x^4+px^2+qx+r$ that you chose on another page about the group of an equation, if you did it in this browser. You can also choose one here.

:::pause
Suppose that the list contains $4$ and also $3+1$. Why does the group then consist of all $24$ permutations? And what do you know if after $25$ primes neither of the two has appeared?
+++
A cycle of length four gives $4\mid|G|$, and one of length three gives $3\mid|G|$. So $G$ has $12$ or $24$ elements. A cycle of length four is odd. The only group with $12$ permutations of four things consists of the even ones. So $G$ has $24$ elements.

That the two have not appeared for $25$ primes proves nothing by our theorem alone. It makes one suspect that $G$ contains no such cycle. A proof can come from above, for example from [the cubic][^cubic]. (For the small coefficients on this page one can also try all equations. A computer did this for $p,q,r$ from $-12$ to $12$: there are $60$ irreducible ones for which neither of the two appears, and for all of them the group consists of the identity and the three double exchanges.)
:::

[^cubic]: [What does a cubic know about an equation of degree four?](/read/dev.fld.inverse-galois.resolvent.three-colours)

::live fld-ask/own show=primes

:::recall guess
This was your question. Is it answered? How do the remainders come to the complex numbers?
:::

:::write whole-proof proof | A prime shows a symmetry, with nothing in front of you
Let $f$ have whole coefficients, leading coefficient $1$ and different complex roots $\alpha_1,\dots,\alpha_n$. Let $R=\mathbb{Z}[\alpha_1,\dots,\alpha_n]$, and let $\varphi$ be a ring homomorphism from $R$ to a field $\Omega$ of characteristic $p$. Suppose that $f$ has no multiple root modulo $p$. Prove that there is a symmetry $\sigma$ in the group $G$ of $f$ with $\varphi(\sigma(\alpha_i))=\varphi(\alpha_i)^p$ for all $i$. You may use that a rational number in $R$ is whole.
+++ hint
One symmetry has to serve all roots. Take a letter for each root.
+++ hint
Compare the images of $\prod_{\sigma\in G}(T-\sum_iu_i\sigma(\alpha_i))$ under $\varphi$ and under $a\mapsto\varphi(a)^p$.
+++
In $\Omega$ we have $(x+y)^p=x^p+y^p$ and $(xy)^p=x^py^p$. So $\psi(a)=\varphi(a)^p$ defines a ring homomorphism $R\to\Omega$.

Let $u_1,\dots,u_n,T$ be letters and $N=\prod_{\sigma\in G}(T-\sum_iu_i\sigma(\alpha_i))$. The elements of $G$ permute the roots, so the coefficients of $N$ lie in $R$. An element of $G$ only exchanges the factors of $N$. So the coefficients are fixed by $G$, and so they are rational. So they are whole. A ring homomorphism to $\Omega$ sends whole numbers to their remainders modulo $p$. So $\varphi$ and $\psi$ send $N$ to the same polynomial $\bar N$.

Applying $\psi$ to the factor with $\sigma=1$ shows that $\bar N=0$ for $T=\sum_iu_i\psi(\alpha_i)$. Applying $\varphi$ to all factors gives
$$\prod_{\sigma\in G}\sum_iu_i\bigl(\psi(\alpha_i)-\varphi(\sigma(\alpha_i))\bigr)=0$$
in $\Omega[u_1,\dots,u_n]$. This ring has no zero divisors. So one factor is $0$, and for this $\sigma$ we have $\varphi(\sigma(\alpha_i))=\psi(\alpha_i)=\varphi(\alpha_i)^p$ for all $i$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A complex root need not have *one* natural image in characteristic $p$. But the ring of the roots has maps into a field of characteristic $p$. If the roots stay different modulo $p$, any two of these maps differ by exactly one symmetry.
- The $p$th power makes one map into another. If the roots stay different, the symmetry that leads from the first to the second has the degrees of the irreducible factors modulo $p$ as its cycle lengths.
- A few primes are often enough to show that all permutations are symmetries.
- Primes give bounds from below. A bound from above can come from an expression that the group keeps, or from the degree of the field of all roots.
- For finding one symmetry for all roots, put a letter before each root.
:::

## Problems

::problem x.fld.equation.patterns

:::write every-degree proof | An equation for every degree
Let $n\ge4$. We want a polynomial of degree $n$ with whole coefficients whose group over $\mathbb{Q}$ consists of all $n!$ permutations.

(a) Let a group $G$ of permutations of $n$ things carry each thing to every other one, and let it contain a cycle of length $n-1$ and an exchange of two things. Show that $G$ contains all permutations.

(b) Show that there is a polynomial $f$ of degree $n$ with whole coefficients and leading coefficient $1$ that is irreducible modulo $2$, has a factor of degree $1$ and an irreducible one of degree $n-1$ modulo $3$, and modulo $5$ has one irreducible factor of degree $2$ and otherwise only different irreducible factors of odd degree.

(c) Conclude.

You may use that over every finite field there are irreducible polynomials of every degree.
+++ hint
For (a), let the long cycle fix the thing $x$. First find an exchange in which $x$ takes part.
+++ hint
For (c), which power of the symmetry for the prime $5$ is an exchange?
+++
(a) Let $c\in G$ be the cycle of length $n-1$, and $x$ the thing that it fixes. Let $G$ contain the exchange of $y$ and $z$. Some $g\in G$ carries $y$ to $x$. Conjugating with $g$ gives an exchange of $x$ and $w=g(z)$ in $G$. Conjugating with the powers of $c$ gives all exchanges of $x$ with another thing. For two different things $u$ and $v$ other than $x$ the exchange of $u$ and $v$ is the product of three of these: $(x\,u)(x\,v)(x\,u)$. So $G$ contains all exchanges, and these generate all permutations.

(b) For the prime $2$ take an irreducible polynomial $f_2$ of degree $n$. For $3$ take $f_3=x\cdot g$ with $g$ irreducible of degree $n-1$. For $5$ take an irreducible $h$ of degree $2$ and multiply it by an irreducible polynomial of degree $n-2$ if $n$ is odd. If $n$ is even, multiply it by $x$ and by an irreducible polynomial of degree $n-3$ other than $x$. All leading coefficients are $1$. By the Chinese remainder theorem, applied to each coefficient, there is a polynomial $f$ with whole coefficients and leading coefficient $1$ that has these three remainders.

(c) Modulo $2$, $3$ and $5$ the polynomial $f$ has only different irreducible factors, and over finite fields these have no multiple roots. So $f$ has no multiple root in $\mathbb{C}$ either, and the theorem can be used for all three primes. The prime $2$ gives a cycle of length $n$, so $G$ carries each root to every other one. The prime $3$ gives a cycle of length $n-1$. The prime $5$ gives a symmetry with one cycle of length $2$ and otherwise cycles of odd lengths. Let $m$ be the product of the odd lengths. The $m$th power of this symmetry is an exchange. By (a) $G$ contains all permutations.
:::

:::write one-root-field proof | When one root generates all
Let $f$ be irreducible over $\mathbb{Q}$ of degree $n$, with whole coefficients and leading coefficient $1$. Suppose that the field $\mathbb{Q}(\alpha)$ of one root contains all roots.

(a) Let $p$ be a prime for which $f$ has no multiple root modulo $p$. Show that all irreducible factors of $f$ modulo $p$ have the same degree.

(b) What does this say about $x^4+x^3+x^2+x+1$ and the primes $p\ne5$? Find the degree for $p=2,3,11,19$.

(c) Use (a) with $x^3-x-1$ and $p=5$ to show that one root of this polynomial does not generate the others.
+++ hint
Which symmetries fix a root?
+++
(a) A symmetry that fixes $\alpha$ fixes $\mathbb{Q}(\alpha)$, so it is the identity. The same holds for each other root $\alpha'$, since $\mathbb{Q}(\alpha')$ is contained in $\mathbb{Q}(\alpha)$ and has the same degree $n$, so the two are equal. Let $\sigma$ be the symmetry for $p$ and $d$ its shortest cycle length. Then $\sigma^d$ fixes a root, so it is the identity. So all cycle lengths divide $d$. As $d$ is the shortest, they are all equal to $d$.

(b) The polynomial is irreducible over $\mathbb{Q}$, by Eisenstein's criterion for the prime $5$ if one puts $x+1$ for $x$. Its roots are the powers $\zeta,\dots,\zeta^4$ of one fifth root of $1$. For $p\ne5$ the polynomial $x^5-1$ has no multiple root modulo $p$, since its derivative $5x^4$ is $0$ only at $0$. So (a) applies. The $p$th power of a root is again a root, and $\varphi(\zeta^p)=\varphi(\zeta)^p$. As $\varphi$ is one to one on the roots, the symmetry $\sigma$ sends each root to its $p$th power, and its cycles have the length of the order of $p$ modulo $5$. For $p=2$ and $p=3$ this is $4$, so the polynomial is irreducible. For $p=11$ it is $1$, and for $p=19$, which leaves the remainder $4$, it is $2$.

(c) $x^3-x-1$ has no rational root, so it is irreducible. Modulo $5$ it has the values $4,4,0,3,4$ at $0,1,2,3,4$. So $2$ is its only root there, and $x^3-x-1=(x-2)(x^2+2x+3)$. The quadratic factor has no root, since $2$ is none of it: $4+4+3=11$. So the degrees are $1$ and $2$, and there is no multiple root. By (a) one root does not generate the others.
:::
