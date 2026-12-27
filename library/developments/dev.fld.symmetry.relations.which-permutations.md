---
id: dev.fld.symmetry.relations.which-permutations
title: Which permutations of the roots are symmetries?
status: draft
commission: the reading "what-may-roots-do" of the inquiry "symmetric-extension" in docs/proposals/levels, for issue 1294 (docs/commissions/first-readings/README.md)
checks: dev.fld.symmetry.relations.which-permutations/checks/
mathematics: dev.fld.symmetry.relations.which-permutations/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes:
  - {atom: fld.embeddings.normal, capability: apply}
  - {atom: fld.embeddings.count, capability: apply}
  - {atom: fld.embeddings.one-root, capability: apply}
  - {atom: grp.actions.orbit, capability: apply}
---

Let $c$ be the positive number with $c^4=2$. The equation $X^4=2$ has four complex solutions:

$$c,\qquad ic,\qquad -c,\qquad -ic .$$

The equation does not care which is which. So let us rename them. Exchange $c$ and $ic$, and leave the other two alone. Does anybody notice?

Somebody does. Before, the first and the third of the numbers had the sum $0$. Now the sum is $ic-c$, and this is not $0$.

There are $24$ ways to permute four things. How many of them send each of the [two pairs][^square] with the sum $0$ to one of these pairs?

[^square]: ![square]
  The four roots in the complex plane. The dashed lines join the roots with the sum $0$.

:::pause
Count them.
+++
Eight. The first root can go to any of the $4$ places. Then the place of its partner is fixed. For the next root there are $2$ places left, and its partner takes the last one.

The four numbers are the corners of a square, and the pairs are its diagonals. The eight permutations are the symmetries of the square.
:::

::live fld-symmetry/rename

::drills notice

But perhaps there are more equations between the four numbers, not so easy to see, which forbid some of the eight. How could one ever be sure to have looked at all equations?

:::write guess line
How many of the eight survive all equations with rational coefficients? Guess, and say in one line what you would try.
:::

## Permutations that respect everything

Instead of looking for equations, look for maps that cannot destroy any.

:::atom fld.galois.group | The automorphisms of an extension
Let $L/K$ be an extension of fields. An *automorphism of $L$ over $K$* is a bijective map $\sigma:L\to L$ with $\sigma(x+y)=\sigma(x)+\sigma(y)$ and $\sigma(xy)=\sigma(x)\sigma(y)$ for all $x,y$ in $L$, and $\sigma(k)=k$ for all $k$ in $K$. With composition these maps form a group, $\operatorname{Aut}(L/K)$.
:::

:::pause
Let $f\ne0$ be a polynomial over $K$ and $a$ a root of $f$ in $L$. Let $\sigma$ be an automorphism of $L$ over $K$. Why is $\sigma(a)$ a root of $f$ again?
+++
The element $f(a)$ is made from $a$ and elements of $K$ by adding and multiplying. The map $\sigma$ respects this, and it fixes the elements of $K$. So $f(\sigma(a))=\sigma(f(a))=\sigma(0)=0$.
:::

So every automorphism sends roots to roots. It never sends two to the same, and there are finitely many. So it permutes the roots of $f$. If $L$ is a [splitting field][^splitting] of $f$, it is even determined by this permutation, for the roots generate $L$. Then we may think of $\operatorname{Aut}(L/K)$ as a group of permutations of the roots. Which ones?

[^splitting]: A field that is generated over $K$ by all roots of $f$, and in which $f$ is a product of factors of degree $1$. [Why does one root of an irreducible polynomial bring all the others?](/read/dev.fld.embeddings.normal.all-or-none)

## Where can one root go?

Begin with one root. It cannot go everywhere: if $f=gh$, a root of $g$ goes to a root of $g$. Within an irreducible factor nothing holds it back.

:::atom fld.symmetry.roots | Orbits of roots
Let $f$ be a polynomial over $K$, not constant, and let $L$ be a splitting field of $f$ over $K$. Two roots $a$ and $b$ of $f$ lie in the same [orbit][^orbit] of $\operatorname{Aut}(L/K)$ if and only if they are roots of the same irreducible factor of $f$ over $K$.
:::

[^orbit]: The orbit of a root consists of all roots to which it can be sent by the group. [What is an arbitrary action made of?](/read/dev.grp.actions.decomposition-into-orbits.pieces)

An automorphism sends the roots of a factor to roots of this factor. Conversely, let $a$ and $b$ be roots of the same irreducible factor. Then there is an embedding of $K(a)$ into $L$ over $K$ that sends $a$ to $b$. It [extends to an embedding of $L$](/atom/fld.embeddings.extend) into some field that contains $L$. And $L$ is a splitting field, so [every embedding of it over $K$](/read/dev.fld.embeddings.normal.all-or-none) into such a field has the image $L$. We have found an automorphism that sends $a$ to $b$.

So to find the orbits, [factor the polynomial][^orbits]. The group need not be known.

[^orbits]: ![orbits]
  The four roots of $(X^2-2)(X^2-3)$ on the real line. Each curve joins the two roots of an orbit over $\mathbb{Q}$.

::drills orbits

## Where can all roots go together?

One root of an irreducible polynomial can go to each other one. But where one goes may decide where others go: if $c$ goes to $ic$, then $-c$ goes to $-ic$. The next statement says that *equations are the only obstacle*.

:::atom fld.symmetry.relations | What is not forbidden is allowed
Let $L$ be a splitting field of $f$ over $K$, and let $r_1,\dots,r_n$ be the different roots of $f$ in $L$. Let $\pi$ be a permutation of these roots. The following are equivalent.

(a) There is an automorphism $\sigma$ of $L$ over $K$ with $\sigma(r_i)=\pi(r_i)$ for all $i$.

(b) Every true equation $P(r_1,\dots,r_n)=0$, where $P$ is a polynomial in $n$ variables over $K$, stays true if each root $r_i$ is replaced by $\pi(r_i)$.
:::

:::aloud
$P(r_1,\dots,r_n)$ | P of r one, and so on, to r n
$\pi(r_i)$ | pi of r i
:::

:::pause
Prove that (b) implies (a). You must construct a map on all of $L$. What are the elements of $L$ made of?
+++
Each element of $L$ can be written as $P(r_1,\dots,r_n)$ with a polynomial $P$ over $K$, for the roots are algebraic and generate $L$. Define

$$\begin{aligned}\sigma\bigl(P(r_1,&\dots,r_n)\bigr)\\&=P\bigl(\pi(r_1),\dots,\pi(r_n)\bigr).\end{aligned}$$

An element can be written in many ways. If $P$ and $Q$ give the same element, then $(P-Q)(r_1,\dots,r_n)=0$ is a true equation. By (b) it stays true, so $P$ and $Q$ give the same value on the right too. This is the whole point.

The map respects sums and products and fixes $K$. A map between fields that respects sums and products and sends $1$ to $1$ is injective. Its image is a field that contains $K$ and all roots, so it is $L$.
:::

That (a) implies (b) you know already: an automorphism respects every equation.

:::note
*Symmetry means that a structure is kept.* A symmetry of the square keeps the distances between its corners. A symmetry of the roots keeps the equations between them. In both cases one asks which permutations do no harm.
:::

## Back to the square

Which of the eight permutations come from automorphisms? We need not look at any more equations. We can count.

The splitting field of $X^4-2$ is $L=\mathbb{Q}(c,i)$. The degree of $\mathbb{Q}(c)$ is $4$, since $X^4-2$ is [irreducible][^eisenstein] over $\mathbb{Q}$. The number $i$ is not in $\mathbb{Q}(c)$, a field of real numbers. So it has degree $2$ over this field, and $L$ has degree $4\cdot2=8$ over $\mathbb{Q}$.

[^eisenstein]: By the criterion of Eisenstein for the prime number $2$. [The statement](/atom/ring.reduction.eisenstein)

:::pause
How many automorphisms has $L$ over $\mathbb{Q}$? And what does this say about the eight permutations?
+++
A field of degree $8$ over $\mathbb{Q}$ has [exactly eight embeddings](/read/dev.fld.embeddings.count.consistent-choices) into $\mathbb{C}$. As $L$ is a splitting field, each has the image $L$. So $L$ has eight automorphisms.

Different automorphisms give different permutations of the roots. Each sends pairs with the sum $0$ to such pairs, and only eight permutations do so. So all eight occur.

What the two equations $c+(-c)=0$ and $ic+(-ic)=0$ do not forbid, no other equation forbids.
:::

One of them is the quarter turn $\sigma$ of the square: $c\mapsto ic\mapsto-c\mapsto-ic\mapsto c$. One is inclined to say that $\sigma$ turns the plane. Does it? Where does it send $i$?

:::pause
Write $i$ with the help of two roots, and find $\sigma(i)$.
+++
$i=\frac{ic}c$. So $\sigma(i)=\frac{\sigma(ic)}{\sigma(c)}=\frac{-c}{ic}=i$.
:::

And $c^2=\sqrt2$ goes to $(ic)^2=-\sqrt2$, to the other side of $0$. So the four corners turn, but [the plane does not turn][^turn] with them. An automorphism knows sums and products. It knows nothing of distances: $1$ and $\sqrt2$ are close together, and their images $1$ and $-\sqrt2$ are not.

[^turn]: ![turn]
  The automorphism $\sigma$. The arrows show what it does with the four roots. The two light points stay, and the two hollow ones change places.

Another of the eight is a real motion of the plane, the reflection $\tau$ in the real axis: $\tau(c)=c$ and $\tau(i)=-i$.

::live fld-symmetry/rename show=field

::drills square

:::recall guess
Did you try to find more equations, or did you look for something else?
:::

## The same number of roots, different groups

An equation between the roots makes the group smaller only if some permutation breaks it. That the sum of all roots is $0$, for example, forbids nothing. If no permutation breaks any equation, all $n!$ are allowed.

This happens for $X^3-2$. Its splitting field is $\mathbb{Q}(\sqrt[3]2,\omega)$ with $\omega=\cos120^\circ+i\sin120^\circ$, a root of $X^2+X+1$. It has degree $3\cdot2=6$, because $\omega$ is not real. So there are six automorphisms, and all six permutations of the three roots occur.

Now take $X^3-3X+1$. It is irreducible over $\mathbb{Q}$ too, for neither $1$ nor $-1$ is a root. But if $a$ is a root, then $a^2-2$ is another one.

:::pause
Check this. Then find out how many permutations of the three roots are allowed.
+++
Let $a^3=3a-1$, and let $b=a^2-2$. Then $a^4=3a^2-a$ and $a^6=(3a-1)^2=9a^2-6a+1$, so

$$\begin{aligned}b^3-3b+1&=a^6-6a^4+12a^2-8\\&\quad-3a^2+6+1\\&=(9-18+12-3)a^2\\&\quad+(-6+6)a+0=0 .\end{aligned}$$

And $b\ne a$, since $a$ has degree $3$ and is not a root of $X^2-X-2$. The three roots have the sum $0$, so the third is $-a-b$. It is different from $a$ and $b$, for an irreducible polynomial over $\mathbb{Q}$ has no multiple root.

So $\mathbb{Q}(a)$ contains all roots, and an automorphism is known as soon as the image of $a$ is known. There are at most three. And $a$ can go to each root, so there are exactly three.

If $a$ goes to $b$, then $b$ goes to $b^2-2=a^4-4a^2+2=-a^2-a+2=-a-b$, the third root. So the three permutations are the identity and the two ways to go around in a circle. An exchange of two roots is forbidden.
:::

::live fld-symmetry/rename show=cubic

The two polynomials look alike. To see the difference we needed no formula for the roots of the second one, only an equation between them.

::drills size

:::write whole-proof proof | What is not forbidden is allowed, without looking back
Let $L$ be a splitting field of a polynomial $f$ over $K$, with the different roots $r_1,\dots,r_n$. Let $\pi$ be a permutation of the roots such that every true equation $P(r_1,\dots,r_n)=0$ with a polynomial $P$ over $K$ stays true if each $r_i$ is replaced by $\pi(r_i)$. Prove that there is exactly one automorphism of $L$ over $K$ that permutes the roots as $\pi$ does.
+++ hint
Write an element of $L$ as a polynomial in the roots.
+++ hint
What if an element can be written in two ways?
+++
The roots are algebraic over $K$ and generate $L$. So each element of $L$ has the form $P(r_1,\dots,r_n)$ with a polynomial $P$ over $K$. An automorphism as wanted must send it to $P(\pi(r_1),\dots,\pi(r_n))$. So there is at most one.

To see that this defines a map, let $P(r_1,\dots,r_n)=Q(r_1,\dots,r_n)$. Then $(P-Q)(r_1,\dots,r_n)=0$. By assumption $(P-Q)(\pi(r_1),\dots,\pi(r_n))=0$, so both ways of writing give the same image.

Call the map $\sigma$. It respects sums and products, because one may add and multiply polynomials before or after putting in numbers. The constant polynomials show that it fixes $K$, and the polynomial $X_i$ shows that $\sigma(r_i)=\pi(r_i)$.

If $x\ne0$, then $\sigma(x)\sigma(x^{-1})=\sigma(1)=1$, so $\sigma(x)\ne0$. Hence $\sigma$ is injective. Its image is a field that contains $K$ and, as $\pi$ is a permutation, all roots. So it is $L$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A permutation of the roots is a symmetry over $K$ exactly if it keeps all equations between them with coefficients in $K$.
- To forbid a permutation, one equation is enough. To allow it, find an automorphism, or count.
- To define a map on things that have many names, show that the result does not depend on the name.
- The orbits of the roots are seen from the irreducible factors of the polynomial over $K$.
- An automorphism may turn the picture of the roots and still not be a turn of the plane.
:::

## Problems

::problem x.fld.symmetry.three-pairs

:::write pentagon proof | The five corners of a pentagon
Let $\zeta=\cos72^\circ+i\sin72^\circ$, a fifth of a turn. The solutions of $X^5=1$ are $1,\zeta,\zeta^2,\zeta^3,\zeta^4$, the corners of a [regular pentagon][^pentagon]. You may use that $1+X+X^2+X^3+X^4$ is irreducible over $\mathbb{Q}$.

(a) Which permutations of the five corners come from automorphisms of $\mathbb{Q}(\zeta)$ over $\mathbb{Q}$? How many are there?

(b) Which of them are symmetries of the pentagon, that is, send neighbours to neighbours? What do the others do with the five sides?

(c) The square of the length of a side is $s=(\zeta-1)(\zeta^{-1}-1)$, and that of a diagonal is $d=(\zeta^2-1)(\zeta^{-2}-1)$. Show that an automorphism exchanges $s$ and $d$. Then find $s+d$ and $sd$, and so $s$ and $d$, without any angle.
+++ hint
In (a), the image of $\zeta$ decides everything.
+++ hint
In (c), $s=2-\zeta-\zeta^{-1}$. Use $1+\zeta+\zeta^2+\zeta^3+\zeta^4=0$.
+++
(a) An automorphism fixes $1$. It sends $\zeta$ to a root of $1+X+X^2+X^3+X^4$, so to $\zeta^k$ with $k=1,2,3$ or $4$, and each of these occurs, by the statement on orbits: all roots are powers of $\zeta$, so $\mathbb{Q}(\zeta)$ is a splitting field. Then $\zeta^j$ goes to $\zeta^{jk}$. So there are four, one for each $k$.

(b) Neighbours are the corners whose quotient is $\zeta$ or $\zeta^{-1}$. After the automorphism the quotient is $\zeta^k$ or $\zeta^{-k}$. So for $k=1$ and $k=4$ neighbours go to neighbours: these are the identity and the reflection in the real axis. For $k=2$ and $k=3$ the five sides go to the five diagonals. The pentagon becomes a star.

(c) The automorphism with $\zeta\mapsto\zeta^2$ sends $s$ to $d$, and $d$ to $(\zeta^4-1)(\zeta^{-4}-1)=(\zeta^{-1}-1)(\zeta-1)=s$. Let $u=\zeta+\zeta^{-1}$ and $v=\zeta^2+\zeta^{-2}$. Then $u+v=-1$, and $uv=\zeta^3+\zeta^{-1}+\zeta+\zeta^{-3}=u+v=-1$, since $\zeta^3=\zeta^{-2}$. As $s=2-u$ and $d=2-v$,

$$\begin{aligned}s+d&=4+1=5,\\sd&=4-2(u+v)+uv=5 .\end{aligned}$$

So $s$ and $d$ are the roots of $X^2-5X+5$. The diagonal is the longer one, so $s=\frac{5-\sqrt5}2$ and $d=\frac{5+\sqrt5}2$.
:::

[^pentagon]: ![pentagon]
  The same five points, joined in two ways. The light one is $1$.
