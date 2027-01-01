---
id: dev.fld.power.returning.steps-that-return
title: Which finite field lies in which?
status: draft
commission: the reading "which-contains-which" of the inquiry "finite-fields" in docs/proposals/levels
mathematics: dev.fld.power.returning.steps-that-return/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes:
  - {atom: fld.power.one-field, capability: apply}
  - {atom: fld.finite.quoted-power-identity, capability: apply}
  - {atom: ring.characteristic.additive-power, capability: apply}
  - {atom: grp.abelian.finite-subgroup-of-field-cyclic, capability: apply}
---

Take a field with $64$ elements. Every element satisfies $x^{64}=x$. Now ask for the solutions of other equations of this kind:

| Equation | Solutions that the degree allows | Solutions that there are |
| --- | --- | --- |
| $x^2=x$ | $2$ | $2$ |
| $x^4=x$ | $4$ | $4$ |
| $x^8=x$ | $8$ | $8$ |
| $x^{16}=x$ | $16$ | $4$ |
| $x^{32}=x$ | $32$ | $2$ |
| $x^{64}=x$ | $64$ | $64$ |

Up to $8$ all goes well. Then it goes wrong, and at the end it is right again. The equation $x^{16}=x$ has no more solutions than $x^4=x$, and $x^{32}=x$ has only $0$ and $1$.

You can check the numbers. The $63$ elements other than $0$ form a cyclic group. In such a group $x^{15}=1$ has [$\gcd(15,63)=3$ solutions][^count], and with $0$ this makes $4$. In the same way $\gcd(31,63)=1$. But this only moves the riddle. Why are the greatest common divisors of $63$ with $1,3,7,15,31$ always numbers of the same form, one less than a power of $2$?

[^count]: Let $c$ generate a cyclic group with $N$ elements, and let $k\ge1$. Write $x=c^j$ with $0\le j<N$. Then $x^k=1$ says that $N$ divides $kj$, that is, $\frac N{\gcd(N,k)}$ divides $j$. There are $\gcd(N,k)$ such $j$.

:::write guess line
There is a field with $4$ elements and one with $8$. Does the first one lie in the second? Guess before you go on, and give a reason.
:::

## Four in eight

It sounds reasonable. Both numbers are powers of $2$, and $4$ is less than $8$. For addition there is no objection either: in the field $\{x+ya+za^2\}$ with $8$ elements, the sums of $1$ and $a$ form a group $\{0,1,a,a+1\}$ with four elements.

But a field also multiplies. The nonzero elements of a subfield with $4$ elements would be a group with $3$ elements inside a group with $7$. And $3$ does not divide $7$.

:::pause
Find another reason, one that does not count the nonzero elements. Look at the large field as a vector space over the small one.
+++
If $S\subseteq E$ are finite fields, $E$ is a vector space over $S$. If $S$ has $s$ elements and the dimension is $k$, then $E$ has $s^k$ elements. But $8$ is not a power of $4$.
:::

From here on $p$ is always a prime, the characteristic of our fields, and $q$ is a power $p^r$ with $r\ge1$.

The second reason says more. If a field with $p^d$ elements lies in one with $p^n$ elements, then $p^n=(p^d)^k$, so $n=dk$. So *$d$ must divide $n$*. In a field with $64=2^6$ elements only $2$, $4$, $8$ and $64$ come into question. A field with $16$ elements cannot lie there. This explains why $x^{16}=x$ cannot have $16$ solutions: by the reasoning of [the last reading][^field] they would form a field.

[^field]: For a prime $p$ and $m\ge1$, the solutions of $x^{p^m}=x$ in a field of characteristic $p$ form a field. [Is there a field with $8$ elements, and is there only one?](/read/dev.fld.power.one-field.eight-elements)

It does not explain why there are $4$ solutions. And we do not know yet whether each divisor $d$ really occurs, and how often.

::drills contain

## An equation is a journey

Look at the equation $x^{16}=x$ once more. To calculate $x^{16}$, one squares four times:

$$x\mapsto x^2\mapsto x^4\mapsto x^8\mapsto x^{16} .$$

So the equation says: *after four steps of squaring, $x$ is back where it began.* And $x^{64}=x$ says that after six steps everybody is back.

Now it is a question about journeys. Let $\varphi(x)=x^2$, and let $\varphi^m$ be $m$ steps. In our field $\varphi^6$ leaves everything in its place. Suppose that an element is back after $4$ steps. It is also back after $6$. Then it is back after $6-4=2$. For from its place after $4$ steps, which is $x$ itself, two more steps lead to its place after $6$ steps, and that is $x$ again.

Conversely, who is back after two steps is back after four, by going the two steps twice. So the solutions of $x^{16}=x$ are the solutions of $x^4=x$. That was the riddle.

::live fld-finite/steps

:::pause
An element is back after $5$ steps and after $6$. What follows? And after $m$ and after $n$ steps?
+++
After $6-5=1$ step it is back, so $x^2=x$, and $x$ is $0$ or $1$. In general one may subtract the smaller number from the larger one again and again. This is Euclid's algorithm, and it ends with the greatest common divisor $g$ of $m$ and $n$. So the element is back after $g$ steps. Conversely, who is back after $g$ steps is back after every multiple of $g$.
:::

## The solutions, counted

Let us say it for a base with $q$ elements in the place of $2$. Let $K$ be a field with $q^n$ elements that contains a field $F$ with $q$ elements, and let

$$\varphi:K\to K,\qquad \varphi(x)=x^q .$$

[This map][^frobenius] is a *symmetry* of $K$. It respects products, and it respects sums, because $q$ is a power of $p$. It is injective, since $x^q=0$ only for $x=0$, and so it is bijective, since $K$ is finite. It leaves the elements of $F$ where they are. And $\varphi^n(x)=x^{q^n}=x$ for all $x$.

[^frobenius]: It is named after Ferdinand Georg Frobenius. A *symmetry*, or automorphism, of a field is a bijective map to itself with $\varphi(x+y)=\varphi(x)+\varphi(y)$ and $\varphi(xy)=\varphi(x)\varphi(y)$.

We know that $x^{q^m}=x$ has the same solutions as $x^{q^g}=x$, where $g=\gcd(m,n)$. How many are there? Now $g$ divides $n$, and this helps.

:::pause
Let $g$ divide $n$. Show that $X^{q^g}-X$ divides $X^{q^n}-X$. What does this say about its roots in $K$?
+++
In general $Y^u-1$ divides $Y^{uv}-1$: put $Z=Y^u$ in $Z^v-1=(Z-1)(Z^{v-1}+\dots+1)$. First take numbers. With $Y=q$ and $u=g$ one sees that $q^g-1$ divides $q^n-1$. Then take polynomials. With $Y=X$ and $u=q^g-1$ one sees that $X^{q^g-1}-1$ divides $X^{q^n-1}-1$. Multiply both by $X$.

The polynomial $X^{q^n}-X$ is the product of all $X-c$ with $c\in K$, each once. So its divisor $X^{q^g}-X$ is the product of $q^g$ of them. So it has $q^g$ different roots in $K$, as many as its degree allows.
:::

:::atom fld.power.returning | What returns after $m$ steps
Let $K$ be a field with $q^n$ elements that contains a field with $q$ elements. Let $m\ge1$ and $g=\gcd(m,n)$. The equations

$$x^{q^m}=x\qquad\text{and}\qquad x^{q^g}=x$$

have the same solutions in $K$. There are exactly $q^g$ of them, and they form a subfield.
:::

For the table at the beginning, $q=2$ and $n=6$. For $m=1,2,3,4,5,6$ the greatest common divisors are $1,2,3,2,1,6$, and the numbers of solutions are $2,4,8,4,2,64$.

Now the riddle with the numbers $63$, $15$ and $31$ is solved as well. Compare the two ways to count. In the cyclic group with $q^n-1$ elements the equation $x^{q^m-1}=1$ has $\gcd(q^m-1,\,q^n-1)$ solutions. In the field there are $q^g-1$ of them. So

$$\gcd(q^m-1,\;q^n-1)=q^{\gcd(m,n)}-1 .$$

This is a statement about integers, and [it has a proof that needs no field][^euclid].

[^euclid]: For $m\ge n$ we have $q^m-1=q^{m-n}(q^n-1)+(q^{m-n}-1)$. So $q^m-1$ and $q^n-1$ have the same common divisors as $q^{m-n}-1$ and $q^n-1$. One may subtract the smaller exponent from the larger one, as Euclid does, until one exponent is $0$. Then the other one is $\gcd(m,n)$. If one subtracts $n$ from $m$ as often as possible, $r<n$ is left, and $q^r-1$ is the remainder of $q^m-1$ on division by $q^n-1$. This holds for every integer $q\ge2$.

::proofs steps-or-powers

::drills count

## Every divisor, once

Now everything is ready. Let $E$ have $p^n$ elements. Take $q=p$. For each divisor $d$ of $n$ the solutions of $x^{p^d}=x$ form a subfield $E_d$ with $p^d$ elements. On the other hand let $S$ be any subfield. We have seen that $S$ has $p^d$ elements, where $d$ divides $n$. All its elements satisfy $x^{p^d}=x$. So $S$ lies in $E_d$, and both have $p^d$ elements. So $S=E_d$.

:::atom fld.finite.divisors | The subfields
Let $p$ be a prime, and let $E$ be a field with $p^n$ elements. For each divisor $d\ge1$ of $n$ it has exactly one subfield with $p^d$ elements, and it has no others. The one for $a$ lies in the one for $b$ exactly if $a$ divides $b$.
:::

So the subfields of a field with $4096=2^{12}$ elements are [arranged like the divisors of $12$][^twelve]. And in our field with $64$ elements there is a field with $4$ and one with $8$ elements. Neither lies in the other. [Together they cover][^sixtyfour] only $4+8-2=10$ elements.

[^twelve]: ![twelve]
  Left the divisors of $12$, right the numbers of elements of the subfields. A line leads up from each one to the next larger ones that contain it.

[^sixtyfour]: ![sixtyfour]
  The $64$ elements. The two closed curves are the subfields with $4$ and with $8$ elements. They share $0$ and $1$. The other $54$ elements lie in no smaller field.

:::pause no
One has a field with $4$ elements in the hand and wants to put it into a field with $64$ elements. Is there only one way to do it?
+++
There is only one *place*, since there is only one subfield with $4$ elements. But there are two ways to put it there. The small field has the symmetry $x\mapsto x^2$, which exchanges its two elements other than $0$ and $1$. One can apply it first. There is no third way, since $0$ and $1$ must go to $0$ and $1$, and the two other elements to the two other elements of the subfield.
:::

::drills lattice

## All the symmetries

A symmetry *over $F$* is one that leaves each element of $F$ in its place. The powers of $\varphi$ are such symmetries. Are there others?

First the powers. We have $\varphi^n=\mathrm{id}$. If $\varphi^k=\mathrm{id}$ with $k\ge1$, then all $q^n$ elements are roots of $X^{q^k}-X$, so $q^k\ge q^n$ and $k\ge n$. So $\mathrm{id},\varphi,\dots,\varphi^{n-1}$ are $n$ different symmetries.

:::pause
Show that there are at most $n$ symmetries of $K$ over $F$. Begin with an element $c$ whose powers are all the nonzero elements of $K$.
+++
There is such a $c$, as the group of nonzero elements is cyclic. Every element of $K$ is $0$ or a power of $c$. So a symmetry is known as soon as one knows where it sends $c$. The space $K$ has dimension $n$ over $F$, so the $n+1$ elements $1,c,\dots,c^n$ are linearly dependent. This gives a polynomial $f\ne0$ over $F$ of degree at most $n$ with $f(c)=0$. A symmetry over $F$ does not move the coefficients of $f$. So it sends $c$ to a root of $f$, and there are at most $n$ of these.
:::

:::atom fld.frobenius.finite | One map makes them all
Let $K$ be a field with $q^n$ elements that contains a field $F$ with $q$ elements. The symmetries of $K$ over $F$ are $\mathrm{id},\varphi,\varphi^2,\dots,\varphi^{n-1}$ with $\varphi(x)=x^q$. They are $n$ different ones, and $\varphi^n=\mathrm{id}$.
:::

So the symmetries of $K$ over $F$ form a cyclic group with $n$ elements. Such a group has [one subgroup for each divisor of $n$][^subgroups]. And $K$ has one field above $F$ for each divisor of $n$. This is no accident. The field with $q^d$ elements consists of all that $\varphi^d$ leaves in its place. The larger the steps, the fewer symmetries there are in the subgroup that $\varphi^d$ generates, and the more elements stay in their place. *Small group, large field.* The order is turned round.

[^subgroups]: [Why has a cyclic group one subgroup for each divisor?](/read/dev.grp.foundations.subgroups-of-cyclic.every-divisor)

This is the first example of a correspondence that holds for many other extensions. Here one can see it with the naked eye.

::drills symmetry

:::recall guess
This was your guess about $4$ and $8$. What is the smallest field that contains both a field with $4$ and a field with $8$ elements?
:::

:::write whole-proof proof | All subfields, with nothing in front of you
Let $p$ be a prime, $n\ge1$, and let $E$ be a field with $p^n$ elements. Prove: for each divisor $d\ge1$ of $n$ there is exactly one subfield with $p^d$ elements, and there are no other subfields.
+++ hint
A subfield $S$ makes $E$ into a vector space. Which equation do the elements of $S$ satisfy?
+++ hint
For the existence, show that $X^{p^d}-X$ divides $X^{p^n}-X$.
+++
*No others.* Let $S$ be a subfield. It contains the multiples of $1$, which form a field with $p$ elements. So it has $p^d$ elements for some $d\ge1$. As $E$ is a vector space over $S$, of dimension $k$ say, $p^n=p^{dk}$, and $d$ divides $n$.

*At most one.* All elements of a subfield with $p^d$ elements satisfy $x^{p^d}=x$. This equation has at most $p^d$ solutions in $E$. So the subfield is the set of all its solutions.

*At least one.* Let $d$ divide $n$. Let $E_d$ be the set of solutions of $x^{p^d}=x$ in $E$. It contains $0$ and $1$ and is closed under products and inverses. It is closed under sums, because $(x+y)^{p^d}=x^{p^d}+y^{p^d}$, and under $x\mapsto-x$, because $-x$ is a sum of $p-1$ terms $x$. So it is a subfield. Now $p^d-1$ divides $p^n-1$, so $X^{p^d-1}-1$ divides $X^{p^n-1}-1$, and $X^{p^d}-X$ divides $X^{p^n}-X$. The latter is the product of all $X-c$ with $c\in E$. So $X^{p^d}-X$ is a product of $p^d$ different factors $X-c$, and $E_d$ has $p^d$ elements.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Let $p$ be a prime. A field with $p^n$ elements has a subfield with $p^d$ elements exactly if $d$ divides $n$, and not already if $p^d\le p^n$. Then it has only one.
- The equation $x^{q^m}=x$ says that $x$ is back after $m$ steps of $x\mapsto x^q$. Who is back after $m$ steps and after $n$ is back after $\gcd(m,n)$.
- The powers of this one map are all the symmetries over the small field.
- An equation with a high power may be a short journey. Ask what one step does.
:::

## Problems

::problem x.fld.power.which-return

:::write small-in-large proof | Two fields inside a third
Let $p$ be a prime, let $E$ be a field with $p^n$ elements, and let $A$ and $B$ be its subfields with $p^a$ and $p^b$ elements.

(a) How many elements has $A\cap B$?

(b) How many elements has the smallest subfield that contains both?

(c) Let $n>1$. Show that the subfields of $E$ other than $E$ itself do not cover $E$.
+++ hint
For (c), how many elements can the subfields have together, if each of them has at most $p^{n/2}$?
+++
(a) $A\cap B$ is a subfield. It consists of the $x$ with $x^{p^a}=x$ and $x^{p^b}=x$. These are back after $a$ and after $b$ steps of $x\mapsto x^p$, so after $g=\gcd(a,b)$ steps, and conversely. As $g$ divides $n$, there are $p^g$ of them.

(b) A subfield with $p^c$ elements contains $A$ and $B$ exactly if $a$ and $b$ divide $c$. The smallest such $c$ is the least common multiple $l$ of $a$ and $b$, which divides $n$. The subfield with $p^l$ elements lies in all the others that contain $A$ and $B$. So the answer is $p^l$.

(c) Each such subfield has $p^d$ elements, where $d$ divides $n$ and $d<n$, so $d\le\frac n2$. There is at most one for each $d$. Let $m$ be the largest integer with $m\le\frac n2$. Together they have at most $p+p^2+\dots+p^m$ elements. This is less than $p^{m+1}$. And $m+1\le n$, since $n\ge2$. So some element of $E$ is left. (Here is another way: an element whose powers are all the nonzero elements lies in no smaller field.)
:::

:::write equation-in-many proof | One polynomial, many fields
Let $p$ be a prime, and $f=X^{p^m}-X$ with $m\ge1$.

(a) In a field with $p^n$ elements, $f$ has $p^{\gcd(m,n)}$ roots. For which $n$ does it split into factors of degree $1$? For which $n$ has it only the $p$ roots $0,1,\dots,p-1$?

(b) Let $p=2$ and $n=4$. Find all numbers $k$ with $2\le k\le16$ for which the solutions of $x^k=x$ in a field with $16$ elements form a field.
+++ hint
In (b), write $x^{k-1}=1$ and use that the group of nonzero elements is cyclic with $15$ elements.
+++
(a) It splits exactly if it has $p^m$ roots, because its roots are simple: the derivative is $-1$. So exactly if $\gcd(m,n)=m$, that is, if $m$ divides $n$. It has only $p$ roots exactly if $m$ and $n$ have no common divisor except $1$.

(b) The nonzero solutions are those with $x^{k-1}=1$. There are $\gcd(k-1,15)$ of them, so together with $0$ there are $2$, $4$, $6$ or $16$ solutions. A subfield has $2$, $4$ or $16$ elements. Conversely, for each divisor $e$ of $15$ the group has only one subgroup with $e$ elements. So if $\gcd(k-1,15)$ is $1$, $3$ or $15$, the solutions are the nonzero elements of the subfield with $2$, $4$ or $16$ elements and $0$. If it is $5$, there are $6$ solutions and no field. So the answer is: all $k$ except those with $\gcd(k-1,15)=5$. These are $k=6$ and $k=11$.
:::
