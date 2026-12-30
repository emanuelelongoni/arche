---
id: dev.fld.radical.real.no-shortcut
title: What can real root signs do if all roots are real?
status: draft
commission: the reading "why-must-cubic-equations-with" of the inquiry "radicals" in docs/proposals/levels/designs/radicals.yaml
mathematics: dev.fld.radical.real.no-shortcut/mathematics.yaml
assumes: []
raised: 2026-12-30
mathematics-changed: yes
---

The three roots of $x^3-3x+1$ are the real numbers $2\cos40°$, $2\cos80°$ and $2\cos160°$. But [the formula](/read/dev.fld.radical.cubic.six-and-two) asks for a cube root of $\omega=\frac{-1+\sqrt{-3}}2$, and this number is not real.

Let us avoid it. Write the cube root as $a+bi$ with real $a$ and $b$, and calculate $a$ and $b$ from real numbers. Since $|\omega|=1$, also $a^2+b^2=1$. The real part of $(a+bi)^3$ is $a^3-3ab^2$, and it has to be $-\frac12$. So

$$a^3-3a(1-a^2)=4a^3-3a=-\tfrac12 .$$

Put $x=2a$, and multiply by $2$. The equation becomes

$$x^3-3x+1=0 .$$

We are back at the start.

:::write guess line
The start and the end are real. Is there a better way, with roots of real numbers and only real values, perhaps with a fifth root or a tenth root in it? Or can one know that there is none?
:::

## Three points on a circle

What does the formula do? The cube roots of a number $\cos\theta+i\sin\theta$ are three points [on the circle][^circle] at the angles $\frac\theta3$, $\frac\theta3+120°$ and $\frac\theta3+240°$. The three roots of the equation are twice the shadows of these points on the real axis.

[^circle]: ![circle]
  The three cube roots of $\omega$ at the angles $40°$, $160°$ and $280°$. Below each point lies half a root of $x^3-3x+1$.

::live fld-radical/shadows

:::pause
Let $x=2\cos\varphi$. Use $\cos3\varphi=4\cos^3\varphi-3\cos\varphi$ to show that $x^3-3x=2\cos3\varphi$. Which angle has to be divided by three for $x^3-3x+1=0$?
+++
$x^3-3x=8\cos^3\varphi-6\cos\varphi=2\cos3\varphi$. This should be $-1$, so $\cos3\varphi=-\frac12$ and $3\varphi=120°$. The other solutions are $3\varphi=480°$ and $3\varphi=840°$.
:::

So for real roots the cube root of a complex number is [a third of an angle](/read/dev.fld.draw.required.out-of-reach) in disguise. In 1572 Rafael Bombelli found a way back from the complex numbers. The formula for $x^3=15x+4$ gives $\sqrt[3]{2+11i}+\sqrt[3]{2-11i}$. He noticed that $(2+i)^3=2+11i$. So the sum is $(2+i)+(2-i)=4$.

:::pause no
"So for each cubic with three real roots one only has to look carefully, and the complex cube root can be found in the same way." Is this right?
+++
No. To find $2+i$ Bombelli needed the root $4$. The real part $2$ of $2+i$ is half of a root. If no root is rational, there is no cube root $a+bi$ with a rational $a$, because $2a$ would be a root. Then one is where we began.
:::

## A real root sign has lonely roots

What would a way through real numbers be? A [tower](/read/dev.fld.radical.tower.out-and-back) in which all fields are real:

$$\begin{aligned}&K=K_0\subseteq K_1\subseteq\cdots\subseteq K_m\subseteq\mathbb R,\\ &K_i=K_{i-1}(a_i),\quad a_i^{n_i}\in K_{i-1} .\end{aligned}$$

We may assume that all $n_i$ are primes. For $\sqrt[6]c=\sqrt[3]{\sqrt c}$ is made in two steps, and so on.

Take one such step. Let $E$ be a real field, $q$ a prime and $b$ a real number with $b^q\in E$, but $b\notin E$.

:::write full-degree proof | It does all or nothing
Show that $x^q-b^q$ is irreducible over $E$. So the degree of $E(b)$ over $E$ is $q$.
+++ hint
All complex roots of $x^q-b^q$ have the absolute value $|b|$. Look at the last coefficient of a factor of degree $k$.
+++
Let $g$ be a factor over $E$ with leading coefficient $1$ and degree $k$, where $1\le k<q$. Its last coefficient is, up to the sign, a product of $k$ roots. So it has the absolute value $|b|^k$, and this lies in $E$. Also $|b|^q=|b^q|$ lies in $E$. As $k$ and $q$ are coprime, $rk+sq=1$ for some integers $r,s$. So $|b|=(|b|^k)^r(|b|^q)^s\in E$, and $b\in E$. This is excluded.
:::

So such a step has a prime degree $q$. Is it Galois?

:::pause
Where are the other roots of $x^q-b^q$? For which $q$ do they lie in $E(b)$?
+++
They are $b$ times the $q$th roots of $1$. For $q=2$ there is only $-b$ besides $b$, and it lies in $E(b)$. For an odd $q$ only $1$ is a real $q$th root of $1$. So all other roots are not real, and they do not lie in the real field $E(b)$.
:::

*A real root sign with an odd prime exponent is never Galois. A square root always is.* This is the whole difference, and it decides everything.

::drills lonely

## Real roots need Galois steps

Let now $f$ be irreducible over the real field $K$, and let all its roots be real. Let $L$ be the field that they generate. It is Galois over $K$, and it is real. Suppose that a real tower contains a root $\alpha$ of $f$.

We want to see that the degree of $L$ over $K$ is a power of $2$. So suppose that an odd prime $p$ divides it.

*First step.* We make the problem small. The group of $L$ over $K$ has a number of elements that is divisible by $p$. So [it contains an element of order $p$](/read/dev.grp.actions.cauchy.rotating-tuples).

:::pause
This symmetry $\sigma$ moves some root of $f$. Find one of order $p$ that moves the root $\alpha$.
+++
Let $\sigma$ move the root $\beta$. [Some symmetry $\tau$ sends $\alpha$ to $\beta$](/read/dev.fld.symmetry.relations.which-permutations), since $f$ is irreducible. Then $\tau^{-1}\sigma\tau$ moves $\alpha$: it sends $\alpha$ to $\tau^{-1}(\sigma(\beta))$, and this is not $\tau^{-1}(\beta)=\alpha$. It has the order $p$ too.
:::

Let $F$ consist of all elements of $L$ that this symmetry fixes. Then $L$ is Galois over $F$ of degree $p$. The root $\alpha$ is not in $F$, and there is no field between $F$ and $L$. So $L=F(\alpha)$.

*Second step.* Build the real tower again, but begin with $F$ in the place of $K$. Leave out the steps that change nothing. The tower ends in a field that contains $\alpha$, and so all of $L$. Let us look for the first field of the tower that contains $L$. Let $E$ be the field before it. The step is $E\subset E(b)$ with $b^q\in E$.

:::pause
$E$ does not contain $L$. So what is $L\cap E$? What can you say about [the group of $L$ over the larger base $E$](/read/dev.fld.symmetry.larger-base.what-is-left)?
+++
$L\cap E$ lies between $F$ and $L$ and is not $L$, so it is $F$. So the smallest field $LE$ that contains $L$ and $E$ is Galois over $E$ of degree $p$, as $L$ was over $F$.
:::

*Third step.* [So $LE$ lies between $E$ and $E(b)$][^first], and it is larger than $E$. The step has the prime degree $q$, so $LE=E(b)$ and $q=p$. And $LE$ is Galois over $E$. But a real root sign with an odd prime exponent is never Galois. This is a contradiction.

[^first]: ![first]
  The step at which the tower reaches $L$ for the first time. The dark line is Galois of degree $p$. If $E(b)$ is the same field as $LE$, it would have to be Galois too.

So no odd prime divides the degree of $L$. *For real roots a real tower would need a Galois step of odd degree, and no real root sign makes one.*

:::atom fld.radical.real-by-real | Real root signs do no more than square roots
Let $K$ be a field of real numbers, and let $f$ be irreducible over $K$ with only real roots. Let $L$ be the field that its roots generate. The following are equivalent.

(a) Some tower of real fields over $K$, each made from the one before by one root sign, contains a root of $f$.

(b) The degree of $L$ over $K$ is a power of $2$.

(c) $L$ is reached from $K$ by adjoining square roots of positive numbers, one after the other.
:::

:::pause
We have shown that (a) implies (b). How do you get from (b) to (c)?
+++
The group has $2^k$ elements. If $k\ge1$, [it has a subgroup of index $2$](/atom/grp.pgroups.maximal-subgroups), and so on down to $1$. To this chain belongs a chain of fields with steps of degree $2$. Each such step adjoins a square root, by the formula for quadratic equations. The number under the root sign is positive, since $L$ is real.
:::

And (c) implies (a), since square roots are root signs.

::drills decide

## What this means for the cubic

An irreducible cubic has a degree that is divisible by $3$. So if its three roots are real, none of them can be written with real root signs. Not with cube roots, not with seventh roots, not with any.

:::atom fld.inverse-galois.casus | The casus irreducibilis
Let $K$ be a field of real numbers, and let $f$ be an irreducible polynomial of degree three over $K$ with three real roots. Then no tower of real fields over $K$, each made from the one before by one root sign, contains a root of $f$.
:::

For centuries people looked for a way around the complex numbers. The case got the name *casus irreducibilis*, the case that cannot be reduced. That there is no way was proved in the nineteenth century.

:::pause
The equation $x^3=2$ is solved by the real root $\sqrt[3]2$. Why does this not contradict the theorem?
+++
Its other two roots are not real. The theorem needs that *all* roots are real. Here the field $\mathbb Q(\sqrt[3]2)$ is not Galois, and no Galois step is needed to reach one root.
:::

It is strange. *A cubic with one real root is solved by real root signs, and one with three real roots is not.* The more real roots, the less one gets from real roots of real numbers.

:::pause
Let $p$ and $q$ be rational and let $x^3+px+q$ have only one real root. Why does the formula stay real?
+++
Here $-4p^3-27q^2$, the square of the product of the differences of the roots, is not positive: the roots are $r$ and $a\pm bi$, and the product is $i$ times a real number. So $\frac{q^2}4+\frac{p^3}{27}\ge0$, and the square root is real. Of two real numbers one can take the real cube roots $U$ and $V$. Their product is real, and its third power is $-\frac{p^3}{27}$, so it is $-\frac p3$. They belong together.
:::

## Two machines

Imagine a machine that can find $\sqrt[n]c$ for all positive numbers $c$ and all $n$, and also adds, subtracts, multiplies and divides. And imagine a ruler and a compass. The machine finds $\sqrt[3]2$, and [ruler and compass do not](/read/dev.fld.draw.required.out-of-reach).

:::pause
Now let both work on irreducible equations over $\mathbb Q$ that have only real roots. For which equations does the machine find a root? For which do ruler and compass?
+++
For the same ones! If the machine finds a root, then by (c) all roots come from square roots, and these can be drawn. Conversely ruler and compass make only square roots of positive numbers, and the machine can do this too.
:::

[Folding paper](/read/dev.geo.constructions.origami.two-things-at-once) is stronger here. One fold finds the roots of $x^3-3x+1$, though no real root sign does. A fold solves cubic equations, and not only $x^3=c$.

::drills machines

:::recall guess
You had asked for a real way. One can know that there is none, without trying a single formula: the real root signs have no companions, and an equation whose roots are all real would need them.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- For three real roots the cube root in the formula is a third of an angle. To calculate it with real numbers leads back to the same equation.
- A real root sign with an odd prime exponent $q$ has degree $q$ or does nothing, and it is never Galois, since the other roots are not real.
- If all roots are real, the field of the roots is a real Galois extension. A real tower that reaches it needs a Galois step.
- So real root signs reach such roots only if the degree is a power of $2$, and then square roots are enough.
:::

## Problems

::problem x.fld.radical.three-equations

:::write trisect-formula proof | Every angle hides a cubic
Let $c$ be a rational number with $|c|<1$, $c=\cos\theta$.

(a) Show that $2\cos\frac\theta3$ is a root of $x^3-3x-2c$, and that all three roots are real.

(b) Show: either $2\cos\frac\theta3$ can be written from rational numbers with real square roots only, or it cannot be written with real root signs at all. Find a rational $c\ne0$ for each of the two cases.
+++ hint
When is $x^3-3x-2c$ not irreducible? You may choose the rational root first.
+++
(a) For $x=2\cos\varphi$ we have $x^3-3x=2\cos3\varphi$. With $\varphi=\frac\theta3$, and also with $\frac\theta3\pm120°$, this is $2\cos\theta=2c$. The three values are different: two of them are equal only if the angles have the sum or the difference $0°$ modulo $360°$, and this leads to $\theta$ being a multiple of $180°$, so $|c|=1$. So all three roots are real.

(b) If the cubic is irreducible over $\mathbb Q$, then by the theorem on cubics no root lies in a real tower. If it is not irreducible, it has a rational root $r$, and the other two are roots of a quadratic polynomial with rational coefficients. They are real, so they are rational or are found with the square root of a positive rational number.

For $c=-\frac12$ we get $x^3-3x+1$, which has no rational root, since $1$ and $-1$ are none. For the other case choose the root $r=1$: $1-3=-2=2c$ gives $c=-1$, which is not allowed. With $r=\frac12$ we get $\frac18-\frac32=-\frac{11}8$, so $c=-\frac{11}{16}$, which is allowed.
:::

:::write one-more-root proof | A sum of real root signs
Let $c_1,\ldots,c_k$ be positive rational numbers, let $n_1,\ldots,n_k\ge1$, and let $s=\sqrt[n_1]{c_1}+\cdots+\sqrt[n_k]{c_k}$ with the positive roots. Suppose that all complex roots of the minimal polynomial of $s$ over $\mathbb Q$ are real. Show that its degree is a power of $2$. Give an example with a degree greater than $1$, and one in which the minimal polynomial has a root that is not real.
+++ hint
In which tower does $s$ lie?
+++
$s$ lies in the real tower that adjoins $\sqrt[n_1]{c_1}$, then $\sqrt[n_2]{c_2}$, and so on. Its minimal polynomial $f$ is irreducible and has only real roots. By the theorem, (a) implies (b), the degree of the field $L$ of all roots is a power of $2$. The degree of $f$ is the degree of $\mathbb Q(s)$, and this divides the degree of $L$. So it is a power of $2$ too.

For $s=\sqrt2+\sqrt3$ the minimal polynomial is $x^4-10x^2+1$ with the four real roots $\pm\sqrt2\pm\sqrt3$. For $s=\sqrt[3]2$ it is $x^3-2$, which has two roots that are not real.
:::
