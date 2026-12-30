---
id: dev.fld.power.digits.beads-on-a-ring
title: Why are there as many irreducible polynomials as necklaces?
status: draft
commission: the reading "why-as-many-as-necklaces" of the inquiry "finite-fields" in docs/proposals/levels
mathematics: dev.fld.power.digits.beads-on-a-ring/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes:
  - {atom: fld.power.orbit-polynomial, capability: apply}
  - {atom: fld.frobenius.finite, capability: apply}
  - {atom: grp.abelian.finite-subgroup-of-field-cyclic, capability: apply}
  - {atom: lin.annihilate.vector, capability: apply}
---

String six beads on a ring, each of them black or white. Two rings count as the same if one can turn the first until it looks like the second. Turning a ring over is not allowed. How many different rings are there? One finds [$14$][^count].

[^count]: This can be counted by looking at what each turn leaves unchanged: $\frac16(2^6+2^3+2\cdot2^2+2\cdot2)=14$. [How many necklaces, bracelets and coloured cubes are there?](/read/dev.grp.actions.orbit-counting.colourings)

Now something quite different. How many irreducible polynomials modulo $2$ have a degree that divides $6$? There are $2$ of degree $1$, one of degree $2$, two of degree $3$ and nine of degree $6$. Together there are $14$.

Is this an accident? Take three colours. There are $130$ rings with six beads. Modulo $3$ there are $3$ irreducible polynomials of degree $1$, $3$ of degree $2$, $8$ of degree $3$ and $116$ of degree $6$, if one takes only those with the leading coefficient $1$. Their sum is $130$.

:::write guess line
What could a polynomial have to do with a ring of beads? What would have to be *turned*? Guess in one line.
:::

## Equal numbers are not yet a reason

We know a good deal about the polynomials. They are [rings themselves][^rings]. Let $K$ be the field with $2^6$ elements. The map $x\mapsto x^2$ moves its elements in closed rings, and each ring consists of the roots of one irreducible polynomial.

[^rings]: The polynomial is the product of all $X-y$, where $y$ runs through the ring. [How many polynomials do not factor?](/read/dev.fld.power.orbit-polynomial.counted-by-orbits)

So on both sides there is a set with $64$ elements and a map that is the identity after six steps. On the one side the set is $K$ and the map is squaring. On the other side the set consists of all colourings, and the map turns them by one place.

:::pause
Show that both maps have equally many rings of each length, without comparing any element with any colouring. How many elements are back after $m$ steps, and how many colourings, if $m$ divides $6$?
+++
In $K$ the elements with $x^{2^m}=x$ form the subfield with $2^m$ elements. A colouring is back after $m$ places if its colours repeat after $m$ beads. One may choose $m$ of them freely, so there are $2^m$. The numbers are equal for $m=1,2,3,6$. Let $R_d$ be the number of rings of length $d$. An element is back after $m$ steps exactly if the length $d$ of its ring divides $m$. So on both sides $2^m=\sum_{d\mid m}d\,R_d$. This gives $R_1$, then $R_2$ and $R_3$, then $R_6$: take away the elements in shorter rings, and divide what is left by $m$. So these numbers are equal too.
:::

So we know *that* the numbers agree, and for every $n\ge1$ and every finite field, with $q$ elements in the place of $2$, in the same way. And still one is not content. I give you the polynomial $X^6+X+1$. Which necklace belongs to it? The calculation does not say. We should like to have a map that takes each element to a colouring, such that *squaring becomes turning*.

## A number that turns

There is a famous number that turns when one multiplies it. It is

$$\tfrac17=0.142857\,142857\ldots$$

Multiply by $10$ and leave out the part before the point: $0.428571\ldots=\frac37$. Once more, and one has $0.285714\ldots=\frac27$. The six digits [go round in a ring][^seventh]. There is no magic in it. Multiplying by $10$ moves all digits one place to the left. Then the first digit stands before the point and is lost there. But the period begins anew, and the same digit appears again at the end.

[^seventh]: ![seventh]
  The digits of $\frac17$ on a ring. The remainders outside belong to the place at which one begins to read: from $1$ one reads $142857$, from $3$ one reads $428571$.

:::pause
Do it with whole numbers. Let $k=142857$. Calculate $10k$ and subtract a multiple of $999999$, so that the result has six digits again.
+++
$10k=1428570=1\cdot999999+428571$. In general let $c$ be the first of the six digits. In $10k$ it stands for $c\cdot10^6=c\cdot999999+c$. Take $c\cdot999999$ away, and $c$ stands at the end.
:::

So *multiplying by $10$ modulo $10^6-1$ turns a number with six digits*. In the same way multiplying by $q$ modulo $q^n-1$ turns a number $k$ with $n$ digits in base $q$, if $1\le k\le q^n-1$ and the result is also taken from $1$ to $q^n-1$. (So the word in which all digits are $q-1$ stays as it is and does not become $0$.)

Where in a field with $q^n$ elements does one multiply by $q$ modulo $q^n-1$? In the exponents. The $q^n-1$ elements other than $0$ are [the powers of one element $a$][^generator], and $a^{q^n-1}=1$. If one raises $a^k$ to the power $q$, one gets $a^{qk}$. So the exponent is multiplied by $q$, and it matters only modulo $q^n-1$.

[^generator]: Such an element is called a *generator* of the group. [Why are the units modulo a prime cyclic?](/read/dev.grp.foundations.primitive-root-mod-p.units-of-a-prime)

:::atom fld.power.digits | The $q$th power turns the digits
Let $K$ be a field with $q^n$ elements that contains a field with $q$ elements, and let $a$ be a generator of the group of its nonzero elements. Write each number $k$ from $1$ to $q^n-1$ with $n$ digits in base $q$, and let the word of these digits stand for $a^k$. Let the word $00\ldots0$ stand for the element $0$.

Then every word with $n$ digits stands for exactly one element of $K$. If $k_{n-1}k_{n-2}\ldots k_0$ stands for $x$, then $k_{n-2}\ldots k_0k_{n-1}$ stands for $x^q$.
:::

The digits are the colours. Now each necklace is an irreducible polynomial.

Let us do it for three beads. In the field with $8$ elements let $a^3=a+1$. The exponents are $1$ to $7$, with three binary digits.

- $001,010,100$ are $a,a^2,a^4$, the roots of $X^3+X+1$. One black bead.
- $011,110,101$ are $a^3,a^6,a^5$, the roots of $X^3+X^2+1$. Two black beads.
- $111$ is $a^7=1$, the root of $X+1$, and $000$ is $0$, the root of $X$.

:::pause no
The word $111$ is $7$, and $7=0$ modulo $7$. So does $111$ stand for the element $0$?
+++
No. The exponent $7$ is $0$ modulo $7$, and $a^0=1$. So $111$ stands for the element $1$. The element $0$ is no power of $a$. We have put it where a word was left over, on $000$.
:::

::drills digits

## Coordinates that turn

There is a second candidate. The field $K$ is a vector space over the field $F$ with $q$ elements. Choose a basis. Then each element has $n$ coordinates from $F$. So it is a word again, and this time *the colours are the elements of $F$*. And $x\mapsto x^q$ is a linear map over $F$. Could it turn the coordinates?

The basis that comes to mind first is $1,a,a^2$. In the field with $8$ elements squaring takes

$$1\mapsto1,\qquad a\mapsto a^2,\qquad a^2\mapsto a^4=a^2+a .$$

This is no rotation. That basis was made for multiplying by $a$. For squaring we need another one.

:::pause
What must be true of a basis $b_0,b_1,b_2$, so that squaring takes the coordinates $(c_0,c_1,c_2)$ to $(c_2,c_0,c_1)$? Which single element decides about everything?
+++
Squaring must take $b_0$ to $b_1$, $b_1$ to $b_2$ and $b_2$ to $b_0$. So $b_1=b_0^2$ and $b_2=b_0^4$, and $b_0^8=b_0$ is true in any case. So we look for an element $b$ such that $b,b^2,b^4$ is a basis.
:::

Try $b=a$. Then $a+a^2+a^4=a+a^2+a^2+a=0$. The three elements depend on each other. Try $b=a^3=a+1$. Then $b^2=a^2+1$ and $b^4=a^2+a+1$. A sum of two of them is not $0$, as they are different, and $b+b^2+b^4=1$. So they form a basis, and now

$$\begin{aligned}x&=c_0b+c_1b^2+c_2b^4,\\x^2&=c_2b+c_0b^2+c_1b^4 .\end{aligned}$$

[Squaring turns the word][^eight] $c_2c_1c_0$ in the same way as before.

[^eight]: ![eight]
  The element $a$ in the field with $8$ elements, with $a^3=a+1$. On the left ring stand the digits of its exponent $1$, on the right ring its coordinates, since $a=b^2+b^4$. The arrows show what squaring does to both.

::live fld-finite/beads

Will such an element $b$ always be found? For $8$ elements we tried twice. For $q^n$ elements we need a reason.

Suppose there is an equation between the steps of $\varphi(x)=x^q$ that is true for *all* $x\in K$:

$$c_0x+c_1x^q+c_2x^{q^2}+\dots+c_{n-1}x^{q^{n-1}}=0 .$$

:::pause
Show that then all $c_i$ are $0$. Read the left side as a polynomial in $x$.
+++
As a polynomial it has degree at most $q^{n-1}$. But all $q^n$ elements of $K$ are roots of it. This is too much for a polynomial other than $0$.
:::

So the linear map $\varphi$ satisfies no equation of degree less than $n$ over $F$, though $\varphi^n=\mathrm{id}$. This is a statement about all $x$ together. We want a *single* $b$ for which $b,\varphi(b),\dots,\varphi^{n-1}(b)$ satisfy no equation. Linear algebra has [a theorem for exactly this][^vector]: for every linear map of a space of finite dimension there is one vector that satisfies no smaller equation than the whole map does. Take this vector for $b$.

[^vector]: [When does one vector carry the whole operator?](/read/dev.lin.annihilate.cyclic.move-the-list)

:::atom fld.power.normal-basis | A basis that the $q$th power turns
Let $K$ be a field with $q^n$ elements that contains a field $F$ with $q$ elements. There is an element $b\in K$ for which $b,b^q,b^{q^2},\dots,b^{q^{n-1}}$ is a basis of $K$ over $F$. If $x$ has the coordinates $c_0,c_1,\dots,c_{n-1}$ in it, then $x^q$ has the coordinates $c_{n-1},c_0,\dots,c_{n-2}$.
:::

One calls it a *normal basis*.

::drills coordinates

## Two pictures of one field

Now the question of the beginning has an answer, and even two.

:::atom fld.power.necklaces | Polynomials and necklaces
Let $F$ be a field with $q$ elements and $n\ge1$. There are as many monic irreducible polynomials over $F$ whose degree divides $n$ as there are necklaces with $n$ beads in $q$ colours. Those of degree $d$ correspond to the necklaces that have exactly $d$ different positions when they are turned.
:::

So each of the two maps gives a list: necklace here, polynomial there. The two lists can be different. In our example with $8$ elements $a$ is $001$ on the first ring and $110$ on the second. So the necklace of $a$ has one black bead in the first list and two in the second.

| | The digits | The coordinates |
| --- | --- | --- |
| The colours are | the numbers $0,\dots,q-1$ | the elements of $F$ |
| One must choose | a generator $a$ | an element $b$ as above |
| One can see | products of elements other than $0$: the exponents are added modulo $q^n-1$ | sums: one adds bead by bead |
| No simple rule in general | for sums | for products |
| The element $1$ is | the word with all digits $q-1$ | a word with all beads equal, not $0$ |

:::pause
Why has the element $1$ equal coordinates in the second picture? And which elements have words that repeat after $d$ beads, if $d$ divides $n$?
+++
$1^q=1$, so the word of $1$ does not change when it is turned. This means that all beads are equal. In both pictures the words that repeat after $d$ beads belong to the elements with $x^{q^d}=x$. These form the subfield with $q^d$ elements.
:::

::proofs count-or-match

Neither of the two lists is *the* natural one. With another generator, or another $b$, one may get another list. (Not always: $a^q$ in the place of $a$, or $b^q$ in the place of $b$, only turns all the words.) What does not depend on a choice is that a field with $q^n$ elements, with the map $x\mapsto x^q$, looks like the set of all words with $n$ letters that one can turn.

::drills pictures

:::recall guess
This was your guess. What is turned, in the first picture and in the second?
:::

:::write whole-proof proof | The digits turn, with nothing in front of you
Let $K$ be a field with $q^n$ elements, let $a$ be a generator of the group of its nonzero elements, and let $1\le k\le q^n-1$ be a number with the digits $k_{n-1}k_{n-2}\ldots k_0$ in base $q$. Let $k'$ be the number with the digits $k_{n-2}\ldots k_0k_{n-1}$. Prove that $(a^k)^q=a^{k'}$.

Conclude that there are as many rings of length $d$ under $x\mapsto x^q$ in $K$ as there are necklaces with $n$ beads in $q$ colours that have exactly $d$ positions.
+++ hint
Compare $qk$ and $k'$. What is their difference?
+++
We have $k=\sum_{i=0}^{n-1}k_iq^i$, so $qk=k_{n-1}q^n+\sum_{i=0}^{n-2}k_iq^{i+1}$. And $k'=k_{n-1}+\sum_{i=0}^{n-2}k_iq^{i+1}$. So $qk-k'=k_{n-1}(q^n-1)$. As $a^{q^n-1}=1$, we get $(a^k)^q=a^{qk}=a^{k'}$.

Let the word of $k$ stand for $a^k$, and $00\ldots0$ for $0$. The numbers from $1$ to $q^n-1$ are all the words except $00\ldots0$, each once, and the $a^k$ with these $k$ are all nonzero elements, each once. So this is a bijection between the words and $K$. By the first part, and since $0^q=0$, it carries the rotation by one place to the map $x\mapsto x^q$. So it carries the rings of the one map to the rings of the other, with the same length. A ring of the rotation of length $d$ is a necklace with exactly $d$ positions.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If two sets have the same size, one can still ask for a map that explains it. Here it should carry $x\mapsto x^q$ to a rotation.
- Multiplying by $q$ modulo $q^n-1$ turns the $n$ digits in base $q$, for the numbers from $1$ to $q^n-1$. In a finite field this happens in the exponents.
- In a suitable basis $b,b^q,b^{q^2},\dots$ the coordinates turn as well. Such a basis exists because a polynomial of small degree has too few roots.
- The first picture shows products, the second one sums. Before you choose coordinates, ask which map they should make simple.
:::

## Problems

::problem x.fld.power.words

::problem x.fld.power.normal-eight

:::write exchange-colours proof | Black becomes white
Let $K$ be a field with $2^n$ elements, $n\ge2$. We exchange the two colours: every $0$ of a word becomes $1$, and every $1$ becomes $0$.

(a) Use the digits with a generator $a$. Let $x\in K$ be neither $0$ nor $1$. Which element belongs to the word with the colours exchanged? What happens to $0$ and $1$?

(b) Use the coordinates in a basis $b,b^2,b^4,\dots,b^{2^{n-1}}$. Which element belongs to the word of $x$ with the colours exchanged?

(c) Let $f$ be the minimal polynomial of $x$ over $\mathbb{F}_2$, of degree $d\ge2$. Give the minimal polynomials of the elements in (a) and (b). What do they become for $f=X^3+X+1$?
+++ hint
For (b), which element has the word $11\ldots1$?
+++
(a) Let $x=a^k$ with $1\le k\le2^n-2$. The word with the colours exchanged is the number $2^n-1-k$, since the two words added give $11\ldots1=2^n-1$. It lies between $1$ and $2^n-2$. The element is $a^{2^n-1-k}=a^{-k}=x^{-1}$. The words $00\ldots0$ and $11\ldots1$ are exchanged, so $0$ and $1$ are.

(b) To exchange all colours one adds $1$ to every coordinate. So one adds the element $s=b+b^2+\dots+b^{2^{n-1}}$. It satisfies $s^2=s$, so it is $0$ or $1$. It is not $0$, because the summands form a basis. So $s=1$, and the element is $x+1$.

(c) Let $f=X^d+c_{d-1}X^{d-1}+\dots+c_0$. As $x\ne0$, we have $c_0=1$. Multiply $f(x)=0$ by $x^{-d}$. This shows that $x^{-1}$ is a root of $g=c_0X^d+c_1X^{d-1}+\dots+c_{d-1}X+1=X^df(X^{-1})$, which is monic. As $\mathbb{F}_2(x^{-1})=\mathbb{F}_2(x)$, the degree of $x^{-1}$ is $d$, so $g$ is its minimal polynomial. And $x+1$ is a root of $f(X+1)$, which is monic of degree $d$, and $\mathbb{F}_2(x+1)=\mathbb{F}_2(x)$. So this is the minimal polynomial of $x+1$. For $f=X^3+X+1$ the first is $X^3+X^2+1$. The second is $(X+1)^3+(X+1)+1=X^3+X^2+1$, the same one.
:::

:::write decimal-rings proof | Other fractions
Let $\ell$ be a prime other than $2$ and $5$, and let $h\ge1$ be the smallest positive integer with $10^h\equiv1$ modulo $\ell$.

(a) Show that the decimal digits of $\frac r\ell$, for $1\le r<\ell$, repeat from the first digit after the point with the least period $h$.

(b) Two such fractions belong to the same ring if the period of one is the period of the other, turned. Show that there are $\frac{\ell-1}h$ rings.

(c) For $\ell=13$ find $h$, the number of rings, and their words.
+++ hint
Let $\{t\}$ be the part of $t$ after the point. What is $\{10\cdot\frac r\ell\}$, and which remainder belongs to it?
+++
(a) Leaving out the first digit after the point of $\frac r\ell$ gives $\{10\frac r\ell\}=\frac{r'}\ell$, where $r'$ is the remainder of $10r$ modulo $\ell$. After $m$ digits one has the remainder of $10^mr$. The rest of the digits is the same as the whole sequence exactly if the number is the same, for these numbers have no expansion that ends in nines only: a number with two expansions is $\frac u{10^j}$ with whole $u$, and $\frac r\ell$ is not of this form, as $\ell$ does not divide $10^j$. So the sequence repeats after $m$ digits exactly if $10^mr\equiv r$ modulo $\ell$. As $\ell$ does not divide $r$, this says $10^m\equiv1$, and the smallest such $m\ge1$ is $h$.

(b) The period of $\frac{r}\ell$ turned by $m$ places is the period of $\frac{r'}\ell$ with $r'\equiv10^mr$. So the ring of $r$ consists of the remainders $r,10r,\dots,10^{h-1}r$, and these are $h$ different ones. The rings divide the $\ell-1$ remainders into parts with $h$ elements each. So there are $\frac{\ell-1}h$ of them.

(c) Modulo $13$ the powers of $10$ are $10,9,12,3,4,1$. So $h=6$, and there are $2$ rings. $\frac1{13}=0.076923\ldots$ belongs to the remainders $1,10,9,12,3,4$. And $\frac2{13}=0.153846\ldots$ belongs to $2,7,5,11,6,8$.
:::
