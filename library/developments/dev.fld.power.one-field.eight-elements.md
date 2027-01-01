---
id: dev.fld.power.one-field.eight-elements
title: Is there a field with $8$ elements, and is there only one?
status: draft
commission: the reading "why-there-one-field-for" of the inquiry "finite-fields" in docs/proposals/levels
mathematics: dev.fld.power.one-field.eight-elements/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes:
  - {atom: ring.multiple.field-size, capability: apply}
  - {atom: ring.splitting.quotient, capability: apply}
  - {atom: ring.characteristic.additive-power, capability: apply}
  - {atom: ring.multiple.test, capability: apply}
  - {atom: fld.embeddings.splitting-unique, capability: apply}
---

Calculate modulo $5$. The squares are $0,1,4$, so $2$ has no square root. We invent one: let $r^2=2$. Then the numbers $a+br$ with $a,b$ from $0,1,2,3,4$ form a field with $25$ elements.

A friend does not like $2$ and prefers $3$. It has no square root modulo $5$ either. So the friend invents $s$ with $s^2=3$ and gets a field with the $25$ elements $a+bs$.

Over the rational numbers $\sqrt2$ and $\sqrt3$ lead to two different fields. But here

$$(2r)^2=4\cdot2=8=3 .$$

[The square root of $3$ was there already.][^grid] It is $2r$, and also $-2r=3r$. The friend has the same field and has only written it differently.

[^grid]: ![grid]
  The $25$ elements $a+br$. The five residues lie on the axis below. The dark dots are $r$ and $-r$, whose square is $2$. The light ones are $2r$ and $-2r$, whose square is $3$.

Now let us have $8$ elements. Modulo $2$ neither $X^3+X+1$ nor $X^3+X^2+1$ has a root. You invent a root of the first, and the friend invents one of the second.

:::write guess line
Do the two of you get the same field again? Or are there two fields with $8$ elements? Guess, and say what your guess rests on.
:::

## A field that is written by hand

The remainders modulo $8$ do not help: there $2\cdot4=0$, and in a field a product of two numbers other than $0$ is not $0$. So let us [invent a root][^invent] $a$ of $X^3+X+1$ over the field $\{0,1\}$. Then $a^3=a+1$, because $-1=1$ here. Every element can be written in exactly one way as $x+ya+za^2$, with $x,y,z$ from $0,1$. These are $2^3=8$ elements.

[^invent]: A polynomial of degree $3$ without a root is irreducible. The remainders modulo an irreducible polynomial form a field, in which the class of $X$ is a root. [How does one adjoin a root?](/read/dev.ring.quotient.kill.adjoin-root)

What are the powers of $a$? Multiply by $a$ each time, and replace $a^3$ by $a+1$:

$$\begin{aligned}a^3&=a+1,&a^4&=a^2+a,\\a^5&=a^2+a+1,&a^6&=a^2+1,\\a^7&=1 .\end{aligned}$$

So all seven elements other than $0$ are powers of $a$.

:::pause
Does the second polynomial $X^3+X^2+1$ have a root in this field? Try $a+1$.
+++
$(a+1)^2=a^2+1$, and $(a+1)^3=(a^3)^3=a^9=a^2$. So $(a+1)^3+(a+1)^2+1=a^2+a^2+1+1=0$. Yes, $a+1$ is a root.
:::

So the friend's field fits into yours, and both have $8$ elements. They are one field again. And these two are the only polynomials of degree $3$ with leading coefficient $1$ and without a root modulo $2$. For let $X^3+uX^2+vX+w$ be one. As $0$ is no root, $w=1$. As $1$ is no root, $1+u+v+1=1$, so exactly one of $u$ and $v$ is $1$. So whoever invents a root in this way gets this field, and every field with $8$ elements arises in this way. For in such a field the sums of ones form a smaller field, over which it is a vector space. As $8$ is a power of $2$ only, this smaller field is $\{0,1\}$, and the dimension is $3$. An element outside $\{0,1\}$ has a degree that divides $3$ and is not $1$. So it is a root of one of these two polynomials. For $8$ elements the matter is settled.

But it was settled by trying. For $2^{100}$ elements one would need an irreducible polynomial of degree $100$ modulo $2$. Does one exist? If there are several, do they all give the same field? Trying does not get us far here.

Perhaps the question was put badly. We looked for an equation of *one* element, from which all others are built. Which one we took was a matter of taste, and then we had to show that the taste did not matter. Is there an equation in which there is nothing to choose?

## An equation for everybody

Take the smallest example with a little life in it, the remainders modulo $5$, and write down powers:

| $x$ | $x^2$ | $x^3$ | $x^4$ | $x^5$ |
| --- | --- | --- | --- | --- |
| $0$ | $0$ | $0$ | $0$ | $0$ |
| $1$ | $1$ | $1$ | $1$ | $1$ |
| $2$ | $4$ | $3$ | $1$ | $2$ |
| $3$ | $4$ | $2$ | $1$ | $3$ |
| $4$ | $1$ | $4$ | $1$ | $4$ |

The last column is the first one. All five elements satisfy *the same* equation $x^5=x$. In the field with $8$ elements it was similar: from $a^7=1$ it follows that $(a^k)^8=a^{8k}=a^k$. So there $x^8=x$ for every $x$.

:::pause
Let $F$ be a field with $q$ elements. Show that $x^q=x$ for every $x\in F$.
+++
The $q-1$ elements other than $0$ form a group under multiplication. In a group with $q-1$ elements [the power $q-1$ of every element is $1$][^lagrange]. So $x^{q-1}=1$, and $x^q=x$. For $x=0$ it is true as well.
:::

[^lagrange]: By the theorem of Lagrange the order of $x$ divides $q-1$. For a commutative group there is a proof in one line: multiplying by $x$ permutes the $q-1$ elements, so their product $P$ satisfies $P=x^{q-1}P$.

This is a strong statement. The polynomial $X^q-X$ has degree $q$, so it can have at most $q$ roots, and here it has $q$ of them. So

$$X^q-X=\prod_{c\in F}(X-c) .$$

*A finite field is the set of all roots of one polynomial.* And one can write this polynomial down as soon as one knows the number $q$. Nothing is left to choose.

:::atom fld.finite.quoted-power-identity | Everybody satisfies it
Let $F$ be a field with $q$ elements. Then $x^q=x$ for every $x\in F$.
:::

Which numbers $q$ can occur? In a finite field the sums $1,1+1,1+1+1,\dots$ must repeat, so some sum of ones is $0$. The least number $p$ of ones with this property is a prime, and the $p$ sums form a field inside $F$. Over it $F$ is a vector space, of some finite dimension $n\ge1$. So [$F$ has $p^n$ elements][^dimension]. There is no field with $6$ elements and none with $100$.

[^dimension]: With a basis of $n$ elements there are $p$ choices for each of the $n$ coefficients. [What does a small field see in a larger one?](/read/dev.fld.extensions.finite-domain.room-to-divide)

::drills equation

## From the equation back to the field

Now turn it round. Take a prime $p$ and a power $q=p^n$. We want a field with $q$ elements. We do not know one yet, but we know the equation that all its elements would have to satisfy. So take a field $L$ that contains the field with $p$ elements, so that $p\cdot1=0$ in $L$, and in which $X^q-X$ splits into factors of degree $1$. There is one, since one can adjoin one root after the other. Collect its roots:

$$R=\{x\in L: x^q=x\} .$$

If a field with $q$ elements lies in $L$ at all, it is this set. So the question is: is $R$ a field?

One should not expect it. A set of roots is hardly ever a field. Take $x^3=x$ modulo $5$. The solutions are $0,1,4$. Products of solutions are solutions, and so are the inverses of the solutions other than $0$. But $1+1=2$, and $2^3=3\ne2$. The equation is about *multiplying*. Why should it know anything about *adding*?

::live fld-finite/powers

:::pause
Go through the exponents for the field with $25$ elements. For which of them are the solutions closed under sums? Which of these exponents are powers of the prime, and what is the reason for the others?
+++
For $5$, $21$ and $25$. The numbers $5$ and $25$ are powers of $5$. The number $21$ is only a disguise of $5$. For every $x\ne0$ in this field $x^{24}=1$. So $x^{20}=1$ says the same as $x^{-4}=1$, that is, $x^4=1$. In the field with $9$ elements the same thing happens with $3$, $7$ and $9$.
:::

A power of the prime knows about sums. In a field where $p\cdot1=0$ one has [$(x+y)^p=x^p+y^p$][^sum]. Apply this $n$ times, and you have $(x+y)^q=x^q+y^q$. So if $x^q=x$ and $y^q=y$, then $(x+y)^q=x+y$. The gap is closed.

[^sum]: In the binomial formula all the coefficients in the middle are multiples of $p$. [When is the power of a sum the sum of the powers?](/read/dev.ring.cancel.power-additive.a-lost-mark)

:::pause
What else must be checked before one may say that $R$ is a field? Do it.
+++
$0$ and $1$ are in $R$. If $x,y\in R$, then $(xy)^q=x^qy^q=xy$. If $x\in R$ and $x\ne0$, then $(x^{-1})^q=(x^q)^{-1}=x^{-1}$. And $-x$ is a sum of $p-1$ terms $x$, so it is in $R$ by what we know about sums.
:::

One point remains. The polynomial $X^q-X$ has degree $q$, but two of its roots could coincide. Then $R$ would have fewer than $q$ elements. A root that occurs twice is also [a root of the derivative][^derivative]. Here the derivative is $qX^{q-1}-1$, and since $q$ is a multiple of $p$, this is $-1$. It has no roots at all. So all $q$ roots are different, and $R$ has exactly $q$ elements.

[^derivative]: Formally, by the usual rules, over any field. [Can one see that a factor occurs twice without finding it?](/read/dev.ring.multiple.remove.nobody-looked)

There is a field with $2^{100}$ elements. We have not seen an irreducible polynomial of degree $100$, and we did not need one.

## Why there is only one

Let $E$ be any field with $q=p^n$ elements, wherever it comes from. We know that its elements are the $q$ roots of $X^q-X$. So over $E$ this polynomial splits, and $E$ is generated by its roots, for it consists of nothing else. This means that $E$ is a *splitting field* of $X^q-X$ over its smallest subfield, the one with $p$ elements. And [two splitting fields of the same polynomial are isomorphic][^splitting].

[^splitting]: One sends the generators of the first field one by one to roots in the second. [Why is there no preferred square root of minus one?](/read/dev.fld.embeddings.splitting-unique.no-preferred-root)

:::atom fld.power.one-field | One field for each prime power
For each prime $p$ and each $n\ge1$ there is a field with $q=p^n$ elements. Any two fields with $q$ elements are isomorphic.

The elements of such a field are the $q$ roots of $X^q-X$, and it is a splitting field of this polynomial over its smallest subfield.
:::

One calls it $\mathbb{F}_q$. For a prime, $\mathbb{F}_p$ is the field of the remainders modulo $p$. For $q=8$ it is *not* the ring of remainders modulo $8$.

:::pause no
Is there exactly one isomorphism between your field $\{a+br\}$ and your friend's field $\{a+bs\}$?
+++
No, there are two. The element $s$ must go to a square root of $3$, and there are two of them, $2r$ and $-2r$. Both choices work. "Only one field" means that any two are isomorphic. It does not say that there is a preferred way to compare them.
:::

::drills compare

## What the two ways can do

We have met two descriptions of a finite field.

| | One element and its equation | The equation of all elements |
| --- | --- | --- |
| Example | $a^3=a+1$ over $\mathbb{F}_2$ | $x^8=x$ |
| What one must choose | an irreducible polynomial of degree $n$ | nothing |
| What it is good for | calculating | proving |
| What it hides | that another choice gives the same field | how one multiplies two elements |

Nobody calculates with "the $57$th root of $X^{64}-X$". For this one takes a polynomial. But in order to see that something exists, or that there is only one, one asks which equation *all* the elements satisfy.

By the way, the second description gives something back to the first. The group of the $q-1$ nonzero elements [is cyclic][^cyclic]. Let $c$ generate it. Then $c$ also generates the field, so its minimal polynomial over $\mathbb{F}_p$ has degree $n$. So there *is* an irreducible polynomial of degree $100$ modulo $2$. This time we know it before we have found one. Such a $c$ also makes [very long sequences][^long] from a very short rule.

[^long]: [How long can a rule with a short memory go on before it repeats?](/read/dev.fld.power.longest-sequence.five-cards)

[^cyclic]: Because $x^d=1$ has at most $d$ solutions for each $d$. [Why are the units modulo a prime cyclic?](/read/dev.grp.foundations.primitive-root-mod-p.units-of-a-prime)

::drills calculate

:::recall guess
This was your guess about the two polynomials of degree $3$. Take two irreducible polynomials of degree $57$ modulo $2$, and invent a root of each. Could you now say, without seeing them, whether the two fields are isomorphic?
:::

:::write whole-proof proof | The field from its equation, with nothing in front of you
Let $p$ be a prime, $n\ge1$ and $q=p^n$. Prove that there is a field with $q$ elements. You may use that $X^q-X$ splits over some field $L$ that contains $\mathbb{F}_p$.
+++ hint
Which elements of $L$ would have to be in the field?
+++ hint
For the number of elements, ask whether a root can occur twice.
+++
Let $R=\{x\in L:x^q=x\}$. In $L$ we have $p\cdot1=0$, so $(x+y)^p=x^p+y^p$, and applying this $n$ times gives $(x+y)^q=x^q+y^q$.

*$R$ is a field.* We have $0,1\in R$. For $x,y\in R$ the sum satisfies $(x+y)^q=x^q+y^q=x+y$ and the product $(xy)^q=x^qy^q=xy$. So both are in $R$. The element $-x=(p-1)x$ is a sum of $p-1$ terms $x$, so it is in $R$. If $x\ne0$, then $(x^{-1})^q=(x^q)^{-1}=x^{-1}$, so $x^{-1}\in R$.

*$R$ has $q$ elements.* The derivative of $X^q-X$ is $qX^{q-1}-1=-1$, because $q\cdot1=0$ in $L$. A root that occurs more than once would be a root of the derivative. So all roots are simple. As $X^q-X$ splits over $L$ and has degree $q$, it has $q$ different roots in $L$, and these are the elements of $R$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- In a field with $q$ elements every element satisfies $x^q=x$. So the field is the set of all roots of $X^q-X$.
- This works backwards. Let $p$ be a prime, $q=p^n$ with $n\ge1$, and take a field of characteristic $p$ in which $X^q-X$ splits. The derivative is $-1$, so the $q$ roots are different. The $q$th power respects sums and products, so the roots form a field.
- So for each power $p^n$ of a prime with $n\ge1$ there is one field, and for other finite numbers there is none. "One" means: any two are isomorphic. For $n=1$ in exactly one way, and [for $n>1$ in several][^several].
- If a construction depends on a choice, look for a description in which there is nothing to choose.
:::

[^several]: An isomorphism sends $1$ to $1$. For $n=1$ this decides everything, as all elements are sums of ones. In general $x\mapsto x^p$ respects sums and products and is injective, so it is an isomorphism of a finite field with itself. It fixes at most $p$ elements, the roots of $X^p-X$. So for $n>1$ it is not the identity, and after any isomorphism one can apply it to get another.

## Problems

::problem x.fld.power.nine

:::write product-and-sums proof | Multiply everything, add everything
Let $F$ be a field with $q$ elements.

(a) Show that the product of all elements other than $0$ is $-1$. What does this say about $(p-1)!$ modulo a prime $p$?

(b) Let $q>2$. Show that the sum of all elements is $0$. What happens for $q=2$?

(c) Let $k\ge1$. Show that $\sum_{x\in F}x^k$ is $-1$ if $q-1$ divides $k$, and $0$ otherwise.
+++ hint
For the first two parts compare coefficients in $X^q-X=\prod(X-c)$.
+++ hint
For (c), if $q-1$ divides $k$, calculate each term. Otherwise choose a generator $c$ of the group of nonzero elements, and multiply all elements by $c$.
+++
(a) Divide $X^q-X=\prod_{c}(X-c)$ by the factor $X$ that belongs to $c=0$. This gives $X^{q-1}-1=\prod_{c\ne0}(X-c)$. Put $X=0$. Then $-1=(-1)^{q-1}P$, where $P$ is the product of all $c\ne0$. If $q$ is odd, $(-1)^{q-1}=1$ and $P=-1$. If $q$ is even, then $-1=1$ in $F$, and again $P=1=-1$. For $F=\mathbb{F}_p$ this says $(p-1)!\equiv-1$ modulo $p$.

(b) The coefficient of $X^{q-1}$ in $\prod(X-c)$ is minus the sum of all $c$. In $X^q-X$ this coefficient is $0$ if $q-1>1$. So the sum is $0$ for $q>2$. For $q=2$ the sum is $0+1=1$.

(c) Let $S$ be the sum. If $q-1$ divides $k$, then $x^k=1$ for all $x\ne0$, and $0^k=0$, so $S=(q-1)\cdot1=-1$, because $q\cdot1=0$. If $q-1$ does not divide $k$, let $c$ be a generator of the cyclic group of nonzero elements. Then $c^k\ne1$. With $x$ also $cx$ runs through all elements once. So $S=\sum(cx)^k=c^kS$, and $(c^k-1)S=0$. As $c^k\ne1$, we get $S=0$.
:::

:::write every-map proof | Every map is a polynomial
Let $F$ be a field with $q$ elements.

(a) Show that for every map $h:F\to F$ there is exactly one polynomial $f\in F[X]$ that is $0$ or has degree less than $q$, with $f(c)=h(c)$ for all $c\in F$.

(b) When do two polynomials in $F[X]$, of any degrees, define the same map?

(c) Let $K$ be an infinite field. Give a map $K\to K$ that is not given by a polynomial.
+++ hint
The polynomial $1-(X-c)^{q-1}$ is a good brick for (a).
+++
(a) For $c\in F$ let $e_c=1-(X-c)^{q-1}$. At $c$ it has the value $1$. At any $d\ne c$ the value is $1-(d-c)^{q-1}=1-1=0$. (For $q=2$ this is $1-(X-c)$, which is also right.) So $f=\sum_ch(c)\,e_c$ has the values that we want, and its degree is at most $q-1$ if it is not $0$. If $f$ and $g$ are two such polynomials, then $f-g$ has $q$ roots. If it were not $0$, its degree would be less than $q$, which is impossible. So $f=g$.

(b) Exactly if $X^q-X$ divides $f-g$. For $f$ and $g$ define the same map exactly if $f-g$ vanishes at all $q$ elements, that is, if all the different factors $X-c$ divide it. This means that their product $X^q-X$ divides it.

(c) Let $h(0)=1$ and $h(x)=0$ for $x\ne0$. If a polynomial $f$ gave this map, it would have infinitely many roots, so $f=0$. But then $f(0)=0\ne1$.
:::
