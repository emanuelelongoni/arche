---
id: dev.ring.points.fractions.in-a-denominator
title: What may stand in a denominator?
status: draft
commission: the reading "what-does-a-fraction-need" of the inquiry "ideal-points" in docs/proposals/levels/designs/ideal-points.yaml (issue 1293)
mathematics: dev.ring.points.fractions.in-a-denominator/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

What is one half on a clock with six hours? It should be an hour $h$ with $2h = 1$. But twice an hour is $0$, $2$ or $4$, so there is none.

Suppose that somebody insists. They send the hours to some commutative ring, by a map that respects sums and products and sends $1$ to $1$. In this ring there is to be an element $h$ with $2h = 1$. Then

$$3 = 3 \cdot 1 = 3 \cdot 2 \cdot h = 6h = 0 .$$

So three hours have become none, and at most three different hours are left: $0$, $1$ and $2$. And there the question has an answer that we need not invent, for $2 \cdot 2 = 4 = 1$. An element has only one inverse, so one half is $2$. The clock with three hours is such a ring, so these three can stay different.

We asked for one half and we got it, but we had to pay. Something else became zero.

:::write guess line
Guess. What becomes of the clock with six hours if one insists on one third? And what becomes of an arbitrary commutative ring if one insists on $\frac10$?
:::

Nobody pays such a price for the fractions that we know from school. The rational numbers contain $\frac1n$ for every integer $n \ne 0$, and no integer other than $0$ has become zero in them. What is the difference? And for which elements may one insist?

## When are two fractions equal?

Let $R$ be a commutative ring, and let $S$ be the set of the elements that we allow as denominators. The usual rules are

$$\frac as \cdot \frac bt = \frac{ab}{st} , \qquad \frac as + \frac bt = \frac{at + bs}{st} .$$

They multiply denominators. So with $s$ and $t$ also $st$ must be in $S$, and $1$ should be there, because $\frac a1$ is to be the fraction that stands for $a$. A set with these two properties is called [*multiplicative*][^mult]. Nothing else is asked of $S$.

[^mult]: The integers other than $0$ are an example, and so are the powers $1, 10, 100, \dots$ and the odd numbers. In $\mathbb{Z}/6$ the powers of $2$ are $1, 2, 4$, and no more, since $2 \cdot 4 = 2$. Even $\lbrace 0, 1 \rbrace$ is multiplicative.

At school $\frac as = \frac bt$ means $at = bs$. Let us try this on the clock with six hours, with the denominators $1, 2, 4$.

:::pause
Compare $\frac31$ with $\frac02$, then $\frac02$ with $\frac01$, and then $\frac31$ with $\frac01$. What is wrong?
+++
$3 \cdot 2 = 0 = 0 \cdot 1$, so by this rule the first two are equal. $0 \cdot 1 = 0 \cdot 2$, so the next two are equal. But $3 \cdot 1 \ne 0 \cdot 1$ in $\mathbb{Z}/6$, so the last two are not. [This cannot serve as equality](/atom/ring.points.false-cross): two things that are equal to a third should be equal to each other.
:::

The opening tells us what to do. There $3$ became $0$ because $2 \cdot 3 = 0$, and $2$ got an inverse. In general let $u(at - bs) = 0$ in $R$ for some $u$ in $S$. In every ring in which the elements of $S$ get inverses, the image of $u$ has one, and so the image of $at - bs$ is $0$. Then $\frac as$ and $\frac bt$ have the same value there. So we have no choice but to call two fractions equal already when some $u$ in $S$ *kills* the difference, that is, when $u(at - bs) = 0$. We call them equal exactly in this case. [This is an equality][^transitive].

[^transitive]: With $u = 1$ every fraction is equal to itself, and exchanging two fractions only changes the sign of the difference. If $u(at - bs) = 0$ and $v(br - ct) = 0$ with $u, v$ in $S$, multiply the first by $vr$ and the second by $us$, and add. The terms with $b$ cancel, and $uvt(ar - cs) = 0$ is left. As $uvt$ is in $S$, this says $\frac as = \frac cr$. One also has to check that sums and products do not depend on how the fractions are written, and that the laws of a ring hold. This is done [with the next theorem](/atom/ring.localisation.arithmetic).

:::atom ring.localisation.arithmetic | The ring of fractions
Let $R$ be a commutative ring and $S$ a multiplicative subset. Let $\frac as = \frac bt$ mean that

$$u(at - bs) = 0 \quad \text{for some } u \text{ in } S .$$

Then the fractions $\frac as$ with $a$ in $R$ and $s$ in $S$ form a commutative ring $S^{-1}R$ with the usual rules.
:::

In $S^{-1}R$ [the fraction $\frac s1$ has an inverse for every $s$ in $S$](/atom/ring.localisation.units), for $\frac s1 \cdot \frac1s = \frac ss = \frac11$. Here are some of these rings, [up to names][^names].

| $R$ | $S$ | the ring $S^{-1}R$ |
|---|---|---|
| $\mathbb{Z}$ | all $n \ne 0$ | the rational numbers |
| $\mathbb{Z}$ | $1, 10, 100, \dots$ | the finite decimals |
| $\mathbb{Z}$ | the odd numbers | the rational numbers that can be written with an odd denominator |
| $\mathbb{R}[X]$ | $1, X, X^2, \dots$ | finite sums of multiples of powers of $X$, negative powers too |
| $\mathbb{Z}/6$ | $1, 2, 4$ | $\mathbb{Z}/3$ |

[^names]: In the first three rows a denominator kills only $0$, so two fractions are equal exactly if they are the same rational number. In the fourth row read $\frac f{X^n}$ as $f \cdot X^{-n}$. Each finite sum arises, since a high power of $X$ makes all exponents positive or $0$. The last row is explained below.

::drills fractions

## What becomes zero?

An element $a$ of $R$ becomes $\frac a1$. By the two rules, with both denominators $1$, this is a homomorphism from $R$ to $S^{-1}R$. It tells us the price: $\frac a1 = \frac01$ holds if and only if $ua = 0$ for some $u$ in $S$. *What the denominators kill becomes zero, [and nothing else does](/atom/ring.localisation.embedding).*

In a [domain][^domain] nothing is lost, as long as $0$ is not a denominator. This is why the fractions at school cost nothing.

[^domain]: A commutative ring with $1 \ne 0$ in which $ua = 0$ only if $u = 0$ or $a = 0$.

And if $0$ is in $S$, then $u = 0$ kills everything. So all fractions are equal, and $S^{-1}R$ is the ring with one element. This is the only way to get it, for $\frac11 = \frac01$ means that $u \cdot 1 = 0$ for some $u$ in $S$. One may insist on an inverse of zero, but then there is only one number.

And one third on the clock with six hours? With $3h = 1$ we get $2 = 2 \cdot 3h = 0$. So at most two different hours are left, $0$ and $1$. On the clock with two hours they are different, and there $3 = 1$. So this clock is left, and one third is $1$.

:::recall guess
Compare with your guess. Did you expect that the two questions have to do with each other?
:::

There is a way to [see the price][^six]. An element of a ring has a value at each [place][^place], that is, under each homomorphism to a field. For the clock with six hours we look at two places, the remainders on division by $2$ and by $3$. An hour is known from these two values, since a number that is divisible by $2$ and by $3$ is divisible by $6$. Any other place [resembles one of the two][^others]. The number $2$ has the value $0$ at the first place and $2$ at the second. In a field $0$ has no inverse. So if $2$ is to have an inverse, the first place has to go, with all that resemble it. The second can stay, and it tells apart what is left, the remainders on division by $3$.

[^six]: ![six]
  On the left each hour stands in the column of its value at $2$ and in the row of its value at $3$. The numbers at the edge are the values. If $2$ gets an inverse, the two hours in a row become equal, for their difference is $3$ or $-3$, and $2$ kills it. The rows stay different, for one can still take the remainder on division by $3$.

[^place]: A *place* of a commutative ring $R$ is [a ring homomorphism $\varphi$ from $R$ to a field](/read/dev.ring.points.first.what-is-a-value). The value of $a$ is $\varphi(a)$.

[^others]: In a field, $2 \cdot 3 = 0$ only if $2$ or $3$ is $0$ there. If $2$ goes to $0$, all even hours do, and the odd ones go to $1$. If $3$ goes to $0$, the values of $0, 1, 2$ are different, and an hour has the same value as its remainder on division by $3$. So the same hours are equal as at one of the two places.

::drills lost

::live ring-points/insist

## Maps out

Let $f : R \to T$ be a homomorphism of commutative rings. When does it extend to the fractions? In $S^{-1}R$ the fraction $\frac s1$ has an inverse for every $s$ in $S$, and a homomorphism sends inverses to inverses. So $f(s)$ must have an inverse for every $s$ in $S$. If this is so, we can send $\frac as$ to $f(a)f(s)^{-1}$, and we have no other choice. That this does not depend on how the fraction is written has to be checked. You will do it below.

:::atom ring.points.fractions-universal | A map out of a ring of fractions
Let $S$ be a multiplicative subset of a commutative ring $R$, and let $f : R \to T$ be a homomorphism of commutative rings.

There is a ring homomorphism $F : S^{-1}R \to T$ with $F(\frac a1) = f(a)$ for all $a$ if and only if $f(s)$ has an inverse for every $s$ in $S$. Then there is only one, and $F(\frac as) = f(a)f(s)^{-1}$.

It is an isomorphism if and only if, in addition, $f(a) = 0$ holds only for elements $a$ that some $u$ in $S$ kills, and every element of $T$ has the form $f(a)f(s)^{-1}$ with $a$ in $R$ and $s$ in $S$.
:::

The last part is quickly seen. $F(\frac as) = 0$ means $f(a) = 0$, and $\frac as = 0$ means that some $u$ in $S$ kills $a$. So the first condition says that $F$ sends only $0$ to $0$. Then $F$ is injective, for if $F(x) = F(y)$, then $F(x - y) = 0$. The second condition says that $F$ is surjective.

It is the same kind of statement as [for polynomials](/read/dev.ring.free.universal.what-goes-for-x). There, with the map on the coefficients given, one was free to choose any element of a commutative ring for $X$. Here [nothing is left to choose][^choice].

[^choice]: So for each $f$ there is either no $F$ or exactly one. Such a statement describes the new ring together with the map $a \mapsto \frac a1$ from $R$. Let another ring with a map from $R$ have the same property. Then there are homomorphisms between the two rings in both directions that respect the maps from $R$. There and back again is the only homomorphism from the ring to itself that fixes every $\frac a1$. So the two are isomorphic, by exactly one isomorphism that respects the maps from $R$.

:::pause
Use the last part to prove that for $R = \mathbb{Z}/6$ and $S = \lbrace 1, 2, 4 \rbrace$ the ring of fractions is $\mathbb{Z}/3$, as we said.
+++
Let $f : \mathbb{Z}/6 \to \mathbb{Z}/3$ take remainders on division by $3$. The denominators $1, 2, 4$ go to $1, 2, 1$, and these have inverses. Only $0$ and $3$ go to $0$, and $2$ kills both. And every element of $\mathbb{Z}/3$ is already an $f(a)$.
:::

Now take a field for $T$. A place $\varphi$ of $R$ extends to the fractions exactly if no $\varphi(s)$ is $0$, and then in only one way. So *the places of $S^{-1}R$ correspond to the places of $R$ at which no denominator is zero*. To a place of $S^{-1}R$ belongs the place $a \mapsto \frac a1 \mapsto \dots$ of $R$. And so a fraction has values too. Let $p$ be an odd prime, and take the fractions with the denominators $1, 2, 4, 8, \dots$. This ring has exactly one homomorphism to $\mathbb{Z}/p$, and [one half][^half] goes to the inverse of $2$ in $\mathbb{Z}/p$. This is the remainder of $\frac{p + 1}2$, since twice this number is $p + 1$. To $\mathbb{Z}/2$ there is none.

[^half]: ![half]
  Above each prime $p$ stand the elements of $\mathbb{Z}/p$, with $0$ at the bottom. Dark: the value of $\frac12$. It is $2$ at $3$, then $3$ at $5$, $4$ at $7$ and so on. At $2$ there is none.

::drills maps

::live ring-points/fraction

## One denominator, one equation

If we insist on an inverse for one element $s$, its powers $S = \lbrace 1, s, s^2, \dots \rbrace$ will do. But there is a second way to get what we want. Take polynomials in a letter $X$, and impose $sX = 1$. The class of $X$ need not be a new element, as we saw on the clocks. This is the quotient of $R[X]$ by the ideal $(sX - 1)$ of all multiples of $sX - 1$.

:::atom ring.points.adjoin-inverse | An inverse by an equation
Let $s$ be an element of a commutative ring $R$, and let $S = \lbrace 1, s, s^2, \dots \rbrace$. There is exactly one isomorphism

$$S^{-1}R \;\cong\; R[X]/(sX - 1)$$

that sends $\frac a1$ to the class of $a$ for every $a$ in $R$. It sends $\frac1s$ to the class of $X$.
:::

:::pause
How can one find maps in both directions, without calculating with multiples of $sX - 1$?
+++
Send each $a$ to its class in the quotient. There the class of $s$ has an inverse, the class of $X$, and so have its powers. So the statement about maps out of a ring of fractions gives a map from the fractions to the quotient, and it sends $\frac1s$ to the class of $X$.

For the other direction, send each coefficient $a$ to $\frac a1$ and put $\frac1s$ in place of $X$. This sends $sX - 1$ to $\frac s1 \cdot \frac1s - 1 = 0$, and so all multiples of $sX - 1$ go to $0$. Two polynomials in the same class differ by such a multiple, so they have the same image. This gives a map from the quotient.

There and back, $\frac a1$ goes to itself, and there is only one such map from $S^{-1}R$ to itself. In the other order the class of each $a$ and the class of $X$ go to themselves, and they generate the quotient.
:::

The two sides are useful for different things. On the right it is clear what a map to a commutative ring $T$ is: a homomorphism $f : R \to T$, and an element $x$ of $T$ with $f(s)x = 1$ to put in place of $X$. But from the equation $sX = 1$ it takes a calculation to see which elements of $R$ become $0$. On the left we know it at once: those that a power of $s$ kills. For example, [everything][^zero] becomes $0$ if and only if some power of $s$ is $0$.

[^zero]: Everything is $0$ if and only if $1$ is. And $s^n \cdot 1 = 0$ means $s^n = 0$.

::drills equation

This pays a debt. An element with a power equal to $0$ is zero at every place, for in a field a product is $0$ only if a factor is. [Earlier](/read/dev.ring.points.first.what-is-a-value) we said, and did not prove, that the converse is true: *an element $s$ of a commutative ring $R$ that is zero at every place has a power that is $0$.*

Suppose that no power of $s$ is $0$. Then the ring of fractions with the powers of $s$ as denominators is not the zero ring. So it has a place, because a commutative ring with $1 \ne 0$ has [a maximal ideal][^maximal], and the quotient by a maximal ideal [is a field](/atom/ring.maximal.field). There $\frac s1$ has an inverse, so its value is not $0$. Now send each $a$ in $R$ to the value of $\frac a1$. This is a place of $R$, and the value of $s$ at it is not $0$. So $s$ is not zero at every place.

[^maximal]: An ideal $M \ne R$ such that no ideal lies strictly between $M$ and $R$. We quote that there is [one above every ideal other than $R$](/atom/ring.maximal.above). Its proof uses Zorn's lemma.

*To show that some power of an element is zero, make the element invertible and see that everything collapses.* This trick returns in a proof of Hilbert's *Nullstellensatz*. There one asks which polynomials over an algebraically closed field are zero at all common zeros of some others.

:::write whole-proof proof | The map that is forced
Let $S$ be a multiplicative subset of a commutative ring $R$, and let $f : R \to T$ be a homomorphism of commutative rings such that $f(s)$ has an inverse for every $s$ in $S$. Prove that there is exactly one ring homomorphism $F : S^{-1}R \to T$ with $F(\frac a1) = f(a)$ for all $a$ in $R$.
+++ hint
What must $F(\frac as) \cdot f(s)$ be?
+++ hint
A fraction can be written in several ways. What do you have to check before you may define $F$ by a formula?
+++
*There is at most one.* From $\frac as \cdot \frac s1 = \frac a1$ follows $F(\frac as)f(s) = f(a)$. So $F(\frac as) = f(a)f(s)^{-1}$.

*The formula makes sense.* Let $\frac as = \frac bt$. Then $u(at - bs) = 0$ for some $u$ in $S$. So $f(u)(f(a)f(t) - f(b)f(s)) = 0$. As $f(u)$ has an inverse, $f(a)f(t) = f(b)f(s)$, and so $f(a)f(s)^{-1} = f(b)f(t)^{-1}$.

*It is a homomorphism.* It sends $\frac11$ to $1$. The inverse of $f(st) = f(s)f(t)$ is $f(s)^{-1}f(t)^{-1}$, since $T$ is commutative. So a product $\frac{ab}{st}$ goes to $f(a)f(b)f(s)^{-1}f(t)^{-1}$, the product of the images. A sum $\frac{at + bs}{st}$ goes to

$$\begin{aligned} (f(a)f(t) &+ f(b)f(s))\,f(s)^{-1}f(t)^{-1} \\ &= f(a)f(s)^{-1} + f(b)f(t)^{-1} . \end{aligned}$$

And $\frac a1$ goes to $f(a)$, since $f(1) = 1$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- One may insist on inverses for any elements of a commutative ring. The question is what it costs.
- An element becomes zero exactly if some denominator kills it. In a domain with no denominator $0$ only $0$ does.
- If a rule that you know fails, ask what the new situation forces. Here it forced the factor $u$.
- If one takes the powers of $s$ as denominators and no others, the places that remain are exactly those at which $s$ is not zero.
- With the powers of $s$ as denominators, the fractions and the equation $sX = 1$ give the same ring. That can be seen from the maps out of the two, and what is hard to see on one side may be easy on the other.
:::

## Problems

:::write digit-sum proof | The digit sum does not see the point
A natural number and its digit sum leave the same remainder on division by $9$. For decimals too there is such a test: $1.2 \cdot 3.45 = 4.14$, the digit sums are $3$, $12$ and $9$, and $3 \cdot 12 = 36$ and $9$ leave the same remainder $0$. Let $D$ be the ring of finite decimals, that is, of the fractions $\frac a{10^k}$ with $a$ in $\mathbb{Z}$ and $k \ge 0$.

(a) Show that there is exactly one ring homomorphism $D \to \mathbb{Z}/9$, and that it sends a decimal $x \ge 0$ to the remainder of its digit sum. Why does the position of the point not matter?

(b) Do the same for $\mathbb{Z}/11$. Which sum of digits does one need now, and where does the point come in? Somebody writes $1.2 \cdot 3.45 = 4.41$. Which of the two tests finds the mistake?

(c) For which $n \ge 1$ is there a ring homomorphism from $D$ to $\mathbb{Z}/n$?
+++ hint
What is the inverse of $10$ in $\mathbb{Z}/9$, and in $\mathbb{Z}/11$?
+++
(a) $D$ is the ring of fractions of $\mathbb{Z}$ with the denominators $1, 10, 100, \dots$. A homomorphism sends $1$ to $1$ and respects sums, so there is exactly one from $\mathbb{Z}$ to $\mathbb{Z}/9$, the remainder. It sends $10$ to $1$, which has an inverse. So there is exactly one homomorphism on $D$, and it sends $\frac1{10}$ to $1^{-1} = 1$. Let $x \ge 0$ be in $D$, and write $x = \frac a{10^m}$. The digits of $a$ make $a$ a finite sum of digits times powers of $10$, and dividing by $10^m$ makes all exponents smaller by $m$. So $x$ is the sum of its finitely many digits times powers of $10$ with positive, negative or zero exponents. All these powers go to $1$, on both sides of the point. So only the sum of the digits is left.

(b) In $\mathbb{Z}/11$ we have $10 = -1$, and this is its own inverse. So there is again exactly one homomorphism, and $10^k$ goes to $1$ if $k$ is even, and to $-1$ if $k$ is odd. One has to add the digits of $x \ge 0$ with alternating signs, beginning with $+$ at the units and going both ways from there. Every position counts, also one with the digit $0$. If the point moves by one place, the result changes its sign, and if it moves by two places, the result stays the same.

The digit sum of $4.41$ is $9$ like that of $4.14$, so the first test finds nothing. For the second, $1.2$ goes to $1 - 2 = -1$, and $3.45$ to $3 - 4 + 5 = 4$, so the product goes to $-4$. But $4.41$ goes to $4 - 4 + 1 = 1$, and $1 \ne -4$ in $\mathbb{Z}/11$. The mistake is found. For $4.14$ one gets $4 - 1 + 4 = 7 = -4$.

(c) There is only one homomorphism $\mathbb{Z} \to \mathbb{Z}/n$. It extends to $D$ if and only if $10$ has an inverse in $\mathbb{Z}/n$. This means that $10b + nc = 1$ for some integers $b$ and $c$, that is, that $10$ and $n$ have no common prime factor. So it is so if and only if $n$ is divisible neither by $2$ nor by $5$. For $n = 1$ the ring has only one element, and this is its own inverse.
:::

The last problem finds all rings between the integers and the rational numbers.

::problem x.ring.points.between
