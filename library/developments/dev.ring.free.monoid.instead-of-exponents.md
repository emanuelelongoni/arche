---
id: dev.ring.free.monoid.instead-of-exponents
title: What can take the place of the exponents?
status: draft
commission: the reading "which-exponents" of the inquiry "polynomial-choices" in docs/proposals/levels/designs/polynomial-choices.yaml (issue 1293)
mathematics: dev.ring.free.monoid.instead-of-exponents/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Throw two dice and add the points. In how many of the $36$ cases do you get $7$? One can count. One can also write $X^k$ for "$k$ points" and [multiply][^dice]:

$$\begin{aligned} (X &+ X^2 + X^3 + X^4 + X^5 + X^6)^2 \\ &= X^2 + 2X^3 + 3X^4 + \cdots + 6X^7 + \cdots + X^{12} . \end{aligned}$$

[^dice]: ![dice]
  How often each sum occurs. To multiply $X^i$ by $X^j$ is to add $i$ and $j$. Dark: the six cases with the sum $7$.

The answer is the coefficient of $X^7$, which is $6$. Multiplying out does the counting. It takes every case of the first die with every case of the second, adds the exponents, and collects what is equal.

Now I have a second die that you cannot see. On its six faces are positive whole numbers that I have chosen, perhaps some of them more than once. I throw it together with an ordinary die, and I tell you how often each sum occurs among the $36$ cases. Can you find out what is on my die?

:::write guess line
Guess. And then suppose that I tell you less, namely only in how many of the $36$ cases the sum is even. How much do you then learn about the numbers on my die?
:::

## What an exponent must be able to do

In the calculation an exponent stood for a result. Of the results we only used that two of them can be combined into one, here by adding them. So let us allow other results and other ways to combine them.

A [*monoid*][^monoid] is a set $M$ in which any two elements $m$ and $n$ have a product $mn$, such that brackets do not matter, and in which there is a neutral element $1$ with $1m = m = m1$. For the dice $M$ consists of the powers of $X$, and $X^i X^j = X^{i + j}$.

[^monoid]: A [group](/read/dev.grp.foundations.one-sided-axioms.how-little) is a monoid in which every element has an inverse. The even integers under multiplication are no monoid, for want of a neutral element.

Take coefficients from a ring $R$. We form finite sums $a_1m_1 + \cdots + a_km_k$, with $a_i$ in $R$ and $m_i$ in $M$, and multiply them as we did with the dice: every term with every term, by $am \cdot bn = ab\,mn$, and then we collect. Two sums are equal only if each element of $M$ has the same coefficient in both. The result is called $R[M]$.

:::aloud
$R[M]$ | the ring of M over R
$a_1m_1 + \cdots + a_km_k$ | a one times m one, and so on up to a k times m k
:::

:::pause
For polynomials one has to show that the product does not depend on brackets. Why is this so in $R[M]$?
+++
By the distributive law in $R$, both ways of multiplying three sums are sums over all choices of one term from each. So it is enough to look at single terms. There $(am \cdot bn) \cdot cp$ is $(ab)c\,(mn)p$, and the other way gives $a(bc)\,m(np)$. These are equal, because brackets matter neither in $R$ nor in $M$.
:::

Here are five kinds of results. With integer coefficients the ring keeps an account of [how often each result occurs][^plane].

| The results | are combined by | The ring $R[M]$ |
|---|---|---|
| a number of points $0, 1, 2, \dots$ | adding | polynomials in $X$ |
| a pair of such numbers | adding in both places | polynomials in $X$ and $Y$ |
| a gain or a loss, an integer | adding | also negative powers of $X$ |
| a word in the letters $x$ and $y$, also the empty one | writing one after the other | "polynomials" with $xy \ne yx$ |
| even or odd | even and odd is odd, and so on | the sums $a + bg$ with $g^2 = 1$ |

[^plane]: ![plane]
  Two numbers at once: each point is a monomial $X^iY^j$, and here are the terms of $(1 + X + Y)^2$. The number beside a dark point is the coefficient. At the open points it is $0$.

In the last line $g$ stands for "odd" and $1$ for "even". An odd number and an odd number make an even one, so $g \cdot g = 1$. A die with $3$ even and $3$ odd faces is the element $3 + 3g$.

::drills combine

## Maps out

[For $X$ one could put in](/read/dev.ring.free.universal.what-goes-for-x) every element that commutes with the images of the coefficients. What can be put in for the elements of $M$? They come with products of their own, and these have to be respected.

:::atom ring.free.monoid | The ring of a monoid, and the maps out of it
Let $R$ be a ring and $M$ a monoid. The finite sums $\sum a_mm$ form a ring $R[M]$.

Let $\varphi : R \to S$ be a ring homomorphism, and let $\mu : M \to S$ be a map with $\mu(mn) = \mu(m)\mu(n)$ and $\mu(1) = 1$. If each $\varphi(a)$ commutes with each $\mu(m)$, then there is exactly one ring homomorphism $R[M] \to S$ that sends each $a1$ to $\varphi(a)$ and each $1m$ to $\mu(m)$. It sends $\sum a_mm$ to $\sum \varphi(a_m)\mu(m)$.
:::

The proof is the one for polynomials. The formula is forced, and for single terms it respects products because $\mu(m)$ can pass $\varphi(b)$.

Take integer coefficients. Their images commute with everything, so one only has to ask what a map $\mu$ is that respects products and sends $1$ to $1$. For the powers of $X$ it is the choice of one element. For two numbers at once it is a choice of two elements that commute with each other. If negative powers are allowed, the element must have an inverse. For words in the letters $x$ and $y$ it is the choice of any two elements, without a condition. And for even and odd it is the choice of an element $s$ with $s^2 = 1$.

Try some of these on the die $d = X + X^2 + \cdots + X^6$. If $X$ goes to $1$, then $d$ goes to $6$, the number of faces. If $X$ goes to $-1$, then $d$ goes to the number of even faces minus the number of odd ones, which is $0$. And if $X$ goes to $g$, then $d$ goes to $3 + 3g$. This last homomorphism forgets everything about a number of points except whether it is even.

If $M$ is a group $G$, then $R[G]$ is called a *group ring*. Let $G$ be a group of invertible additive maps of an abelian group $A$, such as the turns of the plane about the origin. Then $\mathbb{Z}[G]$ acts on $A$: the sum $\sum a_gg$ does what the maps do, with these multiples, and adds the results. Conversely, if $\mathbb{Z}[G]$ acts, so does $G$. *To let a group act by additive maps is the same as to let its group ring $\mathbb{Z}[G]$ act.* So [all that is known about modules](/read/dev.mod.first.action.what-a-ring-does) can be used for such actions.

:::note
*The words are the freest.* Every choice of two elements in any ring gives a map from the ring of words with integer coefficients. If one asks that the two commute, one gets polynomials in two variables, and if one asks instead that both have inverses, one comes to the group ring of a [free group](/atom/grp.free.eg-small-free-groups).
:::

::drills maps-out

## Highest terms

Now to the secret die. Let $d = X + \cdots + X^6$ be the ordinary die, and $s$ the unknown one. You are told $ds$. If there were two possibilities $s$ and $t$ with $ds = dt$, then $d(s - t) = 0$. So the question is whether a product can be $0$ if neither factor is.

:::pause
For polynomials with integer coefficients it cannot. Why? *Hint:* look at the largest exponent in each factor.
+++
Let $u$ and $v$ be polynomials other than $0$. Let $aX^i$ be the term of $u$ with the largest exponent, and $bX^j$ that of $v$. In $uv$ the exponent $i + j$ arises only from these two terms, because all other products of terms have smaller exponents. So the coefficient of $X^{i + j}$ is $ab$. This is not $0$, since $a$ and $b$ are integers other than $0$.
:::

So you can find the numbers on my die. It is even easy: the largest sum minus $6$ is the largest number on my die, and the number of cases with the largest sum tells you on how many faces it stands. Take away all sums that these faces give, and go on with the rest.

::live ring-free/dice

What did the argument use? That $ab \ne 0$ for coefficients other than $0$, that results can be compared, and that a larger one combined with a third is larger than a smaller one combined with it. Pairs of numbers can be compared too, for instance [in the order of a dictionary][^lex]: first by the first place, and if this is equal, by the second.

[^lex]: ![lex]
  The points of $u$, of $v$ and of $uv$, for $u = 1 + X + Y$ and $v = X + Y$, with $X$ to the right and $Y$ upwards. The number is the coefficient. $XY$ arises in two ways, but the dark point, the last in the order of a dictionary, in one way only.

:::atom ring.free.ordered | Highest terms cannot cancel
Let $R$ be a ring with $1 \ne 0$ in which $ab = 0$ only if $a = 0$ or $b = 0$. Let $M$ be a monoid whose elements can be put in an order, of two different ones always one the smaller, so that $m < m'$ always implies $mn < m'n$ and $nm < nm'$. Then a product of two elements of $R[M]$ is $0$ only if one of them is.

The proof is the argument above. It applies to the polynomials in $n$ variables, also if negative exponents are allowed.
:::

::drills highest

## Told only even or odd

And if you are told only in how many cases the sum is even? Then we calculate with $g^2 = 1$, and even and odd cannot be ordered in this way. If $1 < g$, then multiplying by $g$ gives $g < g^2 = 1$, and if $g < 1$, it gives $1 = g^2 < g$. The proof stops. Does the statement fail too?

$$(1 + g)(1 - g) = 1 - g^2 = 0 .$$

It does. Let my die have $a$ even and $b$ odd faces, so that it is $a + bg$. The ordinary die is $3 + 3g$. Together they are

$$3(1 + g)(a + bg) = 3(a + b)(1 + g) = 18 + 18g ,$$

since $(1 + g)g = g + 1$. Whatever my die is, [$18$ of the $36$ sums are even][^hide]. You learn nothing at all.

[^hide]: ![hide]
  Each column is a face of my die, each row a face of the ordinary one. Here two of my faces are even and four are odd. The even sums are shaded.

:::recall guess
Compare with your guess. With which other dice in place of the ordinary one would you have learned just as little?
:::

This has a use. Suppose that I want to send you a yes or a no, and that others can listen. We have thrown a fair coin beforehand, for this one answer, and nobody else knows the result. If it was heads, I send my answer, and if it was tails, I send the opposite. Whatever my answer is, a yes will be sent with probability one half. So the listeners learn nothing, but you can undo the change. With $26$ letters in place of two answers one adds to each letter of a message a new random letter, agreed beforehand, [as on a clock][^wheel].

[^wheel]: Let $g$ be one step on a clock with $n$ hours, so $g^n = 1$. A fair wheel is $e = 1 + g + \cdots + g^{n - 1}$. Then $eg = e$: one step further, a fair wheel is still fair. So $eu$ is a multiple of $e$ for every $u$.

The same calculation works in every group with an element $g \ne 1$ for which some power $g^n$ with $n \ge 2$ is $1$. Take the smallest such $n$, and let $e = 1 + g + \cdots + g^{n - 1}$. Then $e(1 - g) = 1 - g^n = 0$. Neither factor is $0$, because $1, g, \dots, g^{n - 1}$ are different. So if $1 \ne 0$ in $R$, [such a group ring][^domain] always contains two elements other than $0$ with the product $0$.

[^domain]: So $R[M]$ [need not inherit](/atom/ring.free.false-domain) from $R$ that $ab = 0$ only if $a = 0$ or $b = 0$. Between this case and the ordered ones there is a gap. Let $K$ be a field and $G$ a group in which $g^n = 1$ with $n \ge 1$ only for $g = 1$. Can $K[G]$ have $uv = 0$ with $u, v \ne 0$? This is a question of Kaplansky. For a long time no example was known. In the autumn of 2026 [examples were announced](https://arxiv.org/abs/2610.17662) for every field in which some prime number is $0$. For the other fields, such as the rational numbers, the question was still called open there.

::drills hidden

::live ring-free/dice show=parity

:::write whole-proof proof | Two variables, from memory
Let $u$ and $v$ be polynomials in $X$ and $Y$ with integer coefficients, both not $0$. Prove that $uv \ne 0$, without quoting a statement about ordered exponents. Use the order of a dictionary for the exponents, and say what you need to know about it.
+++ hint
Take the last pair of $u$ and the last pair of $v$ in this order. Which other pairs could have the same sum?
+++ hint
Show first: if $(i, j) < (i', j')$, then $(i, j) + (k, l) < (i', j') + (k, l)$.
+++
Say $(i, j) < (i', j')$ if $i < i'$, or if $i = i'$ and $j < j'$. Of two different pairs one is always the smaller, and from $p < q$ and $q < r$ follows $p < r$. If one adds the same pair to both, then $i$ and $i'$ change by the same number, and so do $j$ and $j'$. So $p < q$ implies $p + r < q + r$.

Let $p$ be the largest pair that occurs in $u$ with a coefficient $a \ne 0$, and $q$ the largest that occurs in $v$, with the coefficient $b \ne 0$. Take pairs $p' \le p$ and $q' \le q$, with $p' \ne p$ or $q' \ne q$. Then $p' + q' \le p + q' \le p + q$, and at least one of the two steps is strict. So $p' + q' \ne p + q$.

So in $uv$ the pair $p + q$ arises only once, and its coefficient is $ab$. This is not $0$, since $a$ and $b$ are integers other than $0$. So $uv \ne 0$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Multiplying out combines every case with every case and counts. The exponents only need to know how two of them are combined.
- To map a ring that is built from parts, map the parts, and check that what holds between them still holds.
- If an order is respected, look at the largest term. Nothing can cancel it, as long as $ab \ne 0$ for coefficients $a, b \ne 0$.
- If something repeats, add up a whole round. The sum is not changed by a further step, and it hides where one has begun.
- If $uv = 0$ and $v \ne 0$, then multiplying by $u$ loses something: if one is told only $ux$, one cannot tell $x$ from $x + v$.
:::

## Problems

:::write other-dice proof | Two other dice
Two ordinary dice give each sum in a certain number of cases. Are there two other dice, with whole numbers $\ge 1$ on their six faces, that give each sum in exactly as many cases?

(a) Check by multiplying out that

$$\begin{aligned} X &+ X^2 + \cdots + X^6 \\ &= X(X + 1)(X^2 + X + 1)(X^2 - X + 1) . \end{aligned}$$

(b) The square of this is a product of eight factors. Distribute them over two dice in another way.
+++ hint
Why must each of the two dice contain a factor $X$? And what is the value of a die at $1$?
+++ hint
The value at $1$ of $X + 1$ is $2$, that of $X^2 + X + 1$ is $3$, and that of $X^2 - X + 1$ is $1$. So the last factor can be moved without changing the number of faces.
+++
(a) First $(X^2 + X + 1)(X^2 - X + 1) = X^4 + X^2 + 1$. Multiplied by $X + 1$ this is $X^5 + X^4 + X^3 + X^2 + X + 1$, and multiplied by $X$ it is the die.

(b) Every number on the dice is at least $1$, so both polynomials are multiples of $X$. The value at $1$ is the number of faces. So each die gets one factor $X + 1$ and one factor $X^2 + X + 1$, and only the two factors $X^2 - X + 1$ can be distributed differently. Give both to the same die. Then

$$\begin{aligned} &X(X + 1)(X^2 + X + 1) \\ &\quad= X + 2X^2 + 2X^3 + X^4 , \\ &X(X + 1)(X^2 + X + 1)(X^2 - X + 1)^2 \\ &\quad= X + X^3 + X^4 + X^5 + X^6 + X^8 . \end{aligned}$$

These are dice with the numbers $1, 2, 2, 3, 3, 4$ and $1, 3, 4, 5, 6, 8$. The product of the two polynomials is the same as before, so every sum occurs in exactly as many cases.
:::

:::write third-turn proof | A turn of order three
Let $T(x, y) = (-y, x - y)$, a map from pairs of integers to pairs of integers. Let $G = \lbrace 1, g, g^2 \rbrace$ be a group with three elements, where $g^3 = 1$.

(a) Show that $T^3 = 1$, the map that moves nothing. So there is a ring homomorphism from $\mathbb{Z}[G]$ to the ring of additive maps of $\mathbb{Z}^2$ that sends $g$ to $T$.

(b) Show that $1 + T + T^2 = 0$. Is $1 + g + g^2$ equal to $0$ in $\mathbb{Z}[G]$?

(c) Which elements $a + bg + cg^2$ does this homomorphism send to $0$?
+++ hint
Calculate $T(T(x, y))$ first.
+++ hint
In (c), use (b) to write $a + bT + cT^2$ with $1$ and $T$ alone, and look at the image of $(1, 0)$.
+++
(a) $T^2(x, y) = T(-y, x - y) = (-(x - y), -y - (x - y)) = (y - x, -x)$. Then $T^3(x, y) = T(y - x, -x) = (x, y - x + x) = (x, y)$. As $T^3 = 1$, the map $g^k \mapsto T^k$ respects products, and the integers commute with $T$.

(b) The sum of $(x, y)$, $(-y, x - y)$ and $(y - x, -x)$ is $(0, 0)$. But $1 + g + g^2$ has the coefficients $1, 1, 1$ and is not $0$ in $\mathbb{Z}[G]$. There $1$, $g$ and $g^2$ are only names for three different things, and no sum of them is $0$ except the one with all coefficients $0$. A homomorphism may forget this.

(c) By (b) $T^2 = -1 - T$, so $a + bT + cT^2 = (a - c) + (b - c)T$. Since $T(1, 0) = (0, 1)$, this sends $(1, 0)$ to $(a - c, 0) + (b - c)(0, 1) = (a - c, b - c)$. If this is $(0, 0)$, then $a = b = c$. Conversely, $a + ag + ag^2$ goes to $a(1 + T + T^2) = 0$. So these are the multiples of $1 + g + g^2$.
:::
