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

Throw two ordinary dice, a white one and a black one, each with $1, 2, 3, 4, 5, 6$ on its faces, and add the points. Each face of one can come with each face of the other, which makes $36$ cases. In how many of them do you get $7$? One can count. One can also write $X^k$ for "$k$ points" and [multiply][^dice]:

$$\begin{aligned} (X &+ X^2 + X^3 + X^4 + X^5 + X^6)^2 \\ &= X^2 + 2X^3 + 3X^4 + \cdots + 6X^7 + \cdots + X^{12} . \end{aligned}$$

[^dice]: ![dice]
  How often each sum occurs. To multiply $X^i$ by $X^j$ is to add $i$ and $j$. Dark: the six cases with the sum $7$.

The answer is the coefficient of $X^7$, which is $6$. Multiplying out does the counting. It takes every case of the first die with every case of the second, adds the exponents, and collects what is equal. This is a count because in each factor the coefficient of $X^k$ is the number of faces with $k$ points. In general the coefficients are multiplied and added, and then terms can also cancel, as in $(1 - X + X^2)(1 + X) = 1 + X^3$.

Now I have a second die that you cannot see. On its six faces are positive whole numbers that I have chosen, perhaps some of them more than once. I throw it together with an ordinary die, and I tell you how often each sum occurs among the $36$ cases. Can you find out what is on my die?

:::write guess line
Guess. And then suppose that I tell you less, namely only in how many of the $36$ cases the sum is even. How much do you then learn about the numbers on my die?
:::

## What an exponent must be able to do

In the calculation an exponent stood for a result. Of the results we only used that two of them can be combined into one, here by adding them. So let us allow other results and other ways to combine them.

A [*monoid*][^monoid] is a set $M$ in which any two elements $m$ and $n$ have a product $mn$, such that brackets do not matter, and in which there is a neutral element $1$ with $1m = m = m1$. For the dice $M$ consists of the powers $1, X, X^2, \dots$ of a letter $X$, which all count as different, and $X^i X^j = X^{i + j}$.

[^monoid]: A [group](/read/dev.grp.foundations.one-sided-axioms.how-little) is a monoid in which every element has an inverse. The even integers under multiplication are no monoid, for want of a neutral element. If $e$ were one, then $2e = 2$, but $e = 1$ is not even.

Take coefficients from a ring $R$. All rings on this page have a $1$. We form finite sums $a_1m_1 + \cdots + a_km_k$, with $a_i$ in $R$ and $m_i$ in $M$, and multiply them as we did with the dice: every term with every term, by $am \cdot bn = ab\,mn$, and then we collect. To collect means to add the coefficients that stand at the same element of $M$. An element that does not occur has the coefficient $0$. Two sums are equal if and only if each element of $M$ has the same coefficient in both. It does not matter whether one collects before or after multiplying. For if the $a_i$ at the same $m$ add up to $a$ and the $b_j$ at the same $n$ to $b$, then by the distributive law the products $a_ib_j$ at $mn$ add up to $ab$. One adds sums by adding the coefficients at each element. The sum without terms is $0$, one gets the negative of a sum by changing the sign of each coefficient, and $1 \cdot 1$ is neutral for the product. The result is called $R[M]$.

:::pause
For polynomials one has to show that the product does not depend on brackets. Why is this so in $R[M]$?
+++
By the distributive law in $R$, both ways of multiplying three sums are sums over all choices of one term from each, and there are only finitely many choices. So it is enough to look at single terms. There $(am \cdot bn) \cdot cp$ is $(ab)c\,(mn)p$, and the other way gives $a(bc)\,m(np)$. These are equal, because brackets matter neither in $R$ nor in $M$.
:::

Here are five kinds of results. If the coefficients count how often each result occurs, the product in this ring counts [how often each combined result occurs][^plane].

| The results | are combined by | The ring $R[M]$ |
|---|---|---|
| a number of points $0, 1, 2, \dots$ | adding | polynomials in $X$ |
| a pair of such numbers | adding in both places | polynomials in $X$ and $Y$ |
| a gain or a loss, an integer | adding | also negative powers of $X$ |
| a word in the letters $x$ and $y$, also the empty one | writing one after the other | "polynomials" with $xy \ne yx$, if $1 \ne 0$ in $R$ |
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

The proof is the one for polynomials. In $R[M]$ we have $(a1)(1m) = am = (1m)(a1)$. So the images of $a1$ and $1m$ have to commute, and the value at $am$ is forced, and so is the value at every sum. Conversely, the formula respects sums and sends $1$ to $1$. For single terms it respects products because $\mu(m)$ can pass $\varphi(b)$, and then it does so for all sums.

Take integer coefficients. Ring homomorphisms on this page send $1$ to $1$. So the integer $n$ has to go to $n$ times the $1$ of $S$, and this commutes with everything, for by the distributive laws multiplying $s$ by it from either side gives $n$ times $s$. So one only has to ask what a map $\mu$ is that respects products and sends $1$ to $1$. For the powers of $X$ it is the choice of one element. For two numbers at once it is a choice of two elements that commute with each other. If negative powers are allowed, the element must have an inverse. For words in the letters $x$ and $y$ it is the choice of any two elements, without a condition. And for even and odd it is the choice of an element $s$ with $s^2 = 1$. In each case every such choice gives a map: $X^i$ goes to $s^i$, $X^iY^j$ to $s^it^j$, and a word to the product of the chosen elements in the order of its letters, with $1$ for the empty word. For even and odd $1$ goes to $1$ and $g$ to $s$, and the only product to be tested is $gg = 1$, that is, $s^2 = 1$. Here $s = 1$ is allowed. For pairs one uses that $t^j$ can pass $s^k$, and for negative powers that $s^{-1}$ is the inverse of $s$ on both sides.

Try some of these on the die $d = X + X^2 + \cdots + X^6$. If $X$ goes to the integer $1$, then $d$ goes to $6$, the number of faces. If $X$ goes to the integer $-1$, then $d$ goes to the number of even faces minus the number of odd ones, which is $0$. And if $X$ goes to the $g$ of the last line of the table, then $d$ goes to $3 + 3g$. This last homomorphism forgets everything about a number of points except whether it is even.

If $M$ is a group $G$, then $R[G]$ is called a *group ring*. Let $G$ act on an abelian group $A$ by invertible additive maps, as the turns about the origin act on the plane. Different elements of $G$ may act in the same way. Then $\mathbb{Z}[G]$ acts on $A$: the sum $\sum a_gg$ sends $v$ to $\sum a_g \cdot g(v)$. Here a ring acts on $A$ if there is a ring homomorphism from it to the ring of additive maps from $A$ to $A$. Conversely, if $\mathbb{Z}[G]$ acts, so does $G$: the image of $g$ has the image of $g^{-1}$ as its inverse, since the image of $1$ moves nothing. *To let a group act by additive maps is the same as to let its group ring $\mathbb{Z}[G]$ act.* So [all that is known about modules](/read/dev.mod.first.action.what-a-ring-does) can be used for such actions.

:::note
*The words are the freest.* Every choice of two elements in any ring gives a map from the ring of words with integer coefficients. The polynomials in two variables do the same for every two elements that commute. If one asks instead that both have inverses, one comes to the group ring of a free group on two letters. For [any two elements of a group are the images of the two letters under exactly one homomorphism](/atom/grp.free.universal-property), and here the group consists of the invertible elements of the ring.
:::

::drills maps-out

## Highest terms

Now to the secret die. Let $d = X + \cdots + X^6$ be the ordinary die, and $s$ the unknown one. You are told $ds$. If there were two possibilities $s$ and $t$ with $ds = dt$, then $d(s - t) = 0$. So it is enough to know that a product with $d$ is not $0$ if the other factor is not. We show more: no product is $0$ if neither factor is.

:::pause
For polynomials with integer coefficients it cannot. Why? *Hint:* look at the largest exponent in each factor.
+++
Let $u$ and $v$ be polynomials other than $0$. Let $aX^i$ be the term of $u$ with the largest exponent, and $bX^j$ that of $v$. In $uv$ the exponent $i + j$ arises only from these two terms, because all other products of a term of $u$ and a term of $v$ have smaller exponents. So the coefficient of $X^{i + j}$ is $ab$. This is not $0$, since $a$ and $b$ are integers other than $0$.
:::

So you can find the numbers on my die, and how often each occurs. If they are not all the same, you cannot tell on which face each of them stands. It is even easy: the largest sum minus $6$ is the largest number on my die, and the number of cases with the largest sum tells you on how many faces it stands. Take away all sums that these faces give with the six faces of the ordinary die. What is left belongs to the other faces of my die. Go on with it, until nothing is left.

::live ring-free/dice

What did the argument use? That $ab \ne 0$ for coefficients other than $0$, that the results are in an order, of two different ones always one the larger, and that a larger one combined with a third, from the left or from the right, is larger than a smaller one combined with it in the same way. Pairs of numbers can be compared too, for instance [in the order of a dictionary][^lex]: first by the first place, and if this is equal, by the second.

[^lex]: ![lex]
  The points of $u$, of $v$ and of $uv$, for $u = 1 + X + Y$ and $v = X + Y$, with $X$ to the right and $Y$ upwards. At every point that is shown for $u$ or for $v$ the coefficient is $1$. In $uv$ the number is the coefficient. The dark points are the last ones in the order of a dictionary. $XY$ arises in two ways from a point of $u$ and a point of $v$, but the dark point of $uv$ in one way only.

:::atom ring.free.ordered | Highest terms cannot cancel
Let $R$ be a ring with $1 \ne 0$ in which $ab = 0$ only if $a = 0$ or $b = 0$. Let $M$ be a monoid whose elements can be put in an order, of two different ones always one the smaller, so that $m < m'$ always implies $mn < m'n$ and $nm < nm'$. (An order also means that $m < m'$ and $m' < m''$ imply $m < m''$, and that never $m < m$.) Then a product of two elements of $R[M]$ is $0$ only if one of them is.

The proof is the argument above. Let $u, v \ne 0$, and let $m$ and $n$ be the largest elements with a coefficient other than $0$ in $u$ and in $v$. There are such elements, since only finitely many occur. If $m'$ occurs in $u$ and $n'$ in $v$, then $m'n' \le mn' \le mn$, and for every other pair than $m, n$ one of the steps is strict. So the coefficient of $uv$ at $mn$ is the product of the two coefficients, and this is not $0$. This applies to the polynomials in $n$ variables, also if negative exponents are allowed. One compares the rows of exponents at the first place where they differ.
:::

::drills highest

## Told only even or odd

And if you are told only in how many cases the sum is even? Then we calculate with $g^2 = 1$, and even and odd cannot be ordered in this way. If $1 < g$, then multiplying by $g$ gives $g < g^2 = 1$, and if $g < 1$, it gives $1 = g^2 < g$. The proof stops. Does the statement fail too?

$$(1 + g)(1 - g) = 1 - g^2 = 0 .$$

It does, for $g \ne 1$, so both factors have the coefficient $1$ at $1$ and are not $0$. Let my die have $a$ even and $b$ odd faces, so that it is $a + bg$ with $a + b = 6$. The ordinary die is $3 + 3g$. Together they are

$$3(1 + g)(a + bg) = 3(a + b)(1 + g) = 18 + 18g ,$$

since $(1 + g)g = g + 1$. Whatever my die is, [$18$ of the $36$ sums are even][^hide]. You learn nothing at all.

[^hide]: ![hide]
  Each column is a face of my die, each row a face of the ordinary one. Here two of my faces are even and four are odd. The even sums are shaded.

:::recall guess
Compare with your guess.
:::

:::pause
With which other dice with six faces in place of the ordinary one would you have learned just as little, whatever is on mine?
+++
Exactly with those that have three even and three odd faces. Let the known die have $r$ even faces, and mine $a$. Then $ra + (6 - r)(6 - a) = 6(6 - r) + (2r - 6)a$ of the sums are even. For $r = 3$ this is $18$, whatever $a$ is. For every other $r$ you can find $a$ from it, but no more than $a$.
:::

This has a use. Suppose that I want to send you a yes or a no, and that others can listen. We have thrown a fair coin beforehand, for this one answer. The coin does not depend on my answer, and nobody else knows the result. If it was heads, I send my answer, and if it was tails, I send the opposite. Whatever my answer is, a yes will be sent with probability one half. So the listeners learn nothing, but you can undo the change. With $26$ letters in place of two answers one adds to each letter of a message a new letter, [as on a clock][^wheel]. These letters are drawn by lot and agreed beforehand, as many as the message has, and kept secret. Each row of so many letters has the same chance, whatever the message is. Everybody may know the length of the message. Adding a given message to all these rows only changes their order. So every row of letters is sent with the same chance, whatever the message is.

[^wheel]: Let $g$ be one step on a clock with $n$ hours, so $g^n = 1$, and let $G$ consist of $1, g, \dots, g^{n - 1}$. Let these $n$ powers be different. A wheel that shows each hour once is $e = 1 + g + \cdots + g^{n - 1}$. If all its $n$ parts have the same chance, it is fair. Then $eg = e$: one step further, it still shows each hour once. So $eg^i = e$ for every $i$, and for every $u$ in $\mathbb{Z}[G]$ the product $eu$ is $e$ times the sum of the coefficients of $u$.

The same calculation works in every group with an element $g \ne 1$ for which some power $g^n$ with $n \ge 2$ is $1$. Take the smallest such $n$, and let $e = 1 + g + \cdots + g^{n - 1}$. Then $e(1 - g) = 1 - g^n = 0$. Suppose that $1 \ne 0$ in $R$. The elements $1, g, \dots, g^{n - 1}$ are different, so both factors have the coefficient $1$ at the neutral element, and neither is $0$. So [such a group ring][^domain] always contains two elements other than $0$ with the product $0$.

[^domain]: So $R[M]$ [need not inherit](/atom/ring.free.false-domain) from $R$ that $ab = 0$ only if $a = 0$ or $b = 0$. Between this case and the ordered ones there is a gap. Let $K$ be a field and $G$ a group in which $g^n = 1$ with $n \ge 1$ only for $g = 1$. Can $K[G]$ have $uv = 0$ with $u, v \ne 0$? This is a question of Kaplansky. For a long time no example was known. In the autumn of 2026 [examples were announced](https://arxiv.org/abs/2610.17662) for every field in which some prime number is $0$. For the other fields, such as the rational numbers, the question was still called open there.

::drills hidden

::live ring-free/dice show=parity

:::write whole-proof proof | Two variables, from memory
Let $u$ and $v$ be polynomials in $X$ and $Y$ with integer coefficients, both not $0$. Prove that $uv \ne 0$, without quoting a statement about ordered exponents. Use the order of a dictionary for the exponents, and say what you need to know about it.
+++ hint
Take the last pair that occurs in $u$ and the last that occurs in $v$ in this order. Could a different choice of one pair from $u$ and one from $v$ have the same sum?
+++ hint
Show first: if $(i, j) < (i', j')$, then $(i, j) + (k, l) < (i', j') + (k, l)$.
+++
Say $(i, j) < (i', j')$ if $i < i'$, or if $i = i'$ and $j < j'$. Of two different pairs one is always the smaller, and never $p < p$. From $p < q$ and $q < r$ follows $p < r$: look at the first place where the three pairs do not all agree. There the numbers do not decrease from $p$ to $q$ to $r$, and they increase at least once. If one adds the same pair to both, then $i$ and $i'$ change by the same number, and so do $j$ and $j'$. So $p < q$ implies $p + r < q + r$.

Let $p$ be the largest pair that occurs in $u$ with a coefficient $a \ne 0$, and $q$ the largest that occurs in $v$, with the coefficient $b \ne 0$. Take pairs $p' \le p$ and $q' \le q$, with $p' \ne p$ or $q' \ne q$. Then $p' + q' \le p + q' \le p + q$, and at least one of the two steps is strict. So $p' + q' \ne p + q$.

So in $uv$ the pair $p + q$ arises only from the term of $u$ at $p$ and the term of $v$ at $q$, and its coefficient is $ab$. This is not $0$, since $a$ and $b$ are integers other than $0$. So $uv \ne 0$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Multiplying out combines every case with every case. If the coefficients of the factors count cases, so do those of the product. The exponents may be the elements of any monoid: two of them can be combined, brackets do not matter, and there is a neutral one.
- To map a ring that is given by generators and rules between them, choose the images of the generators, and check that all these rules hold for the images. Then there is exactly one homomorphism with these values.
- Suppose that the exponents have an order, of two different ones always one the larger, and that the larger one stays larger when both are combined with a third, from the left or from the right. Then look at the largest terms of two factors other than $0$. Nothing can cancel their product, as long as $ab \ne 0$ for coefficients $a, b \ne 0$.
- If $g^n = 1$ and $n \ge 1$, add up a whole round $1 + g + \cdots + g^{n - 1}$. The sum is not changed by a further step with $g$, and it hides at which power of $g$ one has begun.
- If $uv = 0$ and $v \ne 0$, then multiplying by $u$ loses something. For every $x$ the products $ux$ and $u(x + v)$ are equal. So if both $x$ and $x + v$ are possible, one cannot tell them apart from the product.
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
The value at $1$ of $X + 1$ is $2$, that of $X^2 + X + 1$ is $3$, and that of $X^2 - X + 1$ is $1$. So the last factor can be moved without changing the value at $1$. Check afterwards that no coefficient is negative.
+++
(a) First $(X^2 + X + 1)(X^2 - X + 1) = X^4 + X^2 + 1$. Multiplied by $X + 1$ this is $X^5 + X^4 + X^3 + X^2 + X + 1$, and multiplied by $X$ it is the die.

(b) Every number on the dice is at least $1$, so both polynomials are multiples of $X$. The value at $1$ is the number of faces, and this has to be $6$. So each die gets one factor $X + 1$ and one factor $X^2 + X + 1$, and of the eight factors only the two $X^2 - X + 1$ can be distributed differently. Give both to the same die. Then

$$\begin{aligned} &X(X + 1)(X^2 + X + 1) \\ &\quad= X + 2X^2 + 2X^3 + X^4 , \\ &X(X + 1)(X^2 + X + 1)(X^2 - X + 1)^2 \\ &\quad= X + X^3 + X^4 + X^5 + X^6 + X^8 . \end{aligned}$$

No coefficient is negative, and in both polynomials they add up to $6$. So these are dice with the numbers $1, 2, 2, 3, 3, 4$ and $1, 3, 4, 5, 6, 8$. The product of the two polynomials is the same as before, so every sum occurs in exactly as many cases.
:::

:::write third-turn proof | A map of order three
Let $T(x, y) = (-y, x - y)$, a map from pairs of integers to pairs of integers. Let $G = \lbrace 1, g, g^2 \rbrace$ be a group with three elements, where $g^3 = 1$.

(a) Show that $T$ is additive and that $T^3 = 1$, the map that moves nothing. So there is a ring homomorphism from $\mathbb{Z}[G]$ to the ring of additive maps of $\mathbb{Z}^2$ that sends $g$ to $T$.

(b) Show that $1 + T + T^2 = 0$. Is $1 + g + g^2$ equal to $0$ in $\mathbb{Z}[G]$?

(c) Which elements $a + bg + cg^2$ does this homomorphism send to $0$?
+++ hint
Calculate $T(T(x, y))$ first.
+++ hint
In (c), use (b) to write $a + bT + cT^2$ with $1$ and $T$ alone, and look at the image of $(1, 0)$.
+++
(a) Both $-y$ and $x - y$ respect sums of pairs, so $T$ is additive. Next, $T^2(x, y) = T(-y, x - y) = (-(x - y), -y - (x - y)) = (y - x, -x)$. Then $T^3(x, y) = T(y - x, -x) = (x, y - x + x) = (x, y)$. The elements $1, g, g^2$ are different and $g^3 = 1$. So if $g^k = g^l$, then $k$ and $l$ have the same remainder on division by $3$, and as $T^3 = 1$, also $T^k = T^l$. So $g^k \mapsto T^k$ is a map. It respects products, since exponents are added on both sides, and $1$ goes to $1$. The integers commute with every additive map, so the theorem gives the homomorphism.

(b) The sum of $(x, y)$, $(-y, x - y)$ and $(y - x, -x)$ is $(0, 0)$. But $1 + g + g^2$ has the coefficients $1, 1, 1$ and is not $0$ in $\mathbb{Z}[G]$. There $1$, $g$ and $g^2$ are only names for three different things, and no sum of them is $0$ except the one with all coefficients $0$. A homomorphism may forget this.

(c) By (b) $T^2 = -1 - T$, so $a + bT + cT^2 = (a - c) + (b - c)T$. Since $T(1, 0) = (0, 1)$, this sends $(1, 0)$ to $(a - c, 0) + (b - c)(0, 1) = (a - c, b - c)$. If this is $(0, 0)$, then $a = b = c$. Conversely, $a + ag + ag^2$ goes to $a(1 + T + T^2) = 0$. So these are the integer multiples of $1 + g + g^2$.
:::
