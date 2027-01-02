---
id: dev.ring.factoring.count.five-equations
title: Can one count the factors modulo a prime before finding any?
status: draft
commission: the reading "count-without-finding" of the inquiry "polynomials" in docs/proposals/levels/designs/polynomials.yaml (issue 1597)
mathematics: dev.ring.factoring.count.five-equations/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Here are two polynomials with coefficients modulo $2$:

$$X^5 + X^2 + 1 , \qquad X^5 + X + 1 .$$

Neither has a root: at $0$ and at $1$ both have the value $1$. One of them is irreducible, and the other is a product. Which is which?

One could try all possible factors of degree $2$. Here there are few. But for degree $50$ one would have to go up to degree $25$. Of degree $25$ alone there are $2^{25}$ polynomials, more than thirty millions, and [more than a million of them are irreducible][^million]. There is a better way. *Five linear equations with five unknowns say how many different irreducible factors there are, before one knows any of them.* For degree $50$ one needs only fifty equations.

[^million]: There are $\tfrac{2^{25} - 2^5}{25} = 1342176$. In the field with $2^{25}$ elements each element outside the field with $2^5$ elements is a root of one of them, and each of them has $25$ roots there.

:::write guess line
How could the solutions of linear equations know something about factors? One line, or a wild idea.
:::

Let $p$ be a prime number, and let $\mathbb{F}_p$ be the field of the remainders modulo $p$. All polynomials have coefficients in $\mathbb{F}_p$. By *factors* we mean irreducible factors. Constants do not count, and two factors count as one if one is a constant times the other.

## First, no repeated factors

If a factor occurs twice, one can [find this out with the derivative][^multiple]. So we assume from now on that no factor of $f$ is repeated.

[^multiple]: If $f$ and $f'$ have only constants as common divisors, no factor is repeated. [Can one see that a factor occurs twice without finding it?](/read/dev.ring.multiple.remove.nobody-looked)

:::pause
Check this for the two polynomials of the opening.
+++
The derivative of $X^5 + X^2 + 1$ is $5X^4 + 2X = X^4$. Its only irreducible factor is $X$, which does not divide $X^5 + X^2 + 1$.

The derivative of $X^5 + X + 1$ is $5X^4 + 1 = X^4 + 1 = (X + 1)^4$. And $X + 1$ is no factor, because $1$ is not a root.
:::

## A ring made of boxes

Let $f$ have degree $n \ge 1$. We calculate with polynomials modulo $f$: only the remainder after division by $f$ counts. This ring $A$ is a vector space over $\mathbb{F}_p$ with the basis $1, x, \dots, x^{n - 1}$, where $x$ is the remainder of $X$.

Let $f$ have the factors $f_1, \dots, f_r$. As none is repeated, any two of them have only constants as common divisors. So [a remainder modulo $f$ is the same as a list of $r$ remainders][^crt], modulo $f_1$, modulo $f_2$ and so on. And the remainders modulo an irreducible polynomial [form a field](/read/dev.ring.quotient.kill.adjoin-root).

[^crt]: This list may be chosen freely, and one adds and multiplies in each place. [What do many coprime ideals give?](/read/dev.ring.crt.family.many-ideals)

*So $A$ consists of $r$ boxes, and each box is a field.* The boxes can have different sizes. We want to count them without looking for them.

:::pause
We need something that looks the same in every box, whatever its size. In a box $E$ ask for the elements $a$ with $a^p = a$. How many are there?
+++
The constants $0, 1, \dots, p - 1$ satisfy it, [by Fermat's little theorem][^fermat]. In a field the polynomial $T^p - T$ has at most $p$ roots. So there are exactly $p$ such elements, the constants.
:::

[^fermat]: $c^p = c$ for every remainder $c$ modulo $p$. [When does a power return to 1?](/read/dev.grp.cosets.fermat-euler.what-powers-do)

It would be wrong to say that $a^p = a$ holds for all $a$, "by Fermat". This is true for the remainders modulo $p$. In a larger field there are other elements, and none of them satisfies the equation. That is what we use.

In $A$ let $B$ be the set of all $a$ with $a^p = a$. An element of $A$ is in $B$ exactly if in *each* box it is one of the $p$ constants. So [$B$ has $p^r$ elements][^boxes].

[^boxes]: ![boxes]
  Three boxes of different sizes. In each of them the dark dots are the constants, here $0$ and $1$ for $p = 2$. An element of $B$ is a choice of one dark dot in each box.

## The equation is linear

The equation $a^p = a$ does not look linear. But in characteristic $p$ [the $p$th power of a sum is the sum of the $p$th powers][^sum], and $(ca)^p = ca^p$ for a constant $c$. So $a \mapsto a^p$ is a linear map from $A$ to $A$, and $B$ is a subspace, the solutions of $n$ linear equations.

[^sum]: [When is the power of a sum the sum of the powers?](/read/dev.ring.cancel.power-additive.a-lost-mark)

:::pause
$B$ is a vector space over $\mathbb{F}_p$ with $p^r$ elements. What is its dimension?
+++
A space of dimension $m$ has $p^m$ elements. So $m = r$: *the dimension of $B$ is the number of factors of $f$.*
:::

Now the first polynomial, $f = X^5 + X^2 + 1$ over $\mathbb{F}_2$. In $A$ we have $x^5 = x^2 + 1$. So $x^6 = x^3 + x$, and $x^8 = x^5 + x^3 = x^3 + x^2 + 1$.

:::pause
Let $a = c_0 + c_1x + c_2x^2 + c_3x^3 + c_4x^4$. Calculate $a^2$ and compare it with $a$. How many solutions are there?
+++
$a^2 = c_0 + c_1x^2 + c_2x^4 + c_3x^6 + c_4x^8$, since $c^2 = c$ for $c = 0, 1$. This is
$$\begin{aligned} (c_0 + c_4) &+ c_3x + (c_1 + c_4)x^2 \\ &+ (c_3 + c_4)x^3 + c_2x^4 . \end{aligned}$$
So $a^2 = a$ says: $c_4 = 0$, $c_1 = c_3$, $c_2 = c_1 + c_4$, $c_4 = 0$ and $c_4 = c_2$. So $c_4 = c_2 = c_1 = c_3 = 0$, and $c_0$ is free. $B$ has dimension $1$, so $f$ is irreducible.
:::

And $f = X^5 + X + 1$: here $x^5 = x + 1$, $x^6 = x^2 + x$ and $x^8 = x^4 + x^3$.

:::pause
Do the same. Which elements has $B$?
+++
$$\begin{aligned} a^2 = c_0 &+ c_3x + (c_1 + c_3)x^2 \\ &+ c_4x^3 + (c_2 + c_4)x^4 . \end{aligned}$$
So $c_1 = c_3$, $c_2 = c_1 + c_3 = 0$, $c_3 = c_4$, and $c_4 = c_2 + c_4$, which holds. So $c_1 = c_3 = c_4$ and $c_0$ are free. $B$ has dimension $2$, with the basis $1$ and $h = x^4 + x^3 + x$. So $f$ has exactly two factors.
:::

:::recall guess
Compare with your guess.
:::

::drills equations

## An element that splits

So we know that $X^5 + X + 1$ is a product, and we have not yet seen a factor. But the element $h$ of $B$ is not a constant. In one box it is $0$, and in the other it is $1$. Let $h$ now be the polynomial $X^4 + X^3 + X$.

:::pause
What does it mean for $h$ and the factor $f_1$ that $h$ is $0$ in the first box? How does one find $f_1$ without knowing it?
+++
$f_1$ divides $h$. The other factor $f_2$ does not, because there $h$ is $1$. So $f_1$ is the greatest common divisor of $f$ and $h$. One finds it by repeated division:
$$\begin{aligned} \gcd(f, h) &= X^3 + X^2 + 1 , \\ \gcd(f, h + 1) &= X^2 + X + 1 . \end{aligned}$$
:::

:::atom ring.factoring.count | Count the factors before finding any
Let $f$ be a polynomial over $\mathbb{F}_p$ of degree $n \ge 1$ that is not divisible by the square of a polynomial of positive degree. Let $A$ be the ring of the remainders modulo $f$, and $B$ the set of all $a$ in $A$ with $a^p = a$.

- The map $a \mapsto a^p$ of $A$ is linear, and the dimension of $B$ is the number of irreducible factors of $f$, counted up to constants.
- Let the remainder of a polynomial $h$ be in $B$. If $f$ has the leading coefficient $1$, then $f$ is the product of the $p$ polynomials $\gcd(f, h - c)$, one for each $c$ in $\mathbb{F}_p$. If $1 \le \deg h < n$, none of them is $f$, so $f$ is split.
:::

With several factors one element $h$ need not separate them all. Then one takes other elements of $B$ and splits further. If $B$ consists only of the constants, $f$ is irreducible.

::live ring-factoring/own-count show=equations

## Follow the exponents with a finger

For some polynomials one does not even need equations. Take $X^7 - 1$ over $\mathbb{F}_2$. Its derivative is $7X^6 = X^6$, so no factor is repeated. In $A$ we have $x^7 = 1$. So the exponents of $x$ count only modulo $7$, and squaring *permutes* the basis $1, x, \dots, x^6$: it sends $x^i$ to $x^{2i}$.

:::pause
Begin with $x^1$ and square again and again. Then begin with $x^3$. When is a sum of basis elements equal to its square? How many factors has $X^7 - 1$?
+++
$1 \to 2 \to 4 \to 8 = 1$ and $3 \to 6 \to 12 = 5 \to 10 = 3$. And $0$ stays where it is.

The square of a sum of basis elements is the sum with the exponents doubled. So it is the same sum exactly if with $x^i$ also $x^{2i}$ occurs. So one chooses whole [cycles][^cycles]: $\{0\}$, $\{1, 2, 4\}$ and $\{3, 6, 5\}$. $B$ has $2^3$ elements, and there are three factors.
:::

[^cycles]: ![cycles]
  Doubling modulo $7$. There are three cycles, with $1$, $3$ and $3$ numbers.

And the sizes of the cycles are the degrees:

$$\begin{aligned} X^7 - 1 = {}& (X + 1)(X^3 + X + 1) \\ & \cdot (X^3 + X^2 + 1) . \end{aligned}$$

:::atom ring.factoring.roots-of-unity | Cycles count the factors of a power minus one
Let $n \ge 1$ be not divisible by $p$. Then $X^n - 1$ has no repeated factor over $\mathbb{F}_p$. The number of its irreducible factors is the number of cycles of the permutation $i \mapsto pi$ of the remainders modulo $n$. The degrees of the factors are the sizes of the cycles, each as often as it occurs.
:::

We have seen why the number is right. [The degrees fit as well](/atom/ring.factoring.roots-of-unity).

:::pause
How many factors has $X^9 - 1$ over $\mathbb{F}_2$, and of which degrees?
+++
Doubling modulo $9$ gives $\{0\}$, $\{1, 2, 4, 8, 7, 5\}$ and $\{3, 6\}$. So there are three factors, of the degrees $1$, $6$ and $2$. They are $X + 1$, $X^6 + X^3 + 1$ and $X^2 + X + 1$.
:::

::drills cycles

::live ring-factoring/own-count show=cycles

:::write whole-proof proof | The dimension is the number of factors, from memory
Let $f$ be a polynomial over $\mathbb{F}_p$ with exactly $r \ge 1$ different irreducible factors, none repeated. Let $A$ be the ring of the remainders modulo $f$. Prove that the $a$ in $A$ with $a^p = a$ form a vector space of dimension $r$.
+++ hint
Look at $A$ as a product of fields. How many solutions has the equation in each of them?
+++
In $A$ we have $(a + b)^p = a^p + b^p$, because $p = 0$ there, and $(ca)^p = c^pa^p = ca^p$ for $c$ in $\mathbb{F}_p$. So $a \mapsto a^p - a$ is linear, and the solutions form a vector space $B$.

Let $f_1, \dots, f_r$ be the irreducible factors. They have in pairs only constants as common divisors. By the Chinese remainder theorem $A$ is the product of the rings $E_i$ of the remainders modulo $f_i$, and each $E_i$ is a field, as $f_i$ is irreducible.

In the field $E_i$ the polynomial $T^p - T$ has at most $p$ roots, and the $p$ constants are roots. So the equation has exactly $p$ solutions in $E_i$. An element of the product is a solution exactly if each of its $r$ entries is one. So $B$ has $p^r$ elements, and its dimension is $r$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If no factor of $f$ is repeated, the remainders modulo $f$ form a product of fields, one for each irreducible factor.
- In each of these fields exactly the $p$ constants satisfy $a^p = a$. So the solutions in the whole ring count the factors.
- The equation $a^p = a$ is linear over $\mathbb{F}_p$. A solution that is not a constant splits $f$ by greatest common divisors.
- For $X^n - 1$, with $n$ not divisible by $p$, one counts the cycles of $i \mapsto pi$ modulo $n$.
:::

## Problems

:::write perfect-shuffles proof | A pack of cards that factors a polynomial
Divide a pack of $52$ cards into two halves and let them fall into each other, exactly one card from each half in turn, so that the first card stays the first. If the places are numbered $0, 1, \dots, 51$, the card at the place $i < 51$ goes to the place $2i$ modulo $51$, and the last card stays the last.

(a) Show that $256 - 1$ is divisible by $51$. After how many such shuffles are all cards back at their places?

(b) How many cycles of each length has $i \mapsto 2i$ modulo $51$? *A way to begin:* the numbers that are divisible by $17$, those that are divisible by $3$, and the others.

(c) Into how many irreducible factors does $X^{51} - 1$ split modulo $2$, and of which degrees?

(d) Which factor belongs to the cards at the places $17$ and $34$?
+++ hint
In (b) multiply $i$ by $2, 4, 8, \dots$ and ask when $i$ comes back the first time.
+++
(a) $255 = 5 \cdot 51$. So $2^8 = 1$ modulo $51$, and after eight shuffles every card is back. For the card at the place $1$ less than eight are not enough: $2, 4, 8, 16, 32, 64 = 13, 26$ are not $1$. So it is eight.

(b) The place $0$ stays. The other multiples of $17$ are $17$ and $34$, and doubling exchanges them. For another number $i$, the number $51$ divides $(2^k - 1)i$ only if $17$ divides $2^k - 1$, because $17$ does not divide $i$. The smallest such $k$ is $8$, since $2^4 = 16 = -1$ modulo $17$. So all other cycles have $8$ numbers. There are $51 - 3 = 48$ such numbers, so there are $6$ cycles. They begin at $1$, $3$, $5$, $9$, $11$ and $19$.

(c) $8$ factors: one of degree $1$, one of degree $2$ and six of degree $8$. Together $1 + 2 + 48 = 51$.

(d) $X^2 + X + 1$. It is the only irreducible polynomial of degree $2$ modulo $2$, because $X^2$, $X^2 + 1 = (X + 1)^2$ and $X^2 + X$ are products. And it divides $X^3 - 1$, which divides $X^{51} - 1$.
:::

::problem x.ring.factoring.one-piece
