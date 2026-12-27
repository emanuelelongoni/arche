---
id: dev.ring.free.values.do-values-decide
title: Do its values determine a polynomial?
status: draft
commission: the reading "when-do-values-decide" of the inquiry "polynomial-choices" in docs/proposals/levels/designs/polynomial-choices.yaml (issue 1293)
mathematics: dev.ring.free.values.do-values-decide/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Think of a polynomial whose coefficients are whole numbers, none of them negative. It may have any degree. I ask for its values at two whole numbers, and then I name it.

First tell me the value at $1$. You say $9$. Then tell me the value at $10$. You say $3024$. So your polynomial is $3X^3 + 2X + 4$.

There is no magic in it. The value at $1$ is the sum of the coefficients. As it is $9$, no coefficient is larger than $9$. So in the value at $10$ they stand side by side, [as the digits of a number][^digits].

::live ring-free/name-it

[^digits]: ![digits]
  $3 \cdot 1000 + 0 \cdot 100 + 2 \cdot 10 + 4$.

Now I let you use negative coefficients too, and I am lost. Whatever finitely many values you have told me, say at the whole numbers $a_1, \dots, a_n$, you may still change your mind and add

$$(X - a_1)(X - a_2) \cdots (X - a_n) ,$$

and none of these values changes. But perhaps I need not stop. If I am told *all* the values, do I know the polynomial?

On a clock there are only finitely many hours, so all the values can be told. With three hours the polynomials $X$ and $X^3$ both have the values $0, 1, 2$ at $0, 1, 2$, since $8$ is $2$ there. [They are different polynomials][^rows]. So here the values do not decide, even all of them.

[^rows]: A polynomial is its row of coefficients. To take the value at $a$ means to put $a$ in place of $X$, and this respects sums and products if the ring is commutative. [More on this](/read/dev.ring.free.universal.what-goes-for-x).

:::write guess line
Turn the question round. Take a clock with $n \ge 2$ hours, and write any hour you like beside each hour, without any plan. Is there always a polynomial with these values? Guess for which $n$.
:::

## A root splits off a factor

Two polynomials $f$ and $g$ have the same value at $a$ if $f - g$ has the value $0$ there. So the question is where a polynomial can be $0$. All rings on this page are commutative. An element $a$ with $p(a) = 0$ is called a *root* of $p$.

Look first at powers. By multiplying out one checks that

$$X^i - a^i = (X - a)(X^{i - 1} + aX^{i - 2} + \cdots + a^{i - 1}) .$$

:::aloud
$p(a)$ | p of a, or p at a
$X^i - a^i$ | X to the i minus a to the i
:::

Take such an equation for each power that occurs in $p$, multiply it by the coefficient, and add. This gives $p - p(a) = (X - a)g$ with some polynomial $g$. If $a$ is a root, then $p = (X - a)g$.

Suppose now that $b$ is another root. Then $0 = p(b) = (b - a)g(b)$. We should like to say that $b$ is a root of $g$, and go on with $g$, which has a smaller degree, until only a constant is left. For this we need that [a product is $0$ only if a factor is $0$][^eight].

[^eight]: ![eight]
  On the clock with eight hours this fails, since $2 \cdot 4 = 0$. The polynomial $X^2 - 1$ has the four roots $1, 3, 5, 7$ there. It is $(X - 1)(X - 7)$, and also $(X - 3)(X - 5)$.

:::atom ring.free.roots | How many roots?
Let $R$ be a commutative ring, $p$ a polynomial with coefficients in $R$, and $a$ in $R$.

(a) $a$ is a root of $p$ if and only if $p = (X - a)g$ for some polynomial $g$.

(b) Suppose that $1 \ne 0$ in $R$ and that a product of two elements is $0$ only if one of them is. Then a polynomial $p \ne 0$ has at most $n$ different roots, where $n$ is its degree.

(c) Under the same condition, two polynomials that are $0$ or of degree less than $n$ and that have the same values at $n$ different elements are equal.
:::

For (b), each root takes away one factor and one degree, and the constant that is left at the end is not $0$, so it has no root. Part (c) follows from (b). If the difference were not $0$, it would have a degree less than $n$ and at least $n$ roots. So if you tell me beforehand that the degree is less than $n$, then $n$ values are enough for me. And if the ring is infinite and satisfies the condition in (b), as $\mathbb{Z}$ and the real numbers do, then all the values together decide. This is why nobody minds in school if a polynomial is called a function.

::drills roots

## Any values at all

Now start from the values. Let $F$ be a [field][^field], and let $a_1, \dots, a_n$ be different elements of it. Somebody prescribes a value for each. We look for a polynomial that has them.

[^field]: A commutative ring with $1 \ne 0$ in which every $a \ne 0$ has an inverse. There a product is $0$ only if a factor is. If $n$ is prime, [the clock $\mathbb{Z}/n$ is a field](/read/dev.mod.first.cyclic.one-element). If $n = kl$ with $1 < k, l < n$, it is not, for there $kl = 0$.

It is enough to solve the simplest case, where one value is $1$ and all others are $0$. For if $L_i$ has the value $1$ at $a_i$ and $0$ at the others, then $b_1L_1 + \cdots + b_nL_n$ has the value $b_i$ at each $a_i$.

:::pause
Find a polynomial that is $1$ at $a_1$ and $0$ at $a_2, \dots, a_n$. *Hint:* begin with the zeros.
+++
The product $(X - a_2) \cdots (X - a_n)$ is $0$ where it should be. At $a_1$ its value is $c = (a_1 - a_2) \cdots (a_1 - a_n)$. No factor is $0$, so $c \ne 0$. Multiply the polynomial by the inverse of $c$.
:::

For example, take the clock with three hours, and prescribe [the values $1, 1, 0$ at $0, 1, 2$][^three]. Here $2X^2 + 1$ is $1$ at $0$ and $0$ at the other two hours, and $2X^2 + 2X$ does the same for the hour $1$. Their sum is $4X^2 + 2X + 1$, that is, $X^2 + 2X + 1$.

[^three]: ![three]
  The values at $0, 1, 2$. The first two rows add up to the third.

:::atom ring.interpolation.lagrange | Prescribed values
Let $a_1, \dots, a_n$ be different elements of a field $F$, with $n \ge 1$, and let $b_1, \dots, b_n$ be any elements of $F$. There is exactly one polynomial $p$ with coefficients in $F$ that has degree less than $n$ or is $0$, and has $p(a_i) = b_i$ for every $i$.
:::

There is one such polynomial by our construction, for no $L_i$ has a degree larger than $n - 1$. And there is only one by the count of roots.

This can keep a secret. Three of five people shall be able to open a safe, but no two of them. Let the number that opens it be an hour $s$ on the clock with $11$ hours. Choose two more hours $b$ and $c$ by lot, and put $p = s + bX + cX^2$. The first person is told $p(1)$, the second $p(2)$, and so on to $p(5)$. Any three of them can find $p$, and so $s = p(0)$.

:::pause
What do two of them know about $s$, if they put their values together?
+++
Nothing. Take any hour $t$ on that clock. There is exactly one polynomial $t + bX + cX^2$ that has their two values. So for every $t$ there is one choice of $b$ and $c$ that fits what they know. As $b$ and $c$ were drawn by lot, no $t$ has become more likely than another. Secret keys can be shared in this way, with a much larger field in place of this clock.
:::

::live ring-free/safe

:::note
*Values as remainders.* As $p - p(a)$ is a multiple of $X - a$, the value $p(a)$ is the remainder of $p$ on division by $X - a$. To prescribe values means to prescribe remainders. [For integers there is the same theorem](/read/dev.ring.interpolation.crt.three-theorems), and it is much older.
:::

::drills prescribe

## All the values, on a clock with a prime number of hours

Let $F$ be a field with finitely many elements, say $q$ of them. For example, let it be the clock with $5$ hours. Prescribe a value at every element. By what we have just seen there is exactly one polynomial with these values among those of degree less than $q$. So every function from $F$ to $F$, however wild, is given by a formula with powers up to $X^{q - 1}$.

And the other polynomials? They have to repeat what has been said already. Two polynomials have the same values everywhere if and only if their difference is $0$ everywhere. One polynomial of this kind is easy to find, the product of all $X - a$ with $a$ in $F$. [On the clock with five hours][^five]

$$X(X - 1)(X - 2)(X - 3)(X - 4) = X^5 - X .$$

[^five]: ![five]
  Beside each hour stands the factor that is $0$ there.

:::pause
You could multiply this out. How can one see it without multiplying? *Hint:* on this clock $a^5 = a$ for every hour $a$, by a [theorem of Fermat](/atom/grp.cosets.fermat-euler).
+++
Both sides have five roots, all the hours. Both begin with $X^5$, so in the difference this term cancels, and the degree is less than $5$. But a polynomial of degree less than $5$ with five roots is $0$. So the two sides are equal.
:::

:::atom ring.free.vanishing | Polynomials that are zero everywhere
Let $F$ be a field with a finite number $q$ of elements.

(a) $a^q = a$ for all $a$ in $F$, and $X^q - X$ is the product of all $X - a$ with $a$ in $F$.

(b) A polynomial $f$ has $f(a) = 0$ for all $a$ in $F$ if and only if it is a multiple of $X^q - X$.
:::

In general $a^q = a$ has the same reason as for a clock. Let $a \ne 0$. Multiply all elements other than $0$ by $a$. This only changes their order, so their product $P$ is not changed. But it has been multiplied by $a^{q - 1}$. So $a^{q - 1}P = P$, and as $P \ne 0$, we get $a^{q - 1} = 1$. The product formula follows as for five hours.

For (b), a multiple of $X^q - X$ is $0$ everywhere by (a). Conversely, split off the roots one after the other. If $f$ is $0$ at every element, then $f = (X - a_1)g$, and $g$ is $0$ at all the others. So $f = (X - a_1)(X - a_2)h$, and in the end the whole product has been split off.

Now we know exactly what the values do not say. To take all the values is a homomorphism, from the ring of polynomials onto the ring of all functions from $F$ to $F$, which are added and multiplied value by value. [Its kernel][^kernel] consists of the multiples of $X^q - X$. So one may calculate with functions on $F$ as with polynomials in which $X^q$ and $X$ are the same.

[^kernel]: The set of all elements that are sent to $0$. Two polynomials have the same values if and only if they are [in the same coset of the kernel](/read/dev.mod.first.cyclic.one-element).

::drills everywhere

## Where every function has a polynomial

What about a clock with four hours? Let us ask for the value $1$ at $0$, and $0$ at the other three hours.

:::pause
Why is there no such polynomial on [the clock with four hours][^four]? *Hint:* compare $p(2)$ with $p(0)$.
+++
Let $p = c_0 + c_1X + c_2X^2 + \cdots$. Then $p(0) = c_0$, and in $p(2) = c_0 + 2c_1 + 4c_2 + \cdots$ everything after $c_0$ is a multiple of $2$. So $p(2)$ and $p(0)$ are both even or both odd. But $1$ is odd and $0$ is even. This makes sense on the clock, because $4$ is even: an hour does not become odd by taking away $4$.
:::

[^four]: ![four]
  The hours $0$ and $2$ are joined, and so are $1$ and $3$.

The same line works in every ring. For each $a$ we have

$$p(a) = p(0) + a \cdot (c_1 + c_2a + c_3a^2 + \cdots) .$$

If $p(0) = 1$ and $p(a) = 0$, then $a$ times something is $-1$, and so $a$ has an inverse. So if $1 \ne 0$ in the ring, and this one function, $1$ at $0$ and $0$ elsewhere, is given by a polynomial, then the ring is a field.

:::atom ring.free.values | The rings on which every function has a polynomial
Let $R$ be a commutative ring with $1 \ne 0$. For every function $h : R \to R$ there is a polynomial $p$ with $p(a) = h(a)$ for all $a$ in $R$ if and only if $R$ is a field with finitely many elements.
:::

If $R$ is a finite field, the values can be prescribed. If every function is given by a polynomial, then $R$ is a field by the function that we have just used. And it is finite, because the polynomial of this function is not $0$, but it has all $a \ne 0$ as roots. So there are only finitely many of these.

:::recall guess
Compare with your guess. A clock with $n \ge 2$ hours is a field if and only if $n$ is prime. So these are the clocks on which you can write what you like.
:::

It is worth looking back. In a finite field every function has a polynomial, but it does not know which one, for there are many. In an infinite field a function has at most one, but some functions have none. No field is good at both.

::drills which-functions

::live ring-free/wild

:::write whole-proof proof | One function decides
Write the last proof down from memory, with all its steps. Let $R$ be a commutative ring with $1 \ne 0$, and suppose that there is a polynomial $p$ with coefficients in $R$ that has the value $1$ at $0$ and the value $0$ at every other element. Prove that $R$ is a field, and that it is finite.
+++ hint
Write $p(a) - p(0)$ as a multiple of $a$.
+++ hint
For the second part, count the roots of $p$. Why may you do that now?
+++
*A field.* Let $p = c_0 + c_1X + \cdots + c_nX^n$. Then $c_0 = p(0) = 1$. For $a \ne 0$ we have

$$0 = p(a) = 1 + a(c_1 + c_2a + \cdots + c_na^{n - 1}) .$$

Let $d$ be the negative of the bracket. Then $ad = 1$. So every $a \ne 0$ has an inverse.

*Finite.* In a field a product is $0$ only if a factor is, so a polynomial of degree $n$ has at most $n$ different roots. Now $p$ is not $0$, since $p(0) = 1$. All $a \ne 0$ are roots of $p$. So there are finitely many of them, and $R$ has only one element more.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To compare two polynomials, ask where their difference is $0$.
- A root splits off a factor. To count roots, a product must be $0$ only if a factor is.
- To prescribe many values, solve the case with one $1$ and zeros elsewhere, and add up.
- $p(a) - p(0)$ is a multiple of $a$. This limits the values of a polynomial in every ring with $1 \ne 0$ that is not a field.
- If some data respect sums and differences, then what they do not tell is exactly what has the data $0$.
:::

## Problems

:::write two-questions proof | Two questions, or any number
(a) Prove that the game at the beginning always works. Let $p$ have whole coefficients that are not negative, and let $s = p(1)$. Show that $p$ is known from its value at $N$, for any whole number $N > s$. Why must the first question be asked before the second?

(b) Now negative coefficients are allowed. Show that no finite number of questions at whole numbers is enough, even if each of them may depend on the answers before.
+++ hint
In (a), divide $p(N)$ by $N$ with remainder.
+++ hint
In (b), suppose that somebody has asked, and believes that the polynomial is known now.
+++
(a) The coefficients are not negative and have the sum $s$, so each is at most $s$, and so less than $N$. Now $p(N) = c_0 + N(c_1 + c_2N + \cdots)$ with $0 \le c_0 < N$. So $c_0$ is the remainder on division by $N$. The quotient is $c_1 + c_2N + \cdots$, and its remainder is $c_1$, and so on. The numbers $c_i$ are the digits of $p(N)$ if one counts with the base $N$.

The second question depends on the first answer. If one always asks at $1$ and $10$, then $X^2 + 10$ and $11X$ give the same answers, $11$ and $110$. In the same way $X^2 + ab$ and $(a + b)X$ agree at $a$ and at $b$, and for $a, b \ge 0$ they have no negative coefficients, so no two such questions that are fixed beforehand will do.

(b) Suppose that the questions were asked at $a_1, \dots, a_n$ and that $p$ was the polynomial. Then $p + (X - a_1) \cdots (X - a_n)$ would have given the same answers. So it would have led to the same questions. It is a different polynomial, because the product has $X^n$ with the coefficient $1$ and is not $0$.
:::

:::write four-hours proof | How many functions have a polynomial?
On the clock with four hours there are $4^4 = 256$ functions. Let us count those that are given by polynomials. Put

$$\begin{aligned} e_2 &= X(X - 1) , \\ e_3 &= X(X - 1)(X - 2) . \end{aligned}$$

(a) Show that $2e_2$, $2e_3$ and $e_3 \cdot (X - 3)$ have the value $0$ at all four hours.

(b) Show that each function given by a polynomial is given by exactly one polynomial $c_0 + c_1X + c_2e_2 + c_3e_3$ with $c_0, c_1$ among $0, 1, 2, 3$ and $c_2, c_3$ among $0, 1$. How many functions is that?
+++ hint
For (a): one of two neighbouring integers is even.
+++ hint
For (b): divide by $e_3 \cdot (X - 3)$, and then take off multiples of $e_3$, of $e_2$ and of $X$. To see that the $c_i$ are determined, put in $0, 1, 2, 3$ one after the other.
+++
(a) For an integer $m$ one of $m$ and $m - 1$ is even, so $m(m - 1)$ is even, and $2m(m - 1)$ is a multiple of $4$. The value of $2e_3$ is a multiple of this. And $e_3 \cdot (X - 3)$ is $X(X - 1)(X - 2)(X - 3)$, in which one factor is $0$ at each hour.

(b) Division with remainder by $e_3 \cdot (X - 3)$ works as in school, because this polynomial begins with $X^4$ and the coefficient $1$, so that no hour has to be divided. The remainder has degree at most $3$ and the same values. Take off a multiple of $e_3$, so that $X^3$ disappears, then a multiple of $e_2$, and what is left is $c_0 + c_1X$. By (a) one may change $c_2$ and $c_3$ by multiples of $2$ without changing the values.

The values determine the $c_i$. At $0$ the value is $c_0$, and at $1$ it is $c_0 + c_1$. At $2$ it is $c_0 + 2c_1 + 2c_2$, so $2c_2$ is known, and this tells whether $c_2$ is $0$ or $1$. At $3$ it is $c_0 + 3c_1 + 6c_2 + 6c_3$. So $6c_3 = 2c_3$ is known, and with it $c_3$.

There are $4 \cdot 4 \cdot 2 \cdot 2 = 64$ choices. So one function in four is given by a polynomial.
:::

The products $X(X - 1) \cdots$ return in the last problem. There they are divided by $2$, $6$, $24$ and so on. For $m \ge 0$ the value at $m$ counts something: [in how many ways one can choose $k$ of $m$ things][^choose]. What happens at the other integers?

[^choose]: The number of subsets with $k$ elements in a set with $m$ elements is $\tfrac{m(m - 1) \cdots (m - k + 1)}{k!}$, where $k! = 1 \cdot 2 \cdots k$. For $k = 2$ this is the number of pairs, $\tfrac{m(m - 1)}2$.

::problem x.ring.free.integer-values
