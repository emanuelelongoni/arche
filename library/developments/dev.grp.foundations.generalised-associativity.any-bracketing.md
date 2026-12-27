---
id: dev.grp.foundations.generalised-associativity.any-bracketing
title: Why may brackets be forgotten?
status: draft
commission: brackets in docs/proposals/levels/designs/group-laws.yaml
purpose: >-
  For a reader who knows the laws of a group: why the law for three factors is enough for any number, how powers with
  all integers as exponents arise from it, and why the power of a product is another matter.
raised: 2026-12-27
assumes:
  - {atom: grp.foundations.group, capability: apply}
  - {atom: grp.foundations.cancellation-left, capability: apply}
---

A product of four factors can be computed in different ways. One may begin with any two neighbours.

:::pause
Write down all ways to put brackets into $abcd$ so that only two things are multiplied at a time. How many are there?
+++
There are five: $((ab)c)d$, $(a(bc))d$, $(ab)(cd)$, $a((bc)d)$ and $a(b(cd))$.
:::

With five factors there are fourteen ways, and with ten there are $4862$. The law of a group speaks of three factors only: $(xy)z = x(yz)$. Why should all the ways give the same element?

:::write guess line | A guess
How would you begin a proof that works for any number of factors? One idea is enough.
:::

For four factors, use the law with $x$, $y$ or $z$ standing for a product. For instance $((ab)c)d = (ab)(cd)$, with $x = ab$. Or use it inside one of the factors, as in $((ab)c)d = (a(bc))d$. The five ways [stand in a circle][^ring], and each step from one to the next is the law for three factors.

[^ring]: ![ring]
  The five ways to compute $abcd$. Each line is one use of the law for three factors.

For more factors we do not want to draw. What we need is a goal towards which every bracketing can be moved.

## All brackets to the left

An operation is called *associative* if $(xy)z = x(yz)$ for all $x$, $y$, $z$. It need not have an identity or inverses.

:::atom grp.foundations.generalised-associativity | Any number of factors
Let an associative operation be given on a set, and let $a_1, \ldots, a_n$ be elements of this set, with $n \ge 1$. However one puts the brackets into $a_1a_2 \cdots a_n$, the result is the same.
:::

As the goal take the product in which [one multiplies from the left][^trees], one factor after the other. Write

$$L(a_1, \ldots, a_n) = (\cdots((a_1a_2)a_3)\cdots)a_n .$$

[^trees]: ![trees]
  Two ways to compute $abcd$. A dot is a product of the two things below it. At the left is the goal $((ab)c)d$, at the right $a(b(cd))$.

That is, $L(a_1) = a_1$, and $L(a_1, \ldots, a_n) = L(a_1, \ldots, a_{n-1})\,a_n$ for $n \ge 2$.

:::aloud
$a_1, \ldots, a_n$ | a one, up to a n
$L(a_1, \ldots, a_{n-1})$ | L of a one, up to a n minus one
:::

::live grp-foundations/own-brackets

:::pause
In $L(a_1, a_2) \cdot L(a_3, a_4, a_5)$, how can the last factor $a_5$ be brought to the outside?
+++
We have $L(a_3, a_4, a_5) = L(a_3, a_4)\,a_5$. So by the law for the three factors $L(a_1, a_2)$, $L(a_3, a_4)$ and $a_5$ the product is $\big(L(a_1, a_2)L(a_3, a_4)\big)a_5$. What remains in the brackets has one factor less.
:::

:::atom grp.foundations.generalised-associativity.proof-induction-on-the-last-product | Move one factor at a time
*Two parts can be joined.* We show that $L(a_1, \ldots, a_k)\,L(a_{k+1}, \ldots, a_n) = L(a_1, \ldots, a_n)$ for $1 \le k < n$, by induction on the number of factors in the second part.

If the second part is $a_n$ alone, this is the definition of $L$. If it has more factors, write $P = L(a_1, \ldots, a_k)$ and $Q = L(a_{k+1}, \ldots, a_{n-1})$. Then the second part is $Qa_n$, and

$$P(Qa_n) = (PQ)a_n = L(a_1, \ldots, a_{n-1})\,a_n = L(a_1, \ldots, a_n) .$$

[The first step][^move] is the law for three factors, the second is the claim for a shorter second part, and the third is the definition of $L$.

*Every bracketing.* Now use induction on $n$. For $n = 1$ there is nothing to show. Any bracketing of $n \ge 2$ factors has a last multiplication. It joins a bracketing of $a_1, \ldots, a_k$ and one of $a_{k+1}, \ldots, a_n$, for some $k$. Both have fewer than $n$ factors. So by induction they are $L(a_1, \ldots, a_k)$ and $L(a_{k+1}, \ldots, a_n)$. And we have seen that these can be joined.
:::

[^move]: ![move]
  From $P(Qa_n)$ to $(PQ)a_n$. A triangle stands for a whole product. The last factor comes to the outside, and $P$ and $Q$ stand together.

So we may write $a_1a_2 \cdots a_n$ without brackets. The order of the factors has not been touched.

:::recall guess
Is your idea in this proof, or would it lead to another one?
:::

The proof has a form that one meets often. To show that many things are equal to each other, one need not compare every two of them. One chooses a *normal form*, here $L$, and brings each thing to it.

:::atom grp.foundations.eg-subtraction | An operation that needs its brackets
Subtraction of integers is not associative: $(1 - 1) - 1 = -1$ and $1 - (1 - 1) = 1$.
:::

Whoever writes $1 - 1 - 1$ has silently agreed to begin on the left.

:::atom grp.foundations.false-commutative-implies-associative | Is it the same law?
*"If $xy = yx$ for all $x$ and $y$, then the operation is associative."*

Take the mean of two numbers, $x * y = \frac{x + y}{2}$. Here $x * y = y * x$. But $(0 * 0) * 4 = 0 * 4 = 2$ and $0 * (0 * 4) = 0 * 2 = 1$.
:::

To exchange the two factors of a product is one thing, and to move a bracket is another. The converse is also false: in a composition of maps brackets do not matter, but the order in general does.

::drills do-they-matter

## Powers

Now let $a$ be an element of a group. Then $a^n = a \cdot a \cdots a$, with $n$ factors, has a meaning for every $n \ge 1$. What should $a^0$ be, and $a^{-2}$?

:::pause
We want $a^ma^n = a^{m+n}$ to hold for all integers. What must $a^0$ and $a^{-n}$ be then?
+++
With $m = 0$ we get $a^0a^n = a^n$, and cancelling $a^n$ gives $a^0 = e$. Then $a^{-n}a^n = a^0 = e$. So $a^{-n}$ must be the inverse of $a^n$.
:::

:::atom grp.foundations.integer-powers | Powers with integers as exponents
Let $a$ be an element of a group. For $n \ge 1$ let $a^n$ be the product of $n$ factors $a$, let $a^0 = e$, and let $a^{-n} = (a^{-1})^n$.
:::

:::aloud
$a^n$ | a to the n
$a^{-n}$ | a to the minus n
$(a^{-1})^n$ | a inverse, to the n
:::

So one [walks along a line][^line], as we shall prove: multiplying by $a$ is a step to the right, multiplying by $a^{-1}$ is a step to the left.

[^line]: ![line]
  The powers of $a$. In some groups different places of this line carry the same element.

:::atom grp.foundations.laws-of-exponents | The laws of exponents
Let $a$ be an element of a group. For all integers $m$ and $n$

$$a^ma^n = a^{m+n}, \qquad (a^n)^{-1} = a^{-n}, \qquad (a^m)^n = a^{mn} .$$

If $b$ is another element of the group and $ab = ba$, then also $(ab)^n = a^nb^n$ for all integers $n$.
:::

If one distinguishes positive and negative exponents, the first law has many cases. There is a better way.

:::atom grp.foundations.laws-of-exponents.proof-shift-the-exponent-by-one | One step at a time
*A single step.* For every integer $n$ we have $a^na = a^{n+1}$ and $a^na^{-1} = a^{n-1}$. For $n \ge 0$ the first is clear, and for $n < 0$ the last of the $-n$ factors $a^{-1}$ is cancelled by $a$. The second is seen in the same way.

*The first law.* Fix $m$. For $n = 0$ both sides are $a^m$. Suppose that the law holds for some $n$. Multiply both sides by $a$ from the right. By the single step we get the law for $n + 1$. Multiply by $a^{-1}$, and we get it for $n - 1$. So from $0$ we reach every integer.

*The others.* We have $a^{-n}a^n = a^0 = e$, so $a^{-n}$ is the inverse of $a^n$. For $(a^m)^n = a^{mn}$ fix $m$. It holds for $n = 0$. If it holds for some $n$, then $(a^m)^{n+1} = (a^m)^na^m = a^{mn}a^m = a^{mn+m}$, by the first law. With $a^{-m}$ in place of the last $a^m$ one gets it for $n - 1$.

Let $ab = ba$. Multiply from the left and from the right by $a^{-1}$, and get $ba^{-1} = a^{-1}b$. So $b$ commutes with $a$ and with $a^{-1}$, and in the same way so does $b^{-1}$. So in a product of factors $a$, $b$, $a^{-1}$, $b^{-1}$ any two neighbours may be exchanged, and the factors can be brought into any order. The products $(ab)^n$ and $a^nb^n$ contain the same factors, also for negative $n$, since $(ab)^{-1} = b^{-1}a^{-1}$. (Indeed $abb^{-1}a^{-1} = e$.)
:::

In a group that is written with addition, $a^n$ becomes $na$. Then the laws read $ma + na = (m + n)a$ and $n(ma) = (nm)a$.

::drills exponents

## The power of a product

:::pause
Three things stand in a row. Let $a$ exchange the first two places and $b$ the last two. Read products from right to left, so in $ab$ first $b$ is done and then $a$. What are $a^2b^2$ and $(ab)^2$?
+++
To exchange twice is to do nothing, and this is the identity $e$. So $a^2 = b^2 = e$ and $a^2b^2 = e$. For $ab$, begin with the things $1, 2, 3$. First $b$ gives $1, 3, 2$, then $a$ gives $3, 1, 2$. So each thing has moved on in a circle. After doing this twice we have [$2, 3, 1$][^letters], and not $1, 2, 3$. So $(ab)^2 \neq e$.
:::

[^letters]: ![letters]
  Read from top to bottom. At the left $(ab)^2 = abab$, at the right $a^2b^2 = aabb$, each time beginning with the last letter. The dark line follows the first of the three things.

:::atom grp.foundations.false-square-of-product | The square of a product
*"In every group $(ab)^2 = a^2b^2$."*

The two exchanges refute this. Written out, the equation says that $abab = aabb$. Cancel $a$ on the left and $b$ on the right. What remains is $ba = ab$. And from $ba = ab$ one gets back to $abab = aabb$. So the equation holds for $a$ and $b$ exactly when $ab = ba$.
:::

So if $(ab)^2 = a^2b^2$, then $(ab)^n = a^nb^n$ for all $n$. The square already decides.

::live grp-foundations/power-of-product

::drills same-letters

Brackets may be forgotten, the order may not. The inverse of $ab$ is $b^{-1}a^{-1}$, and in general one must not replace it by $a^{-1}b^{-1}$. And for $n \ge 1$ the power $(ab)^n$ is, without any further knowledge, only $abab \cdots ab$ with $n$ factors $ab$.

## What to take with you

- To show that many forms are equal, choose one of them as a goal and show that each can be brought to it.
- For products of any length use induction, and look at the last multiplication.
- If a statement on all integers has many cases, show how it passes from $n$ to $n + 1$ and to $n - 1$.
- When a rule for numbers is used in a group, ask whether it exchanges two factors.

:::write whole-proof proof | A proof from memory
An operation satisfies $(xy)z = x(yz)$ for all $x$, $y$, $z$. Prove that for any number of factors $a_1, \ldots, a_n$ every way of putting brackets gives the same result.
+++ hint
Let $L(a_1, \ldots, a_n)$ be the product in which one multiplies from the left. Show first how $L(a_1, \ldots, a_k)$ and $L(a_{k+1}, \ldots, a_n)$ can be joined.
+++
Let $L(a_1) = a_1$ and $L(a_1, \ldots, a_n) = L(a_1, \ldots, a_{n-1})a_n$.

First we show $L(a_1, \ldots, a_k)L(a_{k+1}, \ldots, a_n) = L(a_1, \ldots, a_n)$, by induction on the number $n - k$ of factors in the second part. If it is $1$, this is the definition. Otherwise let $P = L(a_1, \ldots, a_k)$ and $Q = L(a_{k+1}, \ldots, a_{n-1})$. The left side is $P(Qa_n) = (PQ)a_n$. By induction $PQ = L(a_1, \ldots, a_{n-1})$, and so we get $L(a_1, \ldots, a_n)$.

Now we show by induction on $n$ that every way of putting brackets gives $L(a_1, \ldots, a_n)$. For $n = 1$ this is clear. For $n \ge 2$ look at the last multiplication. It joins the results for $a_1, \ldots, a_k$ and for $a_{k+1}, \ldots, a_n$, with some $k$. By induction these are $L(a_1, \ldots, a_k)$ and $L(a_{k+1}, \ldots, a_n)$, and their product is $L(a_1, \ldots, a_n)$.
:::

## Problems

The solutions of the first two problems use $S_3$, the group of the permutations of $\lbrace 1, 2, 3 \rbrace$. There $(1\,2)$ exchanges $1$ and $2$, and $(1\,2\,3)$ sends $1$ to $2$, $2$ to $3$ and $3$ to $1$. Products are read from right to left. A *witness* is an example that shows that a statement is false. In the second problem, $\gcd(m, n) = 1$ says that $m$ and $n$ have no common divisor except $1$ and $-1$. In the last problem the matrices have real entries, and $\begin{pmatrix} p & q \\ r & s \end{pmatrix}$ has the inverse $\frac{1}{ps - qr}\begin{pmatrix} s & -q \\ -r & p \end{pmatrix}$ if $ps - qr \neq 0$.

::problem x.grp.foundations.exponents.08

::problem x.grp.foundations.exponents.04

::problem x.grp.foundations.exponents.06
