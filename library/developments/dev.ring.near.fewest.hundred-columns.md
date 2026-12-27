---
id: dev.ring.near.fewest.hundred-columns
title: When do generators at one point generate?
status: draft
commission: the reading "when-generators-at-one-point" of the inquiry "local" in docs/proposals/levels/designs/local.yaml (issue 1632)
mathematics: dev.ring.near.fewest.hundred-columns/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

Fill a table with whole numbers as you like, but put odd numbers on the diagonal and even numbers everywhere else. Read it as a system of equations, with whole numbers of your choice on the right:

$$\begin{aligned} 3x + 2y &= 1 \\ 4x + 5y &= 0 . \end{aligned}$$

This one has exactly one solution, $x = \frac57$ and $y = -\frac47$. The denominators are odd. Now take a table with $100$ rows and $100$ columns. I have not seen it, but I tell you: there is exactly one solution, and all its denominators are odd.

:::write guess line
How can one be sure without having seen the numbers? And would you still be sure that there is a solution with odd denominators if the table had $200$ columns, the first $100$ filled as before and the others in any way?
:::

## One look at a single point

Look at the table [modulo $2$][^mod]. Then nothing is left but ones on the diagonal and zeros elsewhere. The determinant of this is $1$. So the determinant of your table leaves the remainder $1$ modulo $2$. It is odd, and in particular it is not $0$. So there is exactly one solution, and by [Cramer's rule][^cramer] the determinant is a denominator for all unknowns.

[^mod]: ![shadow]
  On the left the table, on the right its shadow modulo $2$.

[^cramer]: Each unknown is a quotient of two determinants of whole numbers, and the lower one is the determinant of the table. [What does a determinant say where one cannot divide?](/read/dev.lin.det.division.one-in-five)

Let $R$ be the ring of all fractions with an odd denominator. It has [only one maximal ideal][^local], the set $\mathfrak{m} = 2R$ of the fractions with an even numerator, and $R/\mathfrak{m}$ is the field with the two elements $0$ and $1$. What we have seen is this. *If the columns are a basis modulo $\mathfrak{m}$, then they are a basis of $R^{100}$.*

:::aloud
$\mathfrak{m}$ | m, written as an old German letter
$R/\mathfrak{m}$ | R modulo m
$R^{100}$ | R to the hundred, the columns with a hundred entries from R
:::

[^local]: A fraction with odd numerator and odd denominator has an inverse in $R$. So $R$ is what is left of the integers [near the prime number 2](/read/dev.ring.points.near.around-a-prime).

:::recall guess
With more columns there is still a solution. Give the additional unknowns the value $0$, and use the first $100$ columns alone.
:::

If somebody only tells you that the $200$ columns span everything modulo $2$, you choose $100$ of them that are a basis modulo $2$. Then you have a square table with an odd determinant.

This is fine for tables. But a table needs a basis, here the unit vectors of $R^{100}$, and [many modules have none][^nobasis]. What remains if there is no determinant?

[^nobasis]: In the $R$-module $\mathbb{Z}/8$, for instance, $8$ kills every element. [Which modules have a basis?](/read/dev.mod.free.basis.exactly-one-way)

::drills table

::live ring-near/own-table

## The shadow of a module

Let $R$ be a commutative ring with exactly one maximal ideal $\mathfrak{m}$, a [*local ring*](/atom/ring.local), and let $k = R/\mathfrak{m}$ be the field that belongs to it. Let $M$ be an $R$-module. We write $\mathfrak{m}M$ for the set of all sums of products $ax$ with $a$ in $\mathfrak{m}$ and $x$ in $M$. In the quotient $M/\mathfrak{m}M$ all elements of $\mathfrak{m}$ act as $0$. So it is a vector space over $k$. We call it the *shadow* of $M$.

:::pause
Find the shadow of $\mathbb{Z}/8$ over the ring of the fractions with odd denominators. And that of $\mathbb{Z}/8 \times \mathbb{Z}/2$.
+++
In $\mathbb{Z}/8$ the multiples of $2$ are $0, 2, 4, 6$, and modulo these only $0$ and $1$ are left. So the shadow has the dimension $1$. In the product one entry is taken modulo $2$, and so is the other. The dimension is $2$.
:::

Now let $x_1, \dots, x_n$ be elements of $M$ whose shadows span the shadow of $M$. Do they generate $M$?

Let us begin with the smallest case. Suppose that the shadow of $M$ is $0$. Then it is spanned by no elements at all. Is $M = 0$?

That the shadow is $0$ means that $M = \mathfrak{m}M$. Take for $R$ once more the ring of the fractions with odd denominators. There $\mathfrak{m}$ consists of the multiples of $2$, and $M = \mathfrak{m}M$ says that every $x$ in $M$ is $2y$ for some $y$ in $M$. And $y$ is $2z$ again, and so on. It looks as if $x$ had to be divisible by every power of $2$, and as if this could be so only for $x = 0$.

:::pause no
Does $M = 2M$ force $M = 0$?
+++
No. The rational numbers are a module over this ring $R$, and every rational number is twice another one.
:::

The chain $x = 2y$, $y = 2z$ never comes to an end, and [nothing forces it to][^false]. So what do we have to assume?

[^false]: [The claim](/atom/ring.comm.false-nakayama) that $M = \mathfrak{m}M$ gives $M = 0$ for every module over a local ring is refuted by this example.

## One generator too many

Suppose that $M$ has *finitely many* generators. Then the chain can be closed to a circle. Let $M = \mathfrak{m}M$, and let two elements $x_1$ and $x_2$ generate $M$. Then $x_2$ is in $\mathfrak{m}M$, and so

$$x_2 = a_1x_1 + a_2x_2 \quad \text{with } a_1, a_2 \text{ in } \mathfrak{m} .$$

:::pause
Here $x_2$ is written with the help of itself. Solve for it. Why may you divide?
+++
$(1 - a_2)x_2 = a_1x_1$. The element $1 - a_2$ is not in $\mathfrak{m}$, for otherwise $1$ would be. And in a local ring [every element outside $\mathfrak{m}$ has an inverse](/atom/ring.local.criteria). So $x_2$ is a multiple of $x_1$. The generator $x_2$ was not needed.
:::

So $x_1$ alone generates $M$. Now do it again: $x_1 = a x_1$ with $a$ in $\mathfrak{m}$, so $(1 - a)x_1 = 0$ and $x_1 = 0$. In this way one gets rid of any finite number of generators, one after the other, and $M = 0$.

What did we use of $\mathfrak{m}$? Only that $1 - a$ has an inverse for each of its elements $a$. This is so for every ideal that [lies in all maximal ideals][^jacobson] of a ring, however many there are.

[^jacobson]: If $a$ is in every maximal ideal, then $1 - a$ is in none, for otherwise $1$ would be in it too. But [every ideal other than the whole ring lies in a maximal ideal](/atom/ring.maximal.above). So the multiples of $1 - a$ are the whole ring, and $1 - a$ has an inverse. The intersection of all maximal ideals is called the [*Jacobson radical*](/atom/ring.jacobson).

:::atom ring.comm.nakayama | Nakayama's lemma
Let $I$ be an ideal of a commutative ring $R$ that lies in every maximal ideal of $R$, and let $M$ be a finitely generated $R$-module.

If $IM = M$, then $M = 0$.

If $N$ is a submodule of $M$ with $N + IM = M$, then $N = M$.
:::

The second part follows from the first, applied to $M/N$. This module is finitely generated too, and $N + IM = M$ says that $I \cdot (M/N) = M/N$. So $M/N = 0$.

::drills chain

## A basis of the shadow

With this the question of the title is answered in a line. Let $M$ be finitely generated over a local ring, and let the shadows of $x_1, \dots, x_n$ span $M/\mathfrak{m}M$. Let $N$ be the submodule that they generate. Every element of $M$ is then in $N$ up to an element of $\mathfrak{m}M$, so $N + \mathfrak{m}M = M$. And $N = M$.

:::pause
Let $x_1, \dots, x_n$ generate $M$, and suppose that none of them can be left out. What are their shadows?
+++
A basis of $M/\mathfrak{m}M$. They span it. And if a smaller number of the shadows spanned it too, the corresponding elements would already generate $M$, and one could leave one out. [A spanning family from which nothing can be left out is a basis](/read/dev.lin.bases.basis.one-name).
:::

:::atom ring.near.minimal-generators | Generators over a local ring
Let $R$ be a commutative ring with exactly one maximal ideal $\mathfrak{m}$, and let $M$ be a finitely generated $R$-module.

Elements of $M$ generate $M$ if and only if their classes span the vector space $M/\mathfrak{m}M$.

Finitely many elements generate $M$ and none of them can be left out if and only if their classes are a basis of $M/\mathfrak{m}M$. So the least number of generators of $M$ is the dimension of this vector space.

A linear map from any $R$-module to $M$ is surjective if and only if it is surjective modulo $\mathfrak{m}$.
:::

So over a local ring generators behave almost as in a vector space. [Take a basis of the shadow, lift it in any way, and you have a smallest set of generators][^lift]. Compare this with the integers. The number $1$ generates $\mathbb{Z}$. But $2$ and $3$ generate it too, since $3 - 2 = 1$, and neither of them can be left out. Over a local ring there is no such thing. If two elements generate a local ring as a module, then one of them has an inverse, and it is enough alone.

::live ring-near/two-numbers

[^lift]: ![lift]
  Below the shadow, with a basis. Here several elements of $M$ lie above each basis vector. In general they form a coset of $\mathfrak{m}M$. Any choice will do.

But even a smallest set of generators need not be a basis. The class of $1$ in $\mathbb{Z}/8$ generates over the fractions with odd denominators, and $8 \cdot 1 = 0$. In the ring itself $1$ is a basis, and both have the same shadow, a line with the class of $1$ in it. *At one point one can see whether elements generate. One cannot see there whether they are independent.*

::drills count

## Showing that something is not finite

Read backwards, the lemma is a test. If $M \ne 0$ and $M = \mathfrak{m}M$, then no finite number of elements generates $M$. So $\mathbb{Q}$ is not finitely generated over the ring of fractions with odd denominators.

Here is a case that is less obvious. We look at real functions near the number $0$, and we count two functions as equal if they agree on some interval $(-d, d)$ with $d > 0$. Such a class of functions is called a *germ*. The germs of continuous functions form a ring. If $f(0) \ne 0$, then $f$ has no zero near $0$, and $\frac1f$ is a continuous germ. So this is a local ring, and $\mathfrak{m}$ consists of the germs with $f(0) = 0$.

:::pause
Let $f$ be continuous with $f(0) = 0$. Write $f$ as a product of two continuous functions that are both $0$ at $0$. First take $f \ge 0$.
+++
If $f \ge 0$, then $f = \sqrt f \cdot \sqrt f$. In general let $g = \sqrt{|f|}$, and let $h$ be $g$ where $f \ge 0$ and $-g$ where $f < 0$. Then $f = gh$. [Both are continuous][^cont], and $g(0) = h(0) = 0$.
:::

[^cont]: Where $f \ne 0$, the sign of $f$ does not change nearby. Where $f = 0$, the values of $|g| = |h| = \sqrt{|f|}$ tend to $0$.

So $\mathfrak{m} = \mathfrak{m} \cdot \mathfrak{m}$, and $\mathfrak{m}$ is not $0$, since the function $x$ is in it. So there are no finitely many continuous functions $f_1, \dots, f_n$, all $0$ at $0$, such that every continuous function that is $0$ at $0$ is a sum $g_1f_1 + \cdots + g_nf_n$ near $0$, with continuous $g_i$.

Now take germs of *smooth* functions, those with derivatives of every order. Again the ring is local, and $\mathfrak{m}$ consists of the $f$ with $f(0) = 0$. But this time one element is enough, the function $x$. For every smooth $f$ with $f(0) = 0$ is $x$ times a smooth function:

$$f(x) = x \cdot g(x) , \qquad g(x) = \int_0^1 f'(tx)\,dt .$$

[This calculation][^integral] gives $g(0) = f'(0)$ as well. So modulo $\mathfrak{m}^2$, the multiples of $x^2$, the function $f$ is the same as $f'(0) \cdot x$. And $x$ itself is not $0$ there, since $x^2h(x)$ has the derivative $0$ at $0$ for every smooth $h$, and $x$ has the derivative $1$. So the shadow $\mathfrak{m}/\mathfrak{m}^2$ is a line, and *what is seen of a function in this shadow is its derivative*.

[^integral]: For fixed $x$ the derivative of $t \mapsto f(tx)$ is $x f'(tx)$, and its integral from $0$ to $1$ is $f(x) - f(0)$. That $g$ is smooth again needs a theorem on derivatives of integrals, which we quote.

:::atom ring.near.germ-generators | Two rings of functions near zero
In the ring of germs at $0$ of continuous real functions, the ideal $\mathfrak{m}$ of the germs that are $0$ at $0$ satisfies $\mathfrak{m}^2 = \mathfrak{m}$, and it is not finitely generated.

In the ring of germs at $0$ of smooth real functions, the ideal $\mathfrak{m}$ is generated by $x$, and $\mathfrak{m}/\mathfrak{m}^2$ has the dimension $1$ over $\mathbb{R}$. For every germ $f$ the class of $f - f(0)$ is $f'(0)$ times the class of $x$.
:::

::drills functions

:::write whole-proof proof | One generator too many, from memory
Let $R$ be a commutative ring with exactly one maximal ideal $\mathfrak{m}$, let $M$ be a finitely generated $R$-module, and let $N$ be a submodule such that every element of $M$ is a sum of an element of $N$ and an element of $\mathfrak{m}M$. Prove that $N = M$. You may use that an element outside $\mathfrak{m}$ has an inverse.
+++ hint
Go over to $M/N$. What does the assumption say there?
+++ hint
Take as few generators as possible, and write the last one with the help of all.
+++
Let $L = M/N$. It is finitely generated, since the classes of generators of $M$ generate it. By the assumption every element of $L$ is the class of an element of $\mathfrak{m}M$, so $L = \mathfrak{m}L$. We show that $L = 0$.

Suppose that $L \ne 0$, and let $x_1, \dots, x_n$ be generators of $L$ with $n$ as small as possible. Then $n \ge 1$. As $x_n$ is in $\mathfrak{m}L$, it is a sum of elements $ay$ with $a$ in $\mathfrak{m}$ and $y$ in $L$. Each $y$ is a combination of the $x_i$. So $x_n = a_1x_1 + \cdots + a_nx_n$ with all $a_i$ in $\mathfrak{m}$. So $(1 - a_n)x_n = a_1x_1 + \cdots + a_{n-1}x_{n-1}$.

If $1 - a_n$ were in $\mathfrak{m}$, then $1$ would be in $\mathfrak{m}$. So it has an inverse, and $x_n$ is a combination of $x_1, \dots, x_{n-1}$. So $n - 1$ generators are enough, against the choice of $n$. So $L = 0$, that is, $N = M$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Over a commutative ring with a single maximal ideal $\mathfrak{m}$, elements of a finitely generated module generate it if they do so modulo $\mathfrak{m}$. There one calculates in a vector space.
- So the least number of generators is a dimension.
- If something is written with the help of itself, but only with a coefficient $a$ for which $1 - a$ has an inverse, solve for it. It was not needed.
- Without finitely many generators the conclusion can fail. So the lemma can also show that a module is not finitely generated.
- For smooth functions that are $0$ at $0$, the class modulo $\mathfrak{m}^2$ is the derivative at $0$.
:::

## Problems

::problem x.ring.near.counting-generators

:::write new-coordinate proof | Another coordinate
Let $R$ be the ring of germs at $0$ of smooth real functions, and $\mathfrak{m}$ the ideal of those with $f(0) = 0$.

(a) Show that a germ $f$ in $\mathfrak{m}$ generates $\mathfrak{m}$ if and only if $f'(0) \ne 0$.

(b) So every smooth function that is $0$ at $0$ can be written near $0$ as $\sin x$ times a smooth function. Do this for $x$. Can one write $\sin x$ near $0$ as $x^3$ times a smooth function?

(c) Let $f_1, \dots, f_n$ be in $\mathfrak{m}$, and let the ideal that they generate be $\mathfrak{m}$. Show that already one of them generates it. Is the same true of whole numbers that together generate the ideal of all multiples of $1$?
+++ hint
In (a), what is the class of $f$ in $\mathfrak{m}/\mathfrak{m}^2$?
+++
(a) The ideal $\mathfrak{m}$ is generated by $x$, so it is a finitely generated module. So $f$ generates it exactly if the class of $f$ spans $\mathfrak{m}/\mathfrak{m}^2$. This space has the dimension $1$, and the class of $f$ is $f'(0)$ times that of $x$, which is not $0$. So the condition is $f'(0) \ne 0$.

(b) The derivative of $\sin x$ at $0$ is $1$. We have $x = \sin x \cdot \frac x{\sin x}$, where the quotient has the value $1$ at $0$. It is smooth, because $\sin x = x \cdot g(x)$ with a smooth $g$ and $g(0) = 1$, and the quotient is $\frac1g$. For the last question: a multiple of $x^3$ by a smooth function has the derivative $0$ at $0$, and $\sin x$ has not.

(c) The classes of $f_1, \dots, f_n$ span a space of dimension $1$. So one of them is not $0$, and it spans the space alone. By the theorem this $f_i$ generates $\mathfrak{m}$. For whole numbers it is not true. The numbers $2$ and $3$ generate the ideal of all integers, and neither does it alone. The integers have more than one maximal ideal.
:::
