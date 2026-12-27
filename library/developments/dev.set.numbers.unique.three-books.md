---
id: dev.set.numbers.unique.three-books
title: What must one remember about the real numbers?
status: draft
commission: the reading "only-one-line" of the inquiry "numbers" in docs/proposals/levels, lane logic of docs/commissions/first-readings/README.md (issue 1288)
checks: dev.set.numbers.unique.three-books/checks/
mathematics: dev.set.numbers.unique.three-books/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Three students sit at one table in the reading room. Each has a book with the title *The Real Numbers*.

"A real number," reads the first, "is a class of sequences of fractions." "No," says the second, "a real number is a set of fractions, the set of all that lie below it." The third has the oldest book: "A real number is a sequence of digits."

They prove a theorem together. Each uses their own book. Then the first asks: "Is it *one* theorem, or are there three?"

:::write guess line
A class of sequences is not a set of fractions, and neither is a sequence of digits. Do the three books speak of the same numbers? How could one ever check this?
:::

## Three books

The first book we know: [sequences that settle](/read/dev.set.numbers.reals.three-dots) are taken as numbers, and two of them are the same number if their differences go to $0$.

The second book goes back to [an idea of Richard Dedekind](https://www.gutenberg.org/ebooks/21016). In it a real number *is* a set $A$ of fractions. The set is not empty, and it does not contain all fractions. With each fraction it contains all smaller ones, and it has no largest member. The number $\sqrt{2}$ is the set of all fractions that are negative or have a square less than $2$.

In the third book a real number is an integer and after it a sequence of digits, such as $3.14159\dots$, and those in which from some place on there are only nines are forbidden. The digits are always added to the integer. So $-0.5$ is the integer $-1$ and after it the digits $5, 0, 0, \dots$

Each book has pages that are easy and pages that are hard.

| | easy | hard |
|---|---|---|
| sequences | calculating, member by member | least upper bounds |
| sets of fractions | least upper bounds | products, because of the signs |
| digits | comparing | even adding |

In the second book one finds a least upper bound [without any calculation][^union]. And in the third one runs into trouble as soon as one adds [two endless rows of digits][^carry].

[^union]: There "smaller" means "contained in". The least upper bound of many sets is simply their union, if they have an upper bound at all.

[^carry]: What is the first digit of $0.333\dots + 0.666\dots$, if one sees only finitely many places of both? If later a smaller digit comes in one of them, the sum is $0.9\dots$ If a larger one comes, it is $1.0\dots$ No finite number of places is always enough.

The three students could now compare the books page by page. That would be tedious, and tomorrow somebody comes with a fourth book. We need another idea. *Do not compare what the numbers are. Compare what is true of them.*

## One line

All three books have the same last page. For the first book [we have seen the proof](/read/dev.set.numbers.reals.three-dots). For the other two let us trust the authors. On the page stands:

> The real numbers are an [ordered field][^field] in which every nonempty set with an upper bound has a least upper bound.

[^field]: One can add, subtract, multiply, divide by all but $0$, and compare, [with the usual laws](/read/dev.set.numbers.pairs.minus-times-minus). An *upper bound* of a set is an element that no element of the set exceeds. The *least* one is written $\sup S$.

Such a thing is called a *complete* ordered field. We claim that this one line is all one has to remember. First let us see how much is in it.

:::atom ana.line.archimedean | No number is above all natural numbers
For every real number $x$ there is a natural number $n > x$. For every real $\varepsilon > 0$ there is a natural number $n \ge 1$ with $\frac{1}{n} < \varepsilon$.
:::

*Proof.* Otherwise the natural numbers have an upper bound, and so a least one, $s$. Then $s - 1$ is no upper bound, so some $n$ is above it. But then $n + 1$ is above $s$. For the second sentence take $x = \frac{1}{\varepsilon}$. $\blacksquare$

:::atom ana.line.square-root | Roots
For every real number $a \ge 0$ there is exactly one real number $s \ge 0$ with $s^2 = a$.
:::

*Proof.* Let $S$ be the set of all $x \ge 0$ with $x^2 \le a$. It contains $0$, and $a + 1$ is an upper bound, since $x > a + 1$ gives $x^2 > x > a$. Let $s = \sup S$. Now [look at the square][^square] with the side $s$.

- Suppose that it is *too small*, $s^2 < a$. Make the side longer by a little $h$, with $0 < h \le 1$. The area grows by $2 s h + h^2 \le h \, (2 s + 1)$. If $h$ is also at most $\frac{a - s^2}{2 s + 1}$, the area is still not above $a$. So $s + h$ is in $S$, and $s$ was no upper bound.
- Suppose that it is *too large*, $s^2 > a$. Then $s > 0$. Make the side shorter by $h = \frac{s^2 - a}{2 s}$, which is less than $s$. The area shrinks by $2 s h - h^2$, and this is less than $s^2 - a$. So it is still above $a$. So everything in $S$ is below $s - h$, and $s$ was not the least upper bound.

So $s^2 = a$. And of two different numbers that are not negative the larger one has the larger square. $\blacksquare$

[^square]: ![square]
  A square with the side $s$, and the strip by which it grows if the side becomes longer by $h$: two rectangles $s$ by $h$ and a little square.

Both proofs make the same move, and [there are more like them](/read/dev.ana.line.supremum.the-missing-border): *suppose that the claim is false, and then the bound can be moved.* Neither of them asked what a number *is*.

## The dictionary

Let now $K$ and $L$ be any two complete ordered fields, say the first and the second book. We want to translate from $K$ to $L$.

A few words are the same in both. Whoever has $1$ has $1 + 1$ and so on, and then differences and quotients. So [the fractions are in $K$ and in $L$](/read/dev.set.numbers.pairs.minus-times-minus), in exactly one way, with the same sums, products and order. How do we translate the others?

:::pause
Let $x$ and $y$ be two elements of $K$ with $x < y$. Show that there is a fraction $r$ with $x < r < y$.
+++
There is a natural number $n$ with $\frac{1}{n} < y - x$. Walk along the multiples of $\frac{1}{n}$. Some are below $x$ and some above, since no number is above all natural numbers. Let $\frac{m}{n}$ be the first one above $x$. Then $\frac{m - 1}{n} \le x$, so $\frac{m}{n} \le x + \frac{1}{n} < y$.
:::

So two different numbers never have the same fractions below them. *A number is known by the fractions below it.* And fractions we can translate. So look in $L$ for the number that has the same fractions below it:

$$\varphi(x) = \sup \; \lbrace r : r \text{ a fraction}, \; r < x \rbrace , \quad \text{taken in } L.$$

:::aloud
$\varphi(x)$ | phi of x
$\sup S$ | the supremum of S
:::

It exists, because some fraction is below $x$ and some fraction is above $x$, and the latter is an upper bound. [This is the dictionary.][^dictionary]

[^dictionary]: ![dictionary]
  The upper line is $K$, the lower one $L$. The small points are fractions, and they are in both: filled those below $x$, hollow those above. A number in the upper line goes to the one that has the same fractions to its left.

Does $\varphi(x)$ really have the same fractions below it as $x$? Let $r < x$. There is another fraction $r'$ with $r < r' < x$, so $r < r' \le \varphi(x)$. Conversely let $r \ge x$. Then $r$ is an upper bound of the set, and $\varphi(x) \le r$. So

$$r < x \quad \text{exactly when} \quad r < \varphi(x) .$$

From this line everything else is read off. The translation back, made in the same way, gives $x$ again, since $x$ and the result have the same fractions below them. So $\varphi$ is a bijection. And it keeps the order: if $x < y$, there is a fraction $r$ with $x < r < y$, and then $\varphi(x) \le r < \varphi(y)$.

:::pause
And the sums? Show that a fraction $r$ is less than $x + y$ exactly when $r = s + t$ with fractions $s < x$ and $t < y$. Why does it follow that $\varphi(x + y) = \varphi(x) + \varphi(y)$?
+++
If $s < x$ and $t < y$, then $s + t < x + y$. Conversely let $r < x + y$. Then $r - y < x$, and between the two there is a fraction $s$. Let $t = r - s$. Then $t < y$, since $r - y < s$.

So the fractions below a sum are known from the fractions below the summands. But $x$ and $\varphi(x)$ have the same ones, and so have $y$ and $\varphi(y)$. Thus $\varphi(x + y)$ and $\varphi(x) + \varphi(y)$ have the same fractions below them, and are equal.
:::

For products of positive numbers [it is the same][^product] with "times" in the place of "plus", and $\varphi(-x) = -\varphi(x)$ does the other signs.

[^product]: Let $x, y > 0$, and let $r$ be a positive fraction with $r < x y$. Between $\frac{r}{y}$ and $x$ there is a fraction $s$. Then $r = s \cdot \frac{r}{s}$ with $s < x$ and $\frac{r}{s} < y$. Conversely, $0 < s < x$ and $0 < t < y$ give $s t < x y$.

## Nobody mentioned the order

So there is a dictionary. Is there only one? Suppose that another student has a translation $\theta$ from $K$ to $L$. All they promise is that it translates calculations correctly: $\theta(x + y) = \theta(x) + \theta(y)$ and $\theta(x y) = \theta(x) \, \theta(y)$, and that it is a bijection. Of the order they say nothing. It has slipped their mind.

:::aloud
$\theta(x y)$ | theta of x times y
:::

It does not matter.

:::pause
How can one say "$x$ is positive" with products alone, in a complete ordered field?
+++
*$x$ is the square of some $z \ne 0$.* Positive numbers have roots. And squares of such $z$ are positive: if $z < 0$, then $z^2 = (-z)(-z)$ is a product of positive numbers.
:::

:::pause
Now show that $\theta$ keeps the order after all. Then show that $\theta = \varphi$.
+++
Let $x < y$. Then $y - x = z^2$ with $z \ne 0$. So $\theta(y) - \theta(x) = \theta(z)^2$, and $\theta(z) \ne 0$ since $\theta$ is injective and $\theta(0) = 0$. A square of something that is not $0$ is positive. So $\theta(x) < \theta(y)$.

From $\theta(1) \cdot \theta(1) = \theta(1) \ne 0$ we get $\theta(1) = 1$. So $\theta$ leaves the fractions as they are, since they are made from $1$ by sums, differences and quotients. Hence $r < x$ exactly when $r < \theta(x)$. The number $\theta(x)$ has the same fractions below it as $x$, just as $\varphi(x)$. So they are equal.
:::

:::atom ana.line.unique | There is only one
Let $K$ and $L$ be complete ordered fields. There is exactly one bijection $\varphi: K \to L$ with $\varphi(x + y) = \varphi(x) + \varphi(y)$ and $\varphi(x y) = \varphi(x) \, \varphi(y)$ for all $x$ and $y$. It also keeps the order.
:::

The three students can close their books. What is proved from the one line holds in all three books, since the line does. And the dictionary gives more: whatever can be said [with sums, products and the order][^inside] is true in all three or in none, however it was proved. It is one theorem. One had to write *one* book, so that somebody has seen that the line contradicts nothing. After that one need not remember which.

[^inside]: Not everything that stands in a book is of this kind. "The number $0$ is a set of fractions" is true in the second book and false in the first. But no mathematician would call it a theorem about numbers.

::drills dictionary

## Can two numbers change places?

We have allowed that $K$ and $L$ are different. What if they are the same? Then the theorem says something new. The only bijection from the real numbers to themselves that respects sums and products is the one that does nothing.

This sounds harmless. To see that it is not, look at a smaller world: all numbers $a + b \sqrt{2}$ with fractions $a$ and $b$. Since [$\sqrt{2}$ is no fraction](/read/dev.set.numbers.reals.three-dots), each of them has only one $a$ and one $b$. One can calculate in it, and [even divide][^divide]. In this small world let $\sqrt{2}$ and $-\sqrt{2}$ change places:

$$\tau(a + b \sqrt{2}) = a - b \sqrt{2} .$$

[^divide]: $(a + b \sqrt{2})(a - b \sqrt{2}) = a^2 - 2 b^2$ is a fraction, and it is $0$ only if $a = b = 0$.

:::pause
Check that $\tau$ respects sums and products. What does this mean for somebody who can only calculate, and wants to find out which of the two roots is $\sqrt{2}$?
+++
For sums it is seen at once. For products:
$$(a + b \sqrt{2})(c + d \sqrt{2}) = (a c + 2 b d) + (a d + b c) \sqrt{2} ,$$
and if one changes the signs of $b$ and $d$, then $a c + 2 b d$ stays, and $a d + b c$ changes its sign. And $\tau$ done twice does nothing, so it is a bijection.

So whatever is true of the one root, in terms of sums and products in this small world, is true of the other as well. They cannot find out. [It is like left and right on the telephone.](/read/dev.logic.sentences.symmetry.which-hand)
:::

But one of them is positive, and the other is not! Yes, and so in the small world calculation cannot settle the order. It knows that $1$ is positive, since $1 = 1 \cdot 1$. But it does not know which of the two roots is. One can even see that there is a choice. [Two different orders][^orders] go equally well with the sums and products there: the usual one, and the one in which $x$ is called smaller than $y$ if $\tau(x) < \tau(y)$. In the second one $\sqrt{2}$ is negative.

[^orders]: ![orders]
  The point $(a, b)$ stands for $a + b \sqrt{2}$, to the right $a$ and upwards $b$. Dark points are positive, hollow ones negative or $0$. On the slanted line $a + b\sqrt{2}$, or $a - b\sqrt{2}$, would be $0$. The upper picture shows the usual order, the lower one the other. The map $\tau$ is the mirror between them.

Now go up to the real numbers. Here $\sqrt{2}$ has a root of its own, and $-\sqrt{2}$ has none. Whoever can calculate finds out: *look which of the two is a square.* By filling the gaps we have got new numbers, and among them a root of every positive one. So calculation now sees the order, and every single number can be told from every other: between the two there is a fraction $r$, and one of them is $r$ plus a square, and the other is not. Each has its place, and nobody can change places with anybody.

::live set-numbers/orders

(If one then adds a root of $-1$, the game begins anew. There are two such roots, $i$ and $-i$, and [no calculation prefers one](/read/dev.fld.embeddings.splitting-unique.no-preferred-root).)

::drills hidden

:::recall guess
They speak of the same numbers in different words, and the dictionary is unique. One checks it not by looking at what the numbers are, but at one line that is true in each book.
:::

:::write whole-proof proof | Nothing moves
Let $f$ be a map from the real numbers to the real numbers with $f(1) = 1$, $f(x + y) = f(x) + f(y)$ and $f(x y) = f(x) \, f(y)$ for all $x$ and $y$. It is *not* assumed that $f$ is a bijection. Prove, without looking back, that $f(x) = x$ for all $x$. You may use roots, and that there is a fraction between any two real numbers.
+++ hint
First show that $f(r) = r$ for every fraction $r$.
+++ hint
Then show that $x < y$ gives $f(x) < f(y)$. Why can $f(z)$ not be $0$ if $z \ne 0$?
+++ hint
If $f(x) \ne x$, there is a fraction between the two.
+++
*Fractions.* $f(0) = f(0) + f(0)$ gives $f(0) = 0$. So $f(-x) = -f(x)$. From $f(1) = 1$ we get $f(n) = n$ for natural numbers $n$, and then for integers. For a fraction $\frac{m}{n}$ we have $n \cdot f\bigl(\frac{m}{n}\bigr) = f(m) = m$.

*Order.* If $z \ne 0$, then $f(z) \cdot f\bigl(\frac{1}{z}\bigr) = 1$, so $f(z) \ne 0$. Let $x < y$, and let $z$ be a root of $y - x$. Then $f(y) - f(x) = f(z)^2 > 0$.

*All numbers.* Suppose that $x < f(x)$. Take a fraction $r$ with $x < r < f(x)$. From $x < r$ we get $f(x) < f(r) = r$, a contradiction. If $f(x) < r < x$, then $r = f(r) < f(x)$, a contradiction again.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- One line is enough: an ordered field in which every nonempty set with an upper bound has a least upper bound.
- A real number is known by the fractions below it. This is the dictionary between any two books.
- To compare two constructions, do not compare what things are. Find a line that is true in both and that leaves no choice.
- What looks like something new may be hidden in what one already has: among the real numbers "positive" means to be the square of something that is not $0$.
- With new numbers old ones can lose their likeness. $\sqrt{2}$ and $-\sqrt{2}$ can change places among the numbers $a + b\sqrt{2}$, and not among the real numbers.
:::

## Problems

::problem x.set.numbers.two-decimals

:::write how-many-orders proof | How many ways to compare?
A field can sometimes be ordered in several ways. The laws are the usual ones: for any two elements exactly one of $x < y$, $x = y$, $y < x$ is true; $x < y < z$ gives $x < z$; and one may add the same element on both sides, or multiply both by the same positive one.

1. Show that in every ordered field the square of an element that is not $0$ is positive.
2. Show that the fractions can be ordered in only one way.
3. Show that the numbers $a + b \sqrt{2}$ with fractions $a$ and $b$ can be ordered in exactly two ways.
4. Show that the complex numbers cannot be ordered at all.
+++ hint
In the third part ask first whether $\sqrt{2}$ is positive or negative. If it is positive and $a$ and $b$ have different signs, multiply $a + b\sqrt{2}$ by $a - b\sqrt{2}$.
+++
1. If $x > 0$, multiply $0 < x$ by $x$. If $x < 0$, then $-x > 0$, and $x^2 = (-x)(-x)$.

2. $1 = 1^2$ is positive, so $1, 2, 3, \dots$ are. Then $\frac{1}{n} = n \cdot \bigl(\frac{1}{n}\bigr)^2$ is positive too, and so are all $\frac{m}{n}$ with natural numbers $m, n \ge 1$. The others are $0$ and the negatives of these. So it is decided which elements are positive, and $x < y$ means that $y - x$ is.

3. On the fractions the order is the usual one. Suppose that $\sqrt{2} > 0$. Let $x = a + b\sqrt{2} \ne 0$. If $a, b \ge 0$, then $x > 0$, and if $a, b \le 0$, then $x < 0$. If the signs are different, put $x' = a - b\sqrt{2}$. The number $x x' = a^2 - 2 b^2$ is a fraction, not $0$, so its sign is known. The sign of $x'$ is known, since $a$ and $-b$ have the same sign. So the sign of $x$ is known. Hence there is at most one order with $\sqrt{2} > 0$, and the usual one is one. An order with $\sqrt{2} < 0$ becomes one with $\sqrt{2} > 0$ if one compares $\tau(x)$ and $\tau(y)$ instead of $x$ and $y$, so there is at most one of these. And the usual order becomes one with $\sqrt{2} < 0$ in the same way. So there is exactly one.

4. By the first part $1 = 1^2$ and $-1 = i^2$ would both be positive. But then $0 = 1 + (-1)$ would be positive.
:::
