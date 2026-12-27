---
id: dev.lin.bases.basis.one-name
title: When does a family give every vector exactly one name?
status: draft
commission: the reading "when-family-give-every-vector" of the inquiry "basis" in docs/proposals/levels (issue 1297)
checks: dev.lin.bases.basis.one-name/checks/
mathematics: dev.lin.bases.basis.one-name/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

What is $0^2 + 1^2 + 2^2 + \dots + 99^2$? There are a hundred numbers to add, and no shortcut is in sight.

Now look at Pascal's triangle instead. There such sums are easy: [the numbers of a column, added from the top, give the number one step down and to the right of the last one][^pascal]. For example $\binom02 + \binom12 + \dots + \binom{99}2 = \binom{100}3$.

:::aloud
$\binom nk$ | n choose k
$\binom{100}3$ | a hundred choose three
:::

[^pascal]: ![pascal]
  Pascal's triangle, with $\binom nk$ in the row $n$ and the column $k$. The shaded numbers add up to the one in the circle, $1 + 3 + 6 + 10 = 20$. Each number is the sum of the one above it and the left neighbour of that one, so in the next column the column before is added up, step by step.

And a square is made of such numbers. Since $\binom n2 = \frac{n(n-1)}2$, we have $n^2 = n + 2\binom n2$. Here $n = \binom n1$ stands in the column before. Add this up for all $n$ from $0$ to $99$, column by column:

$$\begin{aligned} 0^2 + 1^2 + \dots + 99^2 &= \tbinom{100}2 + 2\tbinom{100}3 \\ &= 4950 + 323400 \\ &= 328350 . \end{aligned}$$

Nothing was done to the squares. They were only given another name, and with that name the work was easy.

:::write guess line
Instead of $1, x, x^2, x^3, \dots$ one may use other polynomials as building blocks. What must a list of polynomials be like, so that every polynomial can be built from it in exactly one way? Guess in one line.
:::

## Two names for one point

The polynomials with rational coefficients and degree below $3$ form a vector space, if we count the polynomial $0$ among them. In it $x^2$ has a name made of three numbers: how much of $1$, how much of $x$, how much of $x^2$. The name is $0, 0, 1$. With the building blocks $1$, $x$ and $\frac{x(x-1)}2$ the same polynomial has the name $0, 1, 2$.

It is the same in the plane. The point $(3, 1)$ is reached by $3$ steps of $(1, 0)$ and $1$ step of $(0, 1)$. It is also reached by [$2$ steps of $(1, 1)$ and $1$ step of $(1, -1)$][^lattices].

[^lattices]: ![lattices]
  One point and two ways to it. With steps along the lines its name is $3, 1$. With slanting steps it is $2, 1$.

When can one give names in this way? Take a *family* of vectors $(b_i)$, that is, one vector $b_i$ for each $i$ in some set $I$. A name for $v$ consists of numbers $c_i$ with $v = \sum c_i b_i$. The set $I$ may be infinite. But [only finitely many $c_i$ may be different from $0$][^finite], so that the sum is a finite one.

[^finite]: Two vectors can be added, and so can a hundred. The laws of a vector space do not say what an infinite sum should be.

*Is there at least one name for each vector?* That says that the family [spans the space](/read/dev.lin.spaces.span.what-is-reached).

*Is there at most one?* Suppose that $v$ has two names, $\sum c_i b_i = \sum d_i b_i$. Subtract: $\sum (c_i - d_i)\,b_i = 0$. So $0$ has a name in which not all numbers are $0$. We need not compare all pairs of names. It is enough to look at the names of zero.

:::atom lin.coords.basis | Bases and coordinates
A family $(b_i)$ is *linearly independent* if $\sum c_i b_i = 0$, with only finitely many $c_i \neq 0$, holds only when all $c_i$ are $0$. A *basis* of $V$ is a family that is independent and spans $V$. The numbers $c_i$ with $v = \sum c_i b_i$ are then called the *coordinates* of $v$ in this basis.
:::

:::atom lin.coords.test | A basis gives each vector one description
A family $(b_i)$ is a basis of $V$ if and only if for every $v$ in $V$ there is exactly one choice of numbers $c_i$, only finitely many of them not $0$, with $v = \sum c_i b_i$.
:::

We have shown one direction. For the other, if each vector has exactly one name, then the family spans. And $0$ has the name in which all numbers are $0$, so it has no other.

The empty family is allowed too. Its only combination is the empty sum, which is $0$. So it is a basis of the space $\{0\}$.

::live lin-bases/own-names

::drills names

## What makes a name ambiguous?

A family that is not independent is called *dependent*. Then there is a *relation*: $\sum c_i b_i = 0$ with some $c_k \neq 0$. Divide by $c_k$, and take $b_k$ to the other side. So $b_k$ can be reached from the others.

:::atom lin.bases.dependent | A dependent family contains a vector that is not needed
A family $(b_i)$ is dependent if and only if there is an index $k$ for which $b_k$ is a combination of the $b_i$ with $i \neq k$. In an independent family all vectors are different from $0$ and from each other.
:::

If $b_k = 0$, then $1 \cdot b_k = 0$ is a relation, and if $b_j = b_k$ for $j \neq k$, then $b_j - b_k = 0$ is one. [Dividing by $c_k$][^division] is allowed because the scalars form a field.

[^division]: With whole numbers as the only scalars it would fail. In $2 \cdot 3 - 3 \cdot 2 = 0$ neither of the numbers $2$ and $3$ is a whole multiple of the other.

:::pause no
In a dependent family, is every vector a combination of the others?
+++
In $(1, 0), (0, 1), (0, 2)$ the last vector is twice the second, so the family is dependent. But $(1, 0)$ is not a combination of the other two. The relation is $0 \cdot (1, 0) + 2 \cdot (0, 1) - 1 \cdot (0, 2) = 0$. Only the vectors that really occur in a relation can be reached from the others.
:::

::live lin-bases/own-names show=needed

## Names can be added

Let $K$ be the field of scalars. The names themselves form a vector space. It consists of all choices of numbers $c = (c_i)$ in $K$ with only finitely many $c_i \neq 0$, and we write $K^{(I)}$ for it. If the family has $n$ members, this is $K^n$. To each name belongs the vector that it names:

$$S(c) = \sum c_i b_i .$$

:::aloud
$\sum c_i b_i$ | the sum of the c i b i
$K^{(I)}$ | K to the I, in brackets
:::

:::atom lin.bases.coordinate-map | A basis makes a space a copy of a space of coordinates
The map $S : K^{(I)} \to V$ is linear. It is injective if and only if the family is independent, and surjective if and only if the family spans $V$. So the family is a basis if and only if $S$ is an isomorphism. Then the way back sends each vector to its coordinates.
:::

You know why it is injective exactly then. [One looks at the kernel only](/read/dev.lin.spaces.solutions.one-and-all), and the kernel of $S$ consists of the names of $0$: the one in which all numbers are $0$, and the relations.

So a basis turns a space into a space of lists of numbers. Whoever wants to add two vectors can add their names. This is what makes it possible to calculate.

What if a family spans $V$ and is not independent? Then the vectors have several names. All names of $v$ are found from one of them by adding the names of $0$. If one [makes the names of $0$ zero](/read/dev.lin.spaces.quotient.make-it-zero), one gets a copy of $V$ again: $K^{(I)}/\ker S \cong V$. So one can describe a space by giving names for its vectors, and saying which names are names of $0$.

::drills relations

## One polynomial of each degree

Which lists of polynomials are bases? Here is a condition that is enough.

:::atom lin.bases.staircase | One polynomial of each degree
Let $p_0, p_1, p_2, \dots$ be polynomials with coefficients in a field $K$, and let $p_n$ have the degree $n$ for every $n \ge 0$. Then they are a basis of the space of all polynomials. And $p_0, \dots, p_{n-1}$ are a basis of the space of the polynomials with degree below $n$, with $0$ among them.
:::

*They span.* Let $p$ have the degree $n$. Subtract the multiple of $p_n$ that removes the term with $x^n$. What is left has a smaller degree, or is $0$. Go on. After at most $n + 1$ steps $0$ is left, and only $p_0, \dots, p_n$ were used.

*They are independent.* In a combination with some coefficient $\neq 0$ look at the largest $n$ with $c_n \neq 0$. Only $c_n p_n$ has a term with $x^n$. So the sum is not $0$.

The condition is enough, but it is not necessary. For example $1 + x,\ x,\ x^2,\ x^3, \dots$ is a basis too, and none of these polynomials has the degree $0$.

So there are very many bases, and one may choose. How does one choose well? *Take a basis in which the map that matters does something simple.* For sums, the map that matters is the difference $\Delta p$, with $(\Delta p)(x) = p(x + 1) - p(x)$. If we know an $s$ with $\Delta s = p$, then

$$p(0) + p(1) + \dots + p(99) = s(100) - s(0) ,$$

because all terms in between cancel. Now let $\binom xk = \frac{x(x-1)\cdots(x-k+1)}{k!}$, and $\binom x0 = 1$. These are polynomials over the rational numbers, one of each degree. And $\Delta\binom xk = \binom x{k-1}$ for $k \ge 1$: this is [the rule of Pascal's triangle][^rule]. The differences just walk down the list. For $x^2 = \binom x1 + 2\binom x2$ one can read off $s = \binom x2 + 2\binom x3$, and this is how we added the squares. In the basis $1, x, x^2, \dots$ they do something messy, $\Delta(x^3) = 3x^2 + 3x + 1$.

[^rule]: $\binom{x+1}k - \binom xk = \binom x{k-1}$ holds in the triangle for all whole numbers $x \ge 0$. Two polynomials that agree at infinitely many places are equal.

How does one find the coordinates in the new basis? Write the values $p(0), p(1), p(2), \dots$ in a row, under them their differences, under these the differences of the differences. [The coordinates stand on the left edge][^table].

[^table]: ![table]
  The squares and their differences. On the left edge stand $0$, $1$, $2$, and $x^2 = 0 \cdot \binom x0 + 1 \cdot \binom x1 + 2 \cdot \binom x2$.

Why? Let $p = c_0\binom x0 + c_1\binom x1 + c_2\binom x2 + \dots$. At $x = 0$ all of these are $0$ except the first, so $p(0) = c_0$. Now $\Delta$ is linear, and it sends constants to $0$. So $\Delta p = c_1\binom x0 + c_2\binom x1 + \dots$, and so $(\Delta p)(0) = c_1$. And so on.

:::aloud
$\Delta p$ | delta p
:::

::live lin-bases/difference-table

:::pause
Another map, another good basis. For the derivative, find polynomials $q_0, q_1, q_2, \dots$ over the rational numbers, one of each degree, with $q_0 = 1$, $q_k' = q_{k-1}$, and $q_k(0) = 0$ for $k \ge 1$. What are the coordinates of $p$ in this basis?
+++
$q_k = \frac{x^k}{k!}$. The same argument gives $c_0 = p(0)$, $c_1 = p'(0)$, $c_2 = p''(0)$, and so on. This is Taylor's formula for polynomials:

$$p = p(0) + p'(0)\,x + p''(0)\,\frac{x^2}{2!} + \dots$$

The table of differences gives the corresponding formula for steps of length $1$. The difference stands in the place of the derivative, and $\binom xk$ in the place of $\frac{x^k}{k!}$.
:::

::drills degrees

## A family that reaches less than it seems

Take the space of all sequences of numbers. Let $e_0 = (1, 0, 0, \dots)$, $e_1 = (0, 1, 0, \dots)$, and so on. These are independent: the sequence $\sum c_i e_i$ has $c_k$ at the place $k$, and so it is zero only if all $c_k$ are.

Are they a basis? It looks as if $(1, 1, 1, \dots) = e_0 + e_1 + e_2 + \cdots$. But this is not a finite sum. Every combination of the $e_i$ is $0$ from some place on. So they span only the space of the sequences that end in zeros, and this space is $K^{(I)}$ for $I = \{0, 1, 2, \dots\}$. In it, they are a basis.

So for all sequences the $e_i$ are not enough. Whether this space has a basis is [a question of its own](/inquiry/basis).

::drills finite

:::write whole-proof proof | One name for each
Let $(b_i)$ be a family of vectors in $V$. Prove: every vector has exactly one name $\sum c_i b_i$, with only finitely many $c_i \neq 0$, if and only if the family spans $V$ and is independent. Then prove that a family is dependent if and only if one of its vectors is a combination of the others.
+++ hint
Subtract two names of the same vector.
+++ hint
From $b_k = \sum_{i \neq k} c_i b_i$ make a name of $0$.
+++
Let the family span $V$ and be independent. Each vector has a name. If $\sum c_i b_i = \sum d_i b_i$, then $\sum (c_i - d_i)\,b_i = 0$, and again only finitely many of the numbers are not $0$. So $c_i = d_i$ for all $i$. Conversely let every vector have exactly one name. Then the family spans $V$. The zero vector has the name with all $c_i = 0$ and so no other, and the family is independent.

If $\sum c_i b_i = 0$ with $c_k \neq 0$, then $b_k = \sum_{i \neq k} (-c_k^{-1} c_i)\,b_i$. Conversely let $b_k = \sum_{i \neq k} c_i b_i$. Then $-b_k + \sum_{i \neq k} c_i b_i = 0$ is a name of zero in which $b_k$ has the number $-1$, and $-1 \neq 0$ in a field.
:::

:::recall guess
This was your guess about the building blocks:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To span means at least one name for each vector. To be independent means at most one. A basis gives exactly one.
- To test whether names are unique, look only at the names of $0$.
- With a basis one may calculate with lists of numbers instead of vectors.
- The basis is yours to choose. Choose one in which the map that matters does something simple.
- Every name is a finite sum, also when the basis is infinite.
:::

## Problems

::problem x.lin.bases.geometric

:::write share-a-secret proof | How to share a secret
Let $K$ be a field, and let $t_1, t_2, t_3$ be three different elements of it. Let $P$ be the space of the polynomials $a + bx + cx^2$ over $K$.

(a) Find polynomials $L_1, L_2, L_3$ in $P$ such that $L_i$ has the value $1$ at $t_i$ and $0$ at the other two. Show that they are a basis of $P$. What are the coordinates of a polynomial $p$ in it?

(b) So how many polynomials in $P$ have given values at $t_1$, $t_2$ and $t_3$?

(c) A bank wants that any three of its directors together can open the safe, and that two of them learn nothing about the secret. The secret is an element $s$ of the field with $q$ elements, for a large prime number $q$. Somebody chooses $b$ and $c$ at random from the whole field. Each director is told a place $t \neq 0$, a different one for each, and the value of $s + bx + cx^2$ there. Why can three of them find $s$? Why can two of them not even exclude one value of $s$?
+++ hint
For (a) begin with $(x - t_2)(x - t_3)$.
+++ hint
For the last question use the places $0$, $t_1$ and $t_2$.
+++
(a) Let $L_1 = \frac{(x - t_2)(x - t_3)}{(t_1 - t_2)(t_1 - t_3)}$, and the other two in the same way. The denominators are not $0$, since the places are different. If $c_1L_1 + c_2L_2 + c_3L_3 = 0$, put in $t_i$, and $c_i = 0$ follows. So they are independent. They span: let $p$ be in $P$, and let $h = p(t_1)L_1 + p(t_2)L_2 + p(t_3)L_3$. Then $p - h$ has the three zeros $t_1, t_2, t_3$ and a degree of at most $2$. A polynomial different from $0$ has no more zeros than its degree, so $p - h$ is $0$. So the coordinates of $p$ are its values at the three places.

(b) Exactly one, because the values are the coordinates.

(c) Three directors know three values at different places. By (b) they know the polynomial, and $s$ is its value at $0$. Two directors know the values at $t_1$ and $t_2$. The places $0$, $t_1$ and $t_2$ are different too. So by (b), for every $s$ there is exactly one polynomial in $P$ that has the value $s$ at $0$ and their two values at $t_1$ and $t_2$. Every secret is possible, and each of them with exactly one choice of $b$ and $c$.
:::
