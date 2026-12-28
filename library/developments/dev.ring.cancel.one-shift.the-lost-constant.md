---
id: dev.ring.cancel.one-shift.the-lost-constant
title: What if $ab=1$, but $ba$ is not $1$?
status: draft
commission: the reading "what-one-sided-inverse-allow" of the inquiry "first-rings" in docs/proposals/levels/designs/first-rings.yaml (issue 1597)
mathematics: dev.ring.cancel.one-shift.the-lost-constant/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Take the polynomial $3x^2 + 5$. Integrate it from $0$ to $x$, and you get $x^3 + 5x$. Differentiate, and $3x^2 + 5$ is back. Nothing has happened.

Now do it in the other order. Differentiate first, which gives $6x$. Then integrate from $0$, which gives $3x^2$. The $5$ is gone.

Write $D$ for differentiating and $J$ for integrating from $0$. Both are linear maps from the real polynomials to themselves, and [such maps form a ring][^ring]. In a product the map on the right acts first. So we have found

[^ring]: Maps are added value by value, and a product means one after the other. The $1$ is the map that changes nothing. [More about rings of maps](/read/dev.mod.first.action.what-a-ring-does).

$$DJ = 1 , \qquad JD \ne 1 .$$

No map $C$ has $CD = 1$ either, because $D$ sends $5$ to $0$. So $D$ has an inverse on one side only. How bad can this be? And where in the ring has the $5$ gone?

:::write guess line
$J$ is a map with $DJ = 1$. Is it the only one? If an element $a$ of a ring has two different right inverses, that is, elements $b$ with $ab = 1$, how many must it have at least? Guess in one line.
:::

## What is lost

Let $a$ and $b$ be elements of any ring, with $ab = 1$. Here is a short proof that $ba = 1$. We have

$$(ba)(ba) = b(ab)a = ba .$$

Cancel $ba$ on both sides, and $ba = 1$.

:::pause
We know that the result can be false. Which word is wrong?
+++
"Cancel". From $(ba)(ba) = (ba)1$ one may conclude $ba = 1$ if $ba$ kills nothing but $0$, that is, if $(ba)y = 0$ only for $y = 0$. But all we know is $(ba)(ba - 1) = 0$.
:::

What stands in the way is the difference between $ba$ and $1$. Give it a name: $e = 1 - ba$. It is $0$ exactly if $ba = 1$. If it is not $0$, we had better get to know it.

:::pause
Let $ab = 1$ and $e = 1 - ba$. Compute $ae$, $eb$ and $e^2$.
+++
$$\begin{aligned} ae &= a - (ab)a = 0 , \\ eb &= b - b(ab) = 0 , \\ e^2 &= e(1 - ba) = e - (eb)a = e . \end{aligned}$$
:::

These three equations do most of the work on this page. For the polynomials, $e = 1 - JD$ takes $f$ to $f - \int_0^x f'$, and this is the constant $f(0)$. So $e$ sends $3x^2 + 5$ to $5$. The map that picks out the lost constant is an element of the ring.

One can see it on [a ladder][^ladder]. Let the rungs be the polynomials $1$, $x$, $\tfrac{x^2}{2}$, $\tfrac{x^3}{6}$ and so on, $\tfrac{x^k}{k!}$ in general. Differentiating goes down one rung, and integrating goes up one. Up and then down is no change. But whoever goes down from the lowest rung falls to $0$, and no way leads back. The element $e$ keeps the lowest rung and sends all others to $0$.

::live ring-cancel/own-word show=ladder

[^ladder]: ![ladder]
  $J$ climbs and $D$ descends. From the lowest rung $D$ leads to $0$.

::drills words

## One too many

Now let $ba \ne 1$. Then $e \ne 0$. Since $ae = 0$, we can add $e$ to $b$ without changing the product: $a(b + e) = 1$. So there is a second right inverse. And $b + 2e$, $b + 3e$ and so on are others. This makes infinitely many.

:::pause no
Is that a proof, for every ring?
+++
All of these are right inverses. But they need not be different. If $1 + 1 = 0$ in the ring, then $b + 2e = b$, and we have found only two.
:::

We need another way to make new ones. What else can be put behind $e$? Anything. For every $x$ in the ring $a(b + ex) = 1 + (ae)x = 1$. Take for $x$ the powers of $a$. We get the right inverses

$$b , \quad b + e , \quad b + ea , \quad b + ea^2 , \quad \dots$$

Suppose that $b + ea^m = b + ea^n$, so $ea^m = ea^n$ with $m < n$. Multiply by $b^n$ on the right. On the left we get $ea^mb^n = eb^{n - m} = 0$, because $eb = 0$. On the right we get $ea^nb^n = e$. So $e = 0$, and this is not so. Nor is $b + ea^n = b$, for then $ea^n = 0$, and multiplying by $b^n$ gives $e = 0$ again.

:::atom ring.cancel.many-inverses | None, one, or infinitely many
Let $ab = 1$ and $ba \ne 1$ in a ring, and let $e = 1 - ba$. Then the elements $b + ea^n$ with $n \ge 0$ are right inverses of $a$, and no two of them are equal. The right inverses of $a$ are exactly the elements $b + ex$ with $x$ in the ring.

So an element of a ring has no right inverse, or exactly one, or infinitely many. If it has exactly one, it is a unit.
:::

That there are no others than the $b + ex$ takes one line. If $ac = 1$, let $x = c - b$. Then $ax = 0$, so $ex = x - bax = x$, and $c = b + x = b + ex$. And if $ba = 1$, then $e = 0$, and $b$ is the only one.

What are they for the derivative? A right inverse of $D$ is a rule that finds an antiderivative for each polynomial, linearly. It may choose the constant as it likes, as long as the choice is linear. The right inverses of $D$ are the maps

$$f \mapsto \int_0^x f + \ell(f) ,$$

where $\ell$ is any [linear map from the polynomials to the numbers](/atom/ring.cancel.eg-calculus). To integrate from $1$ instead of from $0$ is one of them. The rule $J + eD^n$ takes $f^{(n)}(0)$ for the constant.

:::recall guess
This was your guess. Now you know the least number.
:::

And we learn something about finite rings without any further work. In a finite ring there is no room for infinitely many right inverses. So there $ab = 1$ gives $ba = 1$. [Counting elements gives the same][^count].

[^count]: By another way, in [What does a finite ring know by counting?](/read/dev.ring.cancel.few-divisors.nine-at-most) There an injective map from a finite ring to itself had to reach $1$.

::drills inverses

## Is one side enough?

Whoever has computed an inverse matrix $B$ for a square matrix $A$ checks $AB = 1$, and usually does not check $BA = 1$. Is this laziness?

Matrices can be multiplied by numbers, and we shall use this. Let $K$ be a field. A [*$K$-algebra*][^algebra] is a ring that is also a vector space over $K$, with the same addition, such that $c(xy) = (cx)y = x(cy)$ for all $c$ in $K$ and all $x, y$ in the ring. The $n \times n$ matrices over $K$ are one, and so are the linear maps from a vector space to itself.

[^algebra]: So numbers may be moved through a product. The word *algebra* is used here for one such object.

:::pause
Let $ab = 1$ and $ba \ne 1$ in a $K$-algebra. Show that $e, ea, ea^2, ea^3, \dots$ are [linearly independent][^indep]. *Hint:* take a sum that is $0$, look at the last term, and multiply so that all others vanish.
+++
Let $c_0e + c_1ea + \cdots + c_Nea^N = 0$ with $c_N \ne 0$. Multiply by $b^N$ on the right. For $n < N$ we have $ea^nb^N = eb^{N - n} = 0$. Only the last term is left: $c_Ne = 0$. As $c_N \ne 0$, we may divide, and $e = 0$. But $ba \ne 1$.
:::

[^indep]: No sum of finitely many of them, with coefficients that are not all $0$, is $0$. In a space of dimension $d$ there are [at most $d$ such vectors](/read/dev.lin.dimension.size.changing-places).

The $n \times n$ matrices have dimension $n^2$. There is no room for infinitely many independent ones. So for square matrices over a field $AB = 1$ gives $BA = 1$, and it was not laziness. For infinite matrices it would be, where they can be multiplied. In the basis of the rungs, the two maps of the ladder can be written as such, first $D$ and then $J$:

$$\begin{pmatrix} 0 & 1 & 0 & \cdots \\ 0 & 0 & 1 & \cdots \\ 0 & 0 & 0 & \cdots \\ \vdots & \vdots & \vdots & \end{pmatrix} , \quad \begin{pmatrix} 0 & 0 & 0 & \cdots \\ 1 & 0 & 0 & \cdots \\ 0 & 1 & 0 & \cdots \\ \vdots & \vdots & \vdots & \end{pmatrix} .$$

If one cuts out the upper left corner of the size $n \times n$ from each, with $n \ge 1$, the corner of $D$ times that of $J$ is no longer $1$. [The last one on the diagonal is missing][^cut].

[^cut]: ![cut]
  The products of the two corners of size four: on the left the corner of $D$ times that of $J$, on the right in the other order. The dots are zeros. Now each lacks a $1$.

## Other pairs, other rules?

The same thing happens with sequences. Let $a$ drop the first term of a sequence $x_0, x_1, x_2, \dots$, and let $b$ write a $0$ in front. Then $ab = 1$, and $ba$ replaces the first term by $0$. This looks like differentiating and integrating, seen on the ladder. Can there be a pair $a, b$ with $ab = 1$ and $ba \ne 1$ that follows other rules?

Multiply $a$'s and $b$'s in any order. Whenever an $a$ stands directly before a $b$, the two disappear. In the end all $b$'s stand on the left, and all $a$'s on the right. So every such product is one of the $b^ia^j$, and

$$b^ia^j \cdot b^ka^l = \begin{cases} b^{i + k - j}a^l & \text{if } k \ge j , \\ b^ia^{j - k + l} & \text{if } k \le j . \end{cases}$$

This rule does not depend on what $a$ and $b$ are. But two of the $b^ia^j$, or two sums of them, might happen to be equal for one pair and not for another. To exclude this, we must be able to read off the coefficients of a sum. Let $a$ and $b$ be elements of a $K$-algebra with $ab = 1$ and $ba \ne 1$, and let the coefficients be in $K$. Try it with

$$x = 2 + 3ba + 7b^2a .$$

Everything that begins with $b$ is killed by $e$ from the left, and everything that ends with $a$ is killed by $e$ from the right. So $exe = 2e$. This gives the $2$, because $e \ne 0$. To get at $7b^2a$, put $a^2$ in front to remove $b^2$, and $b$ behind to remove $a$: one finds $ea^2xbe = 7e$, since the other terms are killed.

:::pause
What is $eaxbe$? Does it give the coefficient $3$?
+++
$eabe = e$ and $ea(ba)be = e(ab)(ab)e = e$, but $ea(b^2a)be = e(ab)b(ab)e = ebe = 0$. So $eaxbe = 2e + 3e = 5e$. The coefficient of $ba$ is there, but that of $1 = b^0a^0$ has crept in. So one begins with the terms that have the fewest $a$'s, reads them off, takes them away, and goes on.
:::

In general let $j$ be the smallest number of $a$'s in the terms that are left. Put $ea^i$ in front and $b^je$ behind. A term with more than $j$ $a$'s becomes $0$, because after $a^lb^j = a^{l - j}$ an $a$ stands before $e$. A term $b^ka^j$ becomes $ea^ib^ke$, and this is $0$ for $k \ne i$, because $eb = 0$ and $ae = 0$. What remains is $e$ times the coefficient of $b^ia^j$.

In this way every coefficient can be read off, whatever $a$ and $b$ are. So a sum of the $b^ia^j$ is $0$ only if all its coefficients are $0$.

:::atom ring.cancel.one-shift | One way to be invertible on one side
Let $K$ be a field, and let $ab = 1$ and $ba \ne 1$ in a $K$-algebra. Then the elements $b^ia^j$ with $i, j \ge 0$ are linearly independent, and their linear combinations form a ring $T(a, b)$.

If $a', b'$ is another such pair, in the same or in another $K$-algebra, then there is exactly one linear ring homomorphism from $T(a, b)$ to $T(a', b')$ that sends $a$ to $a'$ and $b$ to $b'$, and it is an isomorphism.
:::

The [homomorphism][^hom] sends $b^ia^j$ to $b'^ia'^j$. There is no other choice. It exists because the $b^ia^j$ are a basis of $T(a, b)$, and [on a basis one may choose the values](/read/dev.lin.bases.maps.any-values). It respects products because the rule for products is the same on both sides. It is an isomorphism because the images are a basis too.

[^hom]: A map between rings that respects sums and products and sends $1$ to $1$. It is an *isomorphism* if it is also a bijection. Then the two rings differ only in the names of their elements.

So whoever has understood differentiation and integration of real polynomials has understood every pair with $ab = 1$ and $ba \ne 1$ in an algebra over the real numbers, as far as sums of products of $a$ and $b$ are concerned. What is lost need not be a single constant: $J^2D^2$ loses the constant and the linear term. But the pair $D^2, J^2$ still follows the rules of $D$ and $J$.

::drills coefficients

::live ring-cancel/own-word show=rule

:::write whole-proof proof | One too many, with nothing in front of you
Let $a$ be an element of a ring that has a right inverse $b$, but is not a unit. Prove that $a$ has infinitely many right inverses. Do not assume that $1 + 1 \ne 0$.
+++ hint
Let $e = 1 - ba$. Which products of $e$ with $a$ and with $b$ vanish?
+++ hint
Look at $b + ea^n$. If two of them are equal, multiply by a power of $b$.
+++
Let $e = 1 - ba$. If $e$ were $0$, then $a$ would be a unit. So $e \ne 0$. We have $ae = a - aba = 0$ and $eb = b - bab = 0$.

For $n \ge 0$ let $c_n = b + ea^n$. Then $ac_n = ab + (ae)a^n = 1$. So all $c_n$ are right inverses.

Suppose that $c_m = c_n$ with $m < n$. Then $ea^m = ea^n$. From $ab = 1$ we get $a^kb^k = 1$ for all $k$. Multiplying by $b^n$ on the right gives $ea^mb^n = eb^{n - m} = 0$ on the one side, because $n - m \ge 1$ and $eb = 0$, and $ea^nb^n = e$ on the other. So $e = 0$, a contradiction. Hence the $c_n$ are all different.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If two things ought to be equal and are not, give their difference a name and calculate with it. Here it was $e = 1 - ba$.
- "And so on" is a claim. Check that what comes next is really new, also where $1 + 1 = 0$.
- For square matrices over a field, and in finite rings, one side of an inverse is enough. The reason is that there is no room.
- To read off a coefficient, multiply until all other terms are gone or known already.
- A right inverse of the derivative is the integral from $0$ together with a constant that depends linearly on the polynomial.
:::

## Problems

In the last part of the first problem, a *right ideal* is a subset that contains $0$ and with $x$ and $y$ also $x + y$ and all $xr$ with $r$ in the ring.

::problem x.ring.cancel.matrix-units

:::write fibonacci-sequences proof | A rule for sequences
Let $a$ drop the first term of a real sequence, and let $b$ write a $0$ in front. Both are elements of the ring of all linear maps from the real sequences to themselves. Show that $a^2 - a - 1 = a^2(1 - b - b^2)$. Deduce that for every sequence $y$ there is a sequence $x$ with $x_{n + 2} = x_{n + 1} + x_n + y_n$ for all $n \ge 0$, and that $a^2 - a - 1$ has a right inverse and no left inverse in this ring.
+++ hint
Write a sequence $x_0, x_1, \dots$ as a power series $x_0 + x_1t + x_2t^2 + \cdots$. What does $b$ do to it? When does $1 - t - t^2$ have an inverse?
+++ hint
If $a^2 - a - 1$ had a left inverse, it would kill only $0$. Which sequences does it kill?
+++
Since $ab = 1$, we have $a^2b = a$ and $a^2b^2 = 1$. This gives the first claim.

Written as a power series, $bx$ is $t$ times $x$. So $1 - b - b^2$ is multiplication by $1 - t - t^2$. [This power series has an inverse](/read/dev.ring.cancel.paths.a-sum-that-stops), because its constant term is $1$. Let $c$ be multiplication by the inverse. Then $(1 - b - b^2)c = 1$, and

$$\begin{aligned} (a^2 - a - 1)\,cb^2 &= a^2(1 - b - b^2)cb^2 \\ &= a^2b^2 = 1 . \end{aligned}$$

So $cb^2$ is a right inverse. Given $y$, let $x = cb^2y$. Then $a^2x - ax - x = y$, and this says $x_{n + 2} - x_{n + 1} - x_n = y_n$.

There is no left inverse, because $a^2 - a - 1$ kills the sequence $1, 1, 2, 3, 5, 8, \dots$ and this is not $0$. In fact it kills all sequences that follow the rule $x_{n + 2} = x_{n + 1} + x_n$. For these one may choose $x_0$ and $x_1$ freely.
:::
