---
id: dev.ring.spec.radical.zero-everywhere
title: Can a function be zero at every point and not be zero?
status: draft
commission: the reading "which-functions-vanish-everywhere" of the inquiry "spectrum" in docs/proposals/levels/designs/spectrum.yaml (issue 1632)
mathematics: dev.ring.spec.radical.zero-everywhere/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

Can a polynomial like $1 + 2X$ have an inverse that is a polynomial too? With rational coefficients it cannot. When two polynomials are multiplied, their degrees add, and the product should be $1$, which has the degree $0$.

But calculate modulo $4$:

$$(1 + 2X)(1 + 2X) = 1 + 4X + 4X^2 = 1 .$$

Here $1 + 2X$ is its own inverse. So $\mathbb{Z}/4$ must contain something that $\mathbb{Q}$ does not.

:::write guess line
Now take $1 + 2X$ modulo $6$, modulo $8$ and modulo $12$. In which of these three cases does it have an inverse? Guess, and say what you go by.
:::

The number $2$ in $\mathbb{Z}/4$ has a strange property. The only [point][^point] of this ring is the ideal of the even numbers, and at this point $2$ is zero. So $2$ is zero at every point of the ring. But $2$ is not $0$.

[^point]: The *points* of a commutative ring are its prime ideals, and an element is *zero at* a point if it lies in it. The *value* of an element at the point $P$ is its class modulo $P$. So two elements have the same value at $P$ exactly if their difference is zero at $P$. [Which primes touch a given set of primes?](/read/dev.ring.spec.touching.what-odd-primes-know)

## A blur

The ring $\mathbb{Z}/72$ has two points, the multiples of $2$ and the multiples of $3$. The number $6$ is [zero at both][^blur], and yet $6$ is not $0$. Look at its powers. They are $6$, then $36$, then $216 = 3 \cdot 72 = 0$.

[^blur]: ![blur]
  The two points of $\mathbb{Z}/72$, where $72 = 2^3 \cdot 3^2$. The blur around them stands for what the values at the points do not show. It is wider at $2$, because the exponent $3$ is larger than $2$.

An element with $a^n = 0$ for some $n \ge 1$ is called *nilpotent*. Such an element is zero at every point. For $a^n = 0$ lies in every prime ideal, and a prime ideal that contains the product $a \cdot a \cdots a$ [contains the factor $a$](/atom/ring.spec.powers).

In $\mathbb{Z}/n$ the converse is easy to see. If $a$ is zero at every point, then every prime divisor of $n$ divides $a$. So a high enough power of $a$ is divisible by $n$. Is this so in every commutative ring? Must some power of an element be $0$ if the element is zero at every point?

::drills blur

## Looking for a point

Let us turn the question round. Suppose that no power of $a$ is $0$. We want a point at which $a$ is not zero, a prime ideal without $a$.

Where do prime ideals come from? We know one source: maximal ideals are prime, and every ideal other than the whole ring lies in a maximal one. So let us look for a maximal ideal without $a$.

:::pause no
Let $\mathbb{Z}_{(5)}$ be the ring of all fractions whose denominator in lowest terms is not divisible by $5$, and let $a = 5$. No power of $5$ is $0$. Is there a maximal ideal without $5$?
+++
No. [This ring has only one maximal ideal][^near], the multiples of $5$, and it contains $5$.
:::

[^near]: An element that is not a multiple of $5$ has an inverse in this ring. [What is left if one looks only near a prime ideal?](/read/dev.ring.points.near.around-a-prime)

So the maximal ideals do not help. But there is a point at which $5$ is not zero. It is the ideal $(0)$, and it is as small as an ideal can be. In what way is it nevertheless large? The ideals of $\mathbb{Z}_{(5)}$ [other than $(0)$][^chain] are the multiples of $5^k$, and each of them contains a power of $5$. So among the ideals that contain no power of $5$, the ideal $(0)$ is the largest.

[^chain]: ![chain]
  Some ideals of $\mathbb{Z}_{(5)}$, the larger ones outside. The dots are the first powers of $5$, with $1$ at the edge. Between $(25)$ and $(0)$ there are infinitely many more ideals, each with a power of $5$. Only $(0)$ has none.

So we should not ask for an ideal that is as large as possible. We should ask for one that is as large as possible *among those that contain no power of $a$*. Does such an ideal exist? There is at least one ideal without a power of $a$, namely $(0)$, for this is our assumption. The rest [we quote][^zorn].

[^zorn]: For an infinite ring this needs an argument. Take a family of such ideals, not empty, in which of any two ideals one contains the other. Its union is again an ideal without a power of $a$. From this Zorn's lemma gives one that is not contained in a larger one. [The proof](/atom/ring.maximal.separation.proof).

:::atom ring.maximal.separation | As large as possible, outside a given set
Let $I$ be an ideal of a commutative ring $R$, and let $X$ be a non-empty set of elements of $R$, none of which is in $I$. Among the ideals that contain $I$ and no element of $X$, there is one that is not contained in a larger one of this kind.
:::

Take $I = (0)$ and for $X$ the powers $1, a, a^2, \dots$. Let $P$ be such an ideal, as large as possible. Then $a$ is not in $P$, and $1$ is not in $P$. If only $P$ were prime!

:::pause
Let $b$ and $c$ be two elements outside $P$. What do you know about the ideal of all $p + rb$ with $p$ in $P$ and $r$ in $R$? What do you know about the one with $c$? Try to show that $bc$ is outside $P$.
+++
The first ideal is larger than $P$, since it contains $b$. But among the ideals without a power of $a$ no larger one exists. So it contains a power of $a$, say $a^k = p + rb$. In the same way $a^l = q + sc$ with $q$ in $P$. [Multiply them][^meet]:

$$a^{k + l} = pq + psc + qrb + rs \cdot bc .$$

The first three terms are in $P$. If $bc$ were in $P$, then $a^{k + l}$ would be in $P$. But $P$ contains no power of $a$. So $bc$ is outside $P$.
:::

[^meet]: ![meet]
  $P$ misses all powers of $a$. Each of the two larger ideals has caught one.

So $P$ is prime, and it is a point at which $a$ is not zero. With this we have found the answer.

:::atom ring.spec.radical | Zero at every point
Let $R$ be a commutative ring. An element of $R$ is zero at every point of $R$ if and only if it is nilpotent.
:::

What did the proof use of the powers of $a$? Only that $0$ is not among them, that $1$ is, and that the product of two of them is again one of them. So it works for [every multiplicative set][^mult] without $0$.

[^mult]: A set that contains $1$ and all products of its elements. We met them as [what may stand in a denominator](/read/dev.ring.points.fractions.in-a-denominator).

:::atom ring.spec.separation | Prime ideals that avoid a set
Let $I$ be an ideal of a commutative ring $R$ and let $X$ be a multiplicative set that has no element in common with $I$. If an ideal is as large as possible among those that contain $I$ and no element of $X$, then it is prime.
:::

:::pause
What does this say for $X = \lbrace 1 \rbrace$?
+++
The ideals without $1$ are those other than $R$. So it says that an ideal that is as large as possible among them is prime. This is the old statement that maximal ideals are prime.
:::

::drills avoid

::live ring-spec/avoid

## What the points do not see

For integers and for polynomials with real coefficients, an element that is zero at every point is $0$. In general the points see a ring only up to its nilpotent elements. Two elements have the same value at every point exactly if their difference is nilpotent.

On the other hand, some facts about nilpotent elements become easy. Are sums of nilpotent elements nilpotent? With powers this takes a calculation, which you will find in the first problem. With points it takes a line: if two elements are zero at every point, then so are their sum and all their multiples. So [the nilpotent elements form an ideal](/atom/ring.nilradical.ideal).

This is a method. *To show that an element is nilpotent, go to an arbitrary prime ideal $P$ and calculate modulo $P$.* The ring $R/P$ is a [domain][^domain], and in a domain most things are easier.

[^domain]: A commutative ring with $1 \ne 0$ in which a product is $0$ only if a factor is $0$. The ideal $P$ is prime exactly if $R/P$ is a domain.

## Which polynomials have an inverse?

Let us try the method on the question of the beginning. First we calculate by hand. Let $R$ be a commutative ring and $a$ in $R$. Suppose that $1 + aX$ has an inverse $b_0 + b_1X + \cdots + b_mX^m$.

:::pause
Multiply out, and compare the coefficients on both sides, beginning with the smallest power of $X$. What are $b_0, b_1, b_2, \dots$? What does the coefficient of $X^{m+1}$ say?
+++
$b_0 = 1$. Then $b_1 + ab_0 = 0$, so $b_1 = -a$. Then $b_2 = a^2$, and so on, up to $b_m = (-a)^m$. The coefficient of $X^{m+1}$ in the product is $ab_m$, and it must be $0$. So $a^{m+1} = 0$.
:::

We had no choice. The inverse is [the sum $1 - aX + a^2X^2 - \cdots$](/read/dev.ring.cancel.paths.a-sum-that-stops), and it is a polynomial only if it stops. So $1 + aX$ has an inverse if and only if $a$ is nilpotent.

:::recall guess
The powers of $2$ modulo $8$ are $2, 4, 0$. Modulo $6$ they are $2, 4, 2, 4, \dots$ and modulo $12$ they are $2, 4, 8, 4, 8, \dots$, and they never become $0$. So $1 + 2X$ has an inverse modulo $8$, namely $1 - 2X + 4X^2$, and it has none modulo $6$ and modulo $12$.
:::

::live ring-spec/inverse

Now try $1 + aX + bX^2$ in the same way. The coefficients of the inverse are $1$, then $-a$, then $a^2 - b$, then $-a^3 + 2ab$, and it becomes unpleasant. From the fact that two such expressions in a row are $0$ one has to conclude that $a$ and $b$ are nilpotent.

So let us look at one point at a time. Let $f = a_0 + a_1X + \cdots + a_nX^n$ and $fg = 1$. Take a prime ideal $P$, and replace all coefficients by their classes modulo $P$. Then $fg = 1$ is still true, but now the coefficients are in the domain $R/P$. There the degrees of polynomials add, because the product of the leading coefficients is not $0$. So $f$ has the degree $0$ modulo $P$. That is, $a_1, \dots, a_n$ are all zero at $P$. This holds for every $P$. So $a_1, \dots, a_n$ are nilpotent.

:::atom ring.spec.polynomial-units | The polynomials with an inverse
Let $R$ be a commutative ring and $f = a_0 + a_1X + \cdots + a_nX^n$ a polynomial with coefficients in $R$. Then $f$ has an inverse among these polynomials if and only if $a_0$ has an inverse in $R$ and $a_1, \dots, a_n$ are nilpotent.
:::

That $a_0$ has an inverse, one sees by setting $X = 0$ in $fg = 1$. For the other direction let $a_0$ have an inverse $u$ and let $a_1, \dots, a_n$ be nilpotent. Then the terms $a_iX^i$ with $i \ge 1$ are nilpotent, and so is their sum $h$. So $f = a_0(1 + uh)$ with a nilpotent $uh$, and [the sum $1 - uh + (uh)^2 - \cdots$ stops](/atom/ring.divisors.geometric-inverse) and is an inverse of $1 + uh$.

To see that $a_1, \dots, a_n$ are nilpotent, we did not have to calculate the coefficients of the inverse. It was enough to look at one point after the other.

::drills inverses

## A second proof, with one more letter

Our first attempt failed, because all maximal ideals of $\mathbb{Z}_{(5)}$ contain $5$. But now that we know which polynomials $1 - aX$ have an inverse, the maximal ideals can do the work after all. One has only to look for them in a larger ring.

Let $a$ be zero at every point of $R$. Look at the element $1 - aX$ of $R[X]$.

:::pause
Let $Q$ be a prime ideal of $R[X]$. Which elements of $R$ does it contain? Can $1 - aX$ be zero at $Q$?
+++
The elements of $R$ in $Q$ form a prime ideal of $R$: if $bc$ is in $Q$, then $b$ or $c$ is, and $1$ is not. By our assumption this prime ideal contains $a$. So $aX$ is in $Q$. If $1 - aX$ were in $Q$ too, then $1$ would be in $Q$.
:::

So $1 - aX$ is zero at no point of $R[X]$. In particular it lies in no maximal ideal. But then [it has an inverse][^unit]. By the calculation with coefficients, applied to $-a$, the element $a$ is nilpotent. This proves the theorem again.

[^unit]: Its multiples form an ideal, and every ideal other than the whole ring lies in a maximal one. So this ideal is the whole ring, and $1$ is a multiple of $1 - aX$.

::proofs two-proofs

The first proof invents a new kind of largest ideal. The second uses only maximal ideals, but of a ring with one more letter, where modulo $1 - aX$ the letter $X$ is an inverse of $a$. In our example the ideal of all multiples of $1 - 5X$ in $\mathbb{Z}_{(5)}[X]$ [is maximal][^half], and it contains no number of $\mathbb{Z}_{(5)}$ other than $0$. So the missing point $(0)$ comes back.

[^half]: Send $X$ to $\frac15$. This is a surjective homomorphism from $\mathbb{Z}_{(5)}[X]$ to the field $\mathbb{Q}$, and it sends $1 - 5X$ to $0$. Conversely, modulo $1 - 5X$ we have $aX^k = 5aX^{k+1}$. So every polynomial becomes a single term $cX^m$, and this goes to $\frac c{5^m}$. If that is $0$, then $c = 0$. So the kernel consists of the multiples of $1 - 5X$.

:::write whole-proof proof | Nilpotent, from memory
Let $R$ be a commutative ring, and let $a$ be an element that lies in every prime ideal of $R$. Prove that $a^n = 0$ for some $n \ge 1$. Choose the proof that you like better. You may use the following. If an ideal $I$ contains no element of a given non-empty set, then among the ideals that contain $I$ and no element of the set there is one that is as large as possible.
+++ hint
Suppose that no power of $a$ is $0$. Which set should the ideal avoid?
+++ hint
For the other proof, use the ring $R[X]$, the set $\lbrace 1 \rbrace$ and the ideal of all multiples of $1 - aX$.
+++
Suppose that $a^n \ne 0$ for all $n \ge 1$. Then $1 \ne 0$ too, because otherwise $a = a \cdot 1 = 0$. So the ideal $(0)$ contains none of the powers $1, a, a^2, \dots$. Let $P$ be an ideal that is as large as possible among those that contain none of them. Since $1$ is not in $P$, we have $P \ne R$.

Let $b$ and $c$ be outside $P$. The ideals of all $p + rb$ and of all $q + sc$, with $p, q$ in $P$ and $r, s$ in $R$, are larger than $P$. So there are $k$ and $l$ with $a^k = p + rb$ and $a^l = q + sc$. The product is $a^{k+l} = pq + psc + qrb + rsbc$. If $bc$ were in $P$, then $a^{k+l}$ would be in $P$, which is not so. So $bc$ is not in $P$, and $P$ is prime. But $a = a^1$ is not in $P$, against the assumption on $a$. So some power of $a$ is $0$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- In a commutative ring the elements that are zero at every point are the nilpotent ones.
- If maximal ideals are of no use, ask for one that is as large as possible among those that avoid what you want to avoid.
- To show that elements of a commutative ring are nilpotent, calculate modulo one prime ideal at a time. There a product is $0$ only if a factor is.
- What must hold can sometimes be proved without a formula. If a polynomial has an inverse, then its coefficients after the first are nilpotent, and to see this we did not have to calculate the inverse.
- An additional letter can turn "no power of $a$ is $0$" into a question about a single element, $1 - aX$.
:::

## Problems

::problem x.ring.nilradical.ideal

:::pause
Compare your proof with the one by points: a sum of elements that are zero everywhere is zero everywhere. What does the calculation with powers show in addition?
+++
It shows a power that is always enough. If $x^n = 0$ and $y^n = 0$, then $(ax + by)^{2n - 1} = 0$, since each term contains at least $n$ factors $x$ or at least $n$ factors $y$. The points only say that some power is $0$. On the other hand the calculation needs no theorem about large ideals.
:::

:::write matrices proof | The points of a matrix
Let $T$ be a square matrix with complex entries, with at least one row. The matrices $f(T)$, where $f$ runs through the polynomials with complex coefficients, form a commutative ring $R$.

(a) Show that to every prime ideal $P$ of $R$ there is an eigenvalue $\lambda$ of $T$ such that $P$ consists of the $f(T)$ with $f(\lambda) = 0$. Show that every eigenvalue occurs. You may use that every polynomial $f \ne 0$ is a product of a constant and of factors $X - \lambda$, and that $f(T) = 0$ for some $f \ne 0$.

(b) Conclude that $f(T)$ is nilpotent if and only if $f(\lambda) = 0$ for every eigenvalue $\lambda$ of $T$. When is $T$ itself nilpotent?
+++ hint
In (a), let $P$ be prime, and let $f(T) = 0$ with $f \ne 0$. Write $f$ as a product. For which of its factors $X - \lambda$ must $T - \lambda$ be in $P$? Here $T - \lambda$ means $T$ minus $\lambda$ times the identity matrix.
+++ hint
Let $v \ne 0$ with $Tv = \lambda v$. What is $f(T)v$?
+++
(a) Let $m \ne 0$ be a polynomial of least degree with $m(T) = 0$. Let $P$ be a prime ideal of $R$, and write $m = c(X - \lambda_1) \cdots (X - \lambda_k)$ and $c \ne 0$. The product of the $T - \lambda_i$ is $0$, so it is in $P$. As $P$ is prime, $T - \lambda$ is in $P$ for some $\lambda$ among the $\lambda_i$. For each $f$ the polynomial $f - f(\lambda)$ is a multiple of $X - \lambda$. So $f(T) - f(\lambda)$ is in $P$. Therefore $f(T)$ is in $P$ exactly if the constant $f(\lambda)$ is, and this is so exactly if $f(\lambda) = 0$, because $P \ne R$.

If $\lambda$ were not an eigenvalue, then $T - \lambda$ would be invertible as a matrix. Then its product with any matrix other than $0$ would not be $0$. But $m = (X - \lambda)g$ for some $g$, and $(T - \lambda)g(T) = 0$ would give $g(T) = 0$, against the choice of $m$.

Conversely let $\lambda$ be an eigenvalue, and $Tv = \lambda v$ with $v \ne 0$. Then $f(T)v = f(\lambda)v$. So $f(T) \mapsto f(\lambda)$ is well defined, and it is a homomorphism from $R$ to $\mathbb{C}$. Its kernel is a prime ideal, and it is the one that belongs to $\lambda$.

(b) As the nilpotent elements are those that are zero at every point, $f(T)$ is nilpotent if and only if it is zero at every point of $R$. By (a) this means that $f(\lambda) = 0$ for all eigenvalues. For $f = X$ we find that $T$ is nilpotent if and only if $0$ is its only eigenvalue. (There is at least one eigenvalue, because $R$ is not the zero ring and so has a prime ideal.) [What the powers of such a matrix show](/read/dev.lin.annihilate.nilpotent.hundredth-power) is another story.
:::
