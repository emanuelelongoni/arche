---
id: dev.ring.points.near.around-a-prime
title: What is left if one looks only near a prime ideal?
status: draft
commission: the reading "what-is-seen-near-a-point" of the inquiry "ideal-points" in docs/proposals/levels/designs/ideal-points.yaml (issue 1293)
mathematics: dev.ring.points.near.around-a-prime/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Which fractions have a value at the prime $5$? Write the fraction in lowest terms as $\frac ab$. Its value at $5$ is the $v$ in $\mathbb{Z}/5$ with $bv = a$, if there is exactly one. The value of $\frac12$ is $3$, because $2 \cdot 3 = 6$ leaves the remainder $1$. A value $v$ of $\frac{3}{10}$ would satisfy $10v = 3$, that is, $0 = 3$, so there is none. And $\frac{10}{15}$ is the same number as $\frac23$, so here the $5$ in the denominator does no harm.

| the fraction | $\frac12$ | $\frac73$ | $\frac{10}{15}$ | $\frac{15}{2}$ | $\frac3{10}$ |
|---|---|---|---|---|---|
| its value at $5$ | $3$ | $4$ | $4$ | $0$ | none |

The fractions whose denominator in lowest terms is not divisible by $5$ [have a value, and no others][^value]. Integers and negatives are of this kind. So are sums and products, for they can be written with the product of the two denominators, and reducing a fraction only removes factors from the denominator. So these fractions form a ring. Let us call it $\mathbb{Z}_{(5)}$. It lies between $\mathbb{Z}$ and $\mathbb{Q}$, and it is what one needs if one cares only about the prime $5$.

[^value]: If $5$ does not divide $b$, then $b$ has an inverse in $\mathbb{Z}/5$, and $v = ab^{-1}$ is the only solution of $bv = a$. If $5$ divides $b$, then it does not divide $a$, since the fraction is in lowest terms. So $0 = a$ would have to hold in $\mathbb{Z}/5$, and it does not. One may also calculate with a fraction $\frac cd$ that is not in lowest terms, as long as $5$ does not divide $d$. From $\frac ab = \frac cd$ follows $ad = bc$, and so the values agree.

:::write guess line
Guess. Which of the numbers $2$, $5$, $7$ and $10$ have an inverse in $\mathbb{Z}_{(5)}$? And suppose that you may look at the integers near $2$, near $3$, near $5$ and so on, but never at all of them together. If a statement about integers is true near every prime, must it be true?
:::

## Near a point

Let $R$ be a commutative ring and $P$ a [prime ideal][^prime]. An element $s$ has a value at $P$, and this value is $0$ exactly if $s$ is in $P$. If we care only about $P$, we may divide by every $s$ that is not zero there. So we take as denominators all elements outside $P$.

[^prime]: $P \ne R$, and if $ab$ is in $P$, then $a$ or $b$ is. We call such ideals the [points](/read/dev.ring.points.first.what-is-a-value) of $R$. The value of $a$ at $P$ is its class in $R/P$, read in the field of fractions of $R/P$.

:::pause
Denominators have to be [multiplicative](/read/dev.ring.points.fractions.in-a-denominator): $1$ must be allowed, and with $s$ and $t$ their product. Why is this so for the elements outside $P$?
+++
It is the definition of a prime ideal, read from the other side. If $s$ and $t$ are not in $P$, then $st$ is not in $P$. And $1$ is not in $P$, since $P \ne R$.
:::

The ring of fractions $\frac as$ with $a$ in $R$ and $s$ outside $P$ is written $R_P$. As always, $\frac as = \frac bt$ means that $u(at - bs) = 0$ for some allowed denominator $u$.

:::aloud
$R_P$ | R localised at P
:::

In a domain the factor $u \ne 0$ can be cancelled, so there $\frac as = \frac bt$ means $at = bs$, as in the field of fractions. For $R = \mathbb{Z}$ and $P = (5)$ this is the ring $\mathbb{Z}_{(5)}$. For $P = \lbrace 0 \rbrace$ all $s \ne 0$ are allowed, and we get $\mathbb{Q}$. For the polynomials $\mathbb{R}[X]$ and the ideal of those with $f(0) = 0$ we get the fractions $\frac fg$ with $g(0) \ne 0$. Such a fraction can be read as a function [near $0$][^near], though perhaps not everywhere.

[^near]: A polynomial $g$ with $g(0) \ne 0$ has no zero in some interval around $0$. How large this interval is depends on $g$, and no interval serves for all $g$. If one fraction is written in two ways, the two functions agree on some interval around $0$. This is where the word "near" comes from.

What does $R_P$ look like? Let $\mathfrak{m}$ be the set of all fractions $\frac as$ with $a$ in $P$ and $s$ outside $P$. The value of $\frac as$ is the value of $a$ divided by that of $s$. It [does not depend on how the fraction is written][^same]. So these are the fractions with the value $0$.

[^same]: If $u(at - bs) = 0$ with $u, s, t$ outside $P$, the values of $u$, $s$ and $t$ are not $0$. They lie in a field, so the value of $a$ divided by that of $s$ is the value of $b$ divided by that of $t$.

:::pause
Let $a$ be outside $P$. Has $\frac as$ an inverse in $R_P$?
+++
Yes, $\frac sa$. The numerator $a$ is outside $P$, so it may stand in the denominator.
:::

:::atom ring.points.local-prime | What a ring looks like near a prime ideal
Let $P$ be a prime ideal of a commutative ring $R$.

The elements of $R_P$ without an inverse are those of $\mathfrak{m}$. This is an ideal, and it is the only maximal ideal of $R_P$.

The quotient $R_P/\mathfrak{m}$ is isomorphic to the field of fractions of $R/P$, the field in which the elements of $R$ have their values at $P$.
:::

A commutative ring with exactly one maximal ideal is called a [*local ring*](/atom/ring.local). Why is all this so? If $a$ and $b$ are in $P$, then the numerators of $\frac as + \frac bt = \frac{at + bs}{st}$ and of $\frac as \cdot \frac ct = \frac{ac}{st}$ are in $P$. And $0 = \frac01$ is in $\mathfrak{m}$. So $\mathfrak{m}$ is an ideal. It [does not contain $1$][^unit], and an ideal that contains an element with an inverse contains $1$. So no element of $\mathfrak{m}$ has an inverse, and every ideal other than $R_P$ lies in $\mathfrak{m}$. For the last sentence send $\frac as$ to its value. This is a homomorphism to the field of fractions of $R/P$, by the rules for fractions. It is surjective, since each element of this field is the value of some $a$ divided by the value of some $s$ outside $P$. And its kernel is $\mathfrak{m}$.

[^unit]: If $\frac11$ were equal to $\frac as$ with $a$ in $P$, then $u(s - a) = 0$ for some $u$ outside $P$. So $us = ua$ would be in $P$, but $u$ and $s$ are not.

In $\mathbb{Z}_{(5)}$ the numbers $2$ and $7$ have inverses, but $5$ and $10$ have none. Of all prime numbers only $5$ is left as one without an inverse. Each number $x \ne 0$ in the ring is $5^k \cdot v$ with [exactly one integer $k \ge 0$][^exponent] and exactly one $v$ that has an inverse in the ring. So near $5$ a number $x \ne 0$ is known, up to a factor with an inverse, by [how often it is zero there][^order].

[^order]: This is the number $k$. The value alone does not tell it, for $5$ and $25$ both have the value $0$. One says that $25 \cdot 7$ has a double zero at $5$, for it is a multiple of $5^2$ and not of $5^3$ in the ring. In the same way the polynomial $X^2(X + 2)$ has a double zero at $0$.

[^exponent]: Take all factors $5$ out of the numerator of $x$. The denominator in lowest terms has none. This gives $x = 5^k v$. If also $x = 5^l w$ with $l > k$, where $w$ has an inverse in the ring, then $v = 5^{l - k}w$ would be a multiple of $5$ and have no inverse. So $k$ is determined, and then $v = \frac x{5^k}$ is too.

::drills near

::live ring-points/near-fraction

## What is still in view?

The ring $R_P$ has its own points. Which are they? A ring of fractions keeps the places at which no denominator is zero. For ideals this becomes a statement that we quote:

:::atom ring.points.primes | The prime ideals of a ring of fractions
Let $S$ be a multiplicative subset of a commutative ring $R$. For each prime ideal $Q$ of $S^{-1}R$, the elements $a$ of $R$ with $\frac a1$ in $Q$ form a prime ideal of $R$.

This is a bijection from the prime ideals of $S^{-1}R$ to those prime ideals of $R$ that contain no element of $S$. In both directions it respects inclusions.
:::

If $S$ consists of all elements outside $P$, then a prime ideal contains no element of $S$ exactly if it is contained in $P$. *Near $P$ one sees the prime ideals inside $P$.* For $P = (5)$ in $\mathbb{Z}$ these are [$(5)$ itself and $\lbrace 0 \rbrace$][^only]. [All other points][^lens] have left the field of view.

[^only]: Every ideal of $\mathbb{Z}$ consists of the multiples of some $n \ge 0$. It is prime exactly if $n = 0$ or $n$ is a prime number, for if $n = ab$ with $1 < a, b < n$, then $n$ divides neither $a$ nor $b$. And $5$ is the only prime number that is a multiple of $5$.

[^lens]: ![lens]
  The first points of $\mathbb{Z}$, and in the glass what is seen near $5$. The line stands for $\lbrace 0 \rbrace$, which is contained in every other prime ideal. So it is seen near every prime.

Inside $P$, and not around $P$? This looks strange until one sees it in the plane. Take the polynomials in $X$ and $Y$ with real coefficients, and let $P$ consist of those that are zero at the point $(0, 0)$. This is a prime ideal, as the kernel of a homomorphism to $\mathbb{R}$. The multiples of $Y$ form a [prime ideal][^lines] inside $P$. They are the polynomials that are zero on the whole line $Y = 0$, and [this line goes through the point][^plane]. The multiples of $X - 1$ form a prime ideal too, but $X - 1$ is not zero at $(0, 0)$, and the line $X = 1$ does not go through it. If an ideal is smaller, fewer polynomials have to be zero. So its figure can only stay the same or grow, and here it grows from a point to a line.

[^lines]: Put $0$ for $Y$. This is a homomorphism to the domain $\mathbb{R}[X]$. A polynomial goes to its part without $Y$, so the kernel consists of the multiples of $Y$, and it is prime. If a polynomial is zero at all points $(t, 0)$, its part without $Y$ has infinitely many zeros, so it is $0$. For $X - 1$ put $1$ for $X$, and divide by $X - 1$ with remainder.

[^plane]: ![plane]
  The dark point is $(0, 0)$. The circle only draws the eye to the lines through it and is no measure of what is near. One sees the line that goes through the point. The other line is out of view, however close it may be drawn.

There is also the opposite view, the quotient $R/P$. Its prime ideals correspond to the prime ideals of $R$ that *contain* $P$: take all elements whose class lies in the given ideal. In the other direction take the classes of the elements of a prime ideal $Q$ that contains $P$. In the plane a larger ideal belongs to a smaller figure. So one may say that $R_P$ looks at what goes through the figure that belongs to $P$, and $R/P$ at what lies on it. But the exact statement is the one about the ideals, for [two different prime ideals can have the same figure][^picture].

[^picture]: The multiples of $X^2 + Y^2$ and those of $X^2 + 2Y^2$ form two prime ideals, and neither contains the other. But over the real numbers both polynomials are zero only at $(0, 0)$.

::drills view

The next figure has two more curves, a parabola and a circle. The multiples of $Y - X^2$ and those of $X^2 + Y^2 - 2$ [form prime ideals too][^curves].

[^curves]: For $Y - X^2$ put $X^2$ for $Y$ and argue as for the line. For the circle calculate with $Y^2 = 2 - X^2$. Then each element is $a + bY$ with exactly one pair $a, b$ of polynomials in $X$. Let $(a + bY)c = 0$ with $c \ne 0$. Multiply by $a - bY$. This gives $(a^2 + (X^2 - 2)b^2)c = 0$, and so $a^2 + (X^2 - 2)b^2 = 0$. For a number $x > 2$ in place of $X$ both terms are at least $0$, so $a$ and $b$ are zero at all these $x$. Hence $a = b = 0$, and the quotient is a domain.

::live ring-points/in-view

## Back from all points

Now the second question of the beginning. Suppose that we know something near every point. Do we know it in the ring? This depends on the statement. For the two statements that we shall prove, it is even enough to look at the maximal ideals, [which are prime](/atom/ring.spec.maximal).

We begin with the simplest statement. That $x = 0$ near $P$ means $\frac x1 = 0$ in $R_P$, that is, $ux = 0$ for some $u$ outside $P$.

:::pause
Let $x$ be $0$ near every maximal ideal. Look at all $r$ in $R$ with $rx = 0$. What kind of set is this, and can it lie in a maximal ideal?
+++
It is an ideal: $0 \cdot x = 0$, and if $rx = 0$ and $r'x = 0$, then $(r + r')x = 0$ and $(tr)x = 0$ for every $t$ in $R$. For each maximal ideal $P$ it contains some $u$ outside $P$, so it lies in no maximal ideal. But [every ideal other than $R$ lies in a maximal one][^zorn]. So it is all of $R$. In particular it contains $1$, and $1 \cdot x = 0$.
:::

[^zorn]: We quote [this theorem](/atom/ring.maximal.above). For $\mathbb{Z}$ it is clear. Every ideal consists of the multiples of some $n \ge 0$. If $n \ne 1$, there is a prime number $p$ that divides $n$, and for $n = 0$ any $p$ will do. The multiples of $p$ form a maximal ideal, since $\mathbb{Z}/p$ is a field. For a quotient of $\mathbb{Z}$ apply this to the ideal of all integers whose class lies in the given ideal, and take the classes of the multiples of $p$. In general its proof uses Zorn's lemma.

:::atom ring.comm.local-zero | What can be seen locally
Let $R$ be a commutative ring and $x$ in $R$. Then $x = 0$ if and only if $\frac x1 = 0$ in $R_P$ for every maximal ideal $P$ of $R$.
:::

Compare this with the values. In $\mathbb{Z}/4$ every prime ideal contains $2$, since $2 \cdot 2 = 0$. So the even elements form the only one. The element $2$ has the value $0$ at this only point, but it is not $0$. Near this point it is not $0$ either, for the denominators are $1$ and $3$, and $3 \cdot 2 = 2$. If $x$ is zero near a point, it is zero at the point, for $ux = 0$ lies in $P$ and $u$ does not. But the converse can fail. The values at all points may miss that an element is not $0$. The views near all points do not.

The proof has a pattern that is worth remembering. Near each point there is a denominator $u$ that does the work, and at first it may be a different one for each point. If all elements of $R$ that do the work form an ideal, then it lies in no maximal ideal. So it contains $1$, and *the denominator $1$ does the work everywhere*.

And here is where it stops. In $\mathbb{Z}/6$ [there are two points][^six], the multiples of $2$ and the multiples of $3$. Near the first the ring looks like $\mathbb{Z}/2$, near the second like $\mathbb{Z}/3$. More exactly, the rings of fractions are isomorphic to these two, and both are fields. So near every point it is true that

$$ab = 0 \quad \text{only if} \quad a = 0 \text{ or } b = 0 .$$

[^six]: A prime ideal contains $2 \cdot 3 = 0$, so it contains $2$ or $3$. The multiples of $2$ and those of $3$ form maximal ideals, since the quotients are the fields $\mathbb{Z}/2$ and $\mathbb{Z}/3$. So there are no others. Near the multiples of $2$ the denominators are $1, 3, 5$. As $3 \cdot 2 = 0$, all even elements become $0$. All three denominators are $1$ in $\mathbb{Z}/2$, so one can send $\frac as$ to the remainder of $a$ on division by $2$, and only the fractions with an even numerator go to $0$. Near the multiples of $3$ the denominators are $1, 2, 4, 5$, and $2 \cdot 3 = 0$, so $3$ becomes $0$. These four have inverses in $\mathbb{Z}/3$, and one argues in the same way.

But in $\mathbb{Z}/6$ we have $2 \cdot 3 = 0$.

:::pause
Where does the argument with the denominators fail for this statement?
+++
Near the first point $2 = 0$, near the second $3 = 0$. At each point one of the two is $0$, but not the same one. The elements that kill $2$ form one ideal, and those that kill $3$ another. Near each point one of the two ideals supplies a denominator. So the elements that do the work are those of both ideals together, $0, 3$ and $0, 2, 4$. These do not form an ideal, since $4 - 3 = 1$ is missing.
:::

A statement with an "or" [can hold near every point and fail for the ring](/atom/ring.points.false-local-domain), since the choice may change from point to point. It happens for integers too. Near every prime one of $2$ and $3$ divides the other, because at least one of them has an inverse there. But in $\mathbb{Z}$ neither divides the other.

:::recall guess
Compare with your guess. That a given integer $a$ divides a given integer $b$ can be checked near each prime. Do you see why? You will prove it below.
:::

::drills glue

::live ring-points/divides-near

:::write whole-proof proof | Divisible near every point
Let $a$ and $b$ be elements of a commutative ring $R$. Suppose that for every maximal ideal $P$ the element $\frac b1$ is a multiple of $\frac a1$ in $R_P$. Prove that $b$ is a multiple of $a$ in $R$. What does this say if $a = 0$?
+++ hint
Which elements $r$ of $R$ do the work, in the sense that $rb$ is a multiple of $a$?
+++ hint
What does $\frac b1 = \frac cs \cdot \frac a1$ mean in $R$?
+++
Let $I$ be the set of all $r$ in $R$ such that $rb$ is a multiple of $a$. It is an ideal: it contains $0$, and if $rb = ca$ and $r'b = c'a$, then $(r + r')b = (c + c')a$ and $(tr)b = (tc)a$ for every $t$ in $R$.

Let $P$ be a maximal ideal. There are $c$ in $R$ and $s$ outside $P$ with $\frac b1 = \frac{ca}s$. So $u(sb - ca) = 0$ for some $u$ outside $P$. Then $(us)b = (uc)a$, so $us$ is in $I$. Maximal ideals are prime, so $us$ is not in $P$. Hence $I$ does not lie in $P$.

So $I$ lies in no maximal ideal, and therefore $I = R$. In particular $1$ is in $I$, and $b$ is a multiple of $a$.

For $a = 0$ this says that $b = 0$ if $b$ is $0$ near every maximal ideal. This is the statement that we had before.
:::

The other direction is clear, for if $b = ca$ in $R$, then $\frac b1 = \frac c1 \cdot \frac a1$ in every $R_P$. And the maximal ideals of $\mathbb{Z}$ are the $(p)$ for the prime numbers $p$. So an integer $a$ divides an integer $b$ if and only if it does so near every prime number.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To look near a prime ideal $P$, allow everything outside $P$ as a denominator. What is left is a ring with a single maximal ideal.
- These fractions keep the prime ideals inside $P$, and the quotient by $P$ keeps those that contain $P$.
- An element that is zero near a point has the value zero there. The converse can fail. If an element is zero near every maximal ideal, it is zero.
- To pass from near each point to the whole ring, collect all elements that do the work. If they form an ideal, and no maximal ideal contains it, then $1$ does the work.
- Beware of an "or". The choice may change from point to point.
:::

## Problems

:::write germs proof | Functions near a point
Let $R$ be the ring of all continuous functions $f : \mathbb{R} \to \mathbb{R}$, added and multiplied point by point. Let $P$ be the set of those with $f(0) = 0$.

(a) Show that $P$ is a maximal ideal.

(b) Show that $\frac f1 = 0$ in $R_P$ if and only if $f$ is zero on an interval $(-d, d)$ with $d > 0$.

(c) Find a function that is zero at $0$ but not near $0$, and one that is zero near $0$ but not everywhere.

(d) Is $R_P$ a domain?
+++ hint
In (b), you need a continuous function that is not zero at $0$, but is zero wherever $f$ is not.
+++ hint
In (d), think of two functions that are zero on different sides of $0$.
+++
(a) The map $f \mapsto f(0)$ is a ring homomorphism from $R$ to the field $\mathbb{R}$. It is surjective, because there are constant functions, and $P$ is its kernel. So $R/P$ is isomorphic to a field, and therefore $P$ [is maximal](/atom/ring.maximal.field).

(b) Let $\frac f1 = 0$. Then $uf = 0$ for some $u$ with $u(0) \ne 0$. As $u$ is continuous, it has no zero in some interval $(-d, d)$, and there $f$ must be zero. Conversely let $f$ be zero on $(-d, d)$. Let $u(x)$ be the larger one of $0$ and $d - |x|$. This is continuous, $u(0) = d \ne 0$, and $u$ is zero outside $(-d, d)$. So $uf = 0$.

(c) The function $x$ is zero at $0$ and nowhere else. The larger one of $0$ and $x - 1$ is zero for all $x \le 1$, but not at $2$.

(d) No. Let $f(x)$ be the larger one of $0$ and $x$, and $g(x)$ the larger one of $0$ and $-x$. Then $fg = 0$. But $f$ is not zero on any interval $(-d, d)$, since $f(\tfrac d2) \ne 0$, and in the same way $g$ is not. So by (b) $\frac f1$ and $\frac g1$ are not $0$, and their product is.
:::

:::write integers proof | A fraction near every prime
(a) Let $x$ be a rational number such that for every prime $p$ it can be written with a denominator that is not divisible by $p$. Show that $x$ is an integer, first with lowest terms, and then with the pattern of this page, by looking at all integers $n$ such that $nx$ is an integer.

(b) Let $x$ be a rational number, and let $x$ satisfy an equation $x^n + c_{n-1}x^{n-1} + \cdots + c_0 = 0$ with integers $c_i$ and $n \ge 1$. Let $p$ be a prime. Show that $x$ can be written with a denominator that is not divisible by $p$. What follows from (a), and what does this say about $\sqrt2$?
+++ hint
In (b), suppose that $x = \frac a{p^kb}$ with $k \ge 1$, where $p$ divides neither $a$ nor $b$. Multiply the equation by $(p^kb)^n$.
+++
(a) In lowest terms let $x = \frac ab$ with $b \ge 1$. If $b$ had a prime factor $p$, then $x = \frac cd$ with $p$ not dividing $d$. So $ad = bc$ would be divisible by $p$, though neither $a$ nor $d$ is. So $b = 1$.

With the pattern: the integers $n$ such that $nx$ is an integer form an ideal of $\mathbb{Z}$. It contains $0$, and if $mx$ and $nx$ are integers, so are $(m + n)x$ and $(rn)x$ for every integer $r$. For each prime $p$ it contains a number outside $(p)$, a denominator of $x$ that $p$ does not divide. So it is contained in no $(p)$. But every ideal of $\mathbb{Z}$ other than $\mathbb{Z}$ is contained in some $(p)$. So it is all of $\mathbb{Z}$. So $1 \cdot x$ is an integer.

(b) If $x = 0$, there is nothing to show. Otherwise take all factors $p$ out of the numerator and the denominator. This gives $x = \frac a{p^kb}$, where $p$ divides neither $a$ nor $b$, and the integer $k$ may be positive, negative or $0$. Suppose that $k \ge 1$. Multiplied by $(p^kb)^n$, the equation says that $a^n$ is a sum of terms $-c_ia^i(p^kb)^{n - i}$ with $i < n$. Each of them is divisible by $p$. So $p$ divides $a^n$, and then $a$, which is not so. So $k \le 0$, and $x = \frac{p^{-k}a}b$ has the denominator $b$.

By (a) such an $x$ is an integer. A rational number with $x^2 - 2 = 0$ would be an integer, but no integer $m$ has the square $2$: if $|m| \le 1$, then $m^2 \le 1$, and if $|m| \ge 2$, then $m^2 \ge 4$. So $\sqrt2$ is not rational.
:::
