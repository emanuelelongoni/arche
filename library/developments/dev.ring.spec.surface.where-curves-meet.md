---
id: dev.ring.spec.surface.where-curves-meet
title: What does the space of the polynomials with whole coefficients look like?
status: draft
commission: the reading "what-shape-has-z-x" of the inquiry "spectrum" in docs/proposals/levels/designs/spectrum.yaml (issue 1632)
mathematics: dev.ring.spec.surface.where-curves-meet/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

The polynomials $X^2 + 1$ and $X - 7$ have no common root, neither among the real numbers nor among the complex ones. The root of the second is $7$, and $7^2 + 1 = 50$.

But $50$ is $0$ modulo $2$ and modulo $5$. So modulo $2$ the number $7$ is a root of both polynomials, and modulo $5$ it is as well. For every other prime number it is not.

Let us call the set of all [points][^points] at which a polynomial is zero its *curve*. The curves of $X^2 + 1$ and $X - 7$ meet in two points, one over $2$ and one over $5$. The curves of $X^2 + 1$ and $X - 5$ meet over $2$ and over $13$, because $5^2 + 1 = 26$.

[^points]: The points of a commutative ring are its prime ideals. An element is zero at the points that contain it. Here the ring is $\mathbb Z[X]$, and the point over $5$ consists of all $h$ with $h(7)$ divisible by $5$. [What is the value of a ring element at a point?](/read/dev.ring.points.first.what-is-a-value)

:::write guess line
The polynomials $X^2 + 1$ and $X^2 - 6$ differ by $7$. Over which prime numbers do their curves meet? And at which remainder $X$? Try it, and guess what the answer means.
:::

## A line over each prime number

A drawing needs a floor. The inclusion of $\mathbb Z$ in $\mathbb Z[X]$ gives a map of the points, from the points of $\mathbb Z[X]$ to those of $\mathbb Z$. We know how to find [the points over a given one][^over]. Over $(p)$ we calculate modulo $p$, and we find the points of $\mathbb F_p[X]$. Here $\mathbb F_p$ is the field of the remainders modulo $p$. Over $\lbrace 0 \rbrace$ we make all integers other than $0$ invertible, and we find the points of $\mathbb Q[X]$.

[^over]: They are the points of one ring. In it the elements of the given prime ideal have become zero, and the others invertible. [What does a map of rings do to the points?](/read/dev.ring.spec.map.make-twelve-zero)

In $\mathbb F_5[X]$ there are the points at which $X$ is $0, 1, 2, 3$ or $4$. We write $(5, X - 2)$ for the point at which $5$ and $X - 2$ are zero. So over $5$ there are at least these five points, and we draw them on a vertical line.

:::pause
Draw the lines over $2$, $3$, $5$ and $7$ with their remainders. Mark the curves of $X$, $X - 5$, $X - 7$ and $X^2 + 1$. Where do two of them meet?
+++
Over $2$ the last three all go through $X = 1$, and $X$ goes through $0$.

Over $3$ the first three go through $0$, $2$ and $1$, and $X^2 + 1$ goes through no remainder at all.

Over $5$ the curves of $X$ and $X - 5$ meet at $0$. The curves of $X - 7$ and $X^2 + 1$ meet at $2$, and $X^2 + 1$ goes through $3$ too.

Over $7$ the curves of $X$ and $X - 7$ meet at $0$, and $X^2 + 1$ goes through no remainder.
:::

So we can [begin to draw][^surface]. Two of the points in the drawing still need an explanation.

[^surface]: ![surface]
  The remainders over $2, 3, 5, 7, 13$, and four curves. Where two or more of them meet, there is a ring. The two thick points are not remainders. The order of the remainders has no meaning, and curves that cross between two lines do not meet there.

## A point that is no remainder

What does the curve of $X^2 + 1$ do over $3$ and over $7$? Is there a hole?

Compare it with the curve of $X^2 - 6$. If both polynomials are zero at a point, then their difference $7$ is zero there. So the point lies over $7$. But modulo $7$ no square is $-1$, and no remainder is a root. One could think that the curves do not meet.

But the two polynomials are *equal* modulo $7$. So over $7$ the two curves have the same points. If there were none, then $X^2 + 1$ would be zero at no point of $\mathbb F_7[X]$, and it would be a unit. It is not, since it has the degree $2$. So there is a point after all.

It is easy to find. Modulo $7$ the polynomial $X^2 + 1$ is irreducible, and [an irreducible polynomial over a field gives a new field][^adjoin]. Here it has $49$ elements, the numbers $x + yi$ with remainders $x, y$ modulo $7$. The polynomials that become $0$ in this field are the elements of a prime ideal. We write $(7, X^2 + 1)$ for it.

[^adjoin]: One calculates with polynomials and sets the irreducible one to zero. If it has the degree $d$ and the field has $p$ elements, there are $p^d$ classes. [How does one adjoin a root?](/read/dev.ring.quotient.kill.adjoin-root)

At this point $X$ has a value, namely $i$. It is not in $\mathbb F_7$. The number $-i$ is a root too, and it gives the same point, because a polynomial with coefficients in $\mathbb F_7$ is zero at $i$ exactly if it is zero at $-i$. *The point is a pair of conjugate roots, seen as one.* The same happens over the real numbers, where $X^2 + 1$ stands for the pair $\pm i$.

:::recall guess
The two curves meet over $7$ and nowhere else, in one point. No remainder belongs to it.
:::

## All points

Now we can make a complete list. We go through it line by line.

*Over a prime number $p$.* In $\mathbb F_p[X]$ [every ideal has one generator][^one]. The prime ideals are $\lbrace 0 \rbrace$ and the ideals of the irreducible polynomials, and we may choose these with the leading coefficient $1$. In $\mathbb Z[X]$ this gives the point $(p)$ and the points $(p, f)$, where $f$ is irreducible modulo $p$.

[^one]: Because one can divide with remainder. An element of least degree in the ideal, other than $0$, is a generator. [Must one be able to divide in order to have one generator?](/read/dev.ring.euclid.nineteen-principal.double-the-quotient)

*Over $\lbrace 0 \rbrace$.* The prime ideals of $\mathbb Q[X]$ are $\lbrace 0 \rbrace$ and the ideals of the irreducible polynomials. We multiply such a polynomial by a number and get an $f$ with whole coefficients that have no common divisor except $1$ and $-1$.

:::pause
Which elements of $\mathbb Z[X]$ belong to this point? A polynomial $g$ with whole coefficients belongs to it if $g = fh$ with an $h$ in $\mathbb Q[X]$. Does $h$ have whole coefficients?
+++
Yes. This is [Gauss's lemma][^gauss]: if the coefficients of $f$ have no common divisor and $fh$ has whole coefficients, then so does $h$. So the point consists of the multiples of $f$ in $\mathbb Z[X]$, and we may write $(f)$.
:::

[^gauss]: [Can fractions help to factor an integer polynomial?](/read/dev.ring.content.descend.hidden-six)

:::atom ring.primary.eg-integer-polynomials | The four kinds of points
The prime ideals of $\mathbb Z[X]$ are the following, and no others.

- $\lbrace 0 \rbrace$.
- $(p)$ for a prime number $p$.
- $(f)$ for a polynomial $f$ of positive degree that is irreducible over $\mathbb Q$ and whose coefficients have no common divisor except $\pm1$.
- $(p, f)$ for a prime number $p$ and a polynomial $f$ with leading coefficient $1$ that is irreducible modulo $p$.
:::

What does each of them look like? The points $(p, f)$ are closed. The quotient is a field with $p^d$ elements, where $d$ is the degree of $f$. So the ideal is maximal, and no other point touches it.

The point $(p)$ is touched by all points at which $p$ is zero. *It stands for the whole line over $p$.* In the same way $(f)$ stands for a whole curve, and $\lbrace 0 \rbrace$ for the whole sheet. The chain

$$\lbrace 0 \rbrace \subset (X) \subset (2, X)$$

goes [from the sheet to a curve to a point on it](/atom/ring.spec.indeterminate). That is why one may call this space a surface.

:::pause
Must a curve meet the line over every prime number? Try $2X + 1$.
+++
Modulo $2$ the polynomial $2X + 1$ is $1$, and it is zero nowhere. So this curve misses the line over $2$. Over every odd prime number it goes through one point.
:::

In general let $f$ have a positive degree. If $p$ does not divide the leading coefficient, then $f$ modulo $p$ has the same degree, and it has an irreducible factor. So the curve meets the line over $p$. Therefore it meets all lines but finitely many, and the point $(f)$ is not closed.

::drills kinds

## Where two curves meet

Let us look for the common points of two curves in general. In the first example $7^2 + 1 = 50$ decided. The number $50$ is a combination of the two polynomials:

$$50 = (X^2 + 1) - (X + 7)(X - 7) .$$

At a common point both polynomials are zero, and so is $50$. *An integer that is a combination of the two polynomials tells over which prime numbers one has to look.*

Is there always such an integer, other than $0$? Let $f$ and $g$ have no common divisor in $\mathbb Z[X]$ except $1$ and $-1$. By Gauss's lemma they have no common divisor of positive degree in $\mathbb Q[X]$ either. There every ideal has one generator, so there are $u, v$ in $\mathbb Q[X]$ with $uf + vg = 1$. Multiply by a common denominator $m$ of all coefficients of $u$ and $v$. This gives

$$Uf + Vg = m , \qquad U, V \in \mathbb Z[X], \quad m \ge 1 .$$

So a common point lies over one of the finitely many prime divisors $p$ of $m$. On this line at least one of $f$ and $g$ is not $0$ modulo $p$, and it has only finitely many irreducible factors there. So there are finitely many common points.

:::atom ring.spec.curves-meet | Where two curves meet
Let $f$ and $g$ be polynomials with whole coefficients.

(a) Let $a$ be an integer with $f(a) \ne 0$. The curves of $f$ and $X - a$ meet exactly at the points $(p, X - a)$ for the prime divisors $p$ of $f(a)$.

(b) If $f$ and $g$ have no common divisor in $\mathbb Z[X]$ except $1$ and $-1$, then their curves have only finitely many points in common.
:::

For (a) make $X - a$ zero. Then $X$ is the integer $a$, and we are left with $\mathbb Z$. So the curve of $X - a$ is a copy of the space of $\mathbb Z$, and on it $f$ is the number $f(a)$.

:::pause no
The combination $(2X + 3) - (2X + 1) = 2$ gives $m = 2$. Do the curves of $2X + 1$ and $2X + 3$ meet over $2$?
+++
No. Modulo $2$ both polynomials are $1$. So they do not meet at all. The prime divisors of $m$ are only candidates, and one has to test them.
:::

One thing is missing in the picture. The number $50 = 2 \cdot 5 \cdot 5$ contains $5$ twice, but there is only one common point over $5$. The exponent has a meaning too. It says how closely the curves meet there. Look at the numbers

$$\begin{aligned} 2^2 + 1 &= 5, & 7^2 + 1 &= 2 \cdot 5^2, \\ 57^2 + 1 &= 2 \cdot 5^3 \cdot 13, & 182^2 + 1 &= 5^4 \cdot 53 . \end{aligned}$$

The lines $X - 2$, $X - 7$, $X - 57$ and $X - 182$ all meet the curve $X^2 + 1$ at the same point over $5$, each more closely than the one before.

::drills meet

::live ring-spec/own-curve

:::write whole-proof proof | Finitely many common points, from memory
Let $f$ and $g$ be polynomials with whole coefficients that have no common divisor of positive degree in $\mathbb Q[X]$, and suppose that no prime number divides all coefficients of both. Prove that only finitely many prime ideals of $\mathbb Z[X]$ contain $f$ and $g$. You may use that in $K[X]$, for a field $K$, every ideal has one generator.
+++ hint
Find an integer $m \ge 1$ in the ideal of $f$ and $g$.
+++ hint
The prime ideals that contain $p$ are those of $\mathbb F_p[X]$.
+++
The ideal of $f$ and $g$ in $\mathbb Q[X]$ has one generator. It divides both, so it is a constant other than $0$. (It is not $0$, for otherwise $f = g = 0$, and $X$ would divide both.) Hence $uf + vg = 1$ with $u, v \in \mathbb Q[X]$. Multiplying by a common denominator we get $Uf + Vg = m$ with $U, V \in \mathbb Z[X]$ and an integer $m \ge 1$.

A prime ideal that contains $f$ and $g$ contains $m$. It does not contain $1$, so it contains a prime divisor $p$ of $m$. There are finitely many of these. Fix one of them. The prime ideals that contain $p$ belong to the prime ideals of $\mathbb F_p[X]$. Modulo $p$ one of $f$ and $g$ is not $0$, let us say $f$. A prime ideal of $\mathbb F_p[X]$ that contains $f$ is not $\lbrace 0 \rbrace$, so it is generated by an irreducible polynomial that divides $f$. Up to constant factors there are only finitely many.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- The space of $\mathbb Z[X]$ is drawn over the line of prime numbers. Over $p$ lie the points of $\mathbb F_p[X]$, and over $\lbrace 0 \rbrace$ those of $\mathbb Q[X]$.
- There are points that are no remainders. Their fields have $p^d$ elements, and each stands for a set of conjugate roots.
- To find common points of two curves, look for an integer other than $0$ in the ideal of the two polynomials. Then test its prime divisors.
- Polynomials without a common complex root may still have a common zero modulo a prime number.
:::

## Problems

::problem x.ring.spec.meeting
