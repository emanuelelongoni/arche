---
id: dev.ring.circle.sphere.one-minus-height
title: Why is factorisation unique on the sphere and not on the circle?
status: draft
commission: the reading "circle-and-sphere" of the inquiry "unique-factorisation" in docs/proposals/levels/designs/unique-factorisation.yaml (issue 1597)
mathematics: dev.ring.circle.sphere.one-minus-height/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Take polynomials with real coefficients, and look at them only on the circle $x^2 + y^2 = 1$ or only on the sphere $x^2 + y^2 + z^2 = 1$. Then

$$\begin{aligned} \text{circle:} \quad x \cdot x &= (1 - y)(1 + y) , \\ \text{sphere:} \quad x^2 + y^2 &= (1 - z)(1 + z) . \end{aligned}$$

On the circle these are [two different factorisations][^circle] of the same function. On the sphere the second line looks very similar. But it is only one factorisation: one of the function $x^2 + y^2$. And we shall see that on the sphere factorisation is always unique.

[^circle]: With $x = \cos t$ and $y = \sin t$ this is $\cos^2t = (1 - \sin t)(1 + \sin t)$. [What is a prime, and what is only irreducible?](/read/dev.ring.circle.degree.three-ways)

:::write guess line
What happens if one takes complex numbers as coefficients? Will unique factorisation be more frequent or less? One line for the circle and one for the sphere.
:::

## Two rings, or four

Let $K$ be the field of the real or of the complex numbers. We calculate with polynomials in $x$ and $y$ with coefficients in $K$, and put $x^2 + y^2 = 1$: two polynomials count as equal if their difference is a multiple of $x^2 + y^2 - 1$. For real polynomials this means [that they have the same values on the circle][^values]. This ring is the *circle over $K$*. For the *sphere over $K$* we take $x$, $y$, $z$ and $x^2 + y^2 + z^2 = 1$.

[^values]: On the sphere, too. Divide the difference of two polynomials with the same values by $z^2 + x^2 + y^2 - 1$, as polynomials in $z$. The remainder is $A + zB$ with polynomials $A$ and $B$ in $x$ and $y$. For $x^2 + y^2 < 1$ it is $0$ at two different values of $z$, so $A$ and $B$ are $0$ at all these $(x, y)$, and they are [the polynomial $0$](/read/dev.ring.poly.grid.put-in-numbers). On the circle one does the same with $y$.

So there are four rings, and we want to fill [this table][^table].

[^table]: ![table]
  In which of the four rings is factorisation unique? So far we know one entry.

Splitting stops in all four. For the circle over the real numbers [the degree shows this](/read/dev.ring.circle.degree.three-ways). On the sphere the degree of an element other than $0$ is the smallest degree of a polynomial that represents it.

*On the sphere a product of two elements other than $0$ is not $0$, and the degrees add.* We only say where this comes from. If the product were $0$ or had a smaller degree, the product of the highest parts of the factors would be a multiple of $x^2 + y^2 + z^2$. But this polynomial [is irreducible, also with complex coefficients][^rank]. So it would divide one of the two highest parts, and then this factor could be represented with a smaller degree.

[^rank]: Suppose that it were a product of two linear forms $\ell$ and $m$. Then $\ell = m = 0$ would have a solution $(a, b, c) \ne (0, 0, 0)$. There all three partial derivatives of the product $\ell m$ would be $0$. But those of $x^2 + y^2 + z^2$ are $2x$, $2y$, $2z$.

So on the sphere, over both fields, the units are the constants other than $0$, and elements of degree $1$ are irreducible.

## Is one minus the height prime?

At the highest point of the sphere $z = 1$. So $1 - z$ is zero there. Is it a prime element?

An element $p$, neither $0$ nor a unit, is prime exactly if [the ring becomes an integral domain][^quotient] when one puts $p = 0$.

[^quotient]: To put $p = 0$ means to take the remainders modulo the ideal $(p)$. If a product is $0$ there, $p$ divides the product, and it should divide a factor. [Which maps leave a quotient, and which ideals does it have?](/read/dev.ring.quotient.kill.maps-out)

:::pause
Put $z = 1$ in the ring of the sphere over the real numbers. Which ring do you get? Is it an integral domain? What if the coefficients are complex? What do you get on the circle for $y = 1$?
+++
From $x^2 + y^2 + z^2 = 1$ follows $x^2 + y^2 = 0$. So we get the polynomials in $x$ and $y$, with $x^2 + y^2 = 0$.

With real coefficients $x^2 + y^2$ is irreducible, so it divides a product only if it divides a factor. So this is an integral domain, and $1 - z$ is prime.

With complex coefficients $(x + iy)(x - iy) = 0$, and neither factor is $0$. So $1 - z$ is not prime.

On the circle we get $x^2 = 0$, and $x$ is not $0$. So $1 - y$ is not prime, over both fields.
:::

One can see the difference between the two fields. Over the complex numbers $1 - z$ vanishes not at one point of the sphere but on [two lines][^lines], $x = iy$ and $x = -iy$ at the height $z = 1$. On the real sphere there are no lines. Only the point is left where the two lines meet.

::live ring-circle/own-height

[^lines]: These lines lie completely on the complex sphere, because $x^2 + y^2 = 0$ and $z = 1$ give $x^2 + y^2 + z^2 = 1$.

## A prime denominator repairs nothing

In the last reading we [admitted a denominator to repair a ring][^cut]. Now we use the same idea in the other direction: we admit a denominator to *examine* a ring.

[^cut]: [Can unique factorisation be repaired by admitting denominators?](/read/dev.ring.circle.cut.one-point-removed) $R[\tfrac1p]$ consists of all $\tfrac a{p^k}$ with $a$ in $R$ and $k \ge 0$.

:::atom ring.factors.nagata | Inverting prime elements repairs nothing
Let $R$ be an integral domain in which every element, other than $0$ and the units, is a product of irreducible elements. Let $p$ be a prime element of $R$. If factorisation in $R[\tfrac1p]$ is unique, it is unique in $R$, too.
:::

So one may admit $\tfrac1p$, and the answer in the simpler ring is also the answer for $R$.

It is enough to show that every irreducible element $a$ of $R$ is prime. If $p$ divides $a$, then $a$ is a unit times $p$, so it is prime. So let $p$ not divide $a$.

:::pause
Let $a$ divide $b$ in $R[\tfrac1p]$, where $b$ is in $R$. Show that $a$ divides $b$ already in $R$.
+++
In $R$ we have $p^mb = ac$ for some $m \ge 0$ and some $c$. If $m \ge 1$, then $p$ divides $ac$. It is prime and does not divide $a$, so it divides $c$, and we can cancel $p$ on both sides. After $m$ steps $b = ac'$ with $c'$ in $R$.
:::

:::pause
Show that $a$ is still irreducible in $R[\tfrac1p]$. *Hint:* write a factorisation as $p^ka = bc$ with $b$ and $c$ in $R$.
+++
$a$ is not a unit in $R[\tfrac1p]$, since otherwise it would divide $1$ there, and so in $R$.

Let $a = \tfrac b{p^m} \cdot \tfrac c{p^n}$. Then $p^{m + n}a = bc$. If $m + n \ge 1$, the prime element $p$ divides $b$ or $c$, and we cancel it on both sides. After $m + n$ steps $a = b'c'$ in $R$, where $b$ is $b'$ times a power of $p$ and $c$ is $c'$ times a power of $p$. As $a$ is irreducible, $b'$ or $c'$ is a unit in $R$. Powers of $p$ are units in $R[\tfrac1p]$. So $\tfrac b{p^m}$ or $\tfrac c{p^n}$ is a unit there.
:::

Now we go up and come down again. Let $a$ divide $bc$ in $R$. In $R[\tfrac1p]$ factorisation is unique, so the irreducible element $a$ is prime there, and it divides $b$ or $c$ there. By the first step it divides $b$ or $c$ in $R$. So $a$ is prime in $R$.

*The first step brings divisibility back from the fractions, and the second keeps $a$ irreducible. Each of them needs that $p$ is prime.* The first can hold and the second fail. Among the numbers $a + bw$ with $w^2 = -5$ the number $2$ is irreducible and not prime. If $3$ divides a number $b$ of this ring after one has admitted $\tfrac12$, then $3$ divides some $4^mb$, and so also $b = 4^mb - (4^m - 1)b$. And $3$ is irreducible, but [$3 = \tfrac12(1 + w)(1 - w)$ can be split with $\tfrac12$](/read/dev.ring.circle.cut.one-point-removed).

This also explains something about the circle. Over the real numbers the denominator $1 - y$ does repair the ring. So $1 - y$ cannot be [a product of prime elements][^product].

[^product]: The theorem also holds for a product $f$ of prime elements in the place of $p$. The proof is the same: in $f^mb = ac$ one cancels the prime factors of $f^m$ one after another. If one of them divides $a$, then $a$ is a unit times this prime element, so $a$ is prime anyway.

::drills prime

## The sphere without its highest point

Let $R$ be the sphere over the real numbers, and $p = 1 - z$. We project from the highest point to the plane at the height $0$. The point $(x, y, z)$ goes to $(u, v)$ with

$$u = \frac x{1 - z} , \qquad v = \frac y{1 - z} .$$

:::pause
Calculate $1 + u^2 + v^2$. Then write $z$, $x$ and $y$ with $u$ and $v$.
+++
$$\begin{aligned} u^2 + v^2 &= \frac{x^2 + y^2}{(1 - z)^2} = \frac{1 - z^2}{(1 - z)^2} \\ &= \frac{1 + z}{1 - z} , \end{aligned}$$
so $1 + u^2 + v^2 = \tfrac2{1 - z}$. Hence $1 - z = \tfrac2{1 + u^2 + v^2}$, and $x = u(1 - z)$ and $y = v(1 - z)$.
:::

So $R[\tfrac1{1 - z}]$ consists of all fractions

$$\frac{F(u, v)}{(1 + u^2 + v^2)^k}$$

with a real polynomial $F$ and $k \ge 0$. And $u$ and $v$ are like free letters: every pair of real numbers is the image of a point of the sphere, so a polynomial in $u$ and $v$ that is $0$ in this ring is $0$ at all pairs, and it is [the polynomial $0$](/read/dev.ring.poly.grid.put-in-numbers).

[Polynomials in two letters over a field factor in only one way](/read/dev.ring.content.inheritance.two-kinds). Does this remain true if one admits the denominator $1 + u^2 + v^2$?

:::pause
Let $A$ be an integral domain with unique factorisation and $f \ne 0$. Show that $A[\tfrac1f]$ has unique factorisation. *Hint:* [it is enough to find a prime element in every prime ideal other than $\{0\}$][^kaplansky].
+++
Let $Q \ne \{0\}$ be a prime ideal of $A[\tfrac1f]$, and let $P$ be the set of the elements of $A$ in $Q$. It is a prime ideal of $A$ and not $\{0\}$: with $\tfrac a{f^k}$ also $a$ is in $Q$. So $P$ contains a prime element $q$ of $A$.

It remains prime in $A[\tfrac1f]$. It is no unit, because it lies in $Q$. If $q$ divides a product there, then $f^kab = qc$ in $A$ for some $k$, where $a$ and $b$ are the numerators. $q$ does not divide $f$, since otherwise it would be a unit in $A[\tfrac1f]$. So it divides $a$ or $b$.
:::

[^kaplansky]: [Is it enough to look at the prime ideals?](/read/dev.ring.gcd.prime-criterion.worst-exception)

So $R[\tfrac1{1 - z}]$ has unique factorisation, and $1 - z$ is prime in $R$, and splitting stops in $R$. *By the theorem, factorisation on the real sphere is unique.*

:::recall guess
Compare with your guess. It was about complex coefficients, which come next.
:::

## Exchanged roles

Now we fill the lower line of the table, with complex coefficients.

:::pause
On the circle over the complex numbers put $s = x + iy$. Show that $s$ is a unit, and write $x$ and $y$ with $s$ and $\tfrac1s$. Which ring is this?
+++
$(x + iy)(x - iy) = x^2 + y^2 = 1$, so $\tfrac1s = x - iy$. Hence $x = \tfrac12\bigl(s + \tfrac1s\bigr)$ and $y = \tfrac1{2i}\bigl(s - \tfrac1s\bigr)$.

So every element is a polynomial in $s$, divided by a power of $s$. And $s$ is like a free letter: [different fractions of this kind are different elements][^laurent]. The polynomials in one letter over a field factor in only one way, and so do these fractions.
:::

[^laurent]: Take a free letter $S$ and put $X = \tfrac12\bigl(S + \tfrac1S\bigr)$ and $Y = \tfrac1{2i}\bigl(S - \tfrac1S\bigr)$. Then $X^2 + Y^2 = 1$ and $X + iY = S$. So $x \mapsto X$, $y \mapsto Y$ is a map from the ring of the circle to the fractions in $S$, and it takes $s$ to $S$.

What has become of the two factorisations of $x^2$? One finds

$$\begin{aligned} x &= \tfrac1{2s}(s - i)(s + i) , \\ 1 - y &= \tfrac i{2s}(s - i)^2 , \\ 1 + y &= -\tfrac i{2s}(s + i)^2 . \end{aligned}$$

So both sides fall apart into the same pieces. $\tfrac1{2s}$ and $\pm\tfrac i{2s}$ are units.

:::pause
And the sphere over the complex numbers? Find an element with two different factorisations.
+++
$$\begin{aligned} x^2 + y^2 &= (x + iy)(x - iy) , \\ x^2 + y^2 &= (1 - z)(1 + z) . \end{aligned}$$
All four factors have degree $1$, so they are irreducible. The units are the constants other than $0$, and no two of the four factors are proportional. So these are two different factorisations.
:::

:::atom ring.circle.sphere | Circle and sphere behave in opposite ways
Over the real numbers factorisation is unique on the sphere and not on the circle. Over the complex numbers it is unique on the circle and not on the sphere.
:::

So more numbers as coefficients can help, and they can also do harm. On the circle they split the factors so far that the different factorisations become equal. On the real sphere $(1 - z)(1 + z)$ is the only factorisation of $x^2 + y^2$. Complex numbers add a second one, $(x + iy)(x - iy)$.

::drills table

:::write whole-proof proof | Back from the fractions, from memory
Let $R$ be an integral domain in which every element, other than $0$ and the units, is a product of irreducible elements. Let $p$ be a prime element, and let factorisation in $R[\tfrac1p]$ be unique. Let $a$ be an irreducible element of $R$ that $p$ does not divide. Prove that $a$ is prime in $R$. You may use that $a$ is also irreducible in $R[\tfrac1p]$.
+++ hint
First show: if $a$ divides an element $b$ of $R$ in $R[\tfrac1p]$, it divides $b$ in $R$.
+++
Let $b$ be in $R$, and let $a$ divide $b$ in $R[\tfrac1p]$. Then $p^mb = ac$ with $c$ in $R$ and $m \ge 0$. If $m \ge 1$, the prime element $p$ divides $ac$ and not $a$, so $c = pc_1$, and $p^{m - 1}b = ac_1$. After $m$ steps $a$ divides $b$ in $R$.

Now let $a$ divide $bc$ with $b$ and $c$ in $R$. In $R[\tfrac1p]$ factorisation is unique, so irreducible elements are prime there. So $a$ divides $b$ or $c$ in $R[\tfrac1p]$, and by the first part in $R$. And $a$ is neither $0$ nor a unit in $R$, as it is irreducible. So it is prime.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To see whether an element, neither $0$ nor a unit, is prime, put it equal to $0$ and ask whether an integral domain remains.
- If splitting always stops, one may admit $\tfrac1p$ for a prime element $p$: if factorisation is unique after that, it was unique before.
- If $\tfrac1f$ repairs a ring in which splitting always stops, $f$ is not a product of a unit and prime elements.
- Over the real numbers the sphere has unique factorisation and the circle has not. Over the complex numbers it is the other way round.
:::

## Problems

:::write cooling-tower proof | Lines on a cooling tower
Many cooling towers have nearly the shape of the surface $x^2 + y^2 - z^2 = 1$. Let $R$ be the ring of the real polynomials in $x$, $y$, $z$, where one puts $x^2 + y^2 - z^2 = 1$.

(a) Show that the line of all points $(t, 1, t)$ with a real number $t$ lies on the surface. Find a second line on the surface through the point $(0, 1, 0)$. Then find two lines through each other point $(\cos\varphi, \sin\varphi, 0)$.

(b) Put $1 - y = 0$ in $R$. Is $1 - y$ prime?

(c) You may use that in $R$ degrees add, as on the sphere. Show that factorisation in $R$ is not unique.

(d) What does the real sphere not have, that the cooling tower and the complex sphere have?
+++ hint
In (a) use that the surface does not change if one turns it around its axis.
+++ hint
In (c) bring $y^2$ to the other side.
+++
(a) $t^2 + 1 - t^2 = 1$. The second line consists of the points $(t, 1, -t)$. The surface contains with $(x, y, z)$ every point that arises by turning around the $z$-axis. Turning $(0, 1, 0)$ to $(\cos\varphi, \sin\varphi, 0)$ gives the lines of all points $(\cos\varphi + t\sin\varphi, \sin\varphi - t\cos\varphi, \pm t)$. Indeed the sum of the squares of the first two coordinates is $1 + t^2$.

(b) For $y = 1$ we get $x^2 - z^2 = 0$, so $(x - z)(x + z) = 0$. Neither factor is $0$ in the ring of the polynomials in $x$ and $z$ with $x^2 = z^2$. So $1 - y$ is not prime.

(c) $(x - z)(x + z) = x^2 - z^2 = (1 - y)(1 + y)$. All four factors have degree $1$. As degrees add, the units have degree $0$, so they are constants, and elements of degree $1$ are irreducible. No two of the factors are proportional. So these are two different factorisations.

(d) Lines. On the tower $1 - y$ vanishes on two lines that cross. On one of them the factor $x - z$ is $0$, and on the other the factor $x + z$. On the real sphere $1 - z$ vanishes only at one point.
:::
