---
id: dev.ring.euclid.nineteen-principal.double-the-quotient
title: Must one be able to divide in order to have one generator?
status: draft
commission: the reading "how-division-with-remainder-make" of the inquiry "unique-factorisation" in docs/proposals/levels/designs/unique-factorisation.yaml (issue 1597)
mathematics: dev.ring.euclid.nineteen-principal.double-the-quotient/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

Let $\theta = \tfrac12(1 + \sqrt{-19})$. It satisfies [$\theta^2 = \theta - 5$][^half]. Let $R$ be the ring of all numbers $a + b\theta$ with integers $a$ and $b$.

:::aloud
$\theta$ | theta
$\sqrt{-19}$ | the square root of minus nineteen
:::

[^half]: That is why the half is allowed: $\theta$ is a zero of a polynomial with integer coefficients and leading coefficient $1$. [Which numbers deserve to be called whole?](/read/dev.nt.whole.powers.which-numbers-are-whole)

Try to divide $\theta$ by $2$ with a remainder in $R$. Every remainder $\theta - 2q$ has an absolute value greater than $2$. So no remainder is smaller than the divisor.

But if one may also multiply $\theta$ by something, one gets down to $1$ in one step:

$$(1 - \theta) \cdot \theta - 2 \cdot 2 = \theta - \theta^2 - 4 = 1 .$$

:::write guess line
[Division with remainder][^div] is the usual reason why every ideal has one generator. In $R$ this division fails. Does every ideal of $R$ still have one generator? One line.
:::

[^div]: An ideal is a set of elements that contains $0$, all sums of its elements and all their multiples. It has *one generator* $a$ if it consists of the multiples of $a$. If every ideal of an integral domain has one generator, then [factorisation is unique](/read/dev.ring.factors.pid-unique.two-halves), up to order and units.

## What division is good for

We need a *size*: for each element other than $0$ one of the numbers $0, 1, 2, \dots$. For the integers one takes the absolute value, and for polynomials over a field the degree. *Division with remainder* means: for all $b$ and all $a \ne 0$ there is a $q$ such that $b - qa$ is $0$ or has a smaller size than $a$.

:::pause
Let $I \ne \{0\}$ be an ideal in a ring with such a division. Which element of $I$ generates it? Why?
+++
Take an element $a \ne 0$ of $I$ of smallest size. If $b$ is in $I$, then $b - qa$ is in $I$ for every $q$. Choose $q$ such that it is $0$ or smaller than $a$. It cannot be smaller, so $b = qa$.
:::

:::atom ring.euclid.generator | An element of smallest size generates the ideal
In an integral domain with division with remainder every ideal has one generator.
:::

For the size in $R$ let us take the square of the absolute value, because it is a whole number:

$$\begin{aligned} N(a + b\theta) &= \lvert a + b\theta \rvert^2 \\ &= a^2 + ab + 5b^2 \\ &= \bigl(a + \tfrac b2\bigr)^2 + \tfrac{19}4b^2 . \end{aligned}$$

We call it the *norm*. As absolute values multiply, $N(xy) = N(x)N(y)$.

:::pause
Which norms less than $5$ occur in $R$? Which elements of $R$ have an inverse in $R$? Why are $2$ and $3$ irreducible, that is, not products of two elements without inverse?
+++
If $b \ne 0$, then $N(a + b\theta) \ge \tfrac{19}4$, so it is at least $5$. If $b = 0$, it is $a^2$. So the norms less than $5$ are $0$, $1$ and $4$, and the norm $1$ belongs only to $1$ and $-1$.

If $xy = 1$, then $N(x)N(y) = 1$, so $x = \pm1$. These are the only units. If $2 = xy$ or $3 = xy$, and neither factor is a unit, then $N(x)N(y)$ is $4$ or $9$, and both factors have the norm $2$ or both have the norm $3$. These norms do not occur.
:::

Now the claim about $\theta$ and $2$ is clear. A remainder $\theta - 2q$ is $c + d\theta$ with an odd $d$, so its norm is at least $5$, and $2$ has the norm $4$.

## Perhaps the size was badly chosen

The norm does not give a division. But there are many other sizes. One could give each element some whole number, as wild as one likes. Can one of them work?

Suppose that $R$ has a division for some size. Among the elements that are neither $0$ nor $\pm1$, let $z$ be one of smallest size.

:::pause
What are the possible remainders on division by $z$? Divide $2$ by $z$, and find out what $z$ can be. Then divide $\theta$ by $z$.
+++
A remainder is $0$ or smaller than $z$. The only elements smaller than $z$ can be $1$ and $-1$. So the remainder is $0$, $1$ or $-1$.

Hence $z$ divides $2$, $1$ or $3$. It does not divide $1$, since it is no unit. As $2$ and $3$ are irreducible, $z$ is $\pm2$ or $\pm3$.

In the same way $z$ divides $\theta$, $\theta - 1$ or $\theta + 1$. Their norms are $5$, $5$ and $7$. But the norm of $z$ is $4$ or $9$, and it would have to divide one of these. So there is no such $z$.
:::

:::atom ring.euclid.nineteen-obstruction | No size gives a division
There is no size with the values $0, 1, 2, \dots$ for which $R$ has division with remainder and for which the size of $ab$ is at least the size of $a$, for all $a, b \ne 0$.
:::

The last condition stands here because many books demand it. We did not need it. So the statement is true without it as well.

## What the proof really needs

So there is no division in $R$. Is there still one generator for each ideal? Look at the proof again. It took an element $a$ of smallest size and an element $b$ of the ideal that is not a multiple of $a$. Then it found something smaller in the ideal. It took $b - qa$. But an ideal contains more: all $ax + by$.

:::pause
Formulate a weaker condition on the size for which the proof still works.
+++
If $a \ne 0$ does not divide $b$, then there are $x$ and $y$ such that $ax + by$ is not $0$ and is smaller than $a$. In the proof $ax + by$ lies in the ideal. This contradicts the choice of $a$, so $a$ divides every $b$ in the ideal.
:::

This condition is not only weaker. It is exactly what is needed.

:::atom ring.euclid.almost-iff-principal | Combinations instead of remainders
In an integral domain every ideal has one generator if and only if there is a size with the following property: if $a \ne 0$ does not divide $b$, then some $ax + by$ is not $0$ and has a smaller size than $a$. One can then choose the size such that $ab$ is never smaller than $a$, for $a, b \ne 0$.
:::

:::pause
Prove the other direction. Let every ideal have one generator. Then every element other than $0$ is a product of irreducible elements and a unit. The irreducible factors are determined up to order and units, so their number is determined. Which size could one take? *Hint:* the ideal of all $ax + by$ has a generator $c$. Compare $c$ and $a$.
+++
Take as the size of $a \ne 0$ the number of its irreducible factors, each counted as often as it occurs. Units have the size $0$, and a multiple is never smaller than the element itself.

Let $a$ not divide $b$, and let $c = ax + by$ generate the ideal of all such combinations. It is not $0$, because the ideal contains $a$. As $a$ lies in the ideal, $a = cu$. If $u$ were a unit, then $a$ would divide $c$, and $c$ divides $b$, so $a$ would divide $b$. So $u$ has at least one irreducible factor, and $c$ has fewer than $a$.
:::

::drills sizes

## Double the quotient

Now we test the condition in $R$ with the norm. Let $a \ne 0$ and $b$ be in $R$, and let $a$ not divide $b$. Consider the complex number $\tfrac ba$. If it has a distance less than $1$ from some $q$ in $R$, then $b - qa = \bigl(\tfrac ba - q\bigr)a$ is smaller than $a$, and not $0$. This is ordinary division.

[The discs of radius $1$ around the points of $R$ do not cover the plane][^discs]. The rows of the grid have the distance $\tfrac12\sqrt{19}$, about $2.18$, and halfway between two rows there are gaps. There lies $\tfrac\theta2$.

[^discs]: ![discs]
  The numbers $a + b\theta$ in the plane, with discs of radius $1$. The dark point in a gap is $\tfrac\theta2$. Doubled it becomes $\theta$, a point of the grid.

If $\tfrac ba$ lies in a gap, then *double it*.

:::pause
Let $z$ be a complex number that lies in no open disc. After moving it by an element of $R$ we may take $z = r + s \cdot \tfrac12\sqrt{-19}$ with $\lvert r \rvert \le \tfrac12$ and $\lvert s \rvert \le \tfrac12$. Show that $\lvert s \rvert > 0.39$. In which row does $2z$ almost lie?
+++
$z$ lies in no disc, so $r^2 + \tfrac{19}4s^2 \ge 1$. As $r^2 \le \tfrac14$, we get $\tfrac{19}4s^2 \ge \tfrac34$ and $s^2 \ge \tfrac3{19}$. This is more than $0.39^2 = 0.1521$.

So $\lvert 2s \rvert$ lies between $0.78$ and $1$. The row through $\theta$ belongs to $s = 1$, and the row through $-\theta$ to $s = -1$. So $2z$ is close to one of these two rows.
:::

In this row the points of $R$ have the distance $1$ from each other. So there is a $\delta$ in $R$ whose horizontal distance from $2z$ is at most $\tfrac12$, and whose vertical distance is less than $0.22 \cdot \tfrac12\sqrt{19}$. So

$$\begin{aligned} \lvert 2z - \delta \rvert^2 &< \tfrac14 + \tfrac{19}4 \cdot 0.22^2 \\ &< 0.48 . \end{aligned}$$

We take $z = \tfrac ba$ and a $\delta$ that fits to it. Then $2b - \delta a = (2z - \delta)a$ has a smaller norm than $a$. This is a combination of $a$ and $b$, with the factor $2$ at $b$.

:::pause
Are we finished? What if $2b - \delta a = 0$? Look at the example $a = 2$ and $b = \theta$.
+++
Then the combination is of no use. In the example $\tfrac ba = \tfrac\theta2$ and $2b - \theta a = 0$. We need another combination, as the one at the beginning, where $\theta$ was multiplied by $1 - \theta$.
:::

So let $2b = \delta a$. If $\delta = 2q$ with $q$ in $R$, then $b = qa$, which we have excluded. So $\delta$ is not $0$ [modulo $2$][^mod2]. And now comes the lucky fact: *modulo $2$ the ring $R$ is a field.* It has the four elements $0$, $1$, $\theta$ and $1 + \theta$, and $\theta(1 + \theta) = 2\theta - 5$ is $1$ modulo $2$. So $\delta$ has an inverse modulo $2$: there are $\varepsilon$ and $\gamma$ in $R$ with $\varepsilon\delta = 1 + 2\gamma$.

[^mod2]: Two elements of $R$ are equal modulo $2$ if their difference is $2q$ with $q$ in $R$. For $a + b\theta$ only the remainders of $a$ and $b$ on division by $2$ matter.

:::pause
Calculate $\varepsilon b - \gamma a$, using $b = \tfrac12\delta a$.
+++
$\varepsilon b - \gamma a = \tfrac12\varepsilon\delta a - \gamma a = \tfrac12(1 + 2\gamma)a - \gamma a = \tfrac12a$. This is not $0$, it is a combination of $a$ and $b$, and its norm is $\tfrac14N(a)$.
:::

:::atom ring.euclid.nineteen-principal | One generator without division
In the ring $R$ of all $a + b\theta$ with $\theta = \tfrac12(1 + \sqrt{-19})$ the norm has the property of the last box. So every ideal of $R$ has one generator.
:::

So $R$ has unique factorisation, although there is no division with remainder. For $a = 2$ and $b = \theta$ the last calculation gives $\tfrac12a = 1$, the surprise from the beginning.

:::recall guess
Compare with your guess.
:::

The doubling does not always end so well. Among the numbers $a + b\sqrt{-5}$ one can also double a quotient in a gap. But modulo $2$ that ring is not a field, because $(1 + \sqrt{-5})^2 = -4 + 2\sqrt{-5}$ is $0$ modulo $2$. There [not every ideal has one generator](/read/dev.nt.whole.splitting.no-number-to-divide).

::drills gaps

::live ring-near/own-quotient ring=nineteen

:::write whole-proof proof | No size works, from memory
Let $R$ be the ring of all $a + b\theta$ with integers $a$, $b$, where $\theta^2 = \theta - 5$. You may use that $\pm1$ are the only units, that $2$ and $3$ are irreducible, and that $N(a + b\theta) = a^2 + ab + 5b^2$ satisfies $N(xy) = N(x)N(y)$. Prove that no size with the values $0, 1, 2, \dots$ makes division with remainder possible.
+++ hint
Take an element of smallest size among those that are neither $0$ nor units.
+++
Suppose that there is such a size. The element $2$ is neither $0$ nor a unit. So among these elements there is one of smallest size. Call it $z$. If one divides any $b$ by $z$, the remainder is $0$ or smaller than $z$, so by the choice of $z$ it is $0$, $1$ or $-1$. Hence $z$ divides $b$, $b - 1$ or $b + 1$.

For $b = 2$ this says that $z$ divides $2$, $1$ or $3$. As $z$ is not a unit, it does not divide $1$. As $2$ and $3$ are irreducible, $z$ is a unit times $2$ or $3$. So $N(z)$ is $4$ or $9$.

For $b = \theta$ it says that $z$ divides $\theta$, $\theta - 1$ or $\theta + 1$. Then $N(z)$ divides $N(\theta) = 5$, $N(\theta - 1) = 1 - 1 + 5 = 5$ or $N(\theta + 1) = 1 + 1 + 5 = 7$. But neither $4$ nor $9$ divides $5$ or $7$, a contradiction.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- With division, in an ideal other than $\{0\}$, an element $a \ne 0$ of smallest size generates the ideal.
- To show that no size works in a ring that is not a field, look at a smallest element that is neither $0$ nor a unit. Its remainders are $0$ and units.
- In an integral domain every ideal has one generator exactly if, for some size, one can always get below $a$ with a combination $ax + by$, whenever $a \ne 0$ does not divide $b$.
- The ring made from $\tfrac12(1 + \sqrt{-19})$ has one generator for every ideal, and no division.
:::

## Problems

:::write primes-from-a-formula proof | Four primes from one formula
The numbers $n^2 + n + 5$ are $5, 7, 11, 17$ for $n = 0, 1, 2, 3$, all prime. This is no accident.

(a) Show that $n^2 + n + 5 = (n + \theta)(n + 1 - \theta)$ in the ring $R$.

(b) Let $p$ be a prime number that divides $n^2 + n + 5$ for some integer $n$. Show that $p$ is not a prime element of $R$. Conclude that $p = a^2 + ab + 5b^2$ with integers $a$ and $b$.

(c) Conclude that no prime number less than $5$ divides a number of the form $n^2 + n + 5$, and that $5, 7, 11, 17$ must be prime. What happens for $n = 4$?
+++ hint
In (b) use that in $R$ every irreducible element is prime. What does this say if $p$ is not prime?
+++
(a) $(n + \theta)(n + 1 - \theta) = n^2 + n + \theta - \theta^2 = n^2 + n + 5$, since $\theta^2 = \theta - 5$.

(b) $p$ divides the product $(n + \theta)(n + 1 - \theta)$. It divides neither factor, because the multiples of $p$ are the $a + b\theta$ where $p$ divides both $a$ and $b$. So $p$ is not a prime element. As $R$ has one generator for every ideal, irreducible elements are prime. So $p$ is not irreducible, and it is not a unit. So $p = xy$ with two elements that are not units. Then $N(x)N(y) = p^2$, and neither norm is $1$. So $N(x) = p$.

(c) We saw that the only norms less than $5$ are $0$, $1$ and $4$. So $2$ and $3$ are no norms, and by (b) they divide no $n^2 + n + 5$. If one of the numbers $5, 7, 11, 17$ were not prime, it would have a prime factor whose square is at most $17$. That would be $2$ or $3$. For $n = 4$ the number is $25 = 5^2$. The smallest prime number that can appear is $5$, so $25$ is the smallest number of this form that is not prime.
:::

::problem x.ring.euclid.forty-three
