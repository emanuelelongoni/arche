---
id: dev.ring.spec.glue.three-ways
title: Can an element be put together from fractions?
status: draft
commission: the reading "what-can-be-glued" of the inquiry "spectrum" in docs/proposals/levels/designs/spectrum.yaml (issue 1632)
mathematics: dev.ring.spec.glue.three-ways/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

Somebody has a number $r$ and writes it in three ways, with whole numbers $a$, $b$ and $c$:

$$r = \frac a{36} = \frac b{100} = \frac c{225} .$$

Two of these ways tell little. The number $\frac14$ can be written as $\frac9{36}$ and as $\frac{25}{100}$, the number $\frac19$ as $\frac4{36}$ and as $\frac{25}{225}$, and $\frac1{25}$ as $\frac4{100}$ and as $\frac9{225}$. But if all three ways are possible, then $r$ is a whole number. And one can even say which:

$$r = b + c - 9a .$$

:::write guess line
Check the formula with a whole number $r$ of your choice. Then guess where it comes from. Would there be such a formula for the denominators $6$, $10$ and $15$? For $6$, $10$ and $14$?
:::

## Values cannot be prescribed at will

We have read the elements of a commutative ring $R$ as functions on [its points][^points]. An integer has a remainder at every prime. Let us now go the other way. We are given the values, and we look for the integer.

[^points]: The points are the prime ideals. An element is zero at a point if it lies in it. [Which primes touch a given set of primes?](/read/dev.ring.spec.touching.what-odd-primes-know)

For finitely many primes this works. [Any remainders at finitely many primes][^crt] come from an integer.

[^crt]: This is the theorem on remainders. [What do many coprime ideals give?](/read/dev.ring.crt.family.many-ideals)

:::pause no
Is there an integer that has the value $0$ at $2$ and the value $1$ at every odd prime?
+++
There is not. For such an integer $n$ the number $n - 1$ would be zero at every odd prime. An integer that is divisible by every odd prime is $0$. So $n = 1$. But $1$ is not zero at $2$.
:::

The odd primes [touch][^touch] the prime $2$, and what they say decides what happens at $2$. So we may not prescribe something at one point as if the others were not concerned. We should prescribe on *open* sets. Around each point there must be some room in which the element is already given.

[^touch]: Here $(2)$ is in the closure of the set of all odd primes. So $\lbrace (2) \rbrace$ is not open.

But what does it mean that an element is given on an open set? Let $f$ be an element of $R$, and let $D(f)$ be the set of the points at which $f$ is not zero. There one can divide by $f$. So on $D(f)$ we do not only have the elements of $R$, but also the [fractions][^fractions] $\frac a{f^k}$. They form the ring $R_f$. These are the functions that we admit on $D(f)$.

:::aloud
$D(f)$ | D of f, the points at which f is not zero
$R_f$ | R with f inverted
:::

[^fractions]: Two fractions $\frac a{f^k}$ and $\frac b{f^l}$ are equal if $f^m(af^l - bf^k) = 0$ for some $m \ge 0$. The factor $f^m$ can be left out if $f$ is neither $0$ nor a zero divisor. Otherwise it is needed. [What may stand in a denominator?](/read/dev.ring.points.fractions.in-a-denominator)

So the three ways of writing $r$ say that $r$ is given on $D(36)$, on $D(100)$ and on $D(225)$. [Each of these sets has holes][^holes], but no hole is common to all three. They cover the space of all points.

[^holes]: ![holes]
  The primes at which one may divide by $36$, by $100$ and by $225$. An empty dot is a hole. All larger primes are allowed in every row, and every prime is allowed in at least one.

::drills values

## Cut one into pieces

When do sets $D(f_1), \dots, D(f_m)$ cover the space? Exactly when the elements $f_1, \dots, f_m$ have no common zero. And we know what this means: [there is an equation][^cover]

$$c_1f_1 + \cdots + c_mf_m = 1 .$$

[^cover]: Elements of a commutative ring have [no common zero](/atom/ring.spec.cover) if and only if some combination of them is $1$.

For $36$, $100$ and $225$ it is $-9 \cdot 36 + 100 + 225 = 1$. Now multiply by $r$:

$$r = -9 \cdot 36r + 100r + 225r = -9a + b + c .$$

This is the formula. The number $1$ has been cut into three pieces. Each piece is made so that it removes one denominator, and the pieces of $r$ are whole.

:::recall guess
For $6$, $10$ and $15$ we have $6 + 10 - 15 = 1$. So $r = a + b - c$, and $r$ is whole. The numbers $6$, $10$ and $14$ are all zero at $2$, no combination of them is $1$, and $r = \frac12$ can be written in all three ways.
:::

What if the fractions have other denominators, such as $36^5$, $100^5$ and $225^5$? A combination of the powers is needed. It would be hard to find it by trying. But we do not have to look for it in order to know that it exists.

:::pause
Let $D(f_1), \dots, D(f_m)$ cover the space, and let $K \ge 1$. Why is there also a combination of $f_1^K, \dots, f_m^K$ that is equal to $1$?
+++
A power $f^K$ is zero at the same points as $f$, since a prime ideal that contains a product contains a factor. So $D(f^K) = D(f)$, and the sets $D(f_i^K)$ are the same sets as before. They cover the space, so there is an equation for them.
:::

::drills whole

::live ring-spec/three-ways

## When the pieces are not known to be one thing

So far there was one number $r$ from the beginning. We only wanted to know that it is whole. In a domain all fractions with denominators other than $0$ lie in one field. If they are equal there, they are one element $r$ from the beginning, and one only has to show that $r$ lies in $R$. In general the fractions are only given, each on its own part, and nobody knows whether they come from one thing.

At least they must not contradict each other. Let $s_1$ be given on $D(f_1)$ and $s_2$ on $D(f_2)$. At the points of both sets, that is, on $D(f_1f_2)$, one can look at both, in the ring $R_{f_1f_2}$, where $\frac a{f_1} = \frac{af_2}{f_1f_2}$. There they should be equal. Is this enough?

Let us try with $\mathbb{Z}/6$, where there are few points: the multiples of $2$ and the multiples of $3$. The set $D(2)$ contains only the point $(3)$, and $D(3)$ only the point $(2)$. We give

$$s_1 = \frac12 \text{ on } D(2) , \qquad s_2 = \frac03 \text{ on } D(3) .$$

The two sets have no common point, and [there is nothing in which they could contradict each other][^empty]. Which element $s$ of $\mathbb{Z}/6$ are we looking for? At $(3)$ one half is $2$, because $2 \cdot 2 = 4 = 1$ modulo $3$. At $(2)$ the value is $0$. These values say everything, because the two rings of fractions are $\mathbb{Z}/3$ and $\mathbb{Z}/2$. So $s$ should be $2$.

[^empty]: $D(2 \cdot 3) = D(0)$ is empty, and in the ring $R_0$ one divides by $0$. So all its elements are equal.

And what does the recipe say? From $1 = -1 \cdot 2 + 1 \cdot 3$ we take the same combination of the numerators:

$$-1 \cdot 1 + 1 \cdot 0 = -1 .$$

But $-1$ is odd. At $(2)$ it has the value $1$ and not $0$. The recipe is wrong!

:::pause
In the first example the recipe was right. Go back to it, and write $r = \frac{b_1}{f_1} = \frac{b_2}{f_2}$. Which equation between the numerators and the denominators did we have there, without noticing it? Does it hold for $\frac12$ and $\frac03$ in $\mathbb{Z}/6$?
+++
We had $b_1f_2 = b_2f_1$, since both are $rf_1f_2$. In $\mathbb{Z}/6$ this would say $1 \cdot 3 = 0 \cdot 2$, and it is false.
:::

The two fractions are equal on the overlap, but only after a factor. One has $6 \cdot (1 \cdot 3 - 0 \cdot 2) = 0$, and the difference in the bracket is $3$. Can one get rid of the factor? [Put it into the fractions][^extend]. The factor $6$ is $2 \cdot 3$, so extend the first fraction by $2$ and the second by $3$:

$$\frac12 = \frac24 , \qquad \frac03 = \frac0{9} = \frac03 .$$

[^extend]: In $\mathbb{Z}/6$ we have $9 = 3$, so the second fraction looks as before.

Now the numerators and denominators satisfy $2 \cdot 3 = 0 \cdot 4$ without any further factor. The denominators have become $4$ and $9 = 3$, so we need a new combination, $1 = 4 - 3$. It gives

$$1 \cdot 2 - 1 \cdot 0 = 2 .$$

This is the right element.

## The general theorem

For this repair nothing special to $\mathbb{Z}/6$ was needed.

:::atom ring.spec.glue | Gluing fractions
Let $R$ be a commutative ring, and let $f_1, \dots, f_m$ be elements of $R$ without a common zero. For each $i$ let $s_i$ be an element of $R_{f_i}$, and suppose that $s_i$ and $s_j$ become equal in $R_{f_if_j}$, for all $i$ and $j$.

Then there is exactly one $s$ in $R$ that is equal to $s_i$ in $R_{f_i}$, for every $i$.
:::

*First make the fractions fit.* There are only finitely many of them, so we can write them with one exponent $N$, as $s_i = \frac{a_i}{f_i^N}$. That $s_i$ and $s_j$ are equal in $R_{f_if_j}$ means that

$$(f_if_j)^M (a_if_j^N - a_jf_i^N) = 0$$

for some $M$. Again there are only finitely many pairs, so one $M$ is good for all. Now put the factor into the fractions. Let

$$b_i = a_if_i^M , \quad g_i = f_i^{N + M} , \quad \text{so that } s_i = \frac{b_i}{g_i} .$$

:::pause
Check that now $b_ig_j = b_jg_i$, without any factor.
+++
$b_ig_j - b_jg_i = a_if_i^Mf_j^{N + M} - a_jf_j^Mf_i^{N + M}$, and this is $(f_if_j)^M(a_if_j^N - a_jf_i^N) = 0$.
:::

*Then cut one into pieces.* The $g_i$ are powers of the $f_i$, so they have no common zero either, and there is an equation $c_1g_1 + \cdots + c_mg_m = 1$. If there is an $s$ with $g_is = b_i$ for all $i$, then it can only be $s = c_1g_1s + \cdots + c_mg_ms = c_1b_1 + \cdots + c_mb_m$. So let us take

$$s = c_1b_1 + \cdots + c_mb_m .$$

:::pause
Show that $g_js = b_j$ for every $j$. Where do you need $b_ig_j = b_jg_i$?
+++
In $g_js$ the $i$-th term is $c_ib_ig_j = c_ib_jg_i$. So $g_js = b_j(c_1g_1 + \cdots + c_mg_m) = b_j$. The equation was needed to exchange the indices, so that $b_j$ comes out of the sum.
:::

So $s = \frac{b_j}{g_j} = s_j$ in $R_{f_j}$. This is [the element][^picture] that we were looking for.

[^picture]: ![pieces]
  One is cut into the pieces $c_ig_i$, here three. In each piece the denominator $g_i$ is replaced by the numerator $b_i$, and the sum is $s$.

*There is no other.* Let $s$ and $s'$ both do it, and let $t = s - s'$. Then $\frac t1 = 0$ in each $R_{f_i}$, so some power of $f_i$ kills $t$. One exponent $K \ge 1$ is good for all $i$. And $1$ is a combination of the $f_i^K$, so $1 \cdot t = 0$.

::drills glue

::live ring-spec/repair

## Infinitely many pieces

The proof took a common exponent three times, and it added up all pieces. For infinitely many fractions there need not be a common exponent, and a sum of infinitely many terms has no meaning in a ring. Is the theorem false for them?

:::pause
Let the sets $D(f_i)$, with $i$ in an infinite set, cover the space, and let $s_i$ in $R_{f_i}$ be given that are equal on the overlaps. How can one use the theorem for finitely many?
+++
If infinitely many elements have no common zero, then already finitely many of them have none, because the sum that is equal to $1$ is finite. So [finitely many of the sets cover the space](/atom/ring.primary.spectrum-topology). The theorem gives an $s$ for these.

Is $s$ also equal to $s_j$ for a $j$ that was not used? In $R_{f_j}$ both are given. On each overlap $D(f_jf_i)$ with one of the finitely many $i$ both are equal to $s_i$. And these overlaps cover $D(f_j)$. So by the uniqueness, applied to the ring $R_{f_j}$, whose points are those of $D(f_j)$, they are equal.
:::

So it does not matter how many pieces there are. *What is given near each point, without contradiction, is given as a whole.* Not every property passes in this way from near each point to the whole. A function on the line can be bounded on an interval around each point and unbounded on the whole line.

The trick of cutting $1$ into pieces is much used for smooth functions, where one calls it a [partition of unity][^smooth].

[^smooth]: There $1$ is written as a sum of smooth functions, each of which is zero outside a small region. This is a likeness, not the same theorem. Our pieces $c_ig_i$ are elements of a ring, and among the points of $\mathbb{Z}$ an element other than $0$ is never zero on an open set that is not empty.

:::write whole-proof proof | Three denominators, from memory
Let $R$ be a commutative ring, and let $g_1, g_2, g_3$ and $b_1, b_2, b_3$ be elements of $R$ such that $b_ig_j = b_jg_i$ for all $i$ and $j$. Suppose that no prime ideal contains all three $g_i$. Prove that there is exactly one $s$ in $R$ with $g_is = b_i$ for $i = 1, 2, 3$.
+++ hint
Suppose that you had $s$. How could you get it back from $b_1, b_2, b_3$?
+++
As the $g_i$ have no common zero, there are $c_1, c_2, c_3$ in $R$ with $c_1g_1 + c_2g_2 + c_3g_3 = 1$.

If $g_is = b_i$ for all $i$, then $s = c_1g_1s + c_2g_2s + c_3g_3s = c_1b_1 + c_2b_2 + c_3b_3$. So there is at most one such $s$.

Let $s = c_1b_1 + c_2b_2 + c_3b_3$. For each $j$ we have $g_js = c_1b_1g_j + c_2b_2g_j + c_3b_3g_j$. By assumption $b_ig_j = b_jg_i$, so this is $b_j(c_1g_1 + c_2g_2 + c_3g_3) = b_j$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To show something about $r$, cut $1$ into pieces, and look at each piece of $r$ where it is easy.
- Values at the single points of a space of primes cannot always be prescribed. Fractions on open sets that cover the space can be, if they agree on the overlaps.
- If elements have no common zero, then their powers have none either. So there is an equation for the powers too.
- When a recipe fails, look for the equation that it used without saying so. Then try to make it true.
- Two things that agree near each point are equal. This made the glued element unique. And since finitely many of the sets already cover the space, it also dealt with infinitely many pieces.
:::

## Problems

::problem x.ring.spec.glue-remainders

:::write near-every-prime proof | From near each point
Let $x$ be a rational number, and suppose that for every prime $p$ it can be written with a denominator $d_p \ge 1$ that is not divisible by $p$. [You may have proved before][^before] that $x$ is whole. Prove it now by cutting $1$ into pieces. Are finitely many of the denominators $d_p$ enough? Which ones?
+++ hint
At which points are all $d_p$ zero?
+++
At the point $(p)$ the number $d_p$ is not zero, and at $(0)$ none of them is. So the $d_p$ have no common zero. Then finitely many of them, call them $e_1, \dots, e_m$, satisfy $c_1e_1 + \cdots + c_me_m = 1$ with integers $c_i$. So $x = c_1 \cdot e_1x + \cdots + c_m \cdot e_mx$ is a sum of integers.

Finitely many are enough, though there is one condition for each prime. One can start with any one of the denominators, say $d_2$, the one that belongs to the prime $2$. Besides it one needs only the $d_p$ for the prime divisors $p$ of $d_2$.
:::

[^before]: As the last problem in [What is left if one looks only near a prime ideal?](/read/dev.ring.points.near.around-a-prime) There the integers $n$ for which $nx$ is whole were collected in an ideal.
