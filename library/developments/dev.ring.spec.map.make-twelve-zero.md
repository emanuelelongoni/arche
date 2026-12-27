---
id: dev.ring.spec.map.make-twelve-zero
title: What does a map of rings do to the points?
status: draft
commission: the reading "what-a-ring-map-does-to-points" of the inquiry "spectrum" in docs/proposals/levels/designs/spectrum.yaml (issue 1632)
mathematics: dev.ring.spec.map.make-twelve-zero/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Take the whole numbers, and make $12$ zero. You calculate modulo $12$ now, and of all prime numbers [only $2$ and $3$ are left][^points]. The number $5$ has an inverse, since $5 \cdot 5 = 25 = 1$. The same holds for $7$ and $11$, and for every larger prime number.

[^points]: The points of a commutative ring are its prime ideals. In $\mathbb Z/12$ these are the multiples of $2$ and the multiples of $3$. [What is the value of a ring element at a point?](/read/dev.ring.points.first.what-is-a-value)

Now start again with the whole numbers, and make $12$ invertible. You calculate with the fractions $\frac{a}{12^k}$. This ring is called $\mathbb Z[\frac1{12}]$. In it $2$ and $3$ have inverses, and of the prime numbers exactly these two are gone. All others are still there. And $\lbrace 0 \rbrace$ is still a point too.

So the points of $\mathbb Z$ have been [divided among two rings][^cut], and none was lost.

[^cut]: ![cut]
  Above, the points of $\mathbb Z$. Below, those of $\mathbb Z/12$ and those of $\mathbb Z[\frac1{12}]$. The long bar is the point $\lbrace 0 \rbrace$.

:::write guess line
Put the two rings side by side, and take all pairs with one entry from $\mathbb Z/12$ and one from $\mathbb Z[\frac1{12}]$. Do the points of this ring form the same space as the points of $\mathbb Z$? Guess.
:::

## The points move backwards

Let $\varphi \colon R \to S$ be a homomorphism of commutative rings. How can it move points? One could take a prime ideal of $R$ and look at its image in $S$. This does not work. Among the [Gaussian integers][^gauss] the multiples of $5$ are not a prime ideal, for $5 = (2 + i)(2 - i)$.

[^gauss]: The numbers $a + bi$ with whole $a$ and $b$. Here $\varphi$ is the inclusion of $\mathbb Z$.

So let us go in the other direction. Let $Q$ be a point of $S$, and let $P = \varphi^{-1}(Q)$ consist of all $a$ in $R$ with $\varphi(a) \in Q$.

:::pause
Show that $P$ is a prime ideal of $R$.
+++
It is an ideal, because $\varphi$ respects sums and products. It does not contain $1$, because $\varphi(1) = 1$ is not in $Q$. And if $ab \in P$, then $\varphi(a)\varphi(b) \in Q$. So $\varphi(a)$ or $\varphi(b)$ is in $Q$, that is, $a$ or $b$ is in $P$.
:::

We write $\varphi^*(Q)$ for this point $P$. So a map from $R$ to $S$ gives a map from the points of $S$ to the points of $R$. Its definition can be read as a rule for zeros:

$$a \text{ is zero at } \varphi^*(Q) \iff \varphi(a) \text{ is zero at } Q .$$

This is why the direction must change. The elements of $R$ are like functions, and $\varphi$ carries them to $S$. To evaluate such a function at a point of $S$ one has to go back.

Points of a ring [touch sets of points][^touch]. Does $\varphi^*$ respect this? Let $Q$ touch the set $B$, and let $a$ be zero at all $\varphi^*(Q')$ with $Q'$ in $B$. Then $\varphi(a)$ is zero on $B$, so it is zero at $Q$, and $a$ is zero at $\varphi^*(Q)$. So $\varphi^*(Q)$ touches $\varphi^*(B)$. *What touches is carried to what touches*, and this means that $\varphi^*$ is continuous.

[^touch]: A point touches a set if every element that is zero at all points of the set is zero at the point too. A set is closed if it contains all points that touch it. [Which primes touch a given set of primes?](/read/dev.ring.spec.touching.what-odd-primes-know)

## Two ways to keep a part

Let us see what the two constructions of the beginning do in any commutative ring.

*Make some elements zero.* Let $I$ be an ideal of $R$, and $S = R/I$. The ideals of $S$ [belong to the ideals of $R$ that contain $I$][^ideals], and prime ideals belong to prime ideals. So we keep the points at which all elements of $I$ are zero. This is a closed set.

[^ideals]: To an ideal of $R/I$ belongs its inverse image. [Which maps leave a quotient, and which ideals does it have?](/read/dev.ring.quotient.kill.maps-out)

*Allow denominators.* Let $M$ be a set of elements that contains $1$ and all products of its elements, and let $S$ be the ring of the fractions $\frac am$ with $a \in R$ and $m \in M$. Its prime ideals [belong to the prime ideals of $R$ that contain no element of $M$][^fractions]. So we keep the points at which no denominator is zero.

[^fractions]: Again one takes inverse images. [What is left if one looks only near a prime ideal?](/read/dev.ring.points.near.around-a-prime)

In both cases different points of $S$ go to different points of $R$. And the touching is the same in both rings, not only in one direction.

:::pause
Let $S$ be one of the two rings, and let $\varphi^*(Q)$ touch $\varphi^*(B)$. Why does $Q$ touch $B$?
+++
Let $c \in S$ be zero on $B$. Modulo $I$ we have $c = \varphi(a)$ for some $a \in R$. For fractions we have $c = \frac am$, and this is zero at the same points as $\varphi(a) = \frac a1$, because $\frac1m$ has an inverse. So in both cases $a$ is zero on $\varphi^*(B)$. Then it is zero at $\varphi^*(Q)$, and $c$ is zero at $Q$.
:::

So the points of $S$ form the same space as the part of $R$ that was kept. One says that $\varphi^*$ is a [*homeomorphism*][^homeo] onto this part.

[^homeo]: That is, a bijection that is continuous in both directions. Continuous bijections alone are not enough. [When are two spaces the same?](/read/dev.top.nearness.homeomorphism-tests.the-same-space)

How near does the image of $\varphi^*$ come to all the other points, when $\varphi$ is any homomorphism? An element $a$ is zero on the whole image exactly if $\varphi(a)$ is zero at every point of $S$. This means that [$\varphi(a)$ is nilpotent][^nil], so $\varphi(a^n) = 0$ for some $n \ge 1$. Now let $P$ be a point of $R$ that contains the kernel of $\varphi$. It contains $a^n$, so it contains $a$. Hence $P$ touches the image. And a point that touches the image contains the kernel, because the elements of the kernel are zero on the image.

[^nil]: An element is zero at every point exactly if some power of it is $0$. [Can a function be zero at every point and not be zero?](/read/dev.ring.spec.radical.zero-everywhere)

:::atom ring.spec.map | What a map does to the points
Let $\varphi \colon R \to S$ be a homomorphism of commutative rings. To each point $Q$ of $S$ belongs the point $\varphi^*(Q) = \varphi^{-1}(Q)$ of $R$.

(a) The map $\varphi^*$ is continuous.

(b) If $\varphi$ is onto, then $\varphi^*$ is a homeomorphism onto the closed set of the points that contain the kernel.

(c) If $S$ is the ring of fractions with the denominators in $M$, and $\varphi(a) = \frac a1$, then $\varphi^*$ is a homeomorphism onto the set of the points that contain no element of $M$.

(d) The points that touch the image of $\varphi^*$ are those that contain the kernel of $\varphi$.
:::

For example the field $\mathbb Q$ has only the point $\lbrace 0 \rbrace$. It goes to the point $\lbrace 0 \rbrace$ of $\mathbb Z$. The inclusion of $\mathbb Z$ has the kernel $\lbrace 0 \rbrace$. So this one point is touched by all others.

::drills parts

::live ring-spec/own-modulus

## Can one glue the parts again?

Now to the pairs. Let $S = \mathbb Z/12 \times \mathbb Z[\frac1{12}]$, and let $\varphi$ send $n$ to $(n, n)$. In $S$ we have $(1, 0) \cdot (0, 1) = 0$. So at each point of $S$ one of these two is zero, and not both, since their sum is $1$. The points of $S$ are therefore the points of $\mathbb Z/12$ together with those of $\mathbb Z[\frac1{12}]$. So $\varphi^*$ is a bijection from the points of $S$ to the points of $\mathbb Z$, and it is continuous.

And still the two spaces are different. The points of $S$ [fall into two pieces][^pieces], because $(1, 0)$ is an idempotent. The points of $\mathbb Z$ do not, because $\mathbb Z$ has no idempotents other than $0$ and $1$.

:::recall guess
Did you count the points, or did you ask how they lie? The count is right, and the answer is no all the same.
:::

[^pieces]: That is, into two closed sets that are not empty and have no point in common. For the points of a commutative ring this happens exactly if there is an $e$ with $e^2 = e$ that is neither $0$ nor $1$. [When does the space of primes fall into two pieces?](/read/dev.ring.spec.pieces.two-islands)

What was lost? All points are there. But in $\mathbb Z$ the points $(2)$ and $(3)$ touch $\lbrace 0 \rbrace$. In $S$ they lie in another piece and touch nothing outside it. [To know the points is not to know the space](/atom/ring.spec.false-bijection).

::live ring-spec/own-modulus show=glue

## Both at once

The two constructions become strong when one uses them together. Let $\varphi \colon R \to S$ be a homomorphism again, and let $P$ be a point of $R$. Which points of $S$ go to $P$? We say that they lie *over* $P$.

A point $Q$ lies over $P$ exactly if two things hold. It contains $\varphi(a)$ for every $a$ in $P$, and it does not contain $\varphi(a)$ for any $a$ outside $P$. The first says that something is made zero. The second says that something is made invertible.

Let us find the points of the Gaussian integers over the points of $\mathbb Z$. Take a prime number $p$. A point $Q$ over $(p)$ contains $p$. That is already enough. For then $Q$ contains no integer $a$ that $p$ does not divide: together with $p$ and $a$ it would contain $1$. So we want the points of $\mathbb Z[i]$ modulo $p$.

:::pause
How many points does $\mathbb Z[i]/(p)$ have for $p = 2$, for $p = 3$ and for $p = 5$? You know these [three kinds of arithmetic][^worlds].
+++
For $p = 3$ the ring is a field with nine elements. It has one point, $\lbrace 0 \rbrace$.

For $p = 5$ the ring is isomorphic to the pairs of remainders modulo $5$. At each point $(1, 0)$ or $(0, 1)$ is zero, and there are two points.

For $p = 2$ we have $(1 + i)^2 = 0$. So $1 + i$ lies in every prime ideal. There are four elements, $0, 1, i, 1 + i$, and $1$ and $i$ are units. So the only point is $\lbrace 0, 1 + i \rbrace$.
:::

[^worlds]: [Which primes stay prime?](/read/dev.ring.gauss.worlds.three-tables)

So there is one point over $2$, one over $3$, and there are two over $5$. And over $\lbrace 0 \rbrace$? Here nothing has to be made zero, and every integer other than $0$ must become invertible. This gives the field of all $x + yi$ with rational $x$ and $y$. It has one point. One can [draw the result like a curve][^curve] that lies over the line of the prime numbers.

[^curve]: ![curve]
  Below, the points of $\mathbb Z$. Above, the points of the Gaussian integers over them. The curve turns back over $2$. Over $3$ and $7$ there is one point with a larger field.

In every case the points over $P$ are the points of one ring.

:::atom ring.spec.fibre | The points over a point
Let $\varphi \colon R \to S$ be a homomorphism of commutative rings, and $P$ a point of $R$. In $S$ first allow all denominators $\varphi(a)$ with $a \notin P$. Then make $\varphi(a)$ zero for all $a \in P$.

The points of $S$ over $P$ form the same space as the points of this ring.

If $P$ is a maximal ideal, then the first step is not needed.
:::

*Proof.* Let $M$ be the set of all $\varphi(a)$ with $a \notin P$. Products of its elements are in it, because $P$ is prime. By (c) of the last theorem the points of the ring of fractions are the points of $S$ that contain no element of $M$. By (b) the points of its quotient are those among them that contain $\varphi(a)$ for all $a \in P$. These are the points over $P$. Both steps are homeomorphisms onto their images, and so is the one after the other.

If $P$ is maximal and $Q$ contains $\varphi(P)$, then $\varphi^{-1}(Q)$ contains $P$ and is not all of $R$. So it is equal to $P$, and nothing else has to be asked. ■

There may be no points over $P$ at all. This happens exactly if the ring that one gets has $1 = 0$.

::drills over

::live ring-spec/own-modulus show=over

:::write whole-proof proof | The image and the kernel, from memory
Let $\varphi \colon R \to S$ be a homomorphism of commutative rings, and let $P$ be a prime ideal of $R$. Prove that $P$ touches the set of all $\varphi^{-1}(Q)$, where $Q$ runs through the prime ideals of $S$, if and only if $P$ contains the kernel of $\varphi$. You may use that an element that lies in every prime ideal of $S$ is nilpotent.
+++ hint
Which elements of $R$ lie in all $\varphi^{-1}(Q)$?
+++
An element $a$ lies in $\varphi^{-1}(Q)$ exactly if $\varphi(a)$ lies in $Q$. So $a$ lies in all these ideals exactly if $\varphi(a)$ lies in every prime ideal of $S$. Let $N$ be the set of these $a$. By definition $P$ touches the image exactly if $N \subseteq P$.

The kernel is contained in $N$, because $0$ lies in every ideal. So if $P$ touches the image, it contains the kernel.

Conversely let $P$ contain the kernel, and let $a \in N$. Then $\varphi(a)$ is nilpotent, and $\varphi(a^n) = \varphi(a)^n = 0$ for some $n \ge 1$. So $a^n \in P$. As $P$ is prime, $a \in P$. Hence $N \subseteq P$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Elements go forward, points go backward. An element of $R$ is zero at $\varphi^*(Q)$ exactly if its image is zero at $Q$.
- To make elements zero keeps a closed part. To allow denominators keeps the points at which no denominator is zero.
- To find the points over a point, do both.
- A continuous bijection of the points can still tear the space apart. Ask which points touch which.
:::

## Problems

::problem x.ring.spec.points-over
