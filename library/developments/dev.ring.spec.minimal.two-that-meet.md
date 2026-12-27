---
id: dev.ring.spec.minimal.two-that-meet
title: What does $ab = 0$ say about the shape of the points?
status: draft
commission: the reading "how-prime-ideals-treat-products" of the inquiry "spectrum" in docs/proposals/levels/designs/spectrum.yaml (issue 1632)
mathematics: dev.ring.spec.minimal.two-that-meet/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Take all pairs $(a, b)$ of integers that leave the same remainder modulo $5$, for example $(1, 6)$ and $(-2, 3)$. Add and multiply them entry by entry. The result is again such a pair. So these pairs form a ring $R$. In it

$$(5, 0) \cdot (0, 5) = (0, 0) .$$

Two elements that are not zero have the product zero. In the ring of *all* pairs of integers this happens because the ring is made of two rings, one for each entry. One sees this from the element $(1, 0)$, which is equal to its square. But $(1, 0)$ is not in $R$.

:::write guess line
What do the prime ideals of $R$ look like as a space? And does the equation $ab = 0$ alone tell you that a ring is a product of two rings? Guess.
:::

## Two closed sets

Let $a$ and $b$ be elements of a commutative ring with $ab = 0$. At each [point][^points] the product is zero, so $a$ is zero there or $b$ is. The points at which $a$ is zero form a closed set, and so do those at which $b$ is zero. *So two closed sets fill the whole space.*

[^points]: The points are the prime ideals, and an element is zero at the points that contain it. A set is closed if it consists of the common zeros of some elements. [Which primes touch a given set of primes?](/read/dev.ring.spec.touching.what-odd-primes-know)

We know what follows if they have no point in common and neither is empty: then [the ring is a product][^pieces]. But do they have a point in common?

[^pieces]: [When does the space of primes fall into two pieces?](/read/dev.ring.spec.pieces.two-islands)

Let us look at our ring. If $(0, 5)$ is made zero, then only the first entry counts, and one gets $\mathbb Z$. So the points at which $(0, 5)$ is zero [form a copy of the space of $\mathbb Z$][^quotient]. For $(5, 0)$ one gets a second copy, from the second entry.

[^quotient]: The multiples of $(0, 5)$ in $R$ are the pairs $(0, 5k)$, and these are the pairs whose first entry is $0$. The points of a quotient form a closed part of the space. [What does a map of rings do to the points?](/read/dev.ring.spec.map.make-twelve-zero)

:::pause
At which points are both $(5, 0)$ and $(0, 5)$ zero?
+++
Make both zero. Then $(5k, 5l)$ is zero for all $k$ and $l$, and of a pair $(a, b)$ only the common remainder modulo $5$ is left. This is the field $\mathbb Z/5$. It has one point. So there is exactly one, and it consists of all pairs $(5k, 5l)$.
:::

So the two copies of $\mathbb Z$ [cross at their points over $5$][^cross]. They have not cut the space, they have only filled it. One could say it with a sum too: $(5, 0) + (0, 5) = (5, 5)$ has no inverse, since it is zero at the crossing.

[^cross]: ![cross]
  Two copies of the points of $\mathbb Z$, which have the point $5$ in common. On each copy a long line stands for the point that all others on it touch.

:::recall guess
An equation $ab = 0$ alone does not make a ring a product. The two sets of zeros may meet. Whether our ring is a product for some other reason is a question for the end of the page.
:::

::live ring-spec/own-pairs

## Sets that cannot be filled by two

We can go on and look for equations $ab = 0$ on each part. When does this stop? It stops at a closed set that is not empty and that is *not* the union of two closed sets, both smaller than itself. Such a closed set is called [*irreducible*][^connected].

[^connected]: This is more than to be in one piece. The two parts of such a union may meet. The cross is in one piece and is not irreducible.

One point $P$ and all points that touch it form such a set. For if it is the union of two closed sets, then one of them contains $P$, and with $P$ it contains all points that touch $P$. Are there others?

:::pause
Let $Z$ be an irreducible closed set, and let $P$ be the set of all elements that are zero on all of $Z$. Show that $P$ is a prime ideal.
+++
It is an ideal. It does not contain $1$, because $Z$ is not empty. Let $ab$ be in $P$. Then $Z$ is the union of its points at which $a$ is zero and its points at which $b$ is zero. Both sets are closed, so one of them is all of $Z$. If it is the first, then $a$ is in $P$, and if it is the second, then $b$ is.
:::

So $P$ is itself a point. It touches $Z$ by definition, and $Z$ is closed, so $P$ lies in $Z$. Every point of $Z$ contains $P$, that is, it touches $P$. So there are no others: *an irreducible closed set consists of one point and all that touch it.* This point is unique, for if $P$ and $P'$ touch each other, each contains the other.

The larger the set, the smaller the prime ideal. The largest irreducible sets therefore belong to the prime ideals that contain no other prime ideal. These are called *minimal*. In $\mathbb Z$ there is one, $\lbrace 0 \rbrace$. In $\mathbb Z/12$ there are two, the multiples of $2$ and those of $3$.

Does every ring with $1 \ne 0$ have minimal prime ideals? If a prime ideal is not minimal, one can take a smaller one, and then perhaps a still smaller one. This may go on for ever. Can one then take the intersection?

:::pause no
Is the intersection of two prime ideals always prime? Think of $\mathbb Z$.
+++
No. The numbers divisible by $2$ and by $3$ are the multiples of $6$. The product $2 \cdot 3$ is among them, and neither factor is.
:::

But $(2)$ and $(3)$ are not one inside the other. Let us take prime ideals of which any two are comparable, and let $a$ and $b$ both be outside the intersection. Then $a$ is outside some $P$ of them and $b$ outside some $P'$. The smaller one of $P$ and $P'$ contains neither, so it does not contain $ab$. So $ab$ is outside the intersection. The intersection is prime.

:::atom ring.spec.chain | Chains of prime ideals
Let a nonempty set of prime ideals of a commutative ring be given, such that of any two of them one contains the other. Then their intersection is a prime ideal.
:::

With this [Zorn's lemma][^zorn] shows that every prime ideal contains a minimal one. So every point lies in a largest irreducible set, and *these largest sets fill the space*.

[^zorn]: If in an ordered set every chain has a lower bound in the set, then below each element there is a minimal one. Here the set consists of the prime ideals inside a given one.

::drills shapes

## Who has a partner?

Let us call $b$ a partner of $a$ if $b \ne 0$ and $ab = 0$. Which elements have a partner? In the ring of all pairs of integers these are the pairs in which an entry is $0$. Such an element is zero on a whole copy of $\mathbb Z$. Perhaps this is what matters: *to be zero on a whole largest irreducible set*, not only at some points.

In other words, the elements with a partner should be the elements of the minimal prime ideals. Let $P$ be a minimal prime ideal and $a$ an element of $P$. We need a partner for $a$, and we know nothing about $a$ except that every prime ideal inside $P$ contains it, since there is only $P$ itself.

A way to use this is to try to build a smaller prime ideal without $a$. We know that [any set of elements that contains $1$ and its products, and that does not contain $0$, is avoided by some prime ideal][^avoid]. So let us avoid as much as we can: $a$, and everything outside $P$. The products of these are the elements

$$s\,a^n \quad \text{with } s \notin P \text{ and } n \ge 0 .$$

[^avoid]: Take an ideal that is as large as possible among those that avoid the set. It is prime. [Can a function be zero at every point and not be zero?](/read/dev.ring.spec.radical.zero-everywhere)

:::pause
Suppose that $0$ is not among these elements. What follows? And what do we learn if it is?
+++
Then some prime ideal avoids all of them. It contains nothing outside $P$, so it lies in $P$. It does not contain $a$, so it is smaller than $P$. But $P$ is minimal, a contradiction.

So $sa^n = 0$ for some $s \notin P$ and some $n$. Here $n$ is not $0$, because $s \ne 0$.
:::

Now we have nearly found the partner. Take the smallest $n$ for this $s$. Then $b = sa^{n-1}$ is not $0$, and $ab = sa^n = 0$.

In the other direction let $ab = 0$ and $b \ne 0$. Is $a$ in a minimal prime ideal? If $b$ is not nilpotent, then $b$ is not zero at some point. This point contains a minimal prime ideal $P$, and $b$ is not in $P$ either. As $ab = 0$ is in $P$, the element $a$ is.

:::atom ring.spec.minimal | Minimal prime ideals and partners
Let $R$ be a commutative ring. Every prime ideal of $R$ contains a minimal one.

If $a$ lies in a minimal prime ideal, then there is a $b \ne 0$ in $R$ with $ab = 0$.

If $0$ is the only nilpotent element of $R$, then these are all: an element $a$ has a partner $b \ne 0$ with $ab = 0$ exactly if $a$ lies in some minimal prime ideal.
:::

::drills partners

::live ring-spec/own-pairs show=partner

## What the picture does not show

The last part needs its condition. Let us take the polynomials with whole coefficients, and let $X^2 = 0$ and $5X = 0$. The elements are $c + dX$, where $c$ is an integer and $d$ a remainder modulo $5$. As $X$ is nilpotent, it is zero at every point. So [the points are those of $\mathbb Z$][^hidden]. There is one minimal prime ideal, the multiples of $X$. The number $5$ is not in it. But $5 \cdot X = 0$, and $X \ne 0$, so $5$ has a partner.

[^hidden]: ![hidden]
  The space is one line, with nothing special at $5$. The element $X$ is not $0$, and it can only be felt at $5$.

:::pause
Which elements $c + dX$ of this ring have a partner?
+++
Those with $5 \mid c$, for then $X$ is a partner: $(c + dX)X = cX = 0$. (Also $0$ is among them.) If $5$ does not divide $c$, let $(c + dX)(c' + d'X) = 0$. Then $cc' = 0$, so $c' = 0$. What is left is $cd'X = 0$, so $5$ divides $cd'$ and hence $d'$, and the second factor is $0$.
:::

These elements form an ideal, and it is a prime ideal, though not a minimal one. It is no accident that a prime ideal appears. In every commutative ring with $1 \ne 0$ the elements with a partner, together with $0$, are a [union of prime ideals](/atom/ring.nilradical.divisors). If $0$ is the only nilpotent element, the minimal ones are enough.

:::write whole-proof proof | A partner for every element of a minimal prime, from memory
Let $P$ be a minimal prime ideal of a commutative ring $R$, and $a \in P$. Prove that there is a $b \ne 0$ in $R$ with $ab = 0$. You may use the following. If a set $M$ contains $1$ and the product of any two of its elements, and does not contain $0$, then some prime ideal of $R$ has no element in common with $M$.
+++ hint
Find a set $M$ such that a prime ideal that avoids it would be smaller than $P$.
+++
Let $M$ be the set of all $sa^n$ with $s \notin P$ and $n \ge 0$. It contains $1$. It contains products, because $sa^n \cdot ta^m = (st)a^{n+m}$, and $st \notin P$ as $P$ is prime.

Suppose that $0 \notin M$. Then there is a prime ideal $Q$ that has no element in common with $M$. Every $s \notin P$ is in $M$, so $Q \subseteq P$. Also $a \in M$, so $a \notin Q$, and $Q \ne P$. This is impossible, since $P$ is minimal.

So $sa^n = 0$ for some $s \notin P$ and $n \ge 0$. Choose $n$ as small as possible for this $s$. As $s \ne 0$, we have $n \ge 1$. Then $b = sa^{n-1}$ is not $0$, and $ab = 0$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- $ab = 0$ says that two closed sets fill the space. It does not say that they are disjoint.
- A closed set that is not filled by two smaller closed sets is one point with everything that touches it.
- Intersections of prime ideals are prime if the ideals form a chain. In general they need not be.
- To show that an element of a minimal prime ideal has a partner, try to find a smaller prime ideal and fail.
- Nilpotent elements are zero at all points. So a statement that is read off from the points may need the condition that $0$ is the only one.
:::

## Problems

::problem x.ring.spec.two-lines
