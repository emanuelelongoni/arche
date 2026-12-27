---
id: dev.alg.laws.rank.one-equals-two
title: Can one see how many generators a free algebra has?
status: draft
commission: the reading "count-the-generators" of the inquiry "laws" in docs/proposals/levels (lane algebra of docs/commissions/first-readings)
checks: dev.alg.laws.rank.one-equals-two/checks/
mathematics: dev.alg.laws.rank.one-equals-two/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

Take the [free group][^free] on two letters and the free group on three. Both are infinite. Inside the first one there is a copy of the second, and inside the second there is a copy of the first. How do you prove that they are not isomorphic?

[^free]: A group is *free* on some of its elements, the *generators*, if these can be sent to any elements of any group, and if this always determines exactly one homomorphism. The same word is used for monoids, rings, lattices and so on, each time for the maps to algebras of the same kind. [More about free algebras](/read/dev.alg.laws.free-unique.nothing-equal-without-reason). We do not prove here that each of the two groups contains a copy of the other.

One sentence is enough. *From the first there are four homomorphisms to $\mathbb{Z}/2$, and from the second there are eight.*

For a homomorphism from a free group is given by the values of the generators, and for these one may choose freely. Two letters with two possible values give $2 \cdot 2$ choices, three letters give $2 \cdot 2 \cdot 2$. If the groups were isomorphic, the numbers would be equal.

We have not looked into the groups at all. We have only asked how they see a very small one.

:::write guess line
Now take other laws in the place of the group laws, whatever you like, and let there be an algebra with at least two elements that satisfies them. Can the free algebras on one and on two generators ever be the same? Guess, and say what could go wrong with the proof.
:::

## Count the maps

Let a class of algebras be described by laws, and let $F(n)$ be its free algebra on $n$ generators. Suppose that a *finite* algebra $A$ with at least two elements belongs to the class, with $c$ elements. The homomorphisms from $F(n)$ to $A$ correspond to the ways of giving a value in $A$ to each generator. So there are $c^n$ of them. For $c \ge 2$ the numbers $1, c, c^2, c^3, \dots$ are all different.

:::aloud
$F(n)$ | F of n
$c^n$ | c to the n
:::

:::atom alg.laws.rank | How many free generators?
Let a class of algebras be described by laws, and let it contain a finite algebra with at least two elements. If the free algebras on the sets $X$ and $Y$ are isomorphic, then $X$ and $Y$ have the same number of elements.
:::

For finite sets this is the count. If only one of the two sets is infinite, there are infinitely many homomorphisms from its free algebra to $A$, and finitely many from the other. The case of two infinite sets comes at the end.

So the number of generators can be read off for free groups, abelian groups, monoids, lattices, commutative rings, and for vector spaces over a finite field. Each of these classes contains something finite with more than one element.

:::pause
The [dimension of a vector space](/read/dev.lin.dimension.size.changing-places) over the field with two elements is well defined. Prove it with a count, for a space that has a basis with $n$ elements.
+++
The space is free on its basis. So it has $2^n$ linear maps to the field itself. If it also has a basis with $m$ elements, then $2^n = 2^m$, and $n = m$. Even simpler, one may count the vectors: there are $2^n$ of them. So every basis is finite, too.
:::

::drills count

Over the real numbers the same count says nothing. A real vector space is either $\{0\}$ or infinite. There one needs another idea, and linear algebra has one. But what if no idea helps?

## One equals two

Look for the worst that can happen. We want one element to be as good as two. So let us simply demand it: give the algebra a key that packs two elements into one, and keys that unpack them.

Let $m$ be a key (an operation) with two places, and let $l$ and $r$ be keys with one place, with the laws

$$\begin{aligned} l(m(x, y)) &\approx x , \\ r(m(x, y)) &\approx y , \\ m(l(x), r(x)) &\approx x . \end{aligned}$$

The first two say: what has been packed can be unpacked. The third says: everything is a parcel. So $m$ is a bijection from the pairs of elements to the elements.

Does such a thing exist with at least two elements?

:::pause
Why can no finite algebra with at least two elements satisfy the three laws? And why is there an infinite one?
+++
If $A$ has $c$ elements, there are $c^2$ pairs. For finite $c \ge 2$ there are more pairs than elements. For the numbers $0, 1, 2, \dots$ a bijection from the pairs to the numbers exists: [walk through the grid][^walk] and number the points. Then let $l(k)$ and $r(k)$ be the two coordinates of the point with the number $k$.
:::

[^walk]: ![walk]
  The beginning of a walk through all pairs of numbers, one diagonal after the other. The first number of a pair runs to the right, so $m(2, 0) = 3$. The point $(1, 1)$ has the number $4$, so $m(1, 1) = 4$, $l(4) = 1$ and $r(4) = 1$.

Now let $F$ be the free algebra on *one* generator $z$. Unpack it: $l(z)$ and $r(z)$.

:::pause
Let $a$ and $b$ be any elements of any algebra $A$ with the three laws. Find a homomorphism $f : F \to A$ with $f(l(z)) = a$ and $f(r(z)) = b$. Is there only one?
+++
Since $F$ is free on $z$, we may send $z$ where we like. Send it to the parcel $m(a, b)$. Then $f(l(z)) = l(f(z)) = l(m(a, b)) = a$, and in the same way $f(r(z)) = b$.

There is only one. For if $g$ has these values, then $g(z) = g(m(l(z), r(z))) = m(g(l(z)), g(r(z))) = m(a, b)$, and $F$ is free on $z$.
:::

Read what we have just proved. The two elements $l(z)$ and $r(z)$ can be sent anywhere, and everything else follows. So [$F$ is free on two generators as well][^unpack]. They are two, for in the algebra on $0, 1, 2, \dots$ we can send them to different numbers.

[^unpack]: ![unpack]
  One generator, unpacked into two, to the left with $l$ and to the right with $r$. Then one of these is unpacked again.

:::atom alg.laws.false-rank | Too much to hope for
*"Let a class be described by laws, and let it contain an algebra with at least two elements. Then free algebras on different finite numbers of generators are never isomorphic."*

In the class of the algebras with $m$, $l$, $r$ and the three laws the free algebra on one generator is also free on two. This example is due to [Jónsson and Tarski](https://doi.org/10.7146/math.scand.a-10627).
:::

And one can go on. Unpack $r(z)$, and $F$ is free on the three elements $l(z)$, $l(r(z))$ and $r(r(z))$. In the same way one generator among several can be replaced by two. So all free algebras on $1, 2, 3, \dots$ generators are isomorphic.

::live alg-laws/parcels

Where did the count go? It is not wrong. If an algebra $A$ of the class has $c$ elements, there are $c$ homomorphisms from $F$ if one counts with one generator, and $c^2$ if one counts with two. Both are right, because $c = c^2$. For a finite $c$ this holds only for $0$ and $1$.

:::recall guess
This was your guess. If you wrote that the proof needs something finite, you have seen where it can fail. That the statement itself can fail needed the example.
:::

A strange example, made on purpose? The same thing happens with modules. Over most rings that one meets, [a free module knows how many elements its bases have](/read/dev.mod.free.rank.how-many). But there are rings $R$, with $1 \neq 0$, for which $R$ and $R^2$ are isomorphic as modules. One of them consists of all linear maps from $V$ to $V$, where $V$ is the space of the last problem below.

::drills parcels

## If there are infinitely many generators

For infinitely many generators everything becomes simple again, and no finite algebra is needed. The reason is that a term is [a finite word](/read/dev.alg.laws.unique-reading.open-places). It mentions only finitely many letters.

:::atom alg.laws.rank | Infinitely many generators
If one algebra with at least two elements satisfies the laws, if $X$ is infinite, and the free algebras on $X$ and on $Y$ are isomorphic, then $X$ and $Y$ have the same number of elements.
:::

*First, no generator can be spared.* Suppose that the generators other than $x$ generate $F(X)$. Take an algebra with two different elements $c$ and $d$. Send all generators to $c$. Then send $x$ to $d$ and all others to $c$. These two homomorphisms agree on all generators but $x$, so they would agree everywhere. But they differ at $x$.

*Now compare.* Carry the elements of $Y$ over to $F(X)$ by the isomorphism. They generate it too. Everything in the free algebra on $X$ is the value of a term at elements of $X$. So each $y$ comes from finitely many of them. Collect all elements of $X$ that occur in these terms. They generate everything, since they generate all $y$. So they are all of $X$, because none can be spared. Hence $X$ is a union of finite sets, one for each $y$ in $Y$. If $Y$ were finite, $X$ would be finite. So $Y$ is infinite, and then such a union has [at most as many elements as $Y$][^union]. Exchange the roles, and one gets the other direction. Two sets of which each has at most as many elements as the other have equally many.

[^union]: A union of finite sets, one for each element of an infinite set $Y$, has at most as many elements as $Y$. If $Y$ is countable, one can write all elements one after the other. In general this uses that $Y \times \{0, 1, 2, \dots\}$ has as many elements as $Y$.

:::pause
Take the algebra $F$ from above, which is free on one generator and on two. Is it free on infinitely many?
+++
No. If it were free on an infinite set $X$, then by the theorem each set on which it is free would have as many elements as $X$. But it is free on a set with one element.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To tell two free algebras apart, count their homomorphisms into something small. A free algebra on $n$ generators has $c^n$ homomorphisms into an algebra of the class with $c$ elements.
- One finite algebra with at least two elements in the class is enough.
- Without one, a free algebra on one generator can be free on two. Let one element be a parcel of two.
- If the class contains an algebra with at least two elements, an infinite number of generators can always be seen, because terms are finite.
:::

:::write whole-proof proof | One generator is as good as two, from memory
Let $F$ be free on $z$ in the class of all algebras with keys $m$, $l$, $r$ and the laws $l(m(x, y)) \approx x$, $r(m(x, y)) \approx y$, $m(l(x), r(x)) \approx x$. Prove that $F$ is free on $l(z)$ and $r(z)$ in the same class. Say where you use each of the three laws.
+++ hint
You have to send $l(z)$ to $a$ and $r(z)$ to $b$, but you may only decide about $z$.
+++
Let $A$ belong to the class, and let $a$, $b$ be elements of $A$. As $F$ is free on $z$, there is a homomorphism $f$ with $f(z) = m(a, b)$. By the first law $f(l(z)) = l(m(a, b)) = a$, and by the second law $f(r(z)) = r(m(a, b)) = b$.

Let $g$ be a homomorphism with $g(l(z)) = a$ and $g(r(z)) = b$. By the third law $z = m(l(z), r(z))$, so $g(z) = m(a, b) = f(z)$. Since $F$ is free on $z$, $g = f$. So for all $a$ and $b$ there is exactly one homomorphism with these values.
:::

## Problems

:::write no-two proof | How a group sees small groups
For a group $G$ and $n \ge 1$ let $h_n(G)$ be the number of homomorphisms from $G$ to $\mathbb{Z}/n$.

1. Find $h_n(\mathbb{Z}^k)$, and $h_n(\mathbb{Z}/m)$ for $m \ge 1$.
2. Show with these numbers that $\mathbb{Z}/4$ and $\mathbb{Z}/2 \times \mathbb{Z}/2$ are not isomorphic.
3. The free group on two letters and $\mathbb{Z}^2$ are not isomorphic, since only one of them is abelian. Do the numbers $h_n$ show it?
4. Find a finite group that shows it by a count.
+++ hint
A homomorphism from $\mathbb{Z}/m$ to $\mathbb{Z}/n$ is given by an element $g$ with $mg = 0$. For the last part, count the homomorphisms into the group of the permutations of three things.
+++
1. $\mathbb{Z}^k$ is free on $k$ elements in the class of the abelian groups. So $h_n(\mathbb{Z}^k) = n^k$. For $\mathbb{Z}/m$ one counts the $g$ in $\mathbb{Z}/n$ with $mg = 0$, that is, the multiples of $\frac{n}{d}$ with $d = \gcd(m, n)$. There are $d$ of them.
2. $h_2(\mathbb{Z}/4) = 2$. A homomorphism from $\mathbb{Z}/2 \times \mathbb{Z}/2$ to $\mathbb{Z}/2$ is given by the values at $(1, 0)$ and $(0, 1)$, and every choice will do. So there are $4$.
3. No. Both have $n^2$ homomorphisms to $\mathbb{Z}/n$. For the free group this is always so, and for $\mathbb{Z}^2$ it is so because $\mathbb{Z}/n$ is abelian.
4. In the group of the six permutations of three things there are $36$ pairs, so there are $36$ homomorphisms from the free group. From $\mathbb{Z}^2$ one gets only the pairs of permutations that commute. There are $18$ of these. Any other finite group that is not abelian will do as well.
:::

:::write hotel proof | Packing sequences
Let $V$ be the real vector space of all sequences $(v_0, v_1, v_2, \dots)$. Define linear maps from $V$ to $V$: $l(v) = (v_0, v_2, v_4, \dots)$ and $r(v) = (v_1, v_3, v_5, \dots)$, and let $m(v, w) = (v_0, w_0, v_1, w_1, \dots)$.

1. Check that $V$ with $m$, $l$, $r$ satisfies the three laws.
2. Show that $V$ and $V \times V$ are isomorphic as vector spaces.
3. Can this happen with a vector space that has a finite basis with at least one element?
+++ hint
For the second part, which map from $V \times V$ to $V$ do you have?
+++
1. In $m(v, w)$ the entries at the even places are those of $v$, and at the odd places those of $w$. So $l(m(v, w)) = v$ and $r(m(v, w)) = w$. And if one takes a sequence apart into its even and its odd places and puts them together again, one has the sequence back: $m(l(v), r(v)) = v$.
2. The map $m : V \times V \to V$ is linear, for one adds and multiplies entry by entry on both sides. By the three laws it is a bijection, with the inverse $v \mapsto (l(v), r(v))$.
3. No. If $V$ has a basis with $n$ elements, then $V \times V$ has one with $2n$ elements. Isomorphic spaces have bases of the same size, so $n = 2n$ and $n = 0$.
:::
