---
id: dev.ring.gcd.prime-criterion.worst-exception
title: Is it enough to look at the prime ideals?
status: draft
commission: the reading "enough-to-look-at-prime-ideals" of the inquiry "unique-factorisation" in docs/proposals/levels/designs/unique-factorisation.yaml (issue 1597)
mathematics: dev.ring.gcd.prime-criterion.worst-exception/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

You want to know whether in a certain integral domain every ideal [has one generator][^one]. There are very many ideals, and you have looked only at [the prime ones][^prime]. All of them have one generator.

[^one]: An *ideal* contains $0$, all sums of its elements and all their multiples. It has one generator $a$ if it consists of the multiples of $a$. We write it $(a)$. [Why does one generator for every ideal make factorisation unique?](/read/dev.ring.factors.pid-unique.two-halves)

[^prime]: An ideal $P$ is *prime* if it is not the whole ring, and contains a product only if it contains one of the factors. [What is the value of a ring element at a point?](/read/dev.ring.points.first.what-is-a-value)

Can there still be an exception somewhere among the others? *There cannot.* This is a strange thing. Usually one has to examine all cases, and here a small part of them answers for the rest.

:::write guess line
Suppose that there were an exception. Where would you look for a contradiction: at a small exception or at a large one? One line.
:::

## Make the exception as large as possible

One would like to begin with a small and simple exception. Let us do the opposite. We take an exception $M$ that cannot be enlarged: *$M$ has no single generator, but every ideal that contains $M$ and is not equal to $M$ has one.*

Such an $M$ is a very good place to work. As soon as we add anything to it, we get an ideal that we know completely.

We want to show that $M$ is prime. Then we have a contradiction, since the prime ideals are no exceptions. So suppose that $M$ is not prime. The whole ring is $(1)$ and is no exception, so $M$ is not the whole ring. Hence there are $a$ and $b$ outside $M$ whose product $ab$ is in $M$.

Now add $a$ to $M$. Let $H$ be the ideal of all $m + ra$ with $m$ in $M$ and $r$ in the ring. It is larger than $M$, so it has one generator, $H = (\alpha)$.

The element $b$ gives a second larger ideal. Let $J$ be the set of all $r$ such that $rh$ is in $M$ for every $h$ in $H$.

:::pause
Why is $J$ an ideal that contains $M$ and $b$? What does it have in common with $H$?
+++
Sums and multiples of elements of $J$ are again in $J$. An element of $M$ sends everything into $M$, so it is in $J$. And $b(m + ra) = bm + r \cdot ab$ is in $M$, so $b$ is in $J$.

As $b$ is not in $M$, the ideal $J$ is larger than $M$, too. So it also has one generator, $J = (j)$.
:::

:::pause
Show that $M = (\alpha j)$. *Hint:* an element $m$ of $M$ lies in $H$, so $m = r\alpha$. Why is $r$ in $J$?
+++
$j$ is in $J$ and $\alpha$ is in $H$, so $\alpha j$ is in $M$, and with it all its multiples.

Conversely let $m$ be in $M$. Then $m = r\alpha$ for some $r$. Every $h$ in $H$ is a multiple of $\alpha$, say $h = s\alpha$. So $rh = s \cdot r\alpha = sm$ is in $M$. Hence $r$ is in $J$, so $r = tj$, and $m = t\alpha j$.
:::

So $M$ has one generator after all, a contradiction. A largest exception would have to be prime.

:::atom ring.gcd.prime-criterion | It is enough to look at the prime ideals
Let $R$ be an integral domain in which every prime ideal has one generator. Then every ideal of $R$ has one generator.
:::

## Is there a largest exception?

One question is open. Suppose that there are exceptions. Is there one that cannot be enlarged? One could enlarge an exception, enlarge the result again, and never come to an end.

Here [Zorn's lemma][^zorn] helps. It says: *if for every chain of exceptions there is an exception that contains all of them, then there is an exception that cannot be enlarged.* A *chain* is a set of ideals such that of any two of them one contains the other.

[^zorn]: It follows from the axiom of choice, and we use it without proof. It was used in the same way for subgroups: [What makes sure that a proper subgroup lies in a maximal one?](/read/dev.grp.foundations.finitely-generated-has-maximal.just-before-everything)

:::pause
Take a nonempty chain of ideals without single generators. Let $U$ be the union of all of them. Why is $U$ an ideal? Suppose that $U = (u)$. Find a contradiction.
+++
If $x$ and $y$ are in $U$, each lies in some member of the chain. One of these two members contains the other, so both elements lie in the larger one, and so does $x + y$. Multiples are clear.

If $U = (u)$, the generator $u$ lies in some member $I$ of the chain. Then $(u) \subseteq I \subseteq U = (u)$. So $I = (u)$ has one generator. But the members of the chain have none.
:::

So the union of a nonempty chain of exceptions is again an exception. For the empty chain one can take any exception, since we suppose that there is one. So there is a largest exception, in the sense that it cannot be enlarged. There may be many such.

:::pause
Why did this work for the property "has no single generator"? Would it also work if one looks for a *smallest* exception?
+++
A generator is a single element, so it appears already in one member of the chain. This is why the union has no new generator.

For smallest exceptions one would take the intersection of a chain. It may have one generator though the members have none. For example take the polynomials in $X$ and $Y$ with rational coefficients, and for each $n \ge 0$ the ideal of all $X^n(aX + bY)$ with polynomials $a$ and $b$. None of these ideals [has a single generator][^xy], and each contains the next. But only $0$ is divisible by every power of $X$, so the intersection is $\{0\} = (0)$. So here the argument does not work.
:::

[^xy]: For $n = 0$ a generator would divide $X$ and $Y$, so it would be a constant other than $0$. But every $aX + bY$ is $0$ at the point $(0, 0)$. For $n \ge 1$ a generator is $X^nc$, and cancelling $X^n$ one sees that $c$ would generate the ideal for $n = 0$.

:::recall guess
Compare with your guess.
:::

::drills largest

## The same proof for other exceptions

Now let $S$ be a set of elements of a commutative ring, such as "all powers of one element". Let $S$ contain $1$ and with two elements their product. We look for an ideal that *avoids* $S$, that is, contains no element of $S$, and is as large as possible.

:::atom ring.spec.separation | A largest ideal that avoids a set is prime
Let $I$ be an ideal of a commutative ring, and let $S$ be a set that contains $1$ and with two elements their product. If $I$ contains no element of $S$, then among the ideals that contain $I$ and no element of $S$ there is one that cannot be enlarged. Every such ideal is prime.
:::

Again the union of a nonempty chain is allowed, and for the empty chain one takes $I$. So Zorn's lemma gives a largest one. [Let $M$ be such an ideal][^hit].

[^hit]: ![hit]
  $M$ contains no element of $S$. But both larger ideals contain one. The product of these two elements is in $S$ as well. It lies in both larger ideals, but not in $M$.

:::pause
Let $a$ and $b$ be outside $M$. Show that $ab$ is outside $M$. *Hint:* add $a$ to $M$, and add $b$ to $M$. What do these larger ideals contain?
+++
Both larger ideals contain an element of $S$, because $M$ cannot be enlarged. So there are $s = m + ra$ and $s' = m' + r'b$ in $S$, with $m, m'$ in $M$. The product is
$$ss' = mm' + mr'b + ram' + rr'\,ab .$$
The first three terms are in $M$. If $ab$ were in $M$, then $ss'$ would be in $M$. But $ss'$ is in $S$. So $ab$ is not in $M$. And $M$ is not the whole ring, because $1$ is in $S$.
:::

Compare the two proofs line by line:

| | no single generator | avoids $S$ |
|---|---|---|
| exception | $M$ without generator | $M$ without element of $S$ |
| larger ideals | have a generator | contain an element of $S$ |
| from two of them, if $ab$ is in $M$ | $\alpha j$ generates $M$ | $ss'$ is in $M$ |
| so | $M$ is prime | $M$ is prime |

In both cases *the property of the two larger ideals is passed on to a product. If $ab$ were in $M$, this product would fall back into $M$, and $M$ would be no exception.*

::proofs fall-back

::live ring-avoid/own-avoid

## Unique factorisation

Now we can also ask the prime ideals about factorisation. *Unique* always means: up to the order of the factors and up to units, as in $6 = 2 \cdot 3 = (-3)(-2)$. An element is [prime][^el] if it is not $0$ and generates a prime ideal.

[^el]: That is, it is neither $0$ nor a unit, and it divides a product only if it divides one of the factors.

:::atom ring.factors.kaplansky | Prime ideals know whether factorisation is unique
Let $R$ be an integral domain. Factorisation into irreducible elements exists and is unique in $R$ if and only if every prime ideal other than $\{0\}$ contains a prime element.
:::

One direction is short.

:::pause
Suppose that factorisation into irreducible elements exists and is unique, and let $P \ne \{0\}$ be a prime ideal. Find a prime element in $P$.
+++
Take $a \ne 0$ in $P$. It is no unit, because $P$ is not the whole ring. So it is a product of irreducible elements. As $P$ is prime, it contains one of them. As factorisation is unique, [irreducible elements are prime][^irr]. So this one is a prime element in $P$.
:::

[^irr]: Let an irreducible $q$ divide $ab$. If $a$ or $b$ is $0$ or a unit, $q$ divides $a$ or $b$. Otherwise write $ab = qc$, and factor $a$, $b$ and, if it is not a unit, $c$. As $ab$ has only one factorisation, $q$ is up to a unit one of the factors of $a$ or of $b$.

For the other direction let $S$ be the set of all units and all products of a unit and prime elements. It contains $1$ and with two elements their product. We need one more fact about it: *if a product $ab$ is in $S$, then $a$ and $b$ are in $S$.*

:::pause
Prove this fact. *Hint:* let $ab = up_1 \cdots p_n$, and use induction on $n$. What does $p_n$ divide?
+++
For $n = 0$ the product $ab$ is a unit, so $a$ and $b$ are units. Let $n \ge 1$. The prime element $p_n$ divides $a$ or $b$, say $a = p_na'$. Cancel $p_n$: then $a'b = up_1 \cdots p_{n - 1}$. By induction $a'$ and $b$ are in $S$. So $a = p_na'$ is in $S$, too.
:::

Now suppose that some $c \ne 0$ is not in $S$. By the fact no multiple of $c$ is in $S$. So the ideal $(c)$ avoids $S$. By the theorem above there is a prime ideal $P$ that contains $c$ and avoids $S$. It is not $\{0\}$, so it contains a prime element. But this is in $S$, a contradiction.

So every element other than $0$ is a unit or a product of prime elements and a unit. And [factorisations into prime elements are unique][^match].

[^match]: [Why does one generator for every ideal make factorisation unique?](/read/dev.ring.factors.pid-unique.two-halves) A prime factor of one side divides a factor of the other side. An irreducible element that is a product of a unit and prime elements is a unit times one prime element, so all irreducible elements are prime.

::drills avoid

:::write whole-proof proof | A largest ideal that avoids a set, from memory
Let $R$ be a commutative ring, and let $S$ be a set of elements that contains $1$ and with two elements their product. Let $M$ be an ideal that contains no element of $S$, and suppose that every ideal that contains $M$ and is not $M$ contains an element of $S$. Prove that $M$ is prime.
+++ hint
Let $a$ and $b$ be outside $M$, and add each of them to $M$.
+++
As $1$ is in $S$, it is not in $M$, so $M$ is not the whole ring.

Let $a$ and $b$ be outside $M$. The set of all $m + ra$ with $m$ in $M$ and $r$ in $R$ is an ideal that contains $M$ and $a$. So it contains some $s = m + ra$ in $S$. In the same way there is an $s' = m' + r'b$ in $S$ with $m'$ in $M$.

Then $ss' = m(m' + r'b) + ram' + rr'ab$ is in $S$, so it is not in $M$. The first two terms are in $M$. So $rr'ab$ is not in $M$, and hence $ab$ is not in $M$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To exclude exceptions, take one that cannot be enlarged. Then every larger ideal is known.
- Suppose that there is an exception and that the union of every nonempty chain of exceptions is an exception. Then Zorn's lemma gives one that cannot be enlarged.
- For "no single generator" and for "avoids $S$" a largest exception is a prime ideal. In the second case $S$ has to contain $1$ and all products of its elements.
- In an integral domain it is enough to look at the prime ideals, if one wants to know whether every ideal has one generator, or whether factorisation exists and is unique.
:::

## Problems

:::write zero-at-every-point proof | Zero at every point
Let $R$ be a commutative ring. Prime ideals are the points of $R$, and an element $a$ is *zero at the point $P$* if it lies in $P$.

(a) Let $a^n = 0$ for some $n \ge 1$. Show that $a$ is zero at every point.

(b) Let no power of $a$ be $0$. Show that there is a point where $a$ is not zero.

(c) Find all elements that are zero at every point in the ring of remainders modulo $72$.

(d) A real function that is zero at every point is the function $0$. What is different here?
+++ hint
For (b) use the set $S$ of all powers of $a$, with $a^0 = 1$, and the ideal $\{0\}$.
+++
(a) $a^n = 0$ lies in every prime ideal $P$. A prime ideal contains with a product one of its factors, so it contains $a$.

(b) The set $S$ of the powers $1, a, a^2, \dots$ contains with two elements their product, and it does not contain $0$. So the ideal $\{0\}$ avoids $S$. By the theorem there is a prime ideal that avoids $S$. It does not contain $a$.

(c) By (a) and (b) these are the elements with a power that is $0$. $72 = 2^3 \cdot 3^2$ divides a power of $a$ exactly if $2$ and $3$ divide $a$. So they are the multiples of $6$: $0, 6, 12, \dots, 66$.

(d) An element of a ring is not always determined by its values at the points. The number $6$ modulo $72$ is not $0$, but it is zero everywhere. Among the real functions there is no such element, because a power of a function $f \ne 0$ is not $0$.
:::
