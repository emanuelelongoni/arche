---
id: dev.alg.structures.distributive.eight-cases
title: Which algebras cannot be taken apart any further?
status: draft
commission: the reading "smallest-pieces" of the inquiry "structures" in docs/proposals/levels (lane algebra of docs/commissions/first-readings)
checks: dev.alg.structures.distributive.eight-cases/checks/
mathematics: dev.alg.structures.distributive.eight-cases/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Take three numbers, say $12$, $18$ and $40$. Any two of them have a greatest common divisor: $6$, $2$ and $4$. The least common multiple of these three is $12$.

Now the other way round. Any two of them have a least common multiple: $36$, $360$ and $120$. The greatest common divisor of these three is $12$ again.

Is it always so? For all positive whole numbers $a$, $b$, $c$,

$$\begin{aligned} & \operatorname{lcm}\big(\gcd(a, b), \gcd(b, c), \gcd(c, a)\big) \\ &\quad = \gcd\big(\operatorname{lcm}(a, b), \operatorname{lcm}(b, c), \operatorname{lcm}(c, a)\big) . \end{aligned}$$

This is true, and to prove it for all numbers one has to try only *eight* cases. In them $a$, $b$ and $c$ are $0$ or $1$. The greatest common divisor is replaced by the smaller of two numbers, and the least common multiple by the larger. [Here they are.][^eight]

::live alg-structures/windows

[^eight]: ![eight]
  Each column is one case, and a dark dot is $1$. Below stands the left side, and under it the right side. Both say what the majority of $a$, $b$, $c$ says.

:::write guess line
There are infinitely many numbers and only eight cases. How could eight cases know about all numbers? A guess in one line.
:::

## Looking through windows

First a simpler question. An hour on a six-hour clock is known as soon as one knows its remainder by $3$ and its remainder by $2$. Each remainder is a *window*: through it one sees less, but one can still calculate. If two hours differ, one of the two windows shows it.

A window is a homomorphism from $A$ onto some algebra. It is given by a [congruence][^congruence] $\alpha$, and what one sees is $A/\alpha$. A family of windows shows everything if any two different elements look different in at least one window. For the congruences this says that their intersection is equality.

[^congruence]: An equivalence relation that respects the operations, or *keys*, of $A$. The classes form an algebra $A/\alpha$, called a quotient. [Which relations do this](/read/dev.alg.structures.quotient.what-one-may-forget).

:::atom alg.structures.subdirect | Subdirect products
A *subdirect product* of algebras $A_i$ is a subalgebra $B$ of their product such that each projection $B \to A_i$ is surjective.

If congruences $\alpha_i$ on $A$ have equality as their intersection, then $a \mapsto ([a]_{\alpha_i})$ is an isomorphism of $A$ with a subdirect product of the quotients $A/\alpha_i$.
:::

This is less than we asked for when [two quotients should make up the whole](/read/dev.alg.structures.two-factors.three-corners). There every place of the table had to be taken. Now places may stay empty. The chain $0 < 1 < 2$, with the smaller and the larger as keys, could not be split into a product, for three is a prime number. But two windows show it completely. One asks "is it at least $1$?", the other "is it $2$?". So the chain [sits in a square][^square], with one corner empty.

[^square]: ![square]
  The chain with three elements as three corners of a square. To the right: at least $1$. Upwards: equal to $2$. The hollow corner stays empty.

Why is this so useful? Let an equation be given, such as the one at the beginning. *If it holds in every window of a family that shows everything, it holds in $A$.* For if the two sides were different elements of $A$, some window would show the difference. So one may check an equation in the windows. And the less there is to see in a window, the less there is to check.

::drills windows

## A pair that always goes first

How far can one go on? Look at a four-hour clock, with the hours $0, 1, 2, 3$. Its windows are few. Whoever glues any two different hours $x$ and $y$ has glued $0$ with $y - x$, which is $1$, $2$ or $3$. Twice this is glued with $0$ as well, and one of the two is $2$. So $0$ and $2$ look the same in *every* window except the one that shows everything.

So the four-hour clock [cannot be taken apart][^four]. Open all windows but the one that shows everything, and still nobody sees the difference between $0$ and $2$.

[^four]: ![four]
  The congruences of the four-hour clock and of the six-hour clock, each above those it contains. On the left everything passes through one point. On the right there are two ways up.

:::atom alg.structures.irreducible-pieces | Irreducible algebras
An algebra is *subdirectly irreducible* if in every family of congruences whose intersection is equality one member is already equality. We also call it a *piece*.

This is so exactly when among all congruences other than equality there is a least one.
:::

A *least* one means one that is contained in all others. It glues some pair of different elements. This pair is the first to go: whatever one glues, this pair is glued too.

:::pause
Prove that the two descriptions agree. Take the intersection $\mu$ of all congruences other than equality.
+++
If the algebra is irreducible, $\mu$ is not equality, since no member of the family is equality. So $\mu$ itself is one of these congruences, and it is contained in all others. Conversely, let there be a least one, $\mu$. If no member of a family is equality, each member contains $\mu$, so the intersection contains $\mu$ and is not equality.

If there are no congruences other than equality at all, the algebra has at most one element. For the empty family the intersection is the relation that always holds, which is then equality. So an algebra with at most one element is not irreducible, as $1$ is not a prime number.
:::

::drills irreducible

## There are always enough windows

The four-hour clock is a piece. The six-hour clock is made of two pieces. Is every algebra made of pieces, even an infinite one? We must find, for any two different elements $a$ and $b$, a window that shows their difference and is itself irreducible.

Here is the idea. Glue as much as you can without gluing $a$ and $b$. Go on until any further gluing would make $a$ and $b$ equal. In the quotient that is left, the classes of $a$ and $b$ are the pair that goes first. So this quotient is irreducible.

"Go on until" needs a reason if there is no end in sight. Suppose we have a non-empty chain of congruences: of any two of them one is contained in the other. Let none of them relate $a$ to $b$. Take all their pairs together. This is again a congruence: to calculate with finitely many related pairs, one needs only finitely many of the relations, and the largest of these has all of the pairs. And it does not relate $a$ to $b$. So every non-empty chain has an upper bound. And there is at least one congruence that does not relate $a$ to $b$, namely equality. So [Zorn's lemma][^zorn] gives one that cannot be enlarged without relating them.

[^zorn]: If in an ordered set, which is not empty, every non-empty chain has an upper bound in the set, then the set has a maximal element. [The same argument gives a basis of every vector space](/read/dev.lin.bases.existence.always-a-basis).

:::atom alg.structures.irreducible-pieces | Every algebra is made of pieces (Birkhoff)
For any two different elements $a$ and $b$ of an algebra $A$ there is a congruence $\alpha$ that does not relate them such that $A/\alpha$ is subdirectly irreducible.

So every algebra is isomorphic to a subdirect product of subdirectly irreducible ones, and these are quotients of $A$.
:::

:::pause
Let $\alpha$ be a congruence that does not relate $a$ to $b$, while every larger one does. Why is there a least congruence on $A/\alpha$ other than equality?
+++
The congruences on $A/\alpha$ [come from the congruences on $A$ that contain $\alpha$](/read/dev.alg.structures.first.once-for-all). All of them except $\alpha$ itself relate $a$ to $b$. So all congruences on $A/\alpha$ other than equality relate $[a]$ to $[b]$. Then so does their intersection. As $[a] \ne [b]$, the intersection is not equality, and it is the least one.
:::

## Cut at one element

It remains to find the pieces for the greatest common divisor and the least common multiple. These are the two keys of a [lattice][^lattice], $\wedge$ and $\vee$. In this lattice each of them can be distributed over the other,

:::aloud
$x\wedge(y\vee z)$ | x meet, y join z
$x\vee(y\wedge z)$ | x join, y meet z
:::

$$\begin{aligned} x \wedge (y \vee z) &= (x \wedge y) \vee (x \wedge z) , \\ x \vee (y \wedge z) &= (x \vee y) \wedge (x \vee z) . \end{aligned}$$

[^lattice]: In a lattice any two elements $x$, $y$ have a greatest lower bound $x \wedge y$ and a least upper bound $x \vee y$. For the positive whole numbers with "divides" as the order these are $\gcd$ and $\operatorname{lcm}$.

Such a lattice is called [*distributive*](/atom/grp.order.distributive-lattice). Each of the two laws follows from the other. The subsets of a set satisfy both, with $\cap$ and $\cup$. So do the positive whole numbers: each prime number occurs with certain exponents, one only takes the smaller and the larger of these, and for numbers in a row the two laws are quickly checked.

Think of subsets for a moment, and fix one of them, $F$. If somebody tells you $X \cap F$, you know $X$ inside $F$. If somebody tells you $X \cup F$, you know $X$ outside $F$. Unless $F$ is empty or everything, each of the two forgets something. Together [they forget nothing][^cut].

[^cut]: ![cut]
  Left: $X \cap F$ knows $X$ inside $F$. Right: $X \cup F$ knows $X$ outside $F$.

The same works in every distributive lattice, where nobody has spoken of points or of an inside. Fix an element $a$, and look through the two windows $x \mapsto x \wedge a$ and $x \mapsto x \vee a$. The two laws say that the first map respects $\vee$ and the second respects $\wedge$. The rest is true in every lattice, such as $(x \wedge y) \wedge a = (x \wedge a) \wedge (y \wedge a)$. So both maps are homomorphisms.

:::pause
Let $x \wedge a = y \wedge a$ and $x \vee a = y \vee a$. Show that $x = y$. Begin with $x = x \wedge (x \vee a)$, which is true in every lattice.
+++
$$\begin{aligned} x &= x \wedge (x \vee a) = x \wedge (y \vee a) \\ &= (x \wedge y) \vee (x \wedge a) = (x \wedge y) \vee (y \wedge a) \\ &= y \wedge (x \vee a) = y \wedge (y \vee a) = y . \end{aligned}$$
The assumption on $\vee$ is used twice, the one on $\wedge$ once, and the law twice, once in each direction.
:::

Now let the lattice be irreducible. The two windows show everything, so one of them alone already does. When does $x \wedge a$ show everything? The elements $x \vee a$ and $a$ look the same in this window, for both give $a$. So they must be equal, for every $x$. This says that $a$ is the greatest element. In the same way, if $x \vee a$ shows everything, then $a$ is the least element.

But $a$ was *any* element. So every element is the greatest one or the least one. There are at most two. With one element or none the lattice is not irreducible, as we saw. With two it is: the only congruence other than equality glues both, so it is the least one.

:::atom alg.structures.distributive | Distributive lattices are lattices of sets
A distributive lattice is subdirectly irreducible exactly when it has exactly two elements.

So for every distributive lattice $L$ there are a set $S$ and an injective map from $L$ to the subsets of $S$ that sends $\wedge$ to $\cap$ and $\vee$ to $\cup$.
:::

The second part follows from the first. What one sees in a window is again a distributive lattice. There are enough irreducible windows, and through each of them one sees only two elements, $0$ below $1$. Let $S$ be the set of these windows, and send $x$ to the set of all windows that show $1$ for $x$. A window shows $1$ for $x \wedge y$ if it does so for both, and for $x \vee y$ if it does so for at least one.

## Back to the eight cases

:::recall guess
This was your guess.
:::

Take three numbers $a$, $b$, $c$, and suppose that the two sides of our equation are different. Then some window shows the difference, and in it there are only $0$ and $1$. So $a$, $b$, $c$ are seen there as zeros and ones, and this is one of the eight cases. In none of them do the sides differ. Hence the equation holds, for whole numbers, for sets, and in every distributive lattice, also in those that nobody has thought of yet.

For the whole numbers one can name enough windows. Take a prime number $p$ and an exponent $k \ge 1$, and ask: does $p^k$ divide the number? It divides a greatest common divisor if it divides both numbers, and a least common multiple if it divides at least one of them. And two different numbers differ in the answer to at least one of these questions.

::live alg-structures/windows show=windows

:::pause
Is the distributive law itself needed? Try the equation in the lattice of the subgroups of $\mathbb{Z}/2 \times \mathbb{Z}/2$, with the three subgroups that have two elements.
+++
Yes, it is needed. Any two of them have the intersection $\{0\}$ and together they generate everything. So one side is $\{0\}$ and the other is the whole group. The equation fails. This lattice is a piece too: [its only congruences are the two that every algebra has](/atom/x.alg.structures.diamond). It has five elements, and no homomorphism leads from it onto a lattice with two.
:::

::drills cases

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Congruences that have only equality in common are windows that together show everything. An equation can be checked in the windows.
- An algebra cannot be taken apart if there are two different elements that are glued whenever anything is glued.
- Every algebra is made of such pieces. To see the difference between $a$ and $b$, glue as much as you can without gluing them.
- In a distributive lattice $x \wedge a$ and $x \vee a$ together know $x$. So the only piece has two elements.
- So a table of zeros and ones decides whether an equation in $\wedge$ and $\vee$ holds in all distributive lattices.
:::

:::write whole-proof proof | The only piece, from memory
Let $L$ be a distributive lattice that is subdirectly irreducible. Prove that $L$ has at most two elements. You may use that $x \wedge a$ and $x \vee a$ together determine $x$.
+++ hint
What does it mean for a subdirectly irreducible algebra that two homomorphisms together tell all elements apart?
+++ hint
Suppose that $x \mapsto x \wedge a$ is injective. Find two elements with the same value.
+++
Let $a$ be any element of $L$. The maps $x \mapsto x \wedge a$ and $x \mapsto x \vee a$ are homomorphisms, by the distributive laws. For each of them "same value" is a congruence, and the intersection of the two is equality. Since $L$ is irreducible, one of the two is equality, so one of the maps is injective.

If the first is, then $(x \vee a) \wedge a = a = a \wedge a$ gives $x \vee a = a$ for all $x$. So $a$ is the greatest element. If the second is, then $(x \wedge a) \vee a = a = a \vee a$ gives $x \wedge a = a$ for all $x$. So $a$ is the least element.

Hence every element is the greatest or the least one, and there are at most two.
:::

## Problems

:::write cuts proof | A real number as a set of answers
The real numbers with "the smaller" and "the larger" of two numbers form a distributive lattice. For each real number $q$ let $w_q(x)$ be $1$ if $q < x$, and $0$ otherwise.

1. Show that $w_q$ is a homomorphism onto the lattice $0 < 1$.
2. Show that the windows $w_q$ with rational $q$ together show every difference. Do those with whole $q$ do so?
3. For which sets $Q$ of real numbers do the windows $w_q$ with $q$ in $Q$ show every difference?
+++ hint
When does $w_q$ tell $x$ and $y$ apart, if $x < y$?
+++
1. If $x \le y$, then $w_q(x) \le w_q(y)$. So the larger of two numbers goes to the larger of the two values, and the smaller to the smaller. Both values occur, at $q$ and at $q + 1$.
2. Let $x < y$. Then $w_q$ tells them apart exactly when $x \le q < y$. Between two different real numbers there is always a rational one, so the rational windows show every difference. The whole ones do not: no whole $q$ satisfies $\frac13 \le q < \frac12$.
3. Exactly those with an element in every interval $x \le q < y$ with $x < y$. This is the same as an element in every interval $x < q < y$, for one can make the interval a little smaller. Such a set is called dense in the line.

So a real number is known from the set of all rational numbers below it. This is how [Dedekind built the real numbers](/read/dev.ana.line.supremum.the-missing-border) from the rational ones.
:::

::problem x.alg.structures.irreducible-groups
