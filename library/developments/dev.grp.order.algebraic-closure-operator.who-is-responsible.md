---
id: dev.grp.order.algebraic-closure-operator.who-is-responsible
title: Which closures come from operations?
status: draft
commission: the reading "finitely-many-reasons" of the inquiry "two-orders" in docs/proposals/levels (lane algebra of docs/commissions/first-readings)
checks: dev.grp.order.algebraic-closure-operator.who-is-responsible/checks/
mathematics: dev.grp.order.algebraic-closure-operator.who-is-responsible/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

Begin with the numbers $\frac11, \frac12, \frac13, \frac14, \dots$ and [close][^close] this set in two ways.

First add everything that can be reached by adding and subtracting. Now $\frac56$ is in the set. Ask it: "Who has brought you in?" It answers: "$\frac12$ and $\frac13$." Every new number can give such an answer.

Then begin again, and add instead the limits of all convergent sequences of numbers from the set. There is just one new number, $0$. Ask it: "Who has brought you in?" Was it $\frac12$? Leave $\frac12$ out, and $0$ is still a limit. Was it one of the first thousand? Leave them all out, and $0$ is still a limit. [Nobody in particular has done it][^nobody].

[^close]: A *closure operator* $c$ on a set $X$ makes from each subset $A$ a subset $c(A)$, such that $A \subseteq c(A)$, such that $A \subseteq B$ gives $c(A) \subseteq c(B)$, and such that $c(c(A)) = c(A)$. The sets with $c(A) = A$ are called *closed*. The intersection of closed sets is closed, and $c(A)$ is the smallest closed set around $A$. [More about closing](/read/dev.grp.order.closure-operator.rubber-band).

[^nobody]: ![nobody]
  The numbers $1, \frac12, \frac13, \dots$ and their limit. Any finite number of them may be taken away, and $0$ (the ring) is still the limit.

:::write guess line
In which of the closures that you know can each new element name finitely many old ones that are responsible? And what have these closures in common? Guess.
:::

## Finitely many are responsible

:::atom grp.order.algebraic-closure-operator | Algebraic closure operators
A closure operator $c$ on $X$ is *algebraic* if for each $A \subseteq X$ and each $x$ in $c(A)$ there is a finite subset $F$ of $A$ with $x$ in $c(F)$.

This is the case exactly when the following is true: let $\mathcal D$ be a family of closed sets, not empty, such that any two members of $\mathcal D$ are both contained in some member of $\mathcal D$. Then the union of $\mathcal D$ is closed.
:::

A growing sequence of closed sets $C_1 \subseteq C_2 \subseteq C_3 \subseteq \dots$ is such a family. So if a closure is algebraic, one can go on enlarging for ever and then collect everything, and the result is closed.

:::pause
Let $c$ be algebraic, and let $C$ be the union of closed sets $C_1 \subseteq C_2 \subseteq \dots$. Show that $C$ is closed. Where do you use that a set is finite?
+++
Let $x$ be in $c(C)$. Then $x$ is in $c(F)$ for a finite subset $F$ of $C$. Each element of $F$ lies in one of the sets $C_n$. As there are only finitely many, one $C_n$ is large enough to contain all of $F$. So $x$ is in $c(F) \subseteq c(C_n) = C_n$, and this is part of $C$.
:::

The proof for a family $\mathcal D$ is the same. And conversely, suppose that all such unions are closed. For a set $A$ take all $c(F)$ with $F$ a finite subset of $A$. Two of them, $c(F)$ and $c(G)$, lie in $c(F \cup G)$. So their union is closed. It contains $A$, and so it contains $c(A)$. This says that each element of $c(A)$ lies in some $c(F)$.

Not every closure is of this kind. The limits are one example. Here is another one, with whole numbers only.

:::atom grp.order.false-every-closure-is-finitary | Too much to hope for
*"Every closure operator is algebraic."*

Call a subset of $\{0, 1, 2, \dots\}$ closed if it is finite or contains all numbers. Intersections of closed sets are closed. But the sets $\{0\}$, $\{0, 2\}$, $\{0, 2, 4\}, \dots$ are closed, and their union is not.
:::

Here the closure of the even numbers is everything. The number $1$ belongs to it, and no finite set of even numbers is responsible.

::drills finite

## Where operations are at work

Let $A$ be an [algebra][^algebra], with any keys, and let $S$ be a subset. Each element of the generated subalgebra $\langle S \rangle$ is [the value of a term](/read/dev.alg.laws.unique-reading.open-places) at elements of $S$. A term is a finite word, and so it mentions only finitely many elements. They are the ones that are responsible.

[^algebra]: An *algebra* is a set with some operations. We call them *keys*, as on a calculator. A key with $n$ places takes $n$ elements and returns one, and $n$ is always finite. A key without places is a fixed element. A subset that is closed under all keys is a *subalgebra*. The empty set counts too, if there are no keys without places.

So generating by keys is always algebraic. And now the other direction, which is less expected.

:::atom alg.closure.subalgebras | The closures that come from operations (Birkhoff and Frink)
Let $A$ be an algebra. Then $S \mapsto \langle S \rangle$ is an algebraic closure operator on $A$.

Conversely, let $c$ be an algebraic closure operator on a set $X$. Then one can choose keys on $X$ such that the closed sets of $c$ are exactly the subalgebras.
:::

*Finitely many reasons, and operations with finitely many places: this is the same.* How do you find keys when only the closed sets are given? Let us try a small case.

:::pause
Let $X = \{p, q, r\}$, and let all subsets be closed except $\{p, q\}$. Find one key with two places, such that the closed sets are exactly the subalgebras.
+++
Whoever has $p$ and $q$ must have $r$. So let $s(p, q) = r$. For all other pairs the key should bring nothing new: let $s(x, y) = x$. Then a subset is closed under $s$ unless it contains $p$ and $q$ and not $r$.
:::

::live grp-order/own-family show=keys

This is already the whole idea. For each finite set $F = \{a_1, \dots, a_n\}$ and each $x$ in $c(F)$ take a key with $n$ places. It sends $(a_1, \dots, a_n)$ to $x$, and every other list to its first entry. If $F$ is empty, the key has no place and is the element $x$. These are very many keys, and nobody would want to calculate with them. But they do what they should.

:::pause
Check it: why is each closed set closed under these keys? And why is a set that is closed under them closed for $c$? Where do you need that $c$ is algebraic?
+++
Let $C$ be closed for $c$. If the arguments $a_1, \dots, a_n$ lie in $C$, then $x$ is in $c(F) \subseteq c(C) = C$. For any other list in $C$ the value is one of the entries. So $C$ is closed under the keys.

Conversely, let $B$ be closed under the keys, and let $x$ be in $c(B)$. Since $c$ is algebraic, $x$ is in $c(F)$ for a finite $F \subseteq B$. The key for $F$ and $x$ has the value $x$ at elements of $B$. So $x$ is in $B$.
:::

:::recall guess
Compare with what you thought at the beginning.
:::

::drills keys

## Congruences are subalgebras too

Which [congruence][^congruence] is generated by a few pairs? Suppose that in $\mathbb{Z}/12$ somebody wants $0$ and $4$ to become equal, and also $0$ and $6$. What else must become equal?

[^congruence]: A *congruence* on an algebra $A$ is an equivalence relation that every key respects: related arguments give related values. It is enough to test the keys [in one place at a time](/read/dev.alg.structures.quotient.what-one-may-forget). We regard a relation as a set of pairs, so $\alpha \subseteq \beta$ says that $\beta$ relates at least what $\alpha$ relates.

By adding, each $a$ becomes equal to $a + 4$, and each $a$ to $a + 6$. This gives the congruences "modulo $4$" and "modulo $6$". But the union of the two is not transitive: $0$ is related to $6$, and $6$ to $6 + 8 = 14$, which is $2$ here, but $0$ and $2$ are related by neither. So $0$ and $2$ are related [by a chain][^chain]. With such chains one can go from each number to any other that has the same remainder modulo $2$, and no further. The number $2$ is the greatest common divisor of $4$ and $6$.

[^chain]: ![chain]
  The twelve remainders. Green steps change a number by $4$, red ones by $6$. The even numbers (dark) hang together, and so do the odd ones (light).

::live grp-order/own-chain

:::atom alg.closure.congruences | Congruences
The congruences on an algebra $A$, ordered by inclusion, form a complete lattice. The infimum of a family is its intersection. In the supremum two elements $a$ and $b$ are related exactly when there is a chain from $a$ to $b$ in which each step belongs to one of the congruences of the family. A chain may have no step at all, so $a$ is always related to $a$.

And one can choose keys on the set $A \times A$ of all pairs such that the congruences on $A$ are exactly the subalgebras.
:::

Why is "related by a chain" a congruence? One can go back along a chain, and one can join two. And if one applies a key in one place to every element of a chain, one gets a chain again.

So generating a congruence by pairs is also algebraic: when two elements become equal, finitely many of the given pairs are responsible.

Which keys does one take? [Think of the pairs as the cells of a square][^cells]. The pairs $(a, a)$ are keys without places. One key turns a pair round, $(a, b) \mapsto (b, a)$. For each key $s$ of $A$ there is one that works on both entries. And for transitivity?

[^cells]: ![cells]
  The pairs of four elements, with the first entry to the right and the second one upwards. The diagonal is always there. A dark point brings a hollow one, its mirror image. And from $(a, b)$ and $(b, d)$ comes $(a, d)$, the light green point. The mirror image of this last one is left out.

:::pause
Find a key $t$ with two places, defined for *all* pairs of pairs, that brings in transitivity and nothing else.
+++
Let $t\big((a, b), (b', d)\big) = (a, d)$ if $b = b'$, and let it be the first argument $(a, b)$ otherwise. In the second case nothing new comes. It is the same trick as before. So a set of pairs is closed under all these keys exactly when it contains the pairs $(a, a)$, with each pair its mirror image, with $(a, b)$ and $(b, d)$ also $(a, d)$, and when the keys of $A$ respect it. This is a congruence.
:::

::drills joins

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A closure is algebraic if each new element is there because of finitely many old ones.
- Then the union of a growing sequence of closed sets is closed. For limits this fails.
- The algebraic closures are exactly those that come from operations with finitely many places. For each finite reason invent a key.
- The supremum of congruences relates what is joined by a chain. Modulo $4$ and modulo $6$ together give modulo $2$.
- Congruences on $A$ are subalgebras of an algebra whose elements are the pairs.
:::

:::write whole-proof proof | Keys for a closure, from memory
Let $c$ be an algebraic closure operator on $X$. Find keys on $X$ whose subalgebras are exactly the closed sets of $c$, and prove it.
+++ hint
For each finite $F$ and each $x$ in $c(F)$ one key is enough.
+++
For each finite set $F = \{a_1, \dots, a_n\} \subseteq X$ and each $x$ in $c(F)$ let $s$ be the key with $n$ places with $s(a_1, \dots, a_n) = x$ and $s(b_1, \dots, b_n) = b_1$ for all other lists. For $F = \varnothing$ let it be the element $x$ itself.

If $C$ is closed, it is closed under the keys: at $(a_1, \dots, a_n)$ with all $a_i$ in $C$ the value lies in $c(F) \subseteq c(C) = C$, and at other lists the value is one of the entries.

If $B$ is closed under the keys and $x$ is in $c(B)$, there is a finite $F \subseteq B$ with $x$ in $c(F)$. The key for $F$ and $x$ takes the value $x$ at elements of $B$, so $x$ is in $B$. So $c(B) = B$.
:::

## Problems

::problem x.alg.closure.which

:::write maximal proof | Just before everything
Let $A$ be an algebra that is generated by finitely many elements. Call a subalgebra *proper* if it is not all of $A$.

1. Let $B_1 \subseteq B_2 \subseteq \dots$ be proper subalgebras. Show that their union is a proper subalgebra.
2. The rational numbers with addition, subtraction and $0$ are not generated by finitely many elements. Find proper subalgebras $B_1 \subseteq B_2 \subseteq \dots$ whose union is all of $\mathbb{Q}$.
3. Show that no proper subgroup of $\mathbb{Q}$ is maximal: strictly between it and $\mathbb{Q}$ there is always another one.
+++ hint
In the first part, if the union is everything, where are the generators?
+++ hint
For the third part let $B$ be maximal and $x$ not in $B$. Then $\frac{x}{n}$ is a sum of an element of $B$ and a multiple of $x$, for each $n \ge 1$. What does the group $\mathbb{Q}/B$ look like?
+++
1. The union is a subalgebra, since the closure is algebraic. If it were all of $A$, each of the finitely many generators would lie in some $B_n$, and then all of them in one $B_n$. But then $B_n = A$.
2. Let $B_n$ be the set of all fractions that can be written with the denominator $n! = 1 \cdot 2 \cdots n$. It is closed under addition and subtraction. A fraction $\frac{a}{b}$ with $b \ge 1$ lies in $B_b$. Since $n!$ divides $(n + 1)!$, we have $B_n \subseteq B_{n+1}$. And $B_n$ is proper, for $\frac{1}{n! + 1}$ is not in it. By the first part this proves once more that $\mathbb{Q}$ is not finitely generated.
3. Let $B$ be a maximal proper subgroup. Then the group $Q = \mathbb{Q}/B$ has no subgroups besides $\{0\}$ and $Q$, and $Q \neq \{0\}$. So each element $y \neq 0$ generates $Q$. Take $2y$: if it is $0$, then $Q$ has two elements, and otherwise $y$ is a multiple of $2y$, so $(2k - 1) y = 0$ for some $k$. In both cases $Q$ is finite, with $m \ge 2$ elements, say. Then $m z = 0$ for all $z$ in $Q$. But in $\mathbb{Q}$ each $x$ is $m \cdot \frac{x}{m}$, so each element of $Q$ is $m z$ for some $z$, and is $0$. This is a contradiction.

So a group may be without maximal subgroups. [If it is finitely generated and has more than one element](/read/dev.grp.foundations.finitely-generated-has-maximal.just-before-everything), this cannot happen, and the first part is the heart of the reason.
:::
