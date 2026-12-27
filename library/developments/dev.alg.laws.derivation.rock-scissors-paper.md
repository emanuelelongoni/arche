---
id: dev.alg.laws.derivation.rock-scissors-paper
title: How does one show that an equation does not follow?
status: draft
commission: the reading "what-follows" of the inquiry "laws" in docs/proposals/levels (lane algebra of docs/commissions/first-readings)
checks: dev.alg.laws.derivation.rock-scissors-paper/checks/
mathematics: dev.alg.laws.derivation.rock-scissors-paper/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Rock beats scissors, scissors beat paper, and paper beats rock. Let the product of two moves be the winner, and let a move times itself be itself. So $rs = r$, $sp = s$ and $pr = p$.

It does not matter who is named first, so $xy = yx$. And $xx = x$. Now somebody says: "From these two laws one can derive that brackets do not matter. I have not found the way yet, but give me time."

We need not give any time. [Look at this][^game]:

$$(rs)p = rp = p , \qquad r(sp) = rs = r .$$

[^game]: ![game]
  An arrow leads from the winner to the loser. The product of two different moves is the one from which the arrow comes.

There are infinitely many ways to try. A child's game with three moves shows that all of them will fail.

:::write guess line
So if the given laws hold in some example and another law fails there, that law cannot be derived from them. Now the other direction. Suppose that nobody can derive it. Must there be an example in which the given laws hold and it fails? Guess.
:::

## What is a derivation?

Let us first look at one that succeeds. Suppose that of two operations $\wedge$ and $\vee$ we know only

$$x \wedge (x \vee y) \approx x , \qquad x \vee (x \wedge y) \approx x .$$

Then $x \vee x \approx x$ follows, although it says something about $\vee$ alone. [Here is the way][^steps]:

$$x \vee x \;\approx\; x \vee \big(x \wedge (x \vee x)\big) \;\approx\; x .$$

[^steps]: ![steps]
  The three terms as trees. Red: the part that is exchanged next. In the second tree it is the whole term.

In the first step the second $x$ is replaced by $x \wedge (x \vee x)$. This is the first law, read from right to left, with $x$ in the place of $y$. In the second step the whole term is replaced by $x$. This is the second law, with $x \vee x$ in the place of $y$.

So a step is this. Take a given equation $p \approx q$, in either direction. Insert any [terms][^terms] for its variables. If what is on the left stands somewhere in your term, you may write what is on the right in its place.

[^terms]: A *term* is a written expression in variables and symbols for operations. [More about terms](/read/dev.alg.laws.unique-reading.open-places).

:::atom alg.laws.derivation | Derivations are chains
Let $E$ be a set of identities. An identity $t \approx t'$ is *derivable* from $E$ if there is a chain of terms from $t$ to $t'$ in which each term arises from the one before by one such step. The chain may consist of one term alone, so $t \approx t$ is always derivable.

Derivability is the smallest congruence on the algebra of terms that contains $E$ and in which one may insert terms: if $t \approx t'$ is derivable, then so is every identity that arises from it by inserting terms for the variables.
:::

:::aloud
$t\approx t'$ | t approx t prime
:::

Remember the test for [congruences](/read/dev.alg.structures.quotient.what-one-may-forget): it is enough to change one place at a time. A chain does nothing else. It can be walked in both directions, two chains can be joined, and if one inserts terms everywhere in a chain, it is still a chain.

Note that a derivation is a matter of writing. It does not mention a single algebra.

::drills chain

## One example against all derivations

If $t \approx t'$ can be derived from $E$, then it holds in every algebra in which $E$ holds. For each step exchanges a part of the term for another one with the same value, and so the value of the whole does not change.

Turn this round, and you have the method with which we began. *To show that an equation does not follow, find one algebra in which the given laws hold and this one fails.*

:::pause
Does $x \vee y \approx y \vee x$ follow from the two laws for $\wedge$ and $\vee$ from above? Look for an algebra with two elements. Be bold.
+++
It does not follow. Let $x \wedge y = x$ and $x \vee y = x$ for all $x$ and $y$: each operation returns its first argument. Then both laws hold. But $x \vee y = y \vee x$ says $x = y$, and this fails for two different elements.

Even the other usual laws of lattices do not give it. On $\{0, 1\}$ let $x \wedge y$ be the smaller of the two, and $x \vee y = x$. Then both laws hold, both operations are associative, and $\wedge$ is commutative.
:::

Silly algebras are often the best. An operation that returns one of its arguments, one that returns always the same element, or a table with two or three elements refutes a great many things that do not follow.

::drills refute

::live alg-laws/own-table

## There is no third case

Now to the guess. Suppose that $t \approx t'$ cannot be derived from $E$. Where should we take an algebra in which $E$ holds and $t \approx t'$ fails? We know nothing about $E$. There is nothing at hand but the written terms.

So let us *take the terms*. Let $X$ contain all variables that occur in $t$, in $t'$ and in $E$. The terms over $X$ form an algebra $T(X)$, in which no law holds that does not have to. Make two of them equal if one can derive that they are. Derivability is a congruence, so one can calculate with the classes. Call the algebra of the classes $M$.

In $M$ the identity $t \approx t'$ fails: insert for each variable its own class. Then the value of $t$ is the class of $t$, since one calculates with classes by calculating with members, and the value of $t'$ is the class of $t'$. These are different, because $t \approx t'$ is not derivable.

:::pause
But do the laws of $E$ hold in $M$? Let $p \approx q$ be one of them, and insert any classes $[u_1], \dots, [u_n]$ for its variables.
+++
Choose the terms $u_1, \dots, u_n$ as members of the classes. The value of $p$ is then the class of the term $p(u_1, \dots, u_n)$, again because one calculates with members. In the same way the value of $q$ is the class of $q(u_1, \dots, u_n)$. But $p(u_1, \dots, u_n) \approx q(u_1, \dots, u_n)$ arises from $p \approx q$ by inserting terms. So it is derivable, and the two classes are the same.
:::

:::atom alg.laws.derivation | What holds in all examples can be derived (Birkhoff)
An identity $t \approx t'$ is derivable from $E$ exactly when it holds in every algebra in which all identities of $E$ hold.
:::

So there are two cases and no third one: a derivation, or a counterexample. *What cannot be written down as a proof is refuted by an algebra, and this algebra is made of the writing itself.*

We have met $M$ before. Since "derivable" and "true in all these algebras" are the same, it is the [free algebra](/read/dev.alg.laws.free-unique.nothing-equal-without-reason) for the laws $E$ on the set $X$.

:::recall guess
And your guess?
:::

::drills both

## Which of the two is it?

The theorem says that one of the two exists. It does not say which, and it does not say how long to search.

Let there be finitely many operations and finitely many given laws. One could let a computer search for both at once. Let one program write down all chains, one after the other, and let another go through all finite algebras. Each stops when it finds what it looks for. If a derivation exists, the first one will find it. If a finite counterexample exists, the second one will find it. Must one of them stop?

:::pause no
Remember the three laws $l(m(x, y)) \approx x$, $r(m(x, y)) \approx y$ and $m(l(x), r(x)) \approx x$, by which [one element is a parcel of two](/read/dev.alg.laws.rank.one-equals-two). Think of the equation $x \approx y$. Does one of the two programs stop?
+++
Neither does. In a finite algebra with $c$ elements the laws make $m$ a bijection from pairs to elements, so $c^2 = c$, and there is at most one element. There $x \approx y$ holds. So no finite algebra is a counterexample. And $x \approx y$ cannot be derived, since it fails in the infinite algebra on the numbers $0, 1, 2, \dots$.
:::

And no cleverer program helps in all cases. There are finite lists of laws for which no program at all can decide which equations follow. Markov and [Post](https://doi.org/10.2307/2267170) showed this in 1947 for the associative law together with a few equations between products of given elements. We only tell this. So no single program can take over the search for all lists of laws.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A derivation is a chain. In each step one part of a term is exchanged by one of the given laws, with terms inserted.
- To show that an equation does not follow, give one algebra in which the given laws hold and this equation fails. Try two or three elements and strange operations.
- If there is no derivation, there is a counterexample: the terms, up to derivable equality.
- Which of the two exists cannot always be decided by a program.
:::

:::write whole-proof proof | The algebra made of writing, from memory
Let $E$ be a set of identities over $X$, and let $M$ be the algebra of the terms over $X$ modulo derivability from $E$. Prove that an identity $t \approx t'$ over $X$ holds in $M$ exactly when it is derivable from $E$.
+++ hint
For one direction insert the classes of the variables. For the other direction choose members of the classes that are inserted.
+++
*If it holds in $M$, it is derivable.* Insert for each variable $x$ its class $[x]$. The value of $t$ is $[t]$, and the value of $t'$ is $[t']$. Since the identity holds in $M$, $[t] = [t']$, and this says that $t \approx t'$ is derivable.

*If it is derivable, it holds in $M$.* Insert any classes for the variables, and choose a term $\sigma(x)$ in the class that is inserted for $x$. The value of $t$ is the class of the term $\sigma(t)$ that arises from $t$ by inserting $\sigma(x)$ for each $x$, and the value of $t'$ is the class of $\sigma(t')$. Derivable identities stay derivable if terms are inserted. So $\sigma(t) \approx \sigma(t')$ is derivable, and the two values are equal.
:::

## Problems

::problem x.alg.laws.follows

:::write one-sided proof | How little is a group?
Take a product with two places, an inverse with one place and a symbol $e$. Let the associative law hold, and let

$$e x \approx x , \qquad x^{-1} x \approx e .$$

1. Derive $x x^{-1} \approx e$.
2. Derive $x e \approx x$.
3. Now take the associative law with $e x \approx x$ and $x x^{-1} \approx e$ instead. Does $x e \approx x$ follow?
+++ hint
In the first part, the element $x^{-1}$ has an inverse too. Begin with $x x^{-1} \approx e (x x^{-1})$ and write $(x^{-1})^{-1} x^{-1}$ for $e$.
+++ hint
In the third part, try an operation that returns one of its arguments.
+++
1. Write $y$ for $x^{-1}$. Then
$$\begin{aligned} x y &\approx e (x y) \approx (y^{-1} y)(x y) \\ &\approx y^{-1} \big((y x) y\big) \approx y^{-1} (e y) \\ &\approx y^{-1} y \approx e . \end{aligned}$$
2. $x e \approx x (x^{-1} x) \approx (x x^{-1}) x \approx e x \approx x$, where the third step uses the first part.
3. No. Take a set with at least two elements, choose one of them as $e$, and let $x y = y$ and $x^{-1} = e$ for all $x$ and $y$. The associative law holds, since both sides are the last factor. Also $e x = x$, and $x x^{-1} = x^{-1} = e$. But $x e = e$, and this is not $x$ if $x \neq e$. So it matters that the inverse and the neutral element stand on the same side.
:::
