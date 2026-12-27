---
id: dev.alg.closure.models-laws.two-lists
title: Which laws and which algebras answer each other?
status: draft
commission: the reading "laws-and-models" of the inquiry "two-orders" in docs/proposals/levels (lane algebra of docs/commissions/first-readings)
checks: dev.alg.closure.models-laws.two-lists/checks/
mathematics: dev.alg.closure.models-laws.two-lists/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Two people look at the four rotations of a square: by $0°$, $90°$, $180°$ and $270°$. They want to write down which laws hold for them.

The first one writes three lines: the laws of a group, then $xy = yx$, and $x^4 = e$. "This is all," says the first one. The second one has filled eleven pages. There is $(xy)^4 = e$, and $x^3 = x^{-1}$, and $x^2 y x^2 = y$, and so on, and no end is in sight. "You have forgotten nearly everything," says the second one.

:::write guess line
Who is right? Is there a law on one of the eleven pages that does not follow from the three lines? And how could one ever be sure? Guess.
:::

## Every law can be brought to the first list

Let us write the group with addition. It is $\mathbb{Z}/4$, the remainders modulo $4$, and the last line says $x + x + x + x = 0$, or $4x = 0$.

Take any law that holds in $\mathbb{Z}/4$, with $x$, $y$, $z$, say. With the laws of commutative groups we may bring everything to one side and collect the same letters. So the law can be written as

$$k x + m y + n z = 0$$

with integers $k$, $m$, $n$. It holds in $\mathbb{Z}/4$ for all values. Now choose cleverly.

:::pause
Which values show that $k$ is a multiple of $4$? And why does the law then follow from the three lines?
+++
Put $x = 1$, $y = 0$, $z = 0$. Then $k = 0$ in $\mathbb{Z}/4$, so $4$ divides $k$. In the same way $4$ divides $m$ and $n$. From $4x = 0$ follows $kx = 0$, and in the same way $my = 0$ and $nz = 0$. So the law follows.
:::

:::recall guess
So the first one is right. The eleven pages contain nothing that does not follow from three lines.
:::

::drills list

::live alg-closure/own-law

## Two questions that answer each other

Now fix the operations of our algebras, that is, the [signature][^signature], and an infinite set $X$ of variables. There is a [table of what fits what][^fits]: on one side the algebras, on the other the laws, and an algebra fits a law if the law holds in it. So we have two questions.

[^signature]: A *signature* is a list of symbols for operations with their numbers of places. A *law*, or *identity*, $t \approx t'$ consists of two terms and holds in $A$ if both have the same value for every choice of values in $A$.

[^fits]: From such a table one gets two maps: here all laws that hold in every one of some algebras, and all algebras that satisfy every one of some laws. Going there and back is a closure, and the closed sets on both sides correspond. [More about tables](/read/dev.alg.closure.from-relation.who-speaks-what). The algebras do not form a set, since there are too many. But the few facts that we need are proved in the same way.

- Given some algebras $\mathcal K$, which laws hold in all of them? Call them $\operatorname{Id}(\mathcal K)$.
- Given some laws $E$, which algebras satisfy all of them? Call them $\operatorname{Mod}(E)$, the *models* of $E$.

:::aloud
$\operatorname{Id}(\mathcal K)$ | the identities of K
$\operatorname{Mod}(E)$ | the models of E
:::

More laws never have more models, and more algebras never have more laws in common. Go there and back, and you get two closures. From laws to models to laws: *which laws hold in all models of $E$?* From algebras to laws to algebras: *which algebras satisfy all that is true in $\mathcal K$?*

As always, the connection costs nothing, and to find the closed sets is work. But here the work has been done, on both sides.

:::atom alg.closure.models-laws | Laws and models
Let $E$ be a set of identities over $X$, and let $\mathcal K$ be a class of algebras with the same signature.

- The identities that hold in all models of $E$ are exactly those that can be derived from $E$.
- The algebras that satisfy all identities of $\mathcal K$ are exactly the images of subalgebras of products of members of $\mathcal K$.
:::

Below we say "part" for a subalgebra and "image" for the image under a homomorphism. The product of no algebras counts too. It has one element.

Read it slowly. On the side of the laws there is a *closure by writing*: derive whatever can be derived. On the side of the algebras there is a *closure by building*: products, then parts, then images. They answer each other. Whoever derives laws does not change the class, and whoever builds algebras loses no law. [Only a law that cannot be derived][^sides] narrows the class, and only an algebra that cannot be built costs a law.

[^sides]: ![sides]
  Three pairs, from top to bottom: all commutative groups, those with $4x = 0$ for all $x$, those with $2x = 0$ for all $x$. The widths only show what is larger and what is smaller.

## Why it is true

*The side of the laws.* What can be derived holds in all models. The other direction is the theorem that [what cannot be derived has a counterexample](/read/dev.alg.laws.derivation.rock-scissors-paper), made of the terms themselves.

*The side of the algebras.* That images of parts of products satisfy the old laws is known, for [laws survive](/read/dev.alg.laws.preserved.none-and-some) in all three steps. The surprise is the other direction. Suppose somebody brings an algebra $A$ of which we know only that all laws of $\mathcal K$ hold in it. How can we ever build it out of members of $\mathcal K$?

Through the [free algebra](/read/dev.alg.laws.free-unique.nothing-equal-without-reason). Take one letter for each element of $A$, and let $F$ be the algebra of all terms in these letters, where two terms are equal if they have the same value in every member of $\mathcal K$ for every choice of values. We know that $F$ is a part of a product of members of $\mathcal K$, for whenever two terms are not equal in $F$, some member of $\mathcal K$ tells them apart.

:::pause
Now find a map from $F$ onto $A$. Why does it make sense?
+++
Send each letter to the element of $A$ to which it belongs, and each term to its value in $A$. If two terms are equal in $F$, then they form a law that holds in all members of $\mathcal K$. So this law holds in $A$ too, and the two values in $A$ are equal. The map respects the operations, and it is onto, since each element of $A$ has its own letter.
:::

A small matter remains: such a law is written with the letters of $A$, and not with those of $X$. But two terms contain only finitely many letters, and we may rename these to letters of $X$. This is why $X$ had to be infinite.

So $A$ is an image of $F$, and $F$ is a part of a product. This is [Birkhoff's theorem](/atom/alg.universal.birkhoff) as well: *a class of algebras can be described by laws exactly when one cannot leave it by products, parts and images.* For if one cannot leave it, then every algebra with all its laws is already inside.

::drills sides

## All groups with the laws of the square

Which groups satisfy all laws of $\mathbb{Z}/4$? By our three lines, exactly the commutative groups with $4x = 0$ for all $x$. By the theorem, exactly the images of parts of products of copies of $\mathbb{Z}/4$. So these are the same groups.

:::pause
Find $\mathbb{Z}/2$ and $\mathbb{Z}/4 \times \mathbb{Z}/2$ among them, by building. And why is $\mathbb{Z}/8$ not among them, and the group of all symmetries of the square neither?
+++
$\mathbb{Z}/2$ is an image of $\mathbb{Z}/4$: take remainders modulo $2$. It is also the part $\{0, 2\}$. And $\mathbb{Z}/4 \times \mathbb{Z}/2$ is a part of $\mathbb{Z}/4 \times \mathbb{Z}/4$, the pairs whose second entry is $0$ or $2$. In $\mathbb{Z}/8$ we have $4 \cdot 1 \neq 0$. The symmetries of the square do not all commute, for a reflection and a rotation by $90°$ do not.
:::

And if one begins with the smaller group $\mathbb{Z}/2$? There $2x = 0$ holds as well, and there are fewer models: $\mathbb{Z}/4$ is no longer among them.

Notice what we have here. Four rotations of a square know a whole class of groups, some of them infinite, like the product of infinitely many copies. And three lines know the same class.

::drills small

::live alg-closure/own-law show=models

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Laws and algebras stand in a table: which law holds in which algebra. So there are two closures.
- The laws that hold in all models of $E$ are those that can be derived from $E$.
- The algebras with all the laws of $\mathcal K$ are the images of parts of products of members of $\mathcal K$. To reach an algebra, go through the free algebra with a letter for each element.
- More laws, fewer models, or the same ones if the new laws can be derived.
- For $\mathbb{Z}/4$ all laws follow from those of commutative groups and $4x = 0$.
:::

:::write whole-proof proof | From the laws back to the algebras, from memory
Let $\mathcal K$ be a class of algebras, and let $A$ satisfy every identity that holds in all members of $\mathcal K$, with any variables. Show that $A$ is an image of a subalgebra of a product of members of $\mathcal K$.
+++ hint
Take terms in letters $x_a$, one for each $a$ in $A$. For each pair of terms that some member of $\mathcal K$ tells apart, choose such a member and such values.
+++
Let $T$ be the algebra of the terms in the letters $x_a$ with $a$ in $A$. For each pair of terms $t, t'$ for which $t \approx t'$ does not hold in all members of $\mathcal K$, choose a member $K_{t, t'}$ and values for the letters in it at which $t$ and $t'$ differ. This gives a homomorphism $T \to K_{t,t'}$. Together they give a homomorphism $h$ from $T$ to the product $P$ of all these algebras. Let $U$ be its image, a subalgebra of $P$.

If $h(t) = h(t')$, then $t \approx t'$ holds in all members of $\mathcal K$, for otherwise the component for this pair would differ. So $t \approx t'$ holds in $A$. In particular $t$ and $t'$ have the same value if each $x_a$ has the value $a$. So one may send $h(t)$ to this value of $t$. This is a homomorphism from $U$ to $A$, and it is onto, since $h(x_a)$ goes to $a$.
:::

## Problems

:::write small-lattice proof | Two elements know all semilattices
A *semilattice* is a set with an operation that is associative and commutative and satisfies $xx = x$. Let $M$ be the semilattice $\{0, 1\}$, in which $xy$ is the smaller of the two numbers.

1. Show that every identity that holds in $M$ follows from the three laws. Which letters occur on both sides?
2. So by the theorem every semilattice is an image of a part of a product of copies of $M$. Show more: every semilattice $S$ is isomorphic to a *part* of a product of copies of $M$.
3. In the lattice of the divisors of $12$ let $xy$ be the greatest common divisor. What is the smallest number of copies of $M$ that is enough?
+++ hint
For the first part put $0$ for one letter and $1$ for all others.
+++ hint
For the second part look, for each $s$ in $S$, at the map that sends $x$ to $1$ if $xs = s$, and to $0$ otherwise.
+++
1. Let $t \approx t'$ hold in $M$. Suppose that a letter $x$ occurs in $t$ and not in $t'$. Put $0$ for $x$ and $1$ for all other letters. Then $t$ is $0$ and $t'$ is $1$, a contradiction. So the same letters occur on both sides. By the three laws each term equals the product of its letters, each taken once, in any order. So the identity follows.
2. For $s$ in $S$ let $h_s(x) = 1$ if $xs = s$, and $0$ otherwise. Then $h_s(xy) = 1$ exactly when $h_s(x) = 1$ and $h_s(y) = 1$. For if $xs = s$ and $ys = s$, then $xys = s$. Conversely, if $xys = s$, then $xs = x \cdot xys = xys = s$, and in the same way $ys = s$. So $h_s$ is a homomorphism to $M$. Let all the $h_s$ together lead to a product of copies of $M$. If $h_s(x) = h_s(y)$ for all $s$, take $s = x$: since $h_x(x) = 1$, we have $yx = x$. Take $s = y$: $xy = y$. So $x = y$. The map is injective, and $S$ is isomorphic to its image.
3. Three. Send a divisor $d$ to three answers: does $2$ divide $d$? Does $4$? Does $3$? A number divides $\gcd(d, d')$ exactly when it divides both, so each answer is a homomorphism. And the three answers determine $d$. Two copies have only four elements, and there are six divisors.
:::

:::write six-permutations proof | Six permutations
Let $G$ be the group of the permutations of three things.

1. Show that $x^2 y^2 \approx y^2 x^2$ and $x^6 \approx e$ hold in $G$.
2. Show that $\mathbb{Z}/6$ satisfies all laws of $G$. And $\mathbb{Z}/4$?
3. Which groups with at most five elements satisfy all laws of $G$?
4. The group of the eight symmetries of a square satisfies $x^2 y^2 \approx y^2 x^2$ too. Does it satisfy all laws of $G$?
+++ hint
Which permutations are squares?
+++ hint
For $\mathbb{Z}/6$ find a commutative group with six elements among the images of parts of products. Which parts has $G$?
+++
1. The squares in $G$ are the identity and the two permutations that move all three things round. These three commute with each other, so $x^2 y^2 = y^2 x^2$. The sixth power of each element is $e$, since each has order $1$, $2$ or $3$.
2. $G$ has a part with two elements and one with three, isomorphic to $\mathbb{Z}/2$ and to $\mathbb{Z}/3$. Their product is a part of $G \times G$, and it is isomorphic to $\mathbb{Z}/6$. So all laws of $G$ hold there. In $\mathbb{Z}/4$, written with addition, $x^6 \approx e$ says $6x = 0$, and $6 \cdot 1 = 2 \neq 0$. So it does not satisfy them all.
3. Those with one, two and three elements, for they are isomorphic to parts of $G$. With four elements there are $\mathbb{Z}/4$, which we have excluded, and $\mathbb{Z}/2 \times \mathbb{Z}/2$, which is isomorphic to a part of $G \times G$. With five elements there is only $\mathbb{Z}/5$, and there $6 \cdot 1 = 1 \neq 0$.
4. No. A rotation $r$ by $90°$ has $r^6 = r^2 \neq e$.
:::
