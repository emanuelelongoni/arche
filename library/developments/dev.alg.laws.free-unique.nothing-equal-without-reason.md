---
id: dev.alg.laws.free-unique.nothing-equal-without-reason
title: What is the freest algebra with given laws?
status: draft
commission: the reading "nothing-equal-without-reason" of the inquiry "laws" in docs/proposals/levels (lane algebra of docs/commissions/first-readings)
checks: dev.alg.laws.free-unique.nothing-equal-without-reason/checks/
mathematics: dev.alg.laws.free-unique.nothing-equal-without-reason/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Take two letters, $a$ and $b$, and write down words: $a$, $b$, $ab$, $ba$, $aab$, and so on. There are infinitely many, and no two of them are the same.

Now let somebody decide that the order does not matter. Then $aab$, $aba$ and $baa$ become one and the same. What is left of a word is how often each letter occurs: $a^2 b$.

And now let somebody decide that repetitions do not matter either. Then $a^2 b$ is no more than $ab$. Of all the infinitely many words, [three are left][^folds]: $a$, $b$ and $ab$.

[^folds]: ![folds]
  Words with at most three letters. First all of them. Then each point stands for the words with the same numbers of $a$ (to the right) and of $b$ (upwards). Then only by which letters occur. The hollow point stands for the empty word, which is not counted.

Two small decisions, and an infinite world has shrunk to three things. But look at it from the other side. At each step nothing was made equal that did not *have* to be equal.

::live alg-laws/own-words

:::write guess line
How would you make this last sentence precise? What does it mean that in an algebra nothing is equal without a reason? One line.
:::

## Sending the letters anywhere

Let us begin with the words. Writing one word after another is an operation, and the empty word $1$ changes nothing. So the words form a [monoid][^monoid].

[^monoid]: A *monoid* is a set with an operation that is associative and has a neutral element. The neutral element counts as a key (we call the operations *keys*), so a homomorphism respects it. A group is a monoid in which each element has an inverse.

Take any other monoid $M$, and choose any two elements $g$ and $h$ in it. Send $a$ to $g$ and $b$ to $h$. Then there is no choice any more: $aab$ must go to $ggh$. And this always works. Whatever $M$ is, the rule "read the word, and calculate in $M$" is a homomorphism.

Try this with an algebra in which something is equal without need. In the group $\mathbb{Z}/2$ let us send $1$ to an element $g$ of another group. Since $1 + 1 = 0$, we must have $gg = e$. So $1$ cannot be sent to a rotation by $120°$. The equation $1 + 1 = 0$ is a promise that $1$ has made, and an element of another group need not keep it.

So here is the test: *an algebra makes no unnecessary promises if its generators can be sent anywhere.*

:::atom alg.laws.free-algebra | Free algebras
Let $\mathcal K$ be a class of algebras with the same keys, and let $X$ be a set. An algebra $F$ in $\mathcal K$ with a map $i : X \to F$ is *free* on $X$ in $\mathcal K$ if the following is true.

For each algebra $A$ in $\mathcal K$ and each map $a : X \to A$ there is exactly one homomorphism $f : F \to A$ with $f(i(x)) = a(x)$ for all $x$ in $X$.
:::

"At least one" says: the generators have promised nothing but what everybody in $\mathcal K$ keeps. "At most one" says: the values of the generators decide everything else. If $\mathcal K$ is described by laws, there is then nothing in $F$ but what comes from the generators.

You know a case. A linear map can be prescribed on a basis, in any way, and is then known. So [a vector space is free on each of its bases](/read/dev.lin.bases.maps.any-values), in the class of the vector spaces over the same field.

:::pause
Whether an algebra is free depends on the class. Show that $\mathbb{Z}/2$ with the element $1$ is free on one element in the class of those groups in which $xx = e$ for all $x$.
+++
In $\mathbb{Z}/2$ we have $0 + 0 = 1 + 1 = 0$, so it belongs to the class. Let $A$ be such a group, and let $g$ be an element of $A$. The map $0 \mapsto e$, $1 \mapsto g$ is a homomorphism, because $gg = e$. There is no other one with $1 \mapsto g$, since $0$ must go to $e$. In this class everybody makes the promise.
:::

::drills free

## Words, numbers, sets

Now go back to the beginning. At each of the three stages we have a free algebra, each time in another class. (For the first two we add the empty word.) A *semilattice* is a set with an operation that is associative and commutative and satisfies $xx = x$. An example is the union of sets.

:::atom alg.laws.normal-forms | Words, multiplicities and finite sets
Let $X$ be a set of letters.

The words in $X$, the empty word included, are a free monoid on $X$. The functions $m : X \to \{0, 1, 2, \dots\}$ that are $0$ at all but finitely many letters, with addition, are a free commutative monoid on $X$: they say how often each letter occurs. The finite, non-empty subsets of $X$, with the union, are a free semilattice on $X$. Each letter $x$ stands for itself: as a word, as the function that is $1$ at $x$ and $0$ elsewhere, and as the set $\{x\}$.
:::

:::pause
Show the last statement. Given a semilattice $A$ and a map $a : X \to A$, where must the set $\{x, y, z\}$ go? Why does this work?
+++
Since $\{x, y, z\} = \{x\} \cup \{y\} \cup \{z\}$, it must go to $a(x) a(y) a(z)$. This makes sense: in $A$ neither the order nor the brackets matter. The union of two sets goes to the product of all the factors of both. A factor that occurs twice may be left out once, because $gg = g$. So the map is a homomorphism.
:::

So a free semilattice on $n$ letters has $2^n - 1$ elements. From infinitely many words only finitely many things are left.

Each of the three descriptions gives a *normal form* to every expression. Two expressions are equal by the laws exactly when their normal forms are the same. For commutative rings the normal forms are well known: the [polynomials with integer coefficients](/read/dev.ring.free.universal.what-goes-for-x) are the free commutative ring with $1$ on their variables, whether there is one or many. (Several variables one adds one after the other.) One may put in any elements of any commutative ring for the variables, and this determines the homomorphism.

::drills normal

## There is always one

For lattices, or for some laws that you make up tonight, there may be no such picture. Is there a free algebra all the same?

Let $\mathcal K$ be described by laws, and let $X$ be a set. Begin with *all* [terms][^terms] over $X$, and make equal what must be equal: put $t \sim t'$ if the terms $t$ and $t'$ have the same value in every algebra of $\mathcal K$, for every choice of values for the letters.

:::aloud
$T(X)/{\sim}$ | T of X modulo tilde
:::

[^terms]: A term is a written expression in letters and keys. All terms over $X$ form an algebra $T(X)$, whose keys only write. A map from $X$ to an algebra extends in exactly one way to a homomorphism on $T(X)$, the evaluation. [More about terms](/read/dev.alg.laws.unique-reading.open-places).

:::atom alg.universal.free | The terms, up to what the class makes equal
This relation is a congruence. Let $F = T(X)/{\sim}$. For each $A$ in $\mathcal K$ and each map $a : X \to A$ there is exactly one homomorphism $F \to A$ that sends the class of each $x$ to $a(x)$. It sends the class of $t$ to the value of $t$ at $a$.

And $F$ is isomorphic to a subalgebra of a product of algebras of $\mathcal K$.
:::

The relation is a congruence: if the arguments of a key have the same values everywhere, so has the result. The rest of the first part is what we know about [maps out of a quotient](/read/dev.alg.structures.first.once-for-all). The evaluation $T(X) \to A$ does not separate $t$ and $t'$ if $t \sim t'$, for this is how $\sim$ was defined. So it passes to the classes. And there is only one such map, since every term is made from letters.

But does $F$ itself belong to $\mathcal K$? Only then may we call it free in $\mathcal K$.

:::pause
Use the last sentence. Why does $F$ satisfy the laws that describe $\mathcal K$?
+++
[Laws survive in products and in parts](/read/dev.alg.laws.preserved.none-and-some). The factors belong to $\mathcal K$, so the laws hold in them, then in the product, and then in its part $F$.
:::

And why does the second part hold? If $t$ and $t'$ are *not* related, there is an algebra $A$ in $\mathcal K$ and a choice of values at which they differ. This is a map $F \to A$ which tells the two classes apart. Take one for each pair of different classes. All of them together lead from $F$ into a product, and there [no two classes look the same](/read/dev.alg.structures.distributive.eight-cases).

So for every list of laws and every set $X$ there is a free algebra. (If $X$ is empty and no key is a constant, it has no elements.) For other classes this can fail. A field that is free on the empty set would have exactly one homomorphism into every field.

:::pause no
Think of the fields, with $+$, $-$, $0$, $\cdot$ and $1$ as keys. Is there a field with a homomorphism into every other field?
+++
Such a field $F$ would have a homomorphism to $\mathbb{Q}$ and one to $\mathbb{Z}/2$. The second gives $1 + 1 \mapsto 0$. A homomorphism from a field is injective, since $x \neq 0$ has an inverse, and so its value is not $0$. So $1 + 1 = 0$ in $F$, and then also in $\mathbb{Q}$, which is false.
:::

## There is only one

We have now met the free monoid twice: as the set of words, and as the classes of terms. Have we met two different algebras?

:::atom alg.laws.free-unique | A free algebra is determined by its property
If $F$ with $i : X \to F$ and $F'$ with $i' : X \to F'$ are both free on $X$ in $\mathcal K$, there is exactly one homomorphism $h : F \to F'$ with $h(i(x)) = i'(x)$ for all $x$, and it is an isomorphism.
:::

The proof is one that you will meet again and again. *Go there and back.*

:::write there-and-back proof | There and back
Prove it. Use the property of $F$, the property of $F'$, and then each of them once more.
+++ hint
You get $h : F \to F'$ and $h' : F' \to F$. What do you know about $h' h$, and which other homomorphism from $F$ to $F$ do you know with the same property?
+++
Since $F$ is free and $F'$ belongs to $\mathcal K$, there is exactly one homomorphism $h : F \to F'$ with $h(i(x)) = i'(x)$. In the same way there is $h' : F' \to F$ with $h'(i'(x)) = i(x)$. Now $h' h$ is a homomorphism from $F$ to $F$ that sends each $i(x)$ to itself. The identity does so too. Since $F$ is free, there is only *one* such homomorphism, so $h' h$ is the identity. In the same way $h h'$ is the identity of $F'$. So $h$ is an isomorphism.
:::

The same argument shows that [a product is determined, up to isomorphism, by the maps into it](/read/dev.cat.products.comparison.known-by-arrows). We have never asked what the elements of $F$ are. It is enough to know what can be done with it.

:::recall guess
How near is your guess to the property "the generators can be sent anywhere"?
:::

## One algebra that knows all laws

At last, what are free algebras good for? They know which laws hold everywhere.

:::atom alg.laws.free-unique | Test a law in the free algebra
Let $F$ with $i$ be free on $X$ in $\mathcal K$. An identity $t \approx t'$ between terms over $X$ holds in *all* algebras of $\mathcal K$ exactly when $t$ and $t'$ have the same value in $F$, with each letter $x$ replaced by its generator $i(x)$.
:::

In one direction this is clear, for $F$ belongs to $\mathcal K$. In the other direction, take any $A$ and any values $a(x)$. The homomorphism $F \to A$ that sends each generator to $a(x)$ carries the equation from $F$ to $A$.

So one choice of values in one algebra decides about all choices in all algebras. If $X$ is infinite, this one algebra tests every law. Do you want to know whether $(xy)(xz) = x(yz)$ in every semilattice? Put in the sets $\{x\}$, $\{y\}$, $\{z\}$. Both sides are $\{x, y, z\}$. So it is true. And in every commutative monoid? There the left side has $x$ twice and the right side has it once. So it is not.

::drills test

::live alg-laws/own-words show=law

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- An algebra is free on $X$ if the elements of $X$ can be sent anywhere, and everything else follows.
- Words, multiplicities, finite sets and polynomials are free algebras. A further law can only make more things equal.
- For a class that is described by laws there is always a free algebra: the terms, up to what the class makes equal.
- What has such a property is determined by it, up to isomorphism. Go there and back, and use twice that there is only one map.
- A law holds everywhere in the class if it holds in the free algebra on its letters, with each letter replaced by its own generator.
:::

## Problems

:::write free-orbits proof | One key with one place
An algebra with a single key $f$ with one place is a set with a map from the set to itself. There are no laws.

1. Describe the free algebra on one letter $x$, and then on a set $X$ of letters.
2. Let the law $f(f(f(x))) \approx x$ be added. What is the free algebra on one letter now, and on $n$ letters?
3. A solution of $a_0 = 5$, $a_{k+1} = 2 a_k + 1$ is a sequence of numbers. What has it to do with the first part?
+++ hint
Which terms are there with one letter and the key $f$?
+++
1. The terms are $x, f(x), f(f(x)), \dots$, and nothing makes two of them equal. So it is the set $\{0, 1, 2, \dots\}$ with $f(k) = k + 1$ and the generator $0$. For a set $X$ take one such copy for each letter: pairs $(x, k)$ with $f(x, k) = (x, k + 1)$.
2. Now $f^3(x) = x$. What is left is $x, f(x), f(f(x))$, a circle with three elements. No two of these are equal, since the circle itself satisfies the law. For $n$ letters there are $n$ circles, with $3n$ elements together.
3. Let $A$ be the integers with the key $f(a) = 2a + 1$. Since $\{0, 1, 2, \dots\}$ is free on $0$, there is exactly one homomorphism to $A$ with $0 \mapsto 5$. That it is a homomorphism says $a_{k+1} = 2 a_k + 1$. So *definition by a recursion* $a_{k+1} = g(a_k)$ is the statement that the natural numbers are a free algebra.
:::

:::write matrices proof | A law for all $2 \times 2$ matrices
For $2 \times 2$ matrices over a commutative ring let $\det$ be $x_{11} x_{22} - x_{12} x_{21}$. You want to show $\det(MN) = \det(M) \det(N)$ for all matrices over *all* commutative rings with $1$.

1. Show that it is enough to know it for one pair of matrices over the ring of polynomials in eight variables with integer coefficients. Which pair?
2. Show that it is also enough to know it for all matrices with integer entries.
+++ hint
Each side is a polynomial with integer coefficients in the entries. Which ring is free on the eight variables, and which matrices have them as entries? For the second part: when is a polynomial with integer coefficients zero?
+++
1. Let $P$ be the ring of polynomials with integer coefficients in $x_{11}, x_{12}, x_{21}, x_{22}, y_{11}, \dots, y_{22}$. It is the free commutative ring with $1$ on these eight letters. Let $U$ be the matrix with the entries $x_{ij}$, and $V$ the one with the entries $y_{ij}$. Given matrices $M$ and $N$ over a commutative ring $R$, there is a homomorphism $P \to R$ that sends each letter to the entry in its place. It respects $+$, $-$ and $\cdot$, so it sends $\det(UV)$ to $\det(MN)$ and $\det(U)\det(V)$ to $\det(M)\det(N)$. If $\det(UV) = \det(U)\det(V)$, then $\det(MN) = \det(M)\det(N)$.
2. Let the equation hold for all integer matrices. Then the polynomial $\det(UV) - \det(U)\det(V)$ is $0$ at all integer values of its eight variables. [A polynomial with integer coefficients that is zero at all integer places is the zero polynomial](/read/dev.ring.free.values.do-values-decide). For several variables take one after the other: with integers in the place of the others, every coefficient is zero. So the equation holds in $P$, and by the first part in every commutative ring.
:::
