---
id: dev.set.maps.composite.the-way-back
title: When can a map be undone?
status: draft
commission: the reading "undo" of the inquiry "maps" in docs/proposals/levels, lane logic of docs/commissions/first-readings/README.md (issue 1288)
checks: dev.set.maps.composite.the-way-back/checks/
mathematics: dev.set.maps.composite.the-way-back/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

Take one of the numbers $0, 1, 2, 3, \dots$ Double it, and halve the result. You are back where you began.

Now do it in the other order: halve first, then double. With $6$ this goes well. But half of $7$ is not one of our numbers. So let us round down. Then $7$ becomes $3$, and $3$ becomes $6$. [The $7$ does not come back][^halves].

[^halves]: ![halves]
  Doubling goes down, halving comes back up. What halving does with the odd numbers is left out.

Perhaps it was a bad idea to round down, and a cleverer rule would do better.

:::pause no
You may decide what "half" of each odd number shall be. Any of the numbers $0, 1, 2, 3, \dots$ will do, and a different whim for each odd number is allowed. Can you arrange it so that halving and then doubling always leads back to the number with which one began?
+++
Whatever you decide for $7$, its double is even. So it is not $7$.

Look at the first order again, first doubling and then halving. It works with *every* one of your rules. For the double of a number is even, and what you decided for the odd numbers is never asked for.
:::

So doubling can be undone afterwards, and in endlessly many ways. But whatever one does beforehand, doubling does not always lead back to the beginning, because a double is always even. How can one tell from a step whether it can be undone?

:::write guess line
A step sends each thing to a thing. What must it not do, if one wants to go back? Guess in one line.
:::

## Two sides of a map

A *set* is a collection of things, which are called its *elements*. One writes $x \in X$ if $x$ is an element of the set $X$, and [$\lbrace a, b, c \rbrace$ for the set][^sets] with the elements $a$, $b$ and $c$.

[^sets]: Two sets are equal if they have the same elements. So $\lbrace a, b \rbrace$, $\lbrace b, a \rbrace$ and $\lbrace a, a, b \rbrace$ are one set. A set may have no elements at all. This is the *empty set*, $\varnothing$. The numbers $0, 1, 2, 3, \dots$ form the set $\mathbb{N}$. With the negative numbers $-1, -2, \dots$ they form the set $\mathbb{Z}$. [More about sets](/atom/cat.quotients.sets).

:::atom cat.quotients.maps | Maps
A *map* $f : X \to Y$ consists of a set $X$, its *source*, a set $Y$, its *target*, and a rule that gives each $x \in X$ exactly one *value* $f(x) \in Y$. One also writes $x \mapsto f(x)$.

If $f : X \to Y$ and $g : Y \to Z$ are maps, their *composite* $g \circ f : X \to Z$ is the map $x \mapsto g(f(x))$. **The map on the right is applied first.**

The *identity* $\mathrm{id}_X : X \to X$ sends every $x$ to itself.

Two maps are equal if they have the same source, the same target and the same value at every element.
:::

Look at what is demanded of the two sides. Each element of the source must have a value, and only one. Of the elements of the target nothing is demanded. Some may be values several times, and some not at all.

To undo $f : X \to Y$ *afterwards* means to find a map $g : Y \to X$ with

$$g \circ f = \mathrm{id}_X .$$

It is called a *left inverse* of $f$, because it stands on the left. To undo $f$ *beforehand* means to find a map $h : Y \to X$ with

$$f \circ h = \mathrm{id}_Y ,$$

a *right inverse* of $f$. Doubling, as a map from $\mathbb{N}$ to $\mathbb{N}$, has many left inverses and no right inverse.

:::aloud
$f : X \to Y$ | f, from X to Y
$x \mapsto f(x)$ | x goes to f of x
$g \circ f$ | g after f
$\mathrm{id}_X$ | the identity of X
:::

## Count the solutions

Let us draw the source above and the target below, with an arrow from each $x$ to $f(x)$. Then everything depends on [how many arrows arrive at a point][^columns] of the target. In other words: how many solutions $x$ has the equation $f(x) = y$? The solutions form a set, the *fibre* of $f$ over $y$.

[^columns]: ![columns]
  Two arrows meet at one point, or a point is missed. Either may happen without the other.

:::atom cat.quotients.bijection | At most one, at least one, exactly one
A map $f : X \to Y$ is

- *injective* if for every $y \in Y$ the equation $f(x) = y$ has **at most one** solution. In other words, for all $x, x' \in X$, if $f(x) = f(x')$, then $x = x'$;
- *surjective* if for every $y \in Y$ it has **at least one** solution;
- *bijective*, or a *bijection*, if for every $y \in Y$ it has **exactly one** solution.
:::

::live set-maps/own-map

A bijection matches the elements of $X$ with those of $Y$, and nothing is left over on either side. This is what one does [when one counts](/read/dev.comb.tally.rules.same-number).

Doubling is injective. As a map from $\mathbb{N}$ to $\mathbb{N}$ it is not surjective. But take the set of the *even* numbers as the target, and the same rule is a bijection. So one cannot ask whether a rule is surjective. One has to say what there is to be reached.

::drills arrows

## Afterwards

Suppose that two different elements $x$ and $x'$ have the same value $y$. Then nobody who is shown only $y$ can say where it came from. A left inverse $g$ would have to give $g(y) = x$ and also $g(y) = x'$. So a map that can be undone afterwards is injective.

Is this enough? Let $f$ be injective. We need $g(f(x)) = x$, and this tells us what $g$ has to do with every value of $f$: [send it back to where it came from][^free]. There is only one such place, so no two demands contradict each other. About the other elements of $Y$ nobody has asked. Send them anywhere.

[^free]: ![free]
  Two arrows are forced. The two points that are not values may go to either element, so this map has four left inverses.

This is the freedom that we had with the odd numbers.

::live set-maps/own-map show=after

:::pause
"Send them anywhere": there is one case in which this cannot be done. Which one?
+++
When there is nowhere to go. Let $X$ be the empty set and let $Y$ have an element. There is a map from $\varnothing$ to $Y$. Each element of $\varnothing$ needs a value, but there is none, so nothing remains to be done. This map takes no value twice, and so it is injective. But there is no map from $Y$ to $\varnothing$, because an element of $Y$ would need a value in $\varnothing$.

This is the only exception. If $X$ has an element, one can send all superfluous points there.
:::

::drills afterwards

## Beforehand

Now we look for $h$ with $f(h(y)) = y$. So $h$ has to answer a question for each $y \in Y$: *name an $x$ with $f(x) = y$*. If some $y$ is not a value, there is no answer. So a map that can be undone beforehand is surjective. And if every $y$ is a value, [choose for each $y$ one of the solutions][^choose].

[^choose]: ![choose]
  Halving, with rounding down. Over each number lie two, and a right inverse picks one of them. The dark ones are one possible choice.

:::note
*A choice for every $y$.* If there are infinitely many $y$, and no rule that chooses for us, may we say that all the choices have been made? One assumes that this is so, and the assumption has a name: [the axiom of choice](/atom/grp.order.axiom-of-choice). For halving a rule is at hand, "take the even one".
:::

Doubling is one way to undo halving beforehand. Always taking the odd number, $n \mapsto 2n + 1$, is another. One may also take the even one for some $n$ and the odd one for the others.

::live set-maps/own-map show=before

The two directions have changed roles. Afterwards, a value leaves no choice, and where nothing arrives any element of $X$ will do. Beforehand, one may choose where much arrives, and is lost where nothing does.

## Both

Suppose that somebody has found a map $g$ that undoes $f$ afterwards, and somebody else a map $h$ that undoes it beforehand. They have not spoken to each other. Do their maps have anything in common?

Put all three in a row, $h$ first, then $f$, then $g$. It does not matter where one puts brackets, for in any case $y$ goes to $g(f(h(y)))$. So

$$g = g \circ (f \circ h) = (g \circ f) \circ h = h .$$

They have found the same map. And we may take any left inverse for $g$ and any right inverse for $h$. So as soon as there is one of each kind, there is only one of each kind, and all the freedom is gone.

:::note
*Nothing about maps.* The line uses only that brackets may be moved, and that the identity changes nothing. So it holds for everything that can be combined in this way, such as [shuffles, turns and hours](/read/dev.grp.foundations.units-of-a-monoid.undo). Where, as with these three, every step can also be undone, one speaks of a *group*. Groups will be studied later.
:::

:::atom grp.order.one-sided-inverses | When a map can be undone
Let $f : X \to Y$ be a map.

- **Afterwards.** Let $X$ have an element. Then $f$ has a left inverse exactly if it is injective.
- **Beforehand.** $f$ has a right inverse exactly if it is surjective.
- **Both.** $f$ has a left inverse $g$ and a right inverse $h$ exactly if it is bijective. Then $g = h$, and this map is called *the inverse* of $f$ and written $f^{-1}$.
:::

In the last case $f^{-1}(y)$ is the only solution of $f(x) = y$, and nothing has to be chosen. It works for the empty set too.

:::aloud
$f^{-1}(y)$ | f inverse of y
:::

::drills both

## Two steps in a row

If $f : X \to Y$ and $g : Y \to Z$ can both be undone afterwards, so can $g \circ f$: first undo $g$, then $f$. The same is true for beforehand. But suppose we know only the result of both steps. What does it tell us about each?

If $f$ sends $x$ and $x'$ to the same point, then $g$ cannot tell them apart any more, and $g(f(x)) = g(f(x'))$. What the first step has merged, no later step can separate. And if $g$ misses a point of $Z$, it does not help to do something before. What the last step misses is missed by the whole.

Conversely, let both steps be injective, and let $g(f(x)) = g(f(x'))$. Then $f(x) = f(x')$, and so $x = x'$. And if both are surjective, there is for each $z$ a $y$ with $g(y) = z$, and for this $y$ an $x$ with $f(x) = y$.

:::atom set.maps.composite | What a composite says about its factors
Let $f : X \to Y$ and $g : Y \to Z$ be maps.

- If $f$ and $g$ are injective, so is $g \circ f$. If both are surjective, so is $g \circ f$.
- If $g \circ f$ is injective, then the **first** map $f$ is injective.
- If $g \circ f$ is surjective, then the **last** map $g$ is surjective.
:::

It is tempting to believe more: *if $g \circ f$ is bijective, then so are $f$ and $g$*. But we began with a counterexample. First doubling, then halving is the identity of $\mathbb{N}$, and that is a bijection. Doubling misses the odd numbers, and halving takes every value twice. [Halving hides both faults][^accident], for it merges each point that doubling has missed with one that it has reached.

[^accident]: ![accident]
  The smallest example. The first map misses a point, and the second merges it with another one.

::drills in-a-row

## When it is enough to look at one side

Doubling, as a map from $\mathbb{N}$ to itself, is injective and not surjective. Can this happen with people and chairs? Let there be as many chairs as people, finitely many, and let everybody sit down, no two on one chair. Then no chair stays empty. We believe this at once. But why is it true for chairs, if it is false for the numbers $0, 1, 2, \dots$?

Let $X$ and $Y$ be finite, with $n$ elements each, and let $f : X \to Y$ be a map. For $y \in Y$ let $k_y$ be the number of elements in the fibre over $y$. Every $x$ lies in one fibre only, the one over $f(x)$. So if we [add the numbers $k_y$][^sum], one for each $y$, we have counted every $x$ once:

$$\sum_{y \in Y} k_y = n .$$

:::aloud
$\sum_{y \in Y} k_y$ | the sum of k y, over all y in Y
:::

[^sum]: The sign $\sum$ stands for a sum. The line below it says: one term for each element $y$ of $Y$. If $Y = \lbrace a, b, c \rbrace$, then $\sum_{y \in Y} k_y = k_a + k_b + k_c$. In the same way $\prod_{y \in Y} k_y = k_a \cdot k_b \cdot k_c$ stands for a product.

These are $n$ numbers with the sum $n$. If none is larger than $1$, then none can be $0$, for the sum would be too small. If none is $0$, then none can be larger than $1$, for the sum would be too large.

:::atom grp.order.finite-injective-iff-surjective | As many places as things
Let $X$ and $Y$ be finite sets with the same number of elements. Then a map $f : X \to Y$ is injective exactly if it is surjective, and so exactly if it is bijective.
:::

:::pause
Take $\mathbb{N}$ for $X$ and for $Y$, and doubling for $f$. Every $k_y$ is $1$ or $0$, and infinitely many of them are $0$. There is no number $n$ any more. Which of the two conclusions about the $k_y$ does doubling refute?
+++
That none can be $0$ if none is larger than $1$. We said that the sum would be too small. But if one has infinitely many ones and takes some of them away, infinitely many may be left. There is nothing with which the sum could be compared. Halving refutes the other conclusion: there every $k_y$ is $2$.
:::

So for finite sets of the same size one question answers two. If you know that no value is taken twice, then every element of the target is a value, and you need not find out where. The same happens with systems that have as many linear equations as unknowns. There [equal finite *dimension* plays the part of equal finite size](/read/dev.lin.dimension.equal.two-for-one).

::drills finite

:::recall guess
This is what you guessed at the beginning. Which of the two directions did you have in mind?
:::

:::write whole-proof proof | Undoing afterwards, with nothing in front of you
Let $f : X \to Y$ be a map, and let $X$ have at least one element. Prove that there is a map $g : Y \to X$ with $g \circ f = \mathrm{id}_X$ if and only if $f$ is injective. Say where you have used that $X$ has an element.
+++ hint
For one direction, begin with $f(x) = f(x')$ and apply $g$.
+++ hint
For the other direction, define $g(y)$ in two cases: $y$ is a value of $f$, or it is not.
+++
Let $g \circ f = \mathrm{id}_X$, and let $f(x) = f(x')$. Then $x = g(f(x)) = g(f(x')) = x'$. So $f$ is injective.

Let $f$ be injective, and let $x_0$ be an element of $X$. If $y$ is a value of $f$, there is exactly one $x$ with $f(x) = y$, and we let $g(y)$ be this $x$. If $y$ is not a value, we let $g(y) = x_0$. Now every $y$ in $Y$ has exactly one value $g(y)$. And $g(f(x))$ is the only element that $f$ sends to $f(x)$, which is $x$. So $g \circ f = \mathrm{id}_X$.

That $X$ has an element was used once, for the points that are not values.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- "Is there a solution?" and "Is there more than one?" are two questions. Ask them separately.
- To find a map, write down where its values are forced. If two different values are forced at one place, there is no such map. If nothing is forced there, there may be many.
- Say what the target is before you ask whether everything is reached.
- When one map undoes $f$ on the left and another on the right, put all three in a row and move the brackets.
- If an argument has counted, ask whether the sets were finite. For infinite ones its conclusion may be false.
:::

## Problems

::problem x.set.maps.both-composites

:::write secret-code proof | A secret code
A code replaces each digit $d$ by the last digit of $k \cdot d$, where $k$ is one of the digits $0$ to $9$. With $k = 3$ the number $2026$ becomes $6068$.

1. For which $k$ can every coded message be read again?
2. Suppose that you know of some $k$ only that no two digits have the same code. Show, without trying anything out, that there is a digit $m$ for which the last digit of $k \cdot m$ is $1$.
3. Show that with this $m$ the message can be read by coding it once more, with $m$ in the place of $k$.
+++ hint
For the first part, look for two digits that both become $0$. For the other $k$ write down all ten codes.
+++ hint
For the second part: there are ten digits before, and ten digits after.
+++ hint
For the third part: the last digit of a product depends only on the last digits of its factors.
+++
If $k$ is even, $0$ and $5$ both become $0$. If $k = 5$, then $0$ and $2$ both become $0$. In these cases the code is not injective, and nobody can read it. For $k = 1$ nothing changes. For $k = 3$ the digits $0, 1, \dots, 9$ become $0, 3, 6, 9, 2, 5, 8, 1, 4, 7$. For $k = 7$ they become $0, 7, 4, 1, 8, 5, 2, 9, 6, 3$, and for $k = 9$ they become $0, 9, 8, 7, 6, 5, 4, 3, 2, 1$. All these are different, so with $k = 1, 3, 7, 9$ the message can be read.

Coding is a map from the set of the ten digits to itself. If it is injective, it is surjective, because the set is finite. So $1$ is the code of some digit $m$.

Code $d$ with $k$, and the result with $m$. Since only last digits matter, this gives the last digit of $m \cdot (k \cdot d) = (k \cdot m) \cdot d$. The last digit of $k \cdot m$ is $1$, so this is the last digit of $1 \cdot d$, which is $d$. For $k = 3$ one finds $m = 7$. That there are such pairs of digits [is a matter of remainders](/read/dev.nt.division.linear-congruence.what-remainders-keep).
:::

:::write no-elements proof | Injective, without naming an element
Let $f : X \to Y$ be a map. Show that the following are equivalent:

- $f$ is injective;
- for every set $S$ and all maps $u, v : S \to X$ with $f \circ u = f \circ v$ we have $u = v$.

So one can say what "injective" means by speaking of maps only.
+++ hint
For one direction, take for $S$ a set with one element.
+++
Let $f$ be injective, and let $f \circ u = f \circ v$. For each $s \in S$ we have $f(u(s)) = f(v(s))$, so $u(s) = v(s)$. Hence $u = v$.

Conversely, let the second statement hold, and let $f(x) = f(x')$. Take a set $S$ with one element, let $u$ send it to $x$, and let $v$ send it to $x'$. Then $f \circ u = f \circ v$, so $u = v$, and $x = x'$.

Whoever can say things in this way can say them also where there are no elements to be seen. Much later, [a product is described in this way](/read/dev.cat.products.comparison.known-by-arrows).
:::

In the last problem $f^{-1}(\lbrace y \rbrace)$ is the fibre of $f$ over $y$, also when $f$ has no inverse, and $|A|$ is the number of elements of a finite set $A$. A product without factors is $1$.

::problem x.set.maps.count-inverses
