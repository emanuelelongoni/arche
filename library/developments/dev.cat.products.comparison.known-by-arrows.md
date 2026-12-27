---
id: dev.cat.products.comparison.known-by-arrows
title: What does a product know of its factors?
status: draft
commission: the reading "product-by-its-arrows" of the inquiry "uniqueness" in docs/proposals/levels, written as one of four sample readings (docs/proposals/courses/README.md)
checks: dev.cat.products.comparison.known-by-arrows/checks/
mathematics: dev.cat.products.comparison.known-by-arrows/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Think of a number from $0$ to $5$, and tell me only its remainders on division by $2$ and by $3$. Then I know your number. If they are $1$ and $2$, it was $5$. Every pair of remainders belongs to exactly one number.

Now a number from $0$ to $11$, and its remainders on division by $2$ and by $6$. There are $2 \cdot 6 = 12$ pairs of remainders for $12$ numbers. But if you say "$0$ and $0$", I cannot tell $0$ from $6$. And nobody will ever say "$0$ and $1$".

::live cat-products/remainders

So a number from $0$ to $5$ is as good as a pair, though it is not a pair of anything. And counting does not show whether twelve things are as good as twelve pairs. What does it depend on?

::drills readings

:::note
*Do not look inside.* Nothing about the numbers themselves makes them pairs. Look at what was asked about them.
:::

:::write guess line
What must a set $P$ have, so that its elements can stand for the pairs of an $x$ from $X$ and a $y$ from $Y$? Guess in one line.
:::

## Two readings

It depends on the two questions. Each is a map: $p$ tells the first remainder, $q$ the second.

:::atom cat.pairing.product-of-sets | Products of sets
A set $P$ with two maps $p : P \to X$ and $q : P \to Y$ is a *product* of the sets $X$ and $Y$ if for every $x$ in $X$ and every $y$ in $Y$ there is exactly one element $e$ of $P$ with $p(e) = x$ and $q(e) = y$.
:::

The set of ordered pairs $(x, y)$ is a product, with $p(x,y) = x$ and $q(x,y) = y$. The numbers from $0$ to $5$ with their two remainders are another. The numbers from $0$ to $99$, with their two digits, are a third. The definition does not say what the elements are. It says how they answer.

"Exactly one" is two demands in one. *At least one* means that no pair of answers is missing. *At most one* means that no two elements of $P$ give the same two answers.

## From points to arrows

We could stop here if everything in mathematics were a set. But for a group or a space the elements are not everything. A product of two groups ought to be a group, and a product of two spaces a space. Which group, and which space? The definition is silent.

:::aloud
$p : P \to X$ | p, from P to X
$p(e) = x$ | p of e is x
:::

So let us say it without elements. [Think of a fly on a window pane][^fly], and of its two shadows, one on the sill below and one on the frame beside it. Whoever knows how both shadows move knows how the fly moves. This is more than knowing a place by two numbers. It is a statement about whole motions.

[^fly]: ![fly]
  One moving point, and its two shadows at three moments.

A motion is a map from a stretch of time $S$. For sets there is nothing special about time, and we may take any set $S$. To give a map $u : S \to P$ is the same as to give two maps, $a : S \to X$ and $b : S \to Y$. For at each $s$ in $S$ there is exactly one element of $P$ that answers $a(s)$ and $b(s)$.

This sentence speaks of maps only, and of doing one after the other. So it makes sense in every [category][^category]: for sets and maps, for groups and homomorphisms, for spaces and [continuous maps](/atom/top.limits.continuity). It makes sense even where the arrows are not maps. Draw one arrow from $a$ to $b$ whenever the positive whole number $a$ divides $b$, and none otherwise. This is a category too.

[^category]: Objects, and arrows between them that can be composed. Composition is associative, and each object $P$ has an arrow $1_P$ that changes nothing. We write $p \circ u$ for first $u$, then $p$. An *isomorphism* is an arrow $f : P \to Q$ with a way back: a $g : Q \to P$ with $g \circ f = 1_P$ and $f \circ g = 1_Q$. [More about categories](/atom/cat.products.arrows).

:::atom cat.products.binary | Products
Let $X$ and $Y$ be objects of a category. A *product* of $X$ and $Y$ is an object $P$ with two arrows $p : P \to X$ and $q : P \to Y$, called projections, such that the following holds. For every object $S$ and all arrows $a : S \to X$ and $b : S \to Y$, [there is exactly one arrow][^cone] $u : S \to P$ with

$$p \circ u = a \qquad\text{and}\qquad q \circ u = b .$$

One writes $u = \langle a, b \rangle$.
:::

[^cone]: ![cone]
  Any $S$ with arrows to both factors has its arrow to $P$, and only one.

:::aloud
$p \circ u = a$ | p after u is a: first u, then p
$1_P$ | the identity of P
$\langle a, b \rangle$ | the pair a, b
:::

For sets nothing has changed. If $P$ answers every pair of elements exactly once, then it answers every pair of maps exactly once, as we saw. Conversely, take for $S$ a set with one element. A map from it is just the choice of an element, and we are back at the first definition.

::drills demands

## The same sentence in other places

Let us carry the definition into [the category of divisibility][^gcd]. There is at most one arrow from $S$ to $P$, so "exactly one" says only that there is one. A product of $12$ and $18$ is then a number $P$ that divides $12$ and $18$, and such that every number $S$ that divides both divides $P$ too. We have met this number before. It is $6$, the greatest common divisor.

::live cat-products/refute

[^gcd]: ![gcd]
  The numbers that divide $12$ or $18$. An upward line means "divides". Everything below both goes through $6$.

Among the real numbers, with an arrow from $a$ to $b$ when $a \le b$, the product of two numbers is the smaller one. Among the subsets of a set, with an arrow from $A$ to $B$ when $A \subseteq B$, it is the intersection. The set of pairs, the greatest common divisor, the smaller number and the intersection are one idea, met in four places.

::worlds statement

::drills elsewhere

Now to groups. Let $X$ and $Y$ be groups, and suppose that the pairs $(x, y)$ with some multiplication form a group for which both projections are homomorphisms. When two pairs are multiplied, their first entries are then multiplied, and so are the second:

$$(x, y)(x', y') = (xx', yy') .$$

That one multiplies entry by entry is not a convention. The projections leave no other choice. And [this group is a product](/atom/grp.products.product-universal-property): if $a$ and $b$ are homomorphisms, so is $s \mapsto (a(s), b(s))$.

A [space](/read/dev.top.limits.continuity.open-sets-only) is a set in which some subsets are called open. The empty set and the whole set are open, and so are all unions of open sets and the intersection of any two. The choice of the open sets is called a *topology*. A map is continuous if, for every open set, the points that it sends there form an open set. For spaces there are again two demands on the pairs, and they pull in opposite directions. For the projections to be continuous there must be enough open sets. For all the maps $s \mapsto (a(s), b(s))$ to be continuous there must not be too many.

:::pause
Take the plane as the set of pairs of real numbers, and declare *every* subset open. The projections are continuous. Which motion with continuous shadows is no longer continuous?
+++
The simplest one: $s \mapsto (s, s)$, along the diagonal. Both shadows are the map $s \mapsto s$. But the set with the one point $(0, 0)$ is now open, and the times at which the point is there are $\{0\}$, which is not open in the line.
:::

Exactly one topology meets both demands. In it a set is open exactly when around each of its points $(x, y)$ it contains a box $U \times V$, with $U$ open around $x$ and $V$ open around $y$. In the plane these are the usual open sets. In each case the definition by arrows, which seemed to say so little, has decided everything.

## Nothing is left to choose

Has it? There were several products of a set with two elements and a set with three: ordered pairs, and the numbers from $0$ to $5$. The definition cannot tell which is *the* product. Let us see how far apart two products can be.

:::aloud
$p'$ | p prime
$g \circ f$ | g after f
:::

Let $P$ with $p, q$ and $Q$ with $p', q'$ both be products of $X$ and $Y$. We know nothing about $P$ and $Q$ except what they do. So let them do it to each other.

$P$ has arrows to $X$ and to $Y$. Since $Q$ is a product, there is an arrow $f : P \to Q$ with $p' \circ f = p$ and $q' \circ f = q$. In the same way there is $g : Q \to P$ with $p \circ g = p'$ and $q \circ g = q'$. Now go there and back:

$$\begin{aligned} p \circ (g \circ f) &= p' \circ f = p , \\ q \circ (g \circ f) &= q' \circ f = q . \end{aligned}$$

::live cat-products/there-and-back

So $g \circ f$ is an arrow from $P$ to $P$ that keeps both projections. But $1_P$ is another. Since $P$ is a product, there is only one such arrow, and $g \circ f = 1_P$. With the roles exchanged, $f \circ g = 1_Q$. So $f$ is an isomorphism, with $g$ as the way back.

:::atom cat.products.comparison | Any two products agree
Let $P$ with $p, q$ and $Q$ with $p', q'$ be products of $X$ and $Y$ in any category. There is exactly one isomorphism $f : P \to Q$ with $p' \circ f = p$ and $q' \circ f = q$.
:::

:::pause
We used "exactly one" several times. Where did we need that there *is* an arrow, and where that there is *no more than one*?
+++
Existence gave $f$ and $g$. That there is no more than one gave $g \circ f = 1_P$ and $f \circ g = 1_Q$. It also shows that $f$ is the only arrow that keeps the projections. No element was mentioned, so the proof holds for sets, groups, spaces and divisors at once.
:::

The words "with $p' \circ f = p$ and $q' \circ f = q$" matter. Two sets with six elements each can be matched in many ways. Only one of them respects the readings, and it is this one that lets us speak of *the* product, written $X \times Y$.

No line of the proof says what an arrow is. So it can be told again wherever there are arrows, and each time it becomes a proof that one may have known by another name.

::worlds proof

::drills agree

## The proof behind the proof

The argument was so short that one suspects it has little to do with products. Let us look for what it really uses.

Fix $X$ and $Y$. Consider as a new kind of object everything that competes with a product: an object $S$ together with an arrow $a$ to $X$ and an arrow $b$ to $Y$. An arrow from $(S, a, b)$ to another competitor $(S', a', b')$ is an arrow $u : S \to S'$ with $a' \circ u = a$ and $b' \circ u = b$. In this new category, a product is an object that receives exactly one arrow from every object. One calls that a *terminal* object.

And two terminal objects $P$ and $Q$ are always isomorphic, by one isomorphism only. There is one arrow $P \to Q$ and one arrow $Q \to P$. There and back is an arrow $P \to P$, and there is only one of those, which must be $1_P$.

The second proof is the first one with everything irrelevant removed. The first shows what happens to the projections. The second can be used again, sometimes with all arrows turned round, for every construction that is described as the best competitor of some kind. There are many: quotients, free groups, limits. None of them needs a new proof that it leaves nothing to choose.

## What does it know of its factors?

A set with six elements, taken alone, does not know its factors. It is a product of $2$ and $3$ elements, and of $1$ and $6$. The product is not $P$. It is $P$ *with its two arrows*. Suppose we see only the elements of $P$, and which of them $p$ and $q$ tell apart. Do we then know the factors?

Take $p : P \to X$, for sets. If $Y$ has an element $y$, then each $x$ is reached, by the element of $P$ that answers $x$ and $y$. So $X$ can be recovered, up to the names of its elements: they correspond to the classes of elements of $P$ that $p$ does not tell apart. But if $Y$ is empty, then $P$ is empty too, whatever $X$ was. One empty factor, and the product has forgotten the other.

What the product knows completely is how things map *into* it. That is all we asked for. Maps *out* of it are another matter. In general they are not given by pairs of maps out of the factors.

::drills factors

:::write whole-proof proof | Two products, with nothing in front of you
Let $P$ with $p, q$ and $Q$ with $p', q'$ be products of $X$ and $Y$ in some category. Prove that there is exactly one isomorphism $f : P \to Q$ with $p' \circ f = p$ and $q' \circ f = q$.
+++ hint
The only thing you know about $Q$ is that it answers questions. Which $S$, with which two arrows, should you give it?
+++ hint
To show that $g \circ f$ is $1_P$, show that both answer the same question at $P$.
+++
Apply the property of $Q$ to $S = P$ with the arrows $p$ and $q$: there is exactly one arrow $f : P \to Q$ with $p' \circ f = p$ and $q' \circ f = q$. So there is at most one isomorphism as claimed, and we have to show that $f$ is one. Apply the property of $P$ to $Q$ with $p'$ and $q'$: there is $g : Q \to P$ with $p \circ g = p'$ and $q \circ g = q'$.

Then $p \circ (g \circ f) = p' \circ f = p = p \circ 1_P$, and likewise $q \circ (g \circ f) = q \circ 1_P$. By the property of $P$ there is only one arrow $P \to P$ whose composites with $p$ and $q$ are $p$ and $q$. So $g \circ f = 1_P$. Exchanging the roles gives $f \circ g = 1_Q$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To define a thing, one may say what it does for all others, and leave open what it is made of.
- "There is one" and "there is at most one" do different work. Ask of each proof which of the two it uses.
- When two things have the same property, apply the property of each to the other.
- A construction is an object together with its arrows. Without them it has lost its meaning.
- When a rule looks like a convention, such as multiplying pairs entry by entry, ask whether something forces it.
:::

## Problems

:::write nothing-escapes short | Nothing escapes the projections
Let $P$ with $p$ and $q$ be a product in some category. Let $u$ and $v$ be arrows from $S$ to $P$ with $p \circ u = p \circ v$ and $q \circ u = q \circ v$. Show that $u = v$. Would $p \circ u = p \circ v$ alone be enough?
+++ hint
Put $a = p \circ u$ and $b = q \circ u$.
+++
Let $a = p \circ u$ and $b = q \circ u$. Then $u$ is an arrow with composites $a$ and $b$, and by assumption so is $v$. There is only one, so $u = v$. One projection alone is not enough: in sets, let $S$ have one element, and let $u$ and $v$ choose two pairs with the same first entry and different second entries.
:::

:::write times-one proof | A factor that asks nothing
Let $T$ be a terminal object of a category: every object has exactly one arrow to $T$. Show that $X$ itself, with the arrows $1_X : X \to X$ and $X \to T$, is a product of $X$ and $T$. What does this say for sets, and for the divisors of $60$, with an arrow from $a$ to $b$ when $a$ divides $b$?
+++ hint
Given $a : S \to X$ and $b : S \to T$, which $u : S \to X$ could there be?
+++
Let $a : S \to X$ and $b : S \to T$ be given. An arrow $u : S \to X$ with $1_X \circ u = a$ must be $a$. And $a$ does what is asked for the second factor, because $S \to X \to T$ and $b$ are both arrows from $S$ to $T$, and there is only one. For sets, $T$ is a set with one element, and pairing with it changes nothing. For the divisors of $60$, $T$ is $60$, and the greatest common divisor of $x$ and $60$ is $x$.
:::

:::write turn-round proof | Turn all the arrows round
A *sum* of $X$ and $Y$ is an object $P$ with arrows $i : X \to P$ and $j : Y \to P$, such that for all $a : X \to S$ and $b : Y \to S$ there is exactly one $u : P \to S$ with $u \circ i = a$ and $u \circ j = b$. What is a sum of two numbers $x$ and $y$, when an arrow from $a$ to $b$ means $a \le b$? What is a sum of two sets? Prove your second answer.
+++ hint
In a sum of sets, an element of $X$ and an element of $Y$ must be able to go wherever they like, without regard to each other.
+++
For numbers it is the larger one: $x \le P$ and $y \le P$, and $P \le S$ whenever $x \le S$ and $y \le S$.

For sets it is a copy of $X$ and a copy of $Y$ side by side, with no element in common, for example the pairs $(x, 0)$ and $(y, 1)$, with $i(x) = (x, 0)$ and $j(y) = (y, 1)$. Given $a$ and $b$, the conditions say $u(x, 0) = a(x)$ and $u(y, 1) = b(y)$. This defines $u$ on every element, exactly once. If $X$ and $Y$ have an element $z$ in common, their union, with $i(x) = x$ and $j(y) = y$, would not do. There $u(z)$ would have to be both $a(z)$ and $b(z)$, and these may differ.
:::
