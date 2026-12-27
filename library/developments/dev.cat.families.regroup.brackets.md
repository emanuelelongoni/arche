---
id: dev.cat.families.regroup.brackets
title: How does one calculate with products that nobody has built?
status: draft
commission: the reading "why-products-unique-what-sense" of the inquiry "uniqueness" in docs/proposals/levels, lane categories of docs/commissions/first-readings/README.md
checks: dev.cat.families.regroup.brackets/checks/
mathematics: dev.cat.families.regroup.brackets/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

My calendar stores a day as a month and a day of the month, where a month is itself a pair of a year and a number: $((1987, 6), 13)$. Your calendar stores a year, and with it a pair: $(1987, (6, 13))$. Let a machine compare the two calendars, entry by entry. It reports that we have not one day in common.

The machine is right. The first entry of my pair is a month, and the first entry of yours is a year. And yet nobody would say that we disagree about the days. We write $13/6/1987$, without brackets, and understand each other.

By which right? One could try to agree on one way of writing. But a day can be stored in a hundred other ways, by the number of days since some first day, or by a point on a strip of paper. We want to calculate with triples *whatever they are made of*.

The way out is to forget what a pair is, and to remember only what one asks of it. Let us see how far one gets.

:::write guess line
Which questions can be asked of my days and of yours, so that both calendars give the same answers? How many does one need, if each asks for a year, for the number of a month or for the day of a month? Guess in one line.
:::

## Look at the shadows

We work in any [category][^category]. A [product][^product] $X \times Y$ comes with its two projections $p$ and $q$. These, and the property in the margin, are all that we know of it. If $a : S \to X$ and $b : S \to Y$ are arrows, $\langle a, b \rangle$ is the one arrow $S \to X \times Y$ with $p \circ \langle a, b \rangle = a$ and $q \circ \langle a, b \rangle = b$. In general $p \circ u$ and $q \circ u$ are called the *components* of an arrow $u$ into $X \times Y$.

[^category]: Objects and arrows. If $f$ ends where $g$ begins, there is a composite $g \circ f$, first $f$ and then $g$. Brackets do not matter, and each object $A$ has an identity $1_A$. [More about it](/read/dev.cat.products.arrows.one-after-another).

[^product]: An object with arrows $p$ to $X$ and $q$ to $Y$ such that for all $a : S \to X$ and $b : S \to Y$ exactly one $u : S \to X \times Y$ has $p \circ u = a$ and $q \circ u = b$. [What it knows of its factors](/read/dev.cat.products.comparison.known-by-arrows).

:::aloud
$\langle a, b \rangle$ | the pair a, b
$p \circ u$ | p after u
:::

:::atom cat.pairing.components | Compare the components
Let $S$ be any object.

1. $\langle a, b \rangle = \langle a', b' \rangle$ if and only if $a = a'$ and $b = b'$.
2. Every arrow $u : S \to X \times Y$ is the pair of its components, $u = \langle p \circ u, q \circ u \rangle$.
:::

For the first statement compose with $p$ and with $q$. For the second, $\langle p \circ u, q \circ u \rangle$ is by definition the one arrow that has the same components as $u$, and $u$ has them itself. This gives a method. *To show that two arrows into a product are equal, compose both with $p$, and both with $q$, and compare.* No element is needed, and nobody has to know how the product was built.

Let us try it. What happens if one goes first along $h : T \to S$? The arrow $\langle a, b \rangle \circ h$ has the components $a \circ h$ and $b \circ h$. So

$$\langle a, b \rangle \circ h = \langle a \circ h, b \circ h \rangle .$$

Both components are needed, of course. Or are they?

:::atom cat.products.left-alone | Is one shadow enough?
*"If $u, v : S \to X \times Y$ have the same first component, then $u = v$."*

This is false. Take one point for $S$. The points $(0, 0)$ and $(0, 1)$ of the plane have the same first component.
:::

::drills components

## Two jobs side by side

From here on we suppose that all products that are written down exist. Let $f : X \to X'$ and $g : Y \to Y'$ be arrows. One can do $f$ with the first component and $g$ with the second, and they do not take notice of each other.

:::atom cat.pairing.times | Side by side
For $f : X \to X'$ and $g : Y \to Y'$ let $f \times g : X \times Y \to X' \times Y'$ be the arrow with the components $f \circ p$ and $g \circ q$. For sets, $(f \times g)(x, y) = (f(x), g(y))$.
:::

:::aloud
$f \times g$ | f times g
:::

[Do not mix them up.][^wires] If $f$ and $g$ begin at the same object, there is also $\langle f, g \rangle$. The arrow $f \times g$ takes two things and treats each in its own way. The arrow $\langle f, g \rangle$ takes one thing and treats it in two ways.

[^wires]: ![wires]
  Arrows drawn as boxes on wires. Left $f \times g$, right $\langle f, g \rangle$. The dot is a place where one thing is used twice.

:::atom cat.pairing.times-after-pair | One after the other
For $j : S \to X$, $k : S \to Y$, $f : X \to X'$ and $g : Y \to Y'$ one has $(f \times g) \circ \langle j, k \rangle = \langle f \circ j, g \circ k \rangle$.
:::

The first component of the left side is $f \circ p \circ \langle j, k \rangle = f \circ j$, and the second one is $g \circ k$ in the same way. That is the whole proof.

:::atom cat.pairing.interchange | First here or first there
Let $f : X \to X'$ and $f' : X' \to X''$, and let $g : Y \to Y'$ and $g' : Y' \to Y''$. Then $(f' \times g') \circ (f \times g) = (f' \circ f) \times (g' \circ g)$.
:::

This is the statement before it, with $j = f \circ p$ and $k = g \circ q$.

:::pause
Two people work on the two entries. One does $f$ on the first entry, the other does $g$ on the second. Does it matter who is first?
+++
No. If $f$ is done first, this is $(1_{X'} \times g) \circ (f \times 1_Y)$, and by the last statement it is $(1_{X'} \circ f) \times (g \circ 1_Y) = f \times g$. If $g$ is done first, it is $(f \times 1_{Y'}) \circ (1_X \times g)$, which is again $f \times g$. In general two arrows cannot be exchanged. These two can, because each leaves the component of the other alone.
:::

::drills side-by-side

## Whose triples are right?

Back to the calendars. Mine has two questions, "which month?" and "which day of the month?", and a month has two again. So there are three questions in all: the year, the number of the month, the day. Yours has the same three. Perhaps we should have asked for a product of *three* things from the beginning. To make it easy, let us allow all triples as entries, also the 30th of February.

:::atom cat.families.product | Products of several factors
Let $X_j$ be objects of a category, one for each $j$ in a set $J$. A *product* of them is an object $P$ with an arrow $p_j : P \to X_j$ for each $j$, such that for every object $S$ and all arrows $a_j : S \to X_j$ there is exactly one arrow $u : S \to P$ with $p_j \circ u = a_j$ for every $j$.
:::

Then my entries form $(X \times Y) \times Z$. Is this a product of the three? Let arrows $a$, $b$, $c$ from $S$ to $X$, $Y$ and $Z$ be given. An arrow $u : S \to (X \times Y) \times Z$ is the same as an arrow to $X \times Y$ and one to $Z$, and the first of them is the same as an arrow to $X$ and one to $Y$. So exactly one $u$ has the three components $a$, $b$, $c$, namely $\langle \langle a, b \rangle, c \rangle$. For your entries it is $\langle a, \langle b, c \rangle \rangle$. We have *both* built a product of $X$, $Y$ and $Z$. And two products of the same things agree.

:::atom cat.families.comparison | Any two agree
Let $P$ with arrows $p_j$ and $Q$ with arrows $q_j$ be products of the same objects $X_j$. Then there is exactly one isomorphism $f : P \to Q$ with $q_j \circ f = p_j$ for every $j$.
:::

The proof is [the one for two factors](/read/dev.cat.products.comparison.known-by-arrows), word for word. Or one takes as objects all $S$ with arrows $a_j : S \to X_j$, and as arrows those that respect the $a_j$, and a product is [a terminal object among them](/read/dev.cat.quotients.initial-iso.counting-through-everything).

:::atom cat.families.regroup | Brackets do not matter
Suppose that the products $(X \times Y) \times Z$ and $X \times (Y \times Z)$ exist. There is exactly one isomorphism from the first to the second that respects the three projections to $X$, $Y$ and $Z$. For sets it is $((x, y), z) \mapsto (x, (y, z))$.
:::

This is the right by which one leaves the brackets out. The two objects need not be equal. But [between them there is one translation][^brackets] that keeps the answers to the three questions, and so nobody can misunderstand. The real days are only a part of all triples, and the translation carries mine to yours.

[^brackets]: ![brackets]
  Above the whole entry, hollow the pair inside it, below the answers. The three answers are the same.

::live cat-families/two-calendars

The order does not matter either. For $X \times Y$ with $q$ as its first and $p$ as its second projection is [a product of $Y$ and $X$](/atom/cat.products.order). So it is isomorphic to $Y \times X$, by $\langle q, p \rangle$.

:::pause
Take $X = Y$. Then exchanging the entries is an isomorphism from $X \times X$ to $X \times X$, and so is the identity. For a set $X$ with two or more elements they are different. Did we not say that there is exactly one?
+++
Exactly one *that respects the projections*. The identity does. The exchange $w$ has $p \circ w = q$ and $q \circ w = p$, so it turns the questions round. It is the one isomorphism from the product $X \times X$ with $p, q$ to the product $X \times X$ with $q, p$ that respects the projections of these two. This is why one must not say "the two are isomorphic, so let us call them equal" and forget the projections.
:::

::drills brackets

## A product of nothing

How many factors may a product have? Our definition allows any number. With one factor $X$ one may take $X$ itself with $1_X$. And with none?

:::pause
Read the definition with no $X_j$ at all. What remains?
+++
An object $P$, without any projection, such that for every object $S$ there is exactly one arrow $S \to P$. For there is nothing that $u$ has to satisfy. So a product of no factors is a [terminal object](/read/dev.cat.quotients.initial-iso.counting-through-everything). For sets it is a set with one element.
:::

:::atom cat.products.empty-terminal | Nothing multiplied
An object is a product of no factors if and only if it is terminal.
:::

This fits a convention that is known from numbers: an empty product is $1$. For [the number of elements of a product of finitely many finite sets is the product of the numbers][^one]. And in the category of subsets of a set $M$, with an arrow for each inclusion, the product is the intersection. The intersection of no subsets is then $M$, the greatest one.

[^one]: One asks no question. So all possible answers agree, and there is one way to answer.

:::atom cat.terminal.product-with-terminal | A factor that asks nothing
Let $1$ be a terminal object. Then $X$ with the arrows $X \to 1$ and $1_X$ is a product of $1$ and $X$. So $1 \times X$ is isomorphic to $X$.
:::

For if $S$ has an arrow to $1$ and an arrow $b$ to $X$, then only $u = b$ can be right. And it is, since all arrows $S \to 1$ are equal.

If there are products of two objects and a terminal object, [there are products of any finite number](/atom/cat.families.finite-products), with whatever brackets. So objects can be multiplied like numbers: the order and the brackets do not matter, and $1$ changes nothing. Only that "equal" now means "with one translation that respects all projections".

::drills nothing

:::write whole-proof proof | Leave out the brackets
Let $X$, $Y$, $Z$ be objects of a category in which any two objects have a product. Show that $X \times (Y \times Z)$ with its three composite projections to $X$, $Y$ and $Z$ is a product of the three. Conclude that it is isomorphic to $(X \times Y) \times Z$.
+++ hint
Give names to the four projections: $p, q$ from $Y \times Z$, and $r, s$ from $X \times (Y \times Z)$.
+++ hint
For uniqueness compare components twice.
+++
Let $p, q$ be the projections of $Y \times Z$ and $r, s$ those of $X \times (Y \times Z)$. The three arrows are $r$, $p \circ s$ and $q \circ s$. Let $a : S \to X$, $b : S \to Y$ and $c : S \to Z$ be given.

*There is one.* Let $u = \langle a, \langle b, c \rangle \rangle$. Then $r \circ u = a$, $p \circ s \circ u = p \circ \langle b, c \rangle = b$ and $q \circ s \circ u = c$.

*There is no other.* Let $u$ and $v$ both have these components. Then $s \circ u$ and $s \circ v$ have the same components $b$ and $c$ in $Y \times Z$, so $s \circ u = s \circ v$. Also $r \circ u = r \circ v$. So $u = v$.

In the same way $(X \times Y) \times Z$ is a product of $X$, $Y$ and $Z$. Two products of the same objects are isomorphic, by exactly one isomorphism that respects the three projections.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To compare two arrows into a product, compare their components. All of them.
- $\langle f, g \rangle$ uses one thing twice. $f \times g$ uses two things once each.
- Jobs on different components can be done in any order.
- Two products of the same things are the same up to one translation that respects the projections. Leave the brackets out, but keep the projections.
- A product of nothing asks nothing. It is a terminal object.
:::

## Problems

:::write associative proof | A multiplication without elements
Let $G$ be a set with a multiplication, that is, a map $m : G \times G \to G$. Write each of these as an equation between maps, without naming an element.

(a) The multiplication is commutative.

(b) It is associative.

(c) The element $e$ is neutral. It is given as a map $e : 1 \to G$ from a set with one element.
+++ hint
For (a) use the exchange $w = \langle q, p \rangle$.
+++ hint
For (b) there are two ways from $(G \times G) \times G$ to $G$. One of them needs the translation of the brackets.
+++
(a) $m \circ w = m$ with $w = \langle q, p \rangle$, since $m(w(x, y)) = m(y, x)$.

(b) Let $k : (G \times G) \times G \to G \times (G \times G)$ be the translation of the brackets. Then $m \circ (m \times 1_G) = m \circ (1_G \times m) \circ k$. At $((x, y), z)$ the left side is $(xy)z$ and the right side is $x(yz)$.

(c) Let $t : G \to 1$ be the only map. Then $m \circ \langle e \circ t, 1_G \rangle = 1_G$ and $m \circ \langle 1_G, e \circ t \rangle = 1_G$. At $x$ this says $ex = x$ and $xe = x$.

These sentences make sense in every category with finite products. Among topological spaces they describe spaces with a continuous multiplication that is commutative, associative and has a neutral element. Nobody has to say again what associative means.
:::

:::write out-of proof | And the arrows that go out?
An arrow *into* $X \times Y$ is a pair of arrows. Let $X$ have $2$ elements, $Y$ have $3$, and $W$ have $2$. How many maps $X \times Y \to W$ are there, and how many pairs of a map $X \to W$ and a map $Y \to W$? Is a map out of $X \times Y$ the same as a pair of maps out of $X$ and $Y$?
+++
There are $2^6 = 64$ maps from $X \times Y$ to $W$. There are $2^2 = 4$ maps from $X$ and $2^3 = 8$ maps from $Y$, together $32$ pairs. So in general a map out of a product is not given by a pair of maps out of the factors. A function of two arguments can let them work together, as the sum and the product of two numbers do. The definition of a product describes the arrows into it, and says nothing direct about those out of it.
:::

:::write projections proof | A projection that reaches nothing
For sets, is the projection $p : X \times Y \to X$ always onto? Is it always so if $Y$ is not empty? Show in every category: if there is an arrow $g : X \to Y$, then $p : X \times Y \to X$ has an arrow back, an $s$ with $p \circ s = 1_X$.
+++ hint
Which arrow into $X \times Y$ has $1_X$ as its first component?
+++
If $Y$ is empty, so is $X \times Y$, and $p$ reaches nothing. It is then onto only if $X$ is empty too. If $Y$ has an element $y$, each $x$ is reached by $(x, y)$.

In general let $s = \langle 1_X, g \rangle$. Then $p \circ s = 1_X$. For sets this $s$ goes up from $X$ along the graph of $g$.
:::
