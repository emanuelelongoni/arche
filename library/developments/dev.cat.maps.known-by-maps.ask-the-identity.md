---
id: dev.cat.maps.known-by-maps.ask-the-identity
title: Do all the maps into a thing together determine it?
status: draft
commission: the reading "known-by-maps" of the inquiry "through-maps" in docs/proposals/levels, lane categories of docs/commissions/first-readings/README.md
checks: dev.cat.maps.known-by-maps.ask-the-identity/checks/
mathematics: dev.cat.maps.known-by-maps.ask-the-identity/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

I have hidden a group $G$ with eight elements. You may name any group $X$, and I tell you how many homomorphisms there are from $X$ to $G$. That is all I say.

You name the integers. A homomorphism from the integers can send $1$ to any element, and then everything else is decided. So I say "eight", which you knew. Next you name the group with two elements. Now the element that is not the identity must go to some $x$ with $xx = 1$, the identity of $G$, and every such $x$ will do. I say "six".

You have won. There are [five groups with eight elements][^five], and only in one of them do six elements satisfy $xx = 1$. I had hidden the symmetries of a square.

[^five]: ![five]
  The [groups with eight elements](/read/dev.grp.classification.up-to-fifteen.twenty-eight-groups). Each dot is an element, and it is full if $xx = 1$. The second and the third group are products of cyclic groups, the fourth is that of the square.

::live cat-maps/hidden

It was a short game. But you never saw an element of $G$, nor a product. You only learned how $G$ looks from other groups. Can one always win? What does one have to ask, and of whom?

::drills looks

:::write guess line
Suppose that someone tells you not only how many maps there are into $A$ from each $X$, but everything about them. Is there one $X$ that is the best place to stand? Guess in one line.
:::

## Looking from somewhere

Let us think of an arrow $x : X \to A$ as a *look at $A$ from $X$*. What one sees depends on where one stands.

- From a set with one element one sees, in a set $A$, the elements of $A$.
- From the group of integers one sees, in a group $A$, the elements too. From the group with two elements one sees only those with $xx = 1$.
- From a circle one sees, in a space $A$, its loops. Here the arrows are the continuous maps.
- In an order, with one arrow $x \to a$ when $x \le a$ and none otherwise, one sees from $x$ only whether $x \le a$.

:::atom cat.points.generalised | Looks
Let $A$ and $X$ be objects of a [category][^category]. A *generalised element* of $A$, *of shape $X$*, is an arrow $x : X \to A$.
:::

[^category]: Objects and arrows. If $f$ ends where $g$ begins, there is a composite $g \circ f$, first $f$ and then $g$. Brackets do not matter, and each object $A$ has an identity $1_A$, with $1_B \circ f = f = f \circ 1_A$ for every $f : A \to B$. [More about it](/read/dev.cat.products.arrows.one-after-another).

An arrow $f : A \to B$ turns each look at $A$ into a look at $B$, namely $f \circ x$. Do all these looks together know what $f$ is?

:::atom cat.points.all-probes | One look is enough
Let $f, g : A \to B$ be arrows of a category. If $f \circ x = g \circ x$ for every look $x$ at $A$, from every $X$, then $f = g$. It is enough to try one of them, $x = 1_A$.
:::

This is almost a joke: $f = f \circ 1_A = g \circ 1_A = g$. But keep the joke in mind. Among all places from which one can look at $A$, there is one that nobody thinks of, and that is $A$ itself. And from there, among all looks, there is one that does nothing.

::drills moving

## An endless list with one important line

Now let $A$ and $B$ be two objects. Someone has compared them from everywhere. For every object $X$ this person has matched the looks at $A$ from $X$ one to one with the looks at $B$ from $X$. Write $\tau_X(x)$ for the look at $B$ that belongs to $x : X \to A$.

One thing we must ask of an honest comparison. If one walks from $Y$ to $X$ by an arrow $h : Y \to X$, then [a look $x$ from $X$ becomes the look $x \circ h$ from $Y$][^walk]. The matching must not depend on whether one compares first and then walks, or walks first and then compares:

$$\tau_Y(x \circ h) = \tau_X(x) \circ h .$$

:::aloud
$\tau_X(x)$ | tau X of x
:::

We say that the matchings *respect composition*.

[^walk]: ![walk]
  What is seen from $Y$ through $h$.

So here is a list, endless in most categories, with an entry for every $X$ and every look from $X$. Does it follow that $A$ and $B$ are the same, that is, that there is an [isomorphism][^iso] between them? Nobody has shown us an arrow from $A$ to $B$. We have to find one.

[^iso]: An arrow $f : A \to B$ with an arrow $g : B \to A$ back, so that $g \circ f = 1_A$ and $f \circ g = 1_B$. [More about it](/read/dev.cat.iso.concrete.there-and-back).

:::pause
Where in the list does an arrow from $A$ to $B$ occur?
+++
Among the looks at $B$ from $X = A$. Such a look belongs to a look at $A$ from $A$. And there is one of these that we know, whatever the category is: the identity $1_A$. Its partner $\tau_A(1_A)$ is an arrow from $A$ to $B$.
:::

Let us call this partner $j$. Now take any other entry of the list, any look $x : X \to A$. It is $1_A$, seen after walking along $x$ itself: $x = 1_A \circ x$. Use the rule with the look $1_A$ and the walk $x$:

$$\tau_X(x) = \tau_X(1_A \circ x) = \tau_A(1_A) \circ x = j \circ x .$$

[One line of the list has given all the others.][^list]

[^list]: ![list]
  The identity goes to $j$. Every other look $x$ is $1_A \circ x$, and so it goes to $j \circ x$.

It remains to undo $j$. We have used that the matchings respect composition. We have not used that they are matchings. Since the looks at $B$ from $B$ are all matched, some $i : B \to A$ belongs to $1_B$. So $j \circ i = 1_B$. And $i \circ j$ and $1_A$ are two looks at $A$ from $A$ with the same partner:

$$j \circ (i \circ j) = (j \circ i) \circ j = j = j \circ 1_A .$$

Different looks have different partners, and so $i \circ j = 1_A$.

:::atom cat.maps.known-by-maps | A thing is known by the maps into it
Let $A$ and $B$ be objects of a category. For every object $X$ let $\tau_X$ be a one-to-one matching of all arrows $X \to A$ with all arrows $X \to B$, and let these matchings respect composition. Then there is exactly one arrow $j : A \to B$ with $\tau_X(x) = j \circ x$ for all $X$ and all $x$. It is $j = \tau_A(1_A)$, and it is an isomorphism.
:::

There is only one such $j$, because $x = 1_A$ gives $\tau_A(1_A) = j \circ 1_A = j$. And conversely [every isomorphism $j$ gives matchings](/atom/cat.iso.hom-bijections), by $x \mapsto j \circ x$. They respect composition, because $j \circ (x \circ h) = (j \circ x) \circ h$. So the maps into $A$, and the way they compose, tell $A$ from every object that is not isomorphic to it.

::drills respect

In an order the theorem is small enough to be seen at one glance. From $x$ there is at most one look at $a$, so matchings respect composition by themselves. And $a \le b$ and $b \le a$ together mean $a = b$. So the theorem says: if $x \le a$ holds for the same $x$ as $x \le b$, then $a = b$. For $a \le a$ gives $a \le b$, and $b \le b$ gives $b \le a$. The two looks that decide are again the ones that do nothing. It is how one shows that a positive integer with the same divisors as $12$ is $12$: each of the two divides itself, and so each divides the other.

:::pause
A [product](/read/dev.cat.products.comparison.known-by-arrows) of $Y$ and $Z$ is an object $P$ with arrows $p : P \to Y$ and $q : P \to Z$, such that for every $X$ the looks $x : X \to P$ match the pairs of a look at $Y$ and a look at $Z$ from $X$, by $x \mapsto (p \circ x, q \circ x)$. Why are any two products of $Y$ and $Z$ isomorphic?
+++
Let $P$ be a product, and $Q$ another one with arrows $p'$ and $q'$. The looks at $P$ from $X$ match the pairs, and the pairs match the looks at $Q$. Together they match the looks at $P$ with those at $Q$. This respects composition, since walking along $h$ turns the pair of $p \circ x$ and $q \circ x$ into the pair of $p \circ x \circ h$ and $q \circ x \circ h$, and the same holds for $p'$ and $q'$. So $P$ and $Q$ are isomorphic. No arrow between them had to be found. To describe the maps into a thing, and how they compose, is to describe the thing up to isomorphism.
:::

## Is it enough to count?

In the game I told you only *how many* looks there are. The theorem asks for more, a matching that respects composition. Perhaps this is only our caution. If from every $X$ there are as many looks at $A$ as at $B$, and only finitely many, one can surely match them.

::drills counting

:::atom cat.maps.false-counting | Equal numbers from everywhere
*"If from every object $X$ there are as many arrows to $A$ as to $B$, a finite number each time, then $A$ and $B$ are isomorphic."*

This is false. Take only two objects, $A$ and $B$, each with the underlying set $\{0, 1, 2\}$. Let $s$ be the map with $s(0) = 0$, $s(1) = 0$ and $s(2) = 1$. As arrows allow

- from $A$ to $A$ and from $B$ to $B$: the identity and the three constant maps;
- from $A$ to $B$ and from $B$ to $A$: the map $s$ and the three constant maps.
:::

This is a category. If one of two maps is constant, so is the composite. And $s \circ s$ is constant too, because $s(s(2)) = s(1) = 0$. From every object to every object [there are four arrows][^four]. So all the numbers agree. But no arrow from $A$ to $B$ is one-to-one, and so none can be undone.

[^four]: ![four]
  The constant maps are not drawn: there are three from each object to each object. Besides them there are only the two identities, and the map $s$ in both directions.

Of course one can match the four arrows $A \to A$ with the four arrows $A \to B$, and one can do so in many ways. But no choice of matchings respects composition. If one did, the partner of $1_A$ would be an isomorphism, and there is none.

So the numbers do not say how the looks hang together. Yet for the game with groups they are enough.

:::atom grp.products.hom-counts-determine-group | For finite groups counting is enough
Let $G$ and $H$ be finite groups such that from every finite group $X$ there are as many homomorphisms to $G$ as to $H$. Then $G$ and $H$ are isomorphic.
:::

This is a real theorem. It does not follow from the laws for arrows alone, as the example shows. One has to use something about groups. [Its proof][^inj] counts the homomorphisms that are one-to-one. It tells you that you can always win the game with a finite group. The integers tell you the number $n$ of its elements, and then it is enough to ask for the groups with at most $n$ elements. Asking only for cyclic groups would not do: [two finite groups can have equally many elements of each order](/read/dev.grp.classification.order-statistics.counting-orders) without being isomorphic, and then every cyclic group has equally many homomorphisms to both.

[^inj]: A homomorphism from $X$ first makes some elements equal and is then one-to-one. So the number of all homomorphisms is a sum of numbers of one-to-one homomorphisms from quotients of $X$. From this one finds the latter, beginning with small $X$. In the end one takes $X = G$ and $X = H$. Each of the two groups fits into the other, and as they are finite, they are isomorphic. [The proof](/atom/grp.products.hom-counts-determine-group).

::live cat-maps/hidden size=16

:::write whole-proof proof | One line of the list
Let $A$ and $B$ be objects of a category, and for every object $X$ let $\tau_X$ be a one-to-one matching of all arrows $X \to A$ with all arrows $X \to B$. Let $\tau_Y(x \circ h) = \tau_X(x) \circ h$ for all $h : Y \to X$ and $x : X \to A$. Without looking back, prove that $A$ and $B$ are isomorphic.
+++ hint
Which arrow $A \to B$ is the partner of an arrow that you know?
+++ hint
Which arrow has the partner $1_B$?
+++
Let $j = \tau_A(1_A)$. For $x : X \to A$ we have $\tau_X(x) = \tau_X(1_A \circ x) = \tau_A(1_A) \circ x = j \circ x$.

All arrows $B \to B$ have partners, so there is $i : B \to A$ with $\tau_B(i) = 1_B$, that is, $j \circ i = 1_B$. Moreover $\tau_A(i \circ j) = j \circ i \circ j = j = \tau_A(1_A)$. Different arrows have different partners, and so $i \circ j = 1_A$. Hence $j$ is an isomorphism.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A map into a thing is a look at it from somewhere. Ask what can be seen from the simplest places.
- When something holds for all objects at once, try the object itself, and there the identity.
- If a rule for all arrows into $A$ respects composition, one value decides it: the value at $1_A$.
- Equal numbers of maps need not make two things isomorphic. Ask whether the matching fits together when one moves.
- To describe all maps into a thing, and how they compose, is to describe the thing up to isomorphism.
:::

## Problems

:::write one-object proof | The matchings of a group with itself
Let $G$ be a group, and let $\tau : G \to G$ be one-to-one and reach everything, with $\tau(gh) = \tau(g)h$ for all $g$ and $h$. Show that there is exactly one $c$ in $G$ with $\tau(g) = cg$ for all $g$. What has this to do with the theorem? If $G$ has three elements, how many of the $6$ bijections from $G$ to itself have this property?
+++ hint
What is $\tau$ of the identity element?
+++
Let $e$ be the identity element and $c = \tau(e)$. Then $\tau(g) = \tau(eg) = \tau(e)g = cg$. If also $\tau(g) = c'g$ for all $g$, then $g = e$ gives $c' = c$.

Read the elements of $G$ as the arrows of a category with a single object, composed by multiplication. The only $X$ is this object. Then $\tau$ is a matching of its looks at itself that respects composition, and the proof is the proof of the theorem.

Conversely, for each $c$ the map $g \mapsto cg$ has the property, and $g \mapsto c^{-1}g$ undoes it. Different $c$ give different maps, since they differ at $e$. So for three elements there are $3$ such bijections. In every group the multiplications from the left are exactly the bijections that respect the multiplications from the right.
:::

:::write commuting proof | What the pairs of integers see
Let $X$ be the group of all pairs of integers, with addition entry by entry. Show that the homomorphisms from $X$ to a group $G$ match the pairs $(a, b)$ of elements of $G$ with $ab = ba$. How many are there if $G$ is the group of all permutations of three things?
+++ hint
$(1, 0) + (0, 1) = (0, 1) + (1, 0)$.
+++ hint
For each $a$ count the $b$ with $ab = ba$. There are three kinds of $a$.
+++
Let $f$ be a homomorphism, and $a = f(1, 0)$, $b = f(0, 1)$. Then $ab = f(1, 1) = ba$. Moreover $f(m, n) = a^m b^n$, so $a$ and $b$ decide $f$. Conversely, let $ab = ba$. Then $f(m, n) = a^m b^n$ is a homomorphism, since the powers of $a$ and $b$ may change places.

Among the permutations of three things, the identity commutes with all $6$. Each of the $3$ permutations that swap two things commutes only with itself and the identity, which gives $2$ each. Each of the $2$ that move all three commutes with its $3$ powers and with no swap, which gives $3$ each. Together there are $6 + 3 \cdot 2 + 2 \cdot 3 = 18$.
:::

:::write maps-out proof | Maps out of a thing
State the theorem on the maps *into* a thing for the maps *out of* a thing. Why is no new proof needed? In an order, what does it say?
+++ hint
Turn all arrows round. Where does the arrow that you find go?
+++
Let $A$ and $B$ be objects of a category. For every $X$ let $\sigma_X$ be a one-to-one matching of all arrows $A \to X$ with all arrows $B \to X$, and let $\sigma_Y(h \circ x) = h \circ \sigma_X(x)$ for all $x : A \to X$ and $h : X \to Y$. Then there is exactly one arrow $j : B \to A$ with $\sigma_X(x) = x \circ j$ for all $X$ and $x$. It is $\sigma_A(1_A)$, and it is an isomorphism.

The theorem was proved for all categories. So it holds for the category in which all arrows are turned round, and there it says this about the first category. Note that $j$ now goes from $B$ to $A$.

In an order, where isomorphic things are equal, it says: if $a \le x$ holds for the same $x$ as $b \le x$, then $a = b$.
:::
