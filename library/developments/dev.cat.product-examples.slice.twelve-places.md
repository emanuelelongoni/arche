---
id: dev.cat.product-examples.slice.twelve-places
title: What does a product look like in twelve places?
status: draft
commission: the reading "what-product-look-like-twelve" of the inquiry "uniqueness" in docs/proposals/levels, lane categories of docs/commissions/first-readings/README.md
checks: dev.cat.product-examples.slice.twelve-places/checks/
mathematics: dev.cat.product-examples.slice.twelve-places/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

"It rains and it is cold." When may one conclude this sentence from some sentence $S$? Exactly when one may conclude "it rains" from $S$, and also "it is cold" from $S$.

And from the sentence itself both parts follow.

You have just read the definition of a [product][^product], in the words of every day. Take sentences as objects, and draw one arrow from $S$ to $T$ if $T$ follows from $S$. Then "it rains and it is cold", with its two arrows, is a product of "it rains" and "it is cold". There are no pairs here, and nothing is multiplied.

[^product]: An object $P$ with arrows $p : P \to X$ and $q : P \to Y$, such that for every $S$ with arrows $a : S \to X$ and $b : S \to Y$ there is exactly one arrow $u : S \to P$ with $p \circ u = a$ and $q \circ u = b$. [More about it](/read/dev.cat.products.comparison.known-by-arrows).

If the same few words describe the word *and*, the pairs from two sets, and a good deal more, it is worth going from place to place with them. Here is a walk through twelve places. In nine of them one has to ask the same question: *what must a thing be, so that the arrows into it are the pairs of arrows into $X$ and into $Y$?* In the last three the same is asked about the arrows out of it.

:::write guess line
What is a product of "it rains" and "it is cold" if all arrows are turned round? Guess in one line.
:::

## Where there is at most one arrow

**1. Sentences.** That was the beginning.

:::atom cat.product-examples.entailment | And, and or
Take sentences as objects, with one arrow $X \to Y$ if $Y$ is true in every situation in which $X$ is true. A sentence that is true exactly when both $X$ and $Y$ are true is a product of $X$ and $Y$. A sentence that is true exactly when at least one of them is true has the same property for the arrows turned round: each of $X$ and $Y$ has an arrow to it, and it has an arrow to every sentence to which both $X$ and $Y$ have one.
:::

**2. Numbers and their divisors.** Take the numbers $1, 2, 3, \dots$ and let there be one arrow $a \to b$ if $a$ divides $b$. A product of $8$ and $12$ divides both, and everything that divides both divides it. It is $4$.

**3. An order of any kind.** Both places so far have something in common. Two objects have at most one arrow from the one to the other. In such a place "exactly one arrow" only says that there is one, and the two equations in the definition hold by themselves.

:::atom cat.product-examples.preorder | The greatest lower bound
In an order, read as a category with one arrow $a \to b$ if $a \le b$, a product of $x$ and $y$ is a greatest lower bound: some $m$ with $m \le x$ and $m \le y$, such that $s \le m$ whenever $s \le x$ and $s \le y$.
:::

So one gets the smaller of two real numbers, the intersection of two subsets, the largest subgroup that lies in two given ones.

::drills order

## What structure do the pairs get?

Now to things that are sets with something on them. In the next five places a product consists of the pairs $(x, y)$. [This is no accident][^points], but the question is what the structure on the pairs has to be. We do not have to invent it. The projections must be arrows, and this puts a limit on one side. All pairs of arrows must give an arrow, and this puts a limit on the other.

[^points]: In each of these places there are objects from which one sees the elements. For groups it is the group of integers, for rings the ring of polynomials in one letter with integer coefficients, for spaces and ordered sets a single point. For graphs one needs two, one that sees the points and one that sees the edges. The arrows from there into a product are the pairs of arrows. [Looking from somewhere](/read/dev.cat.maps.known-by-maps.ask-the-identity).

**4. Groups.** The pairs, multiplied entry by entry.

**5. Rings.** The arrows are the homomorphisms, and they send $1$ to $1$. The product consists of the pairs, added and multiplied entry by entry. By the way, [the remainders modulo $6$ are such a product](/read/dev.ring.crt.pair.which-remainders-occur) of the remainders modulo $2$ and modulo $3$.

**6. Topological spaces,** if you have met them. The pairs, with [no more open sets than the projections need](/read/dev.top.built.initial.every-open-set-has-a-price).

**7. Ordered sets.** Now the objects are whole ordered sets, and the arrows are the maps that keep the order. The product is the set of pairs, and $(x, y) \le (x', y')$ means $x \le x'$ *and* $y \le y'$. So two pairs need not be comparable. A dictionary orders the pairs in another way, by the first entry, and looks at the second only if the first ones agree.

:::pause
Take the integers twice. Why is the order of the dictionary not the right one here?
+++
The second projection does not keep it. In the dictionary $(0, 1)$ comes before $(1, 0)$, but the second entry falls from $1$ to $0$.
:::

**8. Graphs.** Here the obvious guess is wrong. A directed graph has points and arrows between them. To avoid confusion let us call the arrows of a graph *edges*. An edge may go from a point to itself, and there may be several from one point to another. A map of graphs sends points to points and edges to edges, so that beginnings go to beginnings and ends to ends. Let $I$ be the graph with two points and one edge, $0 \to 1$. What is $I \times I$? Everyone sees a square, with an edge on each side.

:::atom cat.product-examples.graphs | A product of graphs
The points of $G \times H$ are the pairs of a point of $G$ and a point of $H$. The edges are the pairs $(e, e')$ of an edge $e : x \to y$ of $G$ and an edge $e' : x' \to y'$ of $H$, and $(e, e')$ goes from $(x, x')$ to $(y, y')$.
:::

So $I \times I$ has four points and [one single edge, along the diagonal][^square]. The sides of the square are not there. For where should the first projection send a side along which the first entry does not change? In $I$ there is no edge from a point to itself. For the other sides ask the second projection.

[^square]: ![square]
  The product of $0 \to 1$ with itself. Two of the four points are on no edge.

::drills structure

::live cat-product-examples/own-graphs

## Where both must agree on something

**9. Things over a fixed thing.** In a drawer there are left and right gloves of several colours. A pair of gloves is not any left glove with any right one. Both must have the same colour.

Let $X$ be a set of colours. Take as objects the sets with a colouring, that is, with a map to $X$, and as arrows from $f : A \to X$ to $g : B \to X$ the maps $h : A \to B$ that keep the colour, $g \circ h = f$. What is a product of two coloured sets here? The projections must keep the colour. So both entries of a pair have the colour of the pair.

:::atom cat.product-examples.slice | Matching pairs
Let $f : A \to X$ and $g : B \to X$ be maps of sets. In the category of the sets with a map to $X$, a product of $f$ and $g$ is

$$E = \lbrace (a, b) : f(a) = g(b) \rbrace ,$$

with the map $(a, b) \mapsto f(a) = g(b)$ to $X$ and the two projections.
:::

With $2$ red and $3$ blue left gloves and $4$ red and $1$ blue right ones there are $2 \cdot 4 + 3 \cdot 1 = 11$ matching pairs, out of $25$ pairs in all.

The set $E$ is also called a *pullback* of $f$ and $g$. You may have met one as [the pairs of places at which two climbers are at the same height](/read/dev.top.limits.pushout.factor.two-climbers).

[Count them][^gloves] colour by colour.

[^gloves]: ![gloves]
  Left gloves above, right gloves below. Filled is red, open is blue. Each line is a matching pair.

::drills gloves

:::write matching proof | Gloves
Let $f : A \to X$ and $g : B \to X$ be maps of sets, and $E$ the set of all $(a, b)$ with $f(a) = g(b)$. Prove that $E$, with its map to $X$ and its two projections, is a product of $f$ and $g$ among the sets with a map to $X$.
+++ hint
Let $s : S \to X$ be a third set with a map to $X$, and let $h : S \to A$ and $k : S \to B$ keep the colour. What does this say about $f(h(z))$ and $g(k(z))$?
+++
The projections keep the colour, since $(a, b)$ has the colour $f(a) = g(b)$.

Let $s : S \to X$, $h : S \to A$ and $k : S \to B$ be given with $f \circ h = s$ and $g \circ k = s$. An arrow $u : S \to E$ with the components $h$ and $k$ can only be $u(z) = (h(z), k(z))$. This lies in $E$, because $f(h(z)) = s(z) = g(k(z))$. And it keeps the colour, since the colour of $u(z)$ is $f(h(z)) = s(z)$. So there is exactly one such arrow.
:::

## The same with all arrows turned round

Turn the arrows of the definition round. A *sum* of $X$ and $Y$ is an object $C$ with arrows $i : X \to C$ and $j : Y \to C$, such that for all arrows $a : X \to S$ and $b : Y \to S$ there is exactly one $v : C \to S$ with $v \circ i = a$ and $v \circ j = b$. It is also called a *coproduct*. An arrow out of $C$ is a pair of arrows, one out of $X$ and one out of $Y$.

**10. Sets again.** To know a map on a set one may know it on two parts that do not overlap and together make up the whole.

:::atom cat.product-examples.disjoint-union | Side by side
For sets $X$ and $Y$ let $X + Y$ consist of the $(x, 0)$ with $x$ in $X$ and the $(y, 1)$ with $y$ in $Y$. With $x \mapsto (x, 0)$ and $y \mapsto (y, 1)$ this is a sum of $X$ and $Y$.
:::

The marks $0$ and $1$ keep the two parts apart, even if $X$ and $Y$ have elements in common. In an order the sum is the least upper bound: the least common multiple of two numbers $\ge 1$, the greater of two real numbers, the union of subsets. For sentences it is "or".

**11. The numbers themselves.** Take $0, 1, 2, \dots$ as objects, where $n$ stands for the set $\{0, \dots, n - 1\}$, with all maps between these sets as arrows.

:::atom cat.product-examples.finite-ordinals | Times and plus
In this category $m \cdot n$ is a product of $m$ and $n$, and $m + n$ is a sum of them. No other number is.
:::

For two products of the same things are isomorphic, and finite sets are isomorphic only if they have equally many elements.

So plus and times answer one and the same question, asked in the two directions. Who would have thought this at school?

**12. Groups the other way round.** Among *commutative* groups a surprise is waiting. The group of pairs $G \times H$, with $g \mapsto (g, 1)$ and $h \mapsto (1, h)$, is also a sum. From $a : G \to K$ and $b : H \to K$ one gets $(g, h) \mapsto a(g)\,b(h)$, and this is a homomorphism because $K$ is commutative. Plus and times are the same there.

Among vector spaces it is the same, with $(v, w) \mapsto a(v) + b(w)$. So $\mathbb{R}^2$ is a sum and a product of $\mathbb{R}$ and $\mathbb{R}$. A linear map out of it is a pair of maps, and so is a linear map into it. Together a linear map from $\mathbb{R}^2$ to $\mathbb{R}^2$ is four linear maps from $\mathbb{R}$ to $\mathbb{R}$, that is, four numbers in a square. [You know this square](/read/dev.lin.bases.matrix.two-tables).

:::pause
Does this work for all groups?
+++
No. In $G \times H$ the elements $(g, 1)$ and $(1, h)$ can be exchanged, $(g, 1)(1, h) = (g, h) = (1, h)(g, 1)$. So a homomorphism on $G \times H$ that sends $(g, 1)$ to $a(g)$ and $(1, h)$ to $b(h)$ exists only if $a(g)$ and $b(h)$ can always be exchanged. Two different exchanges of two among three things cannot. So for two groups with two elements each, $G \times H$ is not a sum among all groups. The same is true whenever neither group is trivial, but this needs another example. A sum among all groups consists of words made of elements of $G$ and of $H$ in turn, all different from $1$, together with the empty word. Even for two groups with two elements each it is infinite. We do not prove this here.
:::

::drills sums

## Where there is none

Not every place has products. Perhaps nothing has arrows to both. But there are more interesting ways to fail.

:::atom cat.product-examples.missing | No product
*Too many candidates.* Let $a$ and $b$ both lie below $c$ and below $d$, and let nothing else be comparable. Then $c$ and $d$ have the two lower bounds $a$ and $b$, and neither is the greatest.

*Too little room.* Take the sets with at most two elements, with all maps. Then $\{0, 1\}$ has no product with itself.
:::

The first is [a small picture][^bow]. For the second it is not enough to say that the set of pairs has four elements and so does not belong to the category. Something else might do its work. But count the maps from a set with one element. Into a product $Q$ there would have to be as many as pairs of elements of $\{0, 1\}$, that is, four. So $Q$ would have four elements.

And a thing that seems familiar may behave strangely.

:::atom cat.product-examples.injections | Does everything fit into the sum?
*"If the arrows are maps, then $X$ and $Y$ lie in their sum, that is, $i$ and $j$ are one-to-one."*

This is false. Among rings, with homomorphisms that send $1$ to $1$, the sum of $\mathbb{Z}/2$ and $\mathbb{Z}/3$ is the ring with one element.
:::

For in a ring that receives an arrow from both, $1 + 1 = 0$ and $1 + 1 + 1 = 0$. So $1 = 0$, and nothing is left. For sets and for groups the sentence is true, but it needs a proof of its own, since it is not part of the definition.

[^bow]: ![bow]
  Below stands what is smaller. Neither $a$ nor $b$ lies below the other.

::drills missing

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- In an order the product is the greatest lower bound. For sentences this is "and".
- For sets with structure two demands decide what the pairs get: the projections must be arrows, and every pair of arrows must give an arrow. Do not guess the structure, ask both.
- If two things must agree on something, build it into the category. Then the product consists of the matching pairs.
- With the arrows turned round, "and" becomes "or", and times becomes plus.
- A product may be missing. To show this one has to exclude all candidates, not only the usual one.
:::

## Problems

:::write one-more-place proof | A thirteenth place
Take as objects the sets with a map to themselves, $(X, s)$. An arrow from $(X, s)$ to $(Y, t)$ is a map $f$ with $f(s(x)) = t(f(x))$. Find the product and the sum of two such objects. Let $X$ be a circle of $2$ points, each sent to the other, and $Y$ a circle of $3$ points, each sent to the next. What do the product and the sum of these two look like?
+++ hint
What must happen to a pair when one step is made?
+++
On the pairs the step must be $(x, y) \mapsto (s(x), t(y))$, or the projections would not be arrows. With this step a pair of arrows $h$, $k$ from $(S, r)$ gives an arrow, since $(h(r(z)), k(r(z))) = (s(h(z)), t(k(z)))$. So this is the product. For the sum put $X$ and $Y$ side by side, and let each part make its own steps.

For circles of $2$ and $3$ points the product has $6$ points. After $n$ steps a pair is back exactly if $2$ and $3$ divide $n$, so the $6$ points form one circle. The sum has $5$ points, in two circles. With circles of $2$ and $2$ points the product would fall into two circles of $2$.
:::

:::write two-elements proof | No room side by side
Take again the sets with at most two elements, with all maps. Do $\{0, 1\}$ and $\{0, 1\}$ have a sum there? And which pairs of objects have a product?
+++ hint
This time count the arrows that go out, to $\{0, 1\}$.
+++
There is no sum. The maps from a sum $C$ to $\{0, 1\}$ would match the pairs of maps from $\{0, 1\}$ to $\{0, 1\}$, and there are $4 \cdot 4 = 16$ of these. But from a set with at most two elements there are at most $4$ maps to $\{0, 1\}$.

If one of the two sets has at most one element, the set of pairs has at most two elements, belongs to the category, and is a product there. If both have two elements, there is no product, by the count of the maps from a set with one element. So only these pairs have none.
:::
