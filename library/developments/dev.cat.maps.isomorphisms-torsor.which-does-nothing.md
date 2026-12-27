---
id: dev.cat.maps.isomorphisms-torsor.which-does-nothing
title: What is a group, seen from further away?
status: draft
commission: the reading "group-category" of the inquiry "through-maps" in docs/proposals/levels, lane categories of docs/commissions/first-readings/README.md
checks: dev.cat.maps.isomorphisms-torsor.which-does-nothing/checks/
mathematics: dev.cat.maps.isomorphisms-torsor.which-does-nothing/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Three cups stand on a shelf. They can change places in six ways, if we count the way in which every cup stays where it is. That one does nothing. It is the identity, and every group has one.

Now take three saucers, and put one cup on each. Again there are [six ways][^six]. Which of them does nothing?

[^six]: ![six]
  Three cups above, three saucers below. The first way looks as if it did nothing. But that comes only from the order in which I have drawn the saucers.

The question sounds silly, and it should. No way of putting cups on saucers does nothing. And yet the six ways are not just any six things. If I have put the cups on the saucers, and you do not like it, you may exchange two cups and look again. By such changes you come from my way to yours, and to each other one. So the ways hang together as closely as the elements of a group. They only have no beginning.

A group consists of the ways to match a thing with itself. What do the ways to match a thing with *another* thing form?

:::write guess line
Among the six ways choose one and call it $j$. How do you get from $j$ to all the others? Is there more than one kind of answer?
:::

## One of them is enough

Let $A$ and $B$ be objects of a [category][^category], and suppose that they are [isomorphic][^iso]. The isomorphisms from $A$ to $A$ form a group, because one can compose them and undo them. It is called the *automorphism group* $\operatorname{Aut}(A)$, or simply the symmetries of $A$. Let $\operatorname{Iso}(A, B)$ be the set of all isomorphisms from $A$ to $B$.

[^category]: Objects and arrows. If $f$ ends where $g$ begins, there is a composite $g \circ f$, first $f$ and then $g$. Brackets do not matter, and each object $A$ has an identity $1_A$, with $1_B \circ f = f = f \circ 1_A$ for every $f : A \to B$. [More about it](/read/dev.cat.products.arrows.one-after-another). We assume here that the arrows from one object to another form a set.

[^iso]: There is an arrow $j : A \to B$ that can be undone: with some $j^{-1} : B \to A$ both $j^{-1} \circ j = 1_A$ and $j \circ j^{-1} = 1_B$. [More about it](/read/dev.cat.iso.concrete.there-and-back).

:::aloud
$\operatorname{Aut}(A)$ | the automorphisms of A
$\operatorname{Iso}(A, B)$ | the isomorphisms from A to B
:::

:::pause
Let $j$ and $k$ be two isomorphisms from $A$ to $B$. Which symmetry $b$ of $B$ satisfies $b \circ j = k$? Which symmetry $a$ of $A$ satisfies $j \circ a = k$?
+++
Go back along one of them and forth along the other. From $b \circ j = k$ one gets $b = k \circ j^{-1}$, and this $b$ does it. From $j \circ a = k$ one gets $a = j^{-1} \circ k$, and this $a$ does it. In each case there is exactly one.
:::

With cups: to come from $j$ to $k$ you may first rearrange the cups on the shelf and then serve as before, from each place on the shelf to the same saucer. Or you may serve as before, and then carry the cups from saucer to saucer. There is exactly one right rearrangement of each kind.

::live cat-maps/cups

:::atom cat.maps.isomorphisms-torsor | All from one, on both sides
Let $A$ and $B$ be isomorphic, and let $j : A \to B$ be an isomorphism.

(a) Every isomorphism from $A$ to $B$ is $b \circ j$ for exactly one $b$ in $\operatorname{Aut}(B)$, and it is $j \circ a$ for exactly one $a$ in $\operatorname{Aut}(A)$. So $\operatorname{Iso}(A, B)$ is a [torsor][^torsor] under $\operatorname{Aut}(B)$, and on the other side, where first $a$ is done and then $j$, under $\operatorname{Aut}(A)$.

(b) The map $a \mapsto j \circ a \circ j^{-1}$ is an isomorphism of groups from $\operatorname{Aut}(A)$ to $\operatorname{Aut}(B)$. With $b \circ j$ in place of $j$ one gets the same map, followed by conjugation with $b$, that is, by $c \mapsto b \circ c \circ b^{-1}$.

(c) If $\operatorname{Aut}(A)$ is finite, then $\operatorname{Aut}(A)$, $\operatorname{Aut}(B)$ and $\operatorname{Iso}(A, B)$ have equally many elements.
:::

[^torsor]: A set that is not empty, and that a group moves so that from each element to each there leads exactly one element of the group. The [points of a plane without an origin](/read/dev.grp.actions.torsor.points-without-origin) are one example, and the days of the calendar are another.

The pause has shown (a), and (c) follows from it. You will prove (b) at the end.

A torsor is a group that has forgotten where it begins. Choose one matching, and it plays the part of the identity. Choose another, and that one plays it as well. You have met this in many places, perhaps without a name for it.

- Let $V$ be a vector space of dimension $n$ over a field $K$. An isomorphism from $K^n$ to $V$ sends the standard basis to a basis of $V$, and each basis in a fixed order comes from exactly one isomorphism. So bases are matchings. [In general no basis is marked](/read/dev.lin.bases.matrix.two-tables), and between any two there is exactly one change of coordinates.
- An isomorphism from $\mathbb{Z}$ to an infinite cyclic group $C$ is known by the generator to which it sends $1$. There are two of them, and $C$ alone does not tell you which is the positive one.
- For those who know fields: two splitting fields of a polynomial over $K$ are isomorphic over $K$, but in general [no isomorphism is preferred](/read/dev.fld.embeddings.splitting-unique.no-preferred-root).

::drills matchings

Part (b) needs one more look. *Let $a$ exchange the first two cups. Which exchange on the side of the saucers is the same thing?* Before the cups stand on the saucers, the question makes no sense. If $j$ is chosen, the answer is $j \circ a \circ j^{-1}$: it exchanges the two saucers that carry the first two cups. For another $j$ these may be two other saucers. So the two groups are the same, but one may carry the one into the other in several ways.

:::pause
For which groups does the choice of $j$ make no difference?
+++
For another choice $b \circ j$ the map is followed by conjugation with $b$. This changes nothing, for all $b$, exactly if conjugation in $\operatorname{Aut}(B)$ does nothing, that is, if $\operatorname{Aut}(B)$ is commutative. In a space where any two points are joined by a path, one meets just this: loops at one point, counted as equal if one can be deformed into the other with its ends fixed, are carried to loops at another point along a path. For a group of loops that is not commutative the path matters.
:::

## With a single object

What does the word "group" say, when one looks at it from the side of categories? In a group any two elements can be multiplied. In a category two arrows can be composed only if the first ends where the second begins. This is no restriction if there is only one object.

:::atom cat.group.one-object | A group is a category with one object
Let $G$ be a group. Take a single object $\star$, and take the elements of $G$ as the arrows from $\star$ to $\star$, with $g \circ h = gh$. This is a category, and every arrow is an isomorphism.
:::

An arrow of this category need not be a map, and $\star$ need not have elements. Only the multiplication counts. If one drops the inverses, one gets just the [monoids][^monoid].

[^monoid]: A set with a product such that $(xy)z = x(yz)$ and with an element $1$ such that $1x = x = x1$. The arrows from an object to itself, in any category, form one. [In detail](/atom/cat.group.monoid).

:::atom cat.group.invertible | When everything can be undone
A category with one object, whose arrows form a set, is a group if and only if every arrow is an isomorphism.
:::

For the inverse of an arrow and the inverse of an element are defined by the same two equations.

::drills one-object

So "group" is the answer for one object to the question *what if everything can be undone?* Nothing forces us to stop at one object.

:::atom cat.maps.groupoid | Groupoids
A *groupoid* is a category in which every arrow is an isomorphism.
:::

The sets of three elements, with their matchings, form a groupoid. The cups are one object, the saucers another. The six symmetries of the cups, the six of the saucers, the six ways to serve and the six ways to clear the table all belong to it. The price is that not every two arrows can be composed. Is it worth paying?

## A puzzle that is not a group

Take [a frame with four cells, two rows of two, and three tiles][^frame]. A move slides a tile into the empty cell. Then the empty cell is where the tile was.

[^frame]: ![frame]
  Four moves, each into the empty cell. The empty cell goes once round and is back, but the tiles have changed places.

After "slide the tile from the right" one cannot slide a tile from the right again, since there is none. So the moves cannot be multiplied as in a group. But they can be composed whenever they fit. The objects are the four places of the empty cell. An arrow from one place to another is a way to rearrange the three tiles that can be reached by moves. If two sequences of moves put the tiles in the same way, they count as one arrow. Each move can be undone, and so this is a groupoid.

:::pause
What are the symmetries at one place, that is, the rearrangements that bring the empty cell back?
+++
The empty cell can only go round the frame, or turn back and undo what it did. One round moves the three tiles in a circle, as the picture shows. After three rounds every tile is home. So $\operatorname{Aut}$ has three elements at this place. The theorem on the ways to match gives the same number for every place, and also three arrows from each place to each other one. Together there are $4 \cdot 4 \cdot 3 = 48$ arrows.
:::

::live cat-maps/tiles

So with the empty cell in its old corner one meets $3$ of the $6$ orders of the tiles, and the others never. Since every place can be reached from every other, one group and the number of places tell how many arrows there are. One could now say: forget the other places and keep the group with three elements. But then one has lost the moves. No single move belongs to that group.

::drills puzzle

## The reasons why two points belong together

There is a groupoid behind every [action][^acts]. Let a group $G$ act on a set $X$. The orbits say *whether* $x$ can be carried to $y$. We now write down *how*.

[^acts]: Every element $g$ of $G$ moves each point $x$ to a point $g \cdot x$, so that $e \cdot x = x$ and $(gh) \cdot x = g \cdot (h \cdot x)$. The *orbit* of $x$ consists of all points $g \cdot x$. The *stabiliser* $G_x$ consists of all $g$ with $g \cdot x = x$. The *coset* $kG_x$ consists of all products $kh$ with $h$ in $G_x$.

:::aloud
$g \cdot x$ | g acting on x
$G_x$ | the stabiliser of x
:::

:::atom cat.maps.action-groupoid | An action as a groupoid
Let $G$ act on $X$. Take the points of $X$ as objects. For every $g$ in $G$ and $x$ in $X$ take one arrow from $x$ to $g \cdot x$, written $(g \cdot x, g, x)$, with the end first. Compose by $(z, h, y) \circ (y, g, x) = (z, hg, x)$.

(a) This is a groupoid. The identity of $x$ is $(x, e, x)$.

(b) Two points are isomorphic if and only if they lie in the same orbit.

(c) The symmetries of $x$ are the stabiliser $G_x$, by $(x, g, x) \mapsto g$.

(d) If $k \cdot x = y$, there is an arrow $(y, g, x)$ exactly for the elements $g$ of the coset $kG_x$.
:::

Each part is short. Arrows can be put one after the other, and undone, because $(hg) \cdot x = h \cdot (g \cdot x)$ and $g^{-1} \cdot (g \cdot x) = x$. The second and the third part say what the words mean. And the last one is our theorem on cups: $k$ gives one arrow from $x$ to $y$, and all others come from it by the symmetries of $x$. [That the elements carrying one point to another, if there are any, form a coset](/read/dev.grp.actions.orbit-map.fibres-are-cosets) was the same fact about matchings all the time.

Let all permutations of three things act on these things. Then there are three objects, and an arrow for each permutation and each thing, $18$ in all: [two from each object to each][^eighteen].

[^eighteen]: ![eighteen]
  Each arrow of the picture stands for two. Three objects, $3 \cdot 3$ pairs, two arrows for each pair.

:::pause
The stabilisers of two points in the same orbit are isomorphic. Can you see it without calculation?
+++
They are the symmetries of two isomorphic objects. An isomorphism always carries the symmetries of one object to those of the other, $a \mapsto j \circ a \circ j^{-1}$. With the arrow $j = (y, k, x)$ this is $g \mapsto kgk^{-1}$. So $G_{k \cdot x} = k\,G_x\,k^{-1}$.
:::

::drills orbits

## Do the symmetries know the thing?

Isomorphic objects have isomorphic groups of symmetries. One would like to go back, for a group is often easier to grasp than the thing itself.

:::atom cat.maps.false-symmetries | Do its symmetries determine a thing?
*"If $\operatorname{Aut}(A)$ and $\operatorname{Aut}(B)$ are isomorphic, then $A$ and $B$ are isomorphic."*

This is false. The cyclic groups with $3$ and with $4$ elements have the same symmetries: to do nothing, and to send every element to its inverse.
:::

In a cyclic group a symmetry is decided by where it sends one generator, and it sends it to a generator. Each of the two groups has exactly two generators, $1$ and $-1$. So there are at most two symmetries, and the two that were named are symmetries, since the groups are commutative.

Where would a proof have to break? We have learned to get from an isomorphism $A \to B$ an isomorphism of the two groups. But an isomorphism of the two groups sends arrows $A \to A$ to arrows $B \to B$. It contains no arrow from $A$ to $B$. In a groupoid with two objects that no arrow joins one may choose the two groups at will, and choose them equal.

::drills symmetries

:::write torsor-proof proof | The symmetries are carried over
Let $j : A \to B$ be an isomorphism in a category. Prove that $a \mapsto j \circ a \circ j^{-1}$ is an isomorphism of groups from $\operatorname{Aut}(A)$ to $\operatorname{Aut}(B)$.
+++ hint
How do you undo this map?
+++ hint
In $(j \circ a \circ j^{-1}) \circ (j \circ a' \circ j^{-1})$ something cancels.
+++
If $a$ is a symmetry of $A$, then $j \circ a \circ j^{-1}$ is a symmetry of $B$, undone by $j \circ a^{-1} \circ j^{-1}$. In the same way $b \mapsto j^{-1} \circ b \circ j$ sends symmetries of $B$ to symmetries of $A$. The two maps undo each other, since $j^{-1} \circ (j \circ a \circ j^{-1}) \circ j = a$, and likewise on the other side. The map $a \mapsto j \circ a \circ j^{-1}$ respects products, because
$$(j \circ a \circ j^{-1}) \circ (j \circ a' \circ j^{-1}) = j \circ (a \circ a') \circ j^{-1} .$$
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- When two things are isomorphic, ask how many isomorphisms there are, and whether one of them is preferred.
- One matching gives all the others, by the symmetries of either side.
- A category in which everything can be undone is a groupoid. With one object it is a group.
- Do not only ask whether two points belong together. Keep the reasons, and compose them.
- That two things have the same symmetries does not make them the same.
:::

## Problems

:::write count-arrows proof | Twelve arrows
A groupoid has two objects and $12$ arrows. How many symmetries can the first and the second object have? Find all possibilities, and show that each one occurs.
+++ hint
First let there be an arrow from one object to the other.
+++ hint
If there is no arrow between them, does anything connect the two groups?
+++
Suppose that some arrow goes from one object to the other. It is an isomorphism. So both objects have the same number $m$ of symmetries, and there are $m$ arrows from the first to the second and $m$ back. Together $4m = 12$, and $m = 3$. This occurs: take a group with three elements, take a copy of it as the arrows from each object to each, and compose as in the group.

Suppose that there is none. Then there is none back either, since it could be undone. All arrows are symmetries, and the two numbers $p, q \ge 1$ have the sum $12$. Every such pair occurs: take cyclic groups with $p$ and $q$ elements, and no arrow between the objects.

So the possible pairs are $(3, 3)$, and all $(p, q)$ with $p, q \ge 1$ and $p + q = 12$.
:::

:::write other-order proof | Multiplied the other way round
Let $M$ be a monoid. Take one object $\star$, the elements of $M$ as arrows, and compose by $a \circ b = ba$, in the other order. Is this a category too? When do the two rules $a \circ b = ba$ and $a \circ b = ab$ give the same composites? For a group $G$, find an isomorphism between the two categories, that is, a bijection $t$ of $G$ with $t(ab) = t(b)\,t(a)$.
+++ hint
How does one undo two things that were done one after the other?
+++
It is a category: $a \circ (b \circ c) = (cb)a = c(ba) = (a \circ b) \circ c$, and $1$ is neutral on both sides. It is the category with $a \circ b = ab$, with all arrows turned round. The two agree exactly if $ab = ba$ for all $a$ and $b$.

For a group let $t(a) = a^{-1}$. Then $t(ab) = (ab)^{-1} = b^{-1}a^{-1} = t(b)\,t(a)$, and $t$ undoes itself. Who puts on socks and then shoes takes off the shoes first. So a group looks the same when all its arrows are turned round.
:::

:::write forty-eight proof | Matchings that one can count
Let $P$ be the group of all pairs $(m, n)$ of remainders modulo $3$, with addition entry by entry, and let $B$ be a group isomorphic to $P$, written as a product with neutral element $1$. Show that the isomorphisms from $P$ to $B$ match the pairs $(x, y)$ of elements of $B$ such that $x \ne 1$ and $y$ is not a power of $x$. How many are there? How many symmetries has $B$?
+++ hint
Where do $(1, 0)$ and $(0, 1)$ go?
+++ hint
$B$ is commutative, has $9$ elements, and $z^3 = 1$ for all of them.
+++
An isomorphism $f$ is decided by $x = f(1, 0)$ and $y = f(0, 1)$, since $f(m, n) = x^m y^n$. Because $f$ is one-to-one, $x \ne 1$, and $y$ is none of the powers $f(m, 0)$ of $x$.

Conversely, let $x$ and $y$ be as described. Since $B$ is commutative and all third powers are $1$, the rule $f(m, n) = x^m y^n$ gives a homomorphism. If $x^m y^n = 1$, then $n = 0$, for otherwise $y$ or $y^2 = y^{-1}$ would be a power of $x$, and so $y$ would be one. Then $x^m = 1$ and $m = 0$. So $f$ is one-to-one, and as both groups have $9$ elements, it is an isomorphism.

There are $8$ choices for $x$. It has $3$ powers, so $6$ choices are left for $y$. Together there are $48$ isomorphisms. Hence $B$ has $48$ symmetries, and nobody had to list them. If you read $P$ as the plane over the field with three elements, you have counted its bases, each in a fixed order.
:::
