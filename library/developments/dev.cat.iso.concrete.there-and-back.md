---
id: dev.cat.iso.concrete.there-and-back
title: When are two things the same?
status: draft
commission: the reading "when-same" of the inquiry "through-maps" in docs/proposals/levels, lane categories of docs/commissions/first-readings/README.md
checks: dev.cat.iso.concrete.there-and-back/checks/
mathematics: dev.cat.iso.concrete.there-and-back/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

The number $6$ has the four divisors $1, 2, 3, 6$, and $8$ has the four divisors $1, 2, 4, 8$. We care about which of them divide which, and we allow only maps that respect this. Send the first four to the second four, in this order:

$$1 \mapsto 1, \quad 2 \mapsto 2, \quad 3 \mapsto 4, \quad 6 \mapsto 8 .$$

Each divisor of $8$ is reached exactly once. And the map is allowed: whenever one divisor of $6$ divides another, its image divides the image of the other. Check it. The only pairs of different numbers to look at are $1, 2$ and $1, 3$ and $1, 6$ and $2, 6$ and $3, 6$.

So have $6$ and $8$ the same divisors, up to their names? Surely not. Among the divisors of $6$ there are two, $2$ and $3$, of which neither divides the other. Among the divisors of $8$ [there are no such two][^diamond].

[^diamond]: ![diamond]
  A way upwards means "divides". On the left the divisors of $6$, on the right those of $8$. The broken lines show the map.

The map was one-to-one, it reached everything, and it respected what we care about. What more can one ask of a map that is to say "these are the same"?

:::write guess line
What else would you ask? Try to say it without speaking of $6$ and $8$.
:::

## Ask for the way back

Look at the map in the other direction. It sends $4$ to $3$ and leaves $2$ where it is. Now $2$ divides $4$, but $2$ does not divide $3$. *The way back is a map, but it is not an allowed one.*

Compare the subsets of $\{2, 3\}$. Send $1$ to the empty set, $2$ to $\{2\}$, $3$ to $\{3\}$ and $6$ to $\{2, 3\}$. If $a$ divides $b$, then the set of $a$ is contained in the set of $b$. And the way back is good too: if one of the sets is contained in another, then its number divides the number of the other. Nobody could tell the two orders apart, except by the names. The greatest common divisor of two numbers goes to the intersection of their sets, and the least common multiple to the union.

What we ask for speaks of arrows only. So it can be said in every [category][^category].

[^category]: Objects, and arrows between them. If $f$ ends where $g$ begins, they can be composed. Brackets do not matter, and each object $A$ has an arrow $1_A$ that changes nothing. We write $g \circ f$ for first $f$, then $g$. [More about it](/read/dev.cat.products.arrows.one-after-another).

:::atom cat.iso.isomorphic | Isomorphisms
An arrow $f : A \to B$ of a category is an *isomorphism* if there is an arrow $g : B \to A$ with

$$g \circ f = 1_A \qquad\text{and}\qquad f \circ g = 1_B .$$

The objects $A$ and $B$ are *isomorphic*, written $A \cong B$, if there is an isomorphism from $A$ to $B$.
:::

:::aloud
$A \cong B$ | A is isomorphic to B
:::

In the category of sets and maps these are [the maps that are one-to-one and reach everything][^bijection]. In the category of ordered sets, with the maps that keep the order as arrows, they are fewer, as we have just seen. For groups, for spaces, for matrices the same two equations say each time what "the same" means there.

[^bijection]: One-to-one means that different elements have different images. A map that is one-to-one and reaches every element is a *bijection*. The way back sends each element to the one that it came from.

Why two equations? Suppose that we go from $A$ to $B$ and back, and everything is as before. One would like to stop here.

:::atom cat.arrows.one-way | Is one round trip enough?
*"For homomorphisms $f : G \to H$ and $g : H \to G$ between groups, $g \circ f = 1_G$ implies $f \circ g = 1_H$."*

Let $G$ consist of the integers and $H$ of the pairs of integers, both with addition. Write down each integer together with its double, $f(n) = (n, 2n)$. From the pair one gets the number back, for example by $g(x, y) = y - x$. Both maps respect addition, and $g(f(n)) = 2n - n = n$. But start with the pair $(4, 7)$. Going to a number and back one gets $f(g(4, 7)) = f(3) = (3, 6)$, which is another pair. So the claim is false.
:::

The first trip shows that nothing was lost on the way from $A$ to $B$. It does not show that $B$ holds nothing more.

::drills round-trips

## Two halves make a whole

Now suppose that $f : A \to B$ can be undone on each side, but by two different people. One has an arrow $l$ with $l \circ f = 1_A$. The other has an arrow $r$ with $f \circ r = 1_B$. Nobody claims that the two arrows have anything to do with each other.

:::atom cat.iso.inverse-unique | An inverse on each side
If $l \circ f = 1_A$ and $f \circ r = 1_B$, then $l = r$. So $f$ is an isomorphism, and it has only one inverse.
:::

We need an expression in which both equations can be used. Put $f$ between the other two, $l \circ f \circ r$. [Shorten it from the left, and shorten it from the right][^meet]:

$$r = (l \circ f) \circ r = l \circ (f \circ r) = l .$$

Any inverse of $f$ can play the part of $l$. So every inverse is equal to $r$, and there is only one.

[^meet]: ![meet]
  From $B$ to $A$ by $r$, on to $B$ by $f$, and to $A$ again by $l$. Each red way is an identity, and what is left over is $r$ or $l$.

:::pause
You have seen this argument before, more than once. Where?
+++
Two candidates for the identity of an object, or [of a group](/read/dev.grp.foundations.units-of-a-monoid.undo), meet in one composite, and each of them says that the other is the result. Two inverses of an element of a group are compared in the same way, with the element between them. Each time, two things that seem to have nothing to do with each other are brought together in one expression, and it is read in two ways.
:::

So we may speak of *the* inverse $f^{-1}$. And the rules are those that one knows from groups. An identity is an isomorphism. If $f$ is one, so is $f^{-1}$. If $f : A \to B$ and $g : B \to C$ are isomorphisms, so is $g \circ f$, and [$(g \circ f)^{-1} = f^{-1} \circ g^{-1}$](/atom/cat.iso.closure): what was done last is undone first. In $f^{-1} \circ g^{-1} \circ g \circ f$ everything cancels from the middle, and so it does in $g \circ f \circ f^{-1} \circ g^{-1}$. For the objects this says that $A \cong A$, that $A \cong B$ implies $B \cong A$, and that $A \cong B$ and $B \cong C$ imply $A \cong C$. This is what one expects of a word like "the same".

:::aloud
$f^{-1}$ | f inverse
:::

::drills halves

## When is a bijection enough?

For groups one learns that an isomorphism is a homomorphism that is a bijection. Nobody asks for a condition on the way back. For orders this would be wrong. Is it a mistake in the books on groups?

:::atom cat.iso.concrete | Isomorphisms among maps
Let the objects be sets with some structure and the arrows the allowed maps between them, where identities and composites of allowed maps are allowed. An allowed map $f : A \to B$ is an isomorphism exactly when it is a bijection and its inverse map is allowed from $B$ to $A$.
:::

For the two equations say that $g$ is the inverse map of $f$, and there is only one. So the question is always the same: *is the way back allowed?*

:::atom cat.arrows.reversible | For groups it always is
Let $f : G \to H$ be a homomorphism of groups that is a bijection, with inverse map $r$. Then $r$ is a homomorphism.
:::

:::atom cat.arrows.reversible.proof | Go there, multiply, come back
Let $x$ and $y$ be in $H$. Since $x = f(r(x))$ and $y = f(r(y))$,

$$r(xy) = r\bigl(f(r(x))\,f(r(y))\bigr) = r\bigl(f(r(x)\,r(y))\bigr) = r(x)\,r(y) .$$

The step in the middle uses that $f$ is a homomorphism.
:::

This settles it, but it does not say why orders behave differently. Let us try the same with an order. Let $f$ be a bijection that keeps the order, and let $x \le y$ in the target. Is $r(x) \le r(y)$? We know that $f(r(x)) \le f(r(y))$. We would have to conclude something about $r(x)$ and $r(y)$ from something about their images, and $f$ makes no promise in this direction.

A homomorphism makes no such promise either. It says: if $ab = c$, then $f(a)f(b) = f(c)$. But for a group this is enough, and here is the reason. *Whatever $a$ and $b$ are, there is a $c$ with $ab = c$.* So suppose that $f(a)f(b) = f(c')$. The product $c = ab$ exists, and $f(c) = f(a)f(b) = f(c')$. Since $f$ is one-to-one, $c = c'$. So $ab = c'$ was already true.

> A bijection that respects a *relation* may make new pairs true. A bijection that respects an *operation* cannot: for all $a$ and $b$ the result was already there, and there is no room for a second one.

The map from the divisors of $6$ to those of $8$ made one more pair true. $2$ does not divide $3$, but the image $2$ divides the image $4$. [There was room for it][^room]. This is why nothing has to be checked on the way back for [monoids][^monoid], rings and vector spaces. They are described by operations. For orders and for spaces something has to be checked, because in them some things may hold or not hold.

[^room]: ![room]
  A large dot in row $a$ and column $b$ means that $a$ divides $b$. There are nine for the divisors of $6$ and ten for those of $8$. The new one is ringed.

[^monoid]: A monoid has a product with $(ab)c = a(bc)$ and an identity. Maps between monoids are asked to respect both.

::live cat-iso/divisors

:::pause
If you know continuous maps: can a continuous map be one-to-one and reach everything, although the way back is not continuous?
+++
Yes. [Wind the interval from $0$ to $1$, without its right end, around a circle.](/read/dev.top.nearness.homeomorphism-tests.the-same-space) On the way back the circle is torn. What may hold or not hold here is that a set is *open*. The points $t$ with $0 \le t < \tfrac12$ form an open set of the interval, and their images do not form an open set of the circle.
:::

::drills way-back

## The same, for whom?

Is the real line the same as the interval of all numbers between $-1$ and $1$? [For someone who cares only about continuous maps, it is.](/read/dev.top.nearness.homeomorphism-tests.the-same-space) For someone who measures lengths, it is not, since in the interval no two points are $5$ apart. The question has no answer until it is said which maps are allowed. *An object does not know by itself what it is the same as.*

If more is allowed, more things may be the same, and never fewer. If all maps between sets are allowed, two finite sets are the same as soon as they have equally many elements. One can also go to places where the arrows are not maps. Take the integers, with one arrow from $a$ to $b$ if $a$ divides $b$, and no others. Then $a$ and $b$ are isomorphic when each divides the other, as $2$ and $-2$ do. And let the arrows be [matrices][^matrices]. Then an isomorphism is an invertible matrix, and it exists only from a number to itself.

[^matrices]: The objects are the numbers $1, 2, 3, \dots$, an arrow from $m$ to $n$ is a table of real numbers with $n$ rows and $m$ columns, and composing is multiplying. An [invertible matrix](/atom/lin.pivot.invertible) is square by definition. That a table with $n$ rows and $m$ columns can satisfy the two equations only if $m = n$ is a theorem of linear algebra.

What does one gain from an isomorphism? Arrows can be carried across. Let $f : A \to B$ be an isomorphism, and take any object $X$. An arrow $u : X \to A$ gives an arrow $f \circ u : X \to B$, and $f^{-1} \circ v$ leads back from $v : X \to B$ to an arrow $X \to A$. There and back nothing changes, by the two equations. So the arrows into $A$ [are matched one to one with the arrows into $B$][^matched], and in the same way the arrows out of them.

[^matched]: ![matched]
  Every arrow into $A$ goes on to $B$, and every arrow into $B$ comes back.

:::note
*Which one?* There is often more than one isomorphism between two objects. From the divisors of $6$ to the subsets of $\{2, 3\}$ there are two, since $2$ and $3$ can change places. As far as the orders go, neither is better than the other.
:::

::drills for-whom

:::write whole-proof proof | One inverse on each side
In some category let $f : A \to B$, and let $l, r : B \to A$ be arrows with $l \circ f = 1_A$ and $f \circ r = 1_B$. Prove that $f$ is an isomorphism and that it has exactly one inverse. Then give an example of an arrow that has an $l$ as above, and no $r$.
+++ hint
In which composite of the three arrows can you use both equations?
+++
We have $r = 1_A \circ r = (l \circ f) \circ r = l \circ (f \circ r) = l \circ 1_B = l$. So $l$ satisfies both equations, and $f$ is an isomorphism. If $g$ is any inverse of $f$, then $g \circ f = 1_A$, and the same calculation with $g$ in place of $l$ gives $g = r$. So there is only one.

For the example take sets and maps, $A = \{0\}$ and $B = \{0, 1\}$, and $f(0) = 0$. The map $l$ sends both elements to $0$. There is no $r$, because $f(r(1))$ is $0$ and not $1$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To say that two things are the same, name a map *and* its way back, and check that both are allowed.
- To compare two arrows that do not know each other, look for a composite in which both occur.
- If the structure consists of operations, a bijection that respects it can be undone. If something may hold or not hold, look at the way back.
- Before you ask whether two things are the same, ask which maps are allowed.
:::

## Problems

:::write counting-pairs proof | A finite order and itself
Let $P$ be a finite ordered set, and let $f : P \to P$ be a bijection such that $a \le b$ implies $f(a) \le f(b)$. Show that $f$ is an isomorphism of ordered sets. Then find an infinite ordered set for which this is false.
+++ hint
Count the pairs $(a, b)$ with $a \le b$.
+++ hint
For the second part take many pieces with two elements each. In some of them the two elements are comparable, in the others they are not. Let $f$ carry each piece to the next.
+++
Let $R$ be the set of all pairs $(a, b)$ with $a \le b$. The map $(a, b) \mapsto (f(a), f(b))$ sends $R$ to $R$, and it is one-to-one because $f$ is. Since $R$ is finite, it reaches every element of $R$. So if $f(a) \le f(b)$, then $(f(a), f(b))$ is the image of some pair $(a', b')$ in $R$, and $a' = a$ and $b' = b$, because $f$ is one-to-one. Hence $a \le b$. So the inverse of $f$ keeps the order.

For the second part let $P$ consist of two elements $u_n$ and $v_n$ for every integer $n$. Let $u_n \le v_n$ if $n \ge 0$, let every element be $\le$ itself, and let nothing else hold. Then $f(u_n) = u_{n+1}$, $f(v_n) = v_{n+1}$ is a bijection that keeps the order. But $u_0 \le v_0$, and on the way back they become $u_{-1}$ and $v_{-1}$, which are not comparable.
:::

:::write two-of-six proof | Two composites that can be undone
Let $f : A \to B$, $g : B \to C$ and $h : C \to D$ be arrows of a category such that $g \circ f$ and $h \circ g$ are isomorphisms. Show that $f$, $g$ and $h$ are isomorphisms. Then show that one composite is not enough: find $f$ and $g$ such that $g \circ f$ is an isomorphism, but neither $f$ nor $g$ is one.
+++ hint
Begin with $g$. Find an arrow that undoes it on one side, and another that undoes it on the other.
+++
Let $u$ be the inverse of $g \circ f$ and $v$ the inverse of $h \circ g$. Then $g \circ (f \circ u) = (g \circ f) \circ u = 1_C$ and $(v \circ h) \circ g = v \circ (h \circ g) = 1_B$. So $g$ can be undone on each side, and it is an isomorphism. Hence $f = g^{-1} \circ (g \circ f)$ and $h = (h \circ g) \circ g^{-1}$ are composites of isomorphisms, and so they are isomorphisms.

For the second part take sets, $f : \{0\} \to \{0, 1\}$ with $f(0) = 0$, and the only map $g : \{0, 1\} \to \{0\}$. Then $g \circ f$ is the identity of $\{0\}$, and neither $f$ nor $g$ is a bijection.
:::

:::write relations proof | Which relations can be undone?
Take sets as objects and relations as arrows. A relation $R$ from $A$ to $B$ is a set of pairs $(a, b)$, and $S \circ R$ consists of the pairs $(a, c)$ for which some $b$ has $(a, b)$ in $R$ and $(b, c)$ in $S$. The identity of $A$ consists of the pairs $(a, a)$. A relation can join one $a$ to several $b$, so there are many more arrows than maps. Are there more isomorphisms than bijections?
+++ hint
Let $S$ be the inverse of $R$. First show that for each $a$ there is a $b$ with $(a, b)$ in $R$ and $(b, a)$ in $S$. Can $a$ be joined to a second element $b'$?
+++
No. Let $S$ from $B$ to $A$ be the inverse of $R$. The pair $(a, a)$ lies in $S \circ R$, so there is a $b$ with $(a, b)$ in $R$ and $(b, a)$ in $S$. Suppose that also $(a, b')$ is in $R$. Then $(b, a)$ in $S$ and $(a, b')$ in $R$ show that $(b, b')$ lies in $R \circ S$, which is the identity of $B$. So $b' = b$. Hence $R$ joins each $a$ to exactly one $b$: it is a map. In the same way $S$ is a map from $B$ to $A$. For maps this way of composing is the usual one, so $R$ and $S$ are maps that undo each other, and $R$ is a bijection. Conversely a bijection and its inverse, read as relations, undo each other.
:::
