---
id: dev.top.base.construct.countable-lists
title: What do countable lists buy?
status: draft
commission: the reading "what-countable-lists-buy" of the inquiry "opens" in docs/proposals/levels, lane topology of docs/commissions/first-readings/README.md
checks: dev.top.base.construct.countable-lists/checks/
mathematics: dev.top.base.construct.countable-lists/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

A wire runs through all the real numbers, and at each of its points it has a temperature, which changes continuously along the wire. You may send me temperatures one after another: a first, a second, a third, and so on without end. [No list of points contains every point of the wire][^cantor]. Can you arrange it so that I still learn how warm it is everywhere?

[^cantor]: Given a list $x_1, x_2, \dots$, take an interval of positive length, with its ends, that avoids $x_1$, inside it one that avoids $x_2$, and so on. Some point lies in all of them, and it is not on the list. [More on this](/atom/top.trace.interval-uncountable).

You can. Send me the temperatures at the fractions, positive and negative, for [these can be listed][^snake]. The point $\sqrt2$ is not among them. But $1.4$, $1.41$, $1.414$ and so on are, and they come to rest at $\sqrt2$. So the temperatures there come to rest at the temperature of $\sqrt2$.

[^snake]: ![snake]
  Follow the path without end, and every positive fraction gets its turn, more than once. Insert $0$ and the negative ones on the way.

Now let the wire crumble into dust. Its points are still the real numbers, but any two different grains are at the distance $1$. Then *every* function on them is continuous, for no other grain is nearer to a grain than $1$, so there is nothing to compare. Whatever list you send me, some grain is missing from it, and about this grain I have learned nothing at all.

The wire and the dust have the same points. What does the wire have that the dust has not?

::drills wire

:::write guess line
There are more open sets of real numbers than any list can hold. How could a list of open sets still describe all of them? Guess in one line.
:::

## A list of points

We shall call a set *countable* if it is finite, or if its elements can be listed as a first, a second, a third and so on. From a countable set of lists one can make a single list: write the lists as the rows of a table, and [walk through it][^snake2] as we did through the fractions.

[^snake2]: So, once a list is chosen for each of them, a [union of countably many countable sets](/atom/set.size.countable-union) is countable. And so is the set of pairs $(a, n)$ with $a$ from a countable set and $n = 1, 2, 3, \dots$

What helped with the wire was not only that the fractions can be listed. It was also that they come near every point. This can be said in any [space][^space].

[^space]: A set in which certain subsets are called *open*, so that the empty set and the whole are open, and with them every union of open sets and the intersection of any two. A map $f$ is *continuous* if the set of points that it sends into $V$ is open for every open $V$. [Where this comes from](/read/dev.top.limits.continuity.open-sets-only).

:::atom top.base.dense | Dense sets
A subset $D$ of a space $X$ is *dense* if every non-empty open subset of $X$ contains a point of $D$. A space is *separable* if it has a countable dense subset.
:::

The fractions are dense in the line, for a non-empty open set contains an interval, and in every interval there is a fraction. In the plane, the points with two fractions as coordinates are dense, and they too can be listed. In the dust every single grain is an open set, so the only dense set is the whole. That is the difference we were looking for: the wire is separable, and the dust is not.

:::aloud
$f, g : X \to \mathbb{R}$ | f and g from X to the real numbers
$x \in V \subseteq U$ | x is in V, and V is contained in U
$B(a, \tfrac1n)$ | the ball around a with radius one over n
:::

> If two continuous functions $f, g : X \to \mathbb{R}$ agree on a dense set, then they agree everywhere.

This time we do not need any sequence. The difference $f - g$ is continuous, [as for functions of a number][^difference], and the numbers other than $0$ form an open set. So the points where $f$ and $g$ differ form an open set. If it were not empty, it would contain a point of the dense set. But there they agree.

:::pause no
Let $S = \lbrace 0, 1 \rbrace$ be [the space whose open sets are][^two] $\varnothing$, $\lbrace 1 \rbrace$ and $S$. Can the real numbers be replaced by $S$ in this statement?
+++
The set $\lbrace 1 \rbrace$ is dense in $S$, since every non-empty open set contains $1$. The two maps from $S$ to $S$, the one that changes nothing and the one that sends both points to $1$, are continuous. They agree at $1$, and they differ at $0$. The proof breaks where it says that the points at which two maps differ form an open set. Here this set is $\lbrace 0 \rbrace$.
:::

[^two]: ![two]
  Each outline is an open set. The point $1$ has one for itself, and $0$ has not.

[^difference]: If $f$ and $g$ change by less than $\tfrac\varepsilon2$ on an open set around $x$, then $f - g$ changes by less than $\varepsilon$ there.

::drills dense

## A list of open sets

A list of points has bought us the continuous functions. Let us try something bolder, and list the open sets themselves. That is too much to ask: for every real number $a$ the numbers below $a$ form an open set, and already these are too many for a list.

But an open set of real numbers is a union of open intervals, and one can be modest about these. Take an open set $U$ and a number $x$ in it. Then $U$ contains all numbers between $x - r$ and $x + r$, for some $r > 0$. Choose a fraction $a$ between $x - r$ and $x$, and a fraction $b$ between $x$ and $x + r$. Now [$x$ lies between $a$ and $b$][^fence], and all numbers between $a$ and $b$ lie in $U$.

[^fence]: ![fence]
  The number $x$ may be anything. The two ends are fractions.

So $U$ is the union of all open intervals with fractions as ends that lie in $U$. An interval of this kind is given by a pair of fractions, and pairs of fractions can be listed. Hence there is a list of intervals $V_1, V_2, V_3, \dots$ such that whoever wants to describe an open set has only to say yes or no to each entry.

:::atom top.base.lists | Base
A *base* of a space $X$ is a family of open sets such that for every open set $U$ and every $x$ in $U$ some member $V$ of the family satisfies $x \in V \subseteq U$. In other words, [every open set is a union of members][^basis]. If a space has a countable base, it is called *second countable*.
:::

[^basis]: *Not a basis.* In a vector space each vector is a combination of [basis](/atom/lin.bases.coordinate-map) vectors in exactly one way. An open set is usually a union of members of a base in many ways, and one space can have a countable base and an uncountable one.

::drills bases

:::recall guess
This was your guess. What did the intervals need, besides being few?
:::

## From points to sets

The fractions gave us a list of points, and then a list of open sets. Was that an accident of the line? Let $X$ be any space with a [distance][^metric] $d$, and let $D$ be a countable dense subset. Around each point of $D$ take the balls with the radii $1, \tfrac12, \tfrac13, \dots$ These are countably many balls. Are they a base?

[^metric]: $d(x, y)$ is $0$ if $x = y$ and positive otherwise, $d(x, y) = d(y, x)$, and $d(x, y) \le d(x, z) + d(z, y)$. The *ball* $B(x, r)$ consists of all $y$ with $d(y, x) < r$. A set is open if it contains a ball around each of its points. Balls are open themselves: if $d(y, x) < r$, then $B(y, r - d(y, x))$ lies in $B(x, r)$.

Let $U$ be open and $x$ in $U$. There is some ball $B(x, \varepsilon)$ inside $U$. If $x$ were in $D$, we should be done. It need not be, so we have to move to a point $a$ of $D$ nearby, and to take a ball around $a$. This ball has two things to do: it must reach back to $x$, and it must not leave $U$. [So we leave room for two steps][^halving].

[^halving]: ![halving]
  The large ball lies in $U$. A ball with at most half of its radius may have its centre at $a$ and still lies inside.

Choose $n$ with $\tfrac2n \le \varepsilon$, and let $r = \tfrac1n$. The ball $B(x, r)$ is open and not empty, so it contains some $a$ from $D$. Since $d(x, a) = d(a, x) < r$, the point $x$ lies in $B(a, r)$. And if $y$ lies in $B(a, r)$, then

$$d(y, x) \le d(y, a) + d(a, x) < 2r \le \varepsilon .$$

So $x \in B(a, r) \subseteq U$, as we wanted.

::live top-base/two-tasks

:::atom top.base.construct | A countable base from a countable dense set
Let $X$ be a space with a distance, and $D$ a countable dense subset. The balls $B(a, \tfrac1n)$ with $a$ in $D$ and $n = 1, 2, 3, \dots$ form a countable base of $X$.
:::

::drills halving

## And back again

Suppose now that a space has a countable base. Is there a countable dense set? [From each member of the base that is not empty, choose one point][^choice]. The chosen points form a countable set. If $U$ is open and not empty, take $x$ in $U$, and then a member $V$ of the base with $x \in V \subseteq U$. The point that was chosen from $V$ lies in $U$.

[^choice]: These may be infinitely many choices, with no rule that makes them. That one may do so is the axiom of choice, here for a countable list.

:::atom top.base.choose | A countable dense set from a countable base
Every space with a countable base has a countable dense subset.
:::

For spaces with a distance the circle is closed.

:::atom top.base.equivalence | Two lists, one property
A space with a distance has a countable dense subset if and only if it has a countable base.
:::

That settles the dust as well. No countable set of grains is dense, so no list of open sets is a base.

:::pause
One of the two proofs needs a distance. What exactly does it use of it?
+++
The way back speaks of open sets alone, so it holds in every space. The way from points to sets uses balls. It uses that $d(x, x) = 0$, so that a ball contains its centre, that $d(x, a) = d(a, x)$, and the triangle inequality.
:::

## When there is no distance

One direction is proved for all spaces. Perhaps the other holds too, and only our proof was too narrow? Then let us look for a space in which a very small set is dense, and in which one still needs many open sets.

Take the real numbers, and make $0$ very important. Call a set open if it is empty or contains $0$. [Is this a topology?][^star] A union of such sets contains $0$, unless all of them are empty. If two sets contain $0$, so does what they have in common, and if one of them is empty, they have nothing in common. And $\varnothing$ and the whole are open.

[^star]: ![star]
  Every point has a smallest open set around it: itself and $0$. Only a few of the points are drawn.

In this space a single point is dense, since $0$ lies in every open set that is not empty. But what does a base look like? The set $\lbrace 0, x \rbrace$ is open. A member $V$ of the base with $x \in V \subseteq \lbrace 0, x \rbrace$ contains $x$, and it contains $0$ because it is open and not empty. So $V = \lbrace 0, x \rbrace$. Every base contains all these sets, one for each $x$, and there are too many for a list.

Where would our proof have failed? It said: $a$ is near $x$, therefore $x$ is near $a$. Here $0$ lies in every open set around $x$. But $\lbrace 0 \rbrace$ is an open set around $0$ that does not contain $x$, if $x \ne 0$. The symmetry of nearness came from the distance, and it has gone with it.

:::note
*An old acquaintance.* With $0$ and one more point only, this is the space with two points and three open sets, under other names. Out of such small spaces large strange ones are made.
:::

::drills count

## A list around one point

There is a third list, and it is the most modest one. A sequence converges to $p$ if every open set around $p$ contains all its terms from some place on. To test this, one has to look at every open set around $p$. In a space with a distance it is enough to look at the balls $B(p, 1)$, $B(p, \tfrac12)$, $B(p, \tfrac13)$ and so on, since every open set around $p$ contains one of them.

:::atom top.base.lists | Local base
A *local base* at a point $p$ is a family of open sets that contain $p$, such that every open set that contains $p$ contains a member of the family. If every point has a countable local base, the space is called *first countable*.
:::

A space with a distance is always first countable. So is a space with a countable base: at $p$ keep those members of the base that contain $p$. Do local lists give a list for the whole?

:::pause no
Suppose that every point of a space has a countable local base. Must the space have a countable base?
+++
[The dust refutes it][^local]. Around each grain $x$ the single open set $\lbrace x \rbrace$ is a local base, the shortest list there can be. But there is no countable base, for each of these sets must belong to every base. If one joins the lists at all points into one, one joins far too many lists.
:::

[^local]: This is the general form of an old mistake: something exists *for each point*, but nothing single serves *for all points*.

What does the local list buy? It lets one go towards $p$ in steps. Let $V_1, V_2, \dots$ be the list, in which we repeat the last member without end if there are only finitely many. Suppose that every open set around $p$ contains a point of a certain set $A$. Choose $x_1$ in $A$ from $V_1$, then $x_2$ in $A$ from $V_1 \cap V_2$, then $x_3$ in $A$ from $V_1 \cap V_2 \cap V_3$, and so on. [This sequence converges to $p$][^steps]. So where there are countable local bases, sequences reach every point $p$ that $A$ comes near, in the sense that every open set around $p$ meets $A$. Without such lists [they may fail to](/atom/top.filters.eg-many-coordinates), and something else has to take their place.

[^steps]: An open set around $p$ contains some $V_k$. From $x_k$ on, all points of the sequence lie in $V_k$.

::drills local

## The bill

Let us put together [who pays for what][^bill].

[^bill]: ![bill]
  An arrow means "implies". The dashed arrow needs a distance.

- A countable *dense set* buys this: a continuous function with real values is known as soon as it is known on a list.
- A countable *base* buys this: an open set is known as soon as one has said yes or no to each entry of a list. It includes the other two.
- Countable *local bases* buy this: if a set comes near a point, then a sequence in the set converges to it.

A distance gives the third for nothing, and it makes the first two equivalent.

:::write whole-proof proof | From points to sets, with nothing in front of you
Let $X$ be a space with a distance $d$, and let $D$ be a countable dense subset. Prove that $X$ has a countable base. Mark the place where you use that $d(x, a) = d(a, x)$.
+++ hint
Which balls can you list?
+++ hint
Let $x \in U$ with $U$ open, and $B(x, \varepsilon) \subseteq U$. How near to $x$ should the new centre $a$ be, and how large may the ball around $a$ be?
+++
Take all balls $B(a, \tfrac1n)$ with $a \in D$ and $n = 1, 2, 3, \dots$ They belong to the pairs $(a, n)$, and these form a countable set. Balls are open.

Let $U$ be open and $x \in U$. There is $\varepsilon > 0$ with $B(x, \varepsilon) \subseteq U$. Choose $n$ with $\tfrac2n \le \varepsilon$. The ball $B(x, \tfrac1n)$ is open and contains $x$. Since $D$ is dense, it contains some $a \in D$, so $d(a, x) < \tfrac1n$. **By symmetry** $d(x, a) < \tfrac1n$, so $x \in B(a, \tfrac1n)$. If $y \in B(a, \tfrac1n)$, then $d(y, x) \le d(y, a) + d(a, x) < \tfrac2n \le \varepsilon$, so $y \in U$. Hence $x \in B(a, \tfrac1n) \subseteq U$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- What cannot be listed can sometimes be described by a list. Look for few things that come near everything.
- When you have to replace a point by a neighbour, halve the radius first.
- Of a statement with two directions, ask separately what each of them uses.
- "$a$ is near $x$" and "$x$ is near $a$" are the same for a distance, and need not be the same where there is no distance.
- A short list for each point is not yet a list for the whole.
:::

## Problems

:::write gaps proof | How often can a rising function jump?
Let $f : \mathbb{R} \to \mathbb{R}$ satisfy $f(x) \le f(y)$ whenever $x \le y$. Say that $f$ *jumps* at $p$ if there are numbers $u < v$ such that $f(x) \le u$ for all $x < p$ and $f(x) \ge v$ for all $x > p$. Show that the set of points at which $f$ jumps is countable. First show the following: if one has a family of non-empty open sets in a space with a countable dense subset, and no two of them have a point in common, then the family is countable.
+++ hint
In each of the open sets lies a point of the dense set. Can two of the open sets give the same point?
+++ hint
For a jump at $p$ look at the numbers between $u$ and $v$. Why have two such intervals, for jumps at $p < q$, no number in common?
+++
Let $D$ be the countable dense subset, listed as $a_1, a_2, \dots$, perhaps with an end. Give to each set of the family the first $a_k$ that lies in it. Different sets have no common point, so they get different $a_k$. Thus the family has no more members than $D$ has elements, and it is countable.

Let $f$ jump at $p$, with $u < v$, and at $q > p$, with $u' < v'$. Take $x$ between $p$ and $q$. Then $v \le f(x) \le u'$. So the numbers between $u$ and $v$ and the numbers between $u'$ and $v'$ have none in common. If for each jump we choose such an interval, we get non-empty open sets of real numbers, no two with a common point. The fractions are countable and dense, so there are countably many jumps.
:::

:::write cover proof | From many to countably many
Let $X$ be a space with a countable base, and suppose that $X$ is the union of a family of open sets, which may be uncountable. Show that $X$ is already the union of countably many of them. Then give a family for which this fails in the dust, that is, for the real numbers when any two different ones have the distance $1$.
+++ hint
Look at those members of the base that lie in some set of the family.
+++
Let $V_1, V_2, \dots$ be those members of the base that are contained in at least one set of the family, be they finitely or infinitely many. For each $V_n$ choose one set $U_n$ of the family with $V_n \subseteq U_n$. These are countably many sets. Let $x$ be any point. It lies in some set $U$ of the family, and there is a member $V$ of the base with $x \in V \subseteq U$. This $V$ is one of the $V_n$, so $x \in V_n \subseteq U_n$. So the $U_n$ have the union $X$.

In the dust take the sets $\lbrace x \rbrace$. They are open, and their union is everything. If one of them is left out, its grain is missing. So all are needed, and no list contains them all.
:::

:::write strings proof | Endless words
Let $X$ be the set of all infinite sequences of zeros and ones. For two different sequences let $d(s, t) = \tfrac1k$, where $k$ is the first place at which they differ, and $d(s, s) = 0$. Show that $d$ is a distance. What is the ball $B(s, \tfrac1n)$? Find a countable dense subset and a countable base. Then compare: how many balls are there, and how many points?
+++ hint
If $s$ and $t$ agree in the first $m$ places, and so do $t$ and $u$, what about $s$ and $u$?
+++
Clearly $d(s, t) = d(t, s)$, and it is $0$ only for $s = t$. If $s$ and $t$ first differ at $k$, then for any $u$ at least one of $s$, $t$ differs from $u$ at the place $k$, and perhaps earlier. So one of $d(s, u)$ and $d(u, t)$ is at least $\tfrac1k$, and $d(s, t) \le d(s, u) + d(u, t)$.

$d(s, t) < \tfrac1n$ says that the first difference comes after the place $n$. So $B(s, \tfrac1n)$ consists of all sequences that begin with the same $n$ digits as $s$. The sequences that have only zeros from some place on form a dense set, for every finite beginning can be continued by zeros. They are countable, because each is given by the finite string before the last zeros begin, and there are $2^n$ strings of length $n$. So, by what we proved about dense sets, the balls around them with the radii $\tfrac1n$ form a countable base. It consists of the sets of all sequences with a given beginning of at least one digit.

There are countably many of these balls, one for each finite string of at least one digit. But there are uncountably many points. Given any list of sequences, the sequence whose $n$-th digit differs from the $n$-th digit of the $n$-th one is not on the list.
:::
