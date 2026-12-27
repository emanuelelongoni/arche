---
id: dev.cat.cancel.iso-criteria.what-decides
title: Can one see without elements that a map is injective?
status: draft
commission: the reading "what-can-cancelled" of the inquiry "through-maps" in docs/proposals/levels, lane categories of docs/commissions/first-readings/README.md
checks: dev.cat.cancel.iso-criteria.what-decides/checks/
mathematics: dev.cat.cancel.iso-criteria.what-decides/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

I have a function $F$ that gives an integer to every positive fraction, with $F(xy) = F(x) + F(y)$ for all $x$ and $y$. I tell you two of its values, $F(2) = 1$ and $F(3) = 5$. What is $F(\tfrac34)$?

You know $F(4) = F(2) + F(2) = 2$. And $\tfrac34 \cdot 4 = 3$, so $F(\tfrac34) + 2 = 5$. So $F(\tfrac34) = 3$. You have calculated a value that nobody told you.

Go on in this way. Suppose I tell you all the values at $1, 2, 3, \dots$ Then you know the value at every fraction, since $F(\tfrac mn) = F(m) - F(n)$. [The whole numbers are few among the fractions, and they decide everything][^decide].

[^decide]: ![decide]
  Some positive fractions. You are told the values in the left column. The others follow. A gap stands where the fraction can be reduced.

::live cat-cancel/told

With an arbitrary function this would be absurd. Whoever knows the ages of the people whose names begin with A knows nothing about the others. What a part decides about the whole depends on which functions one admits. We shall see that this is an old friend in disguise: it is what becomes of "reaching everything" when one is no longer allowed to look at elements.

::drills decide

:::write guess line
Let $f : A \to B$ be a map. You may not look at the elements of $A$ and $B$, but you may put other maps before $f$ and after it, and compare the results. How would you find out whether $f$ is one-to-one?
:::

## A probe with two arms

Suppose $f$ sends two different elements $a$ and $a'$ of $A$ to the same place. Take a set with a single element, and two maps from it into $A$: $u$ sends the element to $a$, and $v$ sends it to $a'$. These are different maps, but [after $f$ one no longer sees a difference][^fork]: $f \circ u = f \circ v$.

[^fork]: ![fork]
  Two arrows that differ before $f$ and agree after it.

Conversely, suppose that $f$ is one-to-one, and that $f \circ u = f \circ v$ for some maps $u, v : X \to A$. For each $x$ the elements $u(x)$ and $v(x)$ have the same image, so they are equal. So $u = v$.

So $f$ is one-to-one exactly if $f \circ u = f \circ v$ always implies $u = v$. This sentence speaks only of arrows. It makes sense in every [category][^category].

[^category]: Objects and arrows. If $f$ ends where $g$ begins, there is a composite $g \circ f$, first $f$ and then $g$. Brackets do not matter, and each object $A$ has an identity $1_A$, with $1_B \circ f = f = f \circ 1_A$ for every $f : A \to B$. [More about it](/read/dev.cat.products.arrows.one-after-another).

:::atom cat.cancel.mono | Monic arrows
An arrow $f : A \to B$ of a category is *monic* if for every object $X$ and all arrows $u, v : X \to A$

$$f \circ u = f \circ v \quad\text{implies}\quad u = v .$$
:::

:::atom cat.cancel.injective | For sets nothing has changed
A map between sets is monic if and only if it is one-to-one.
:::

With numbers one *cancels* $3$ when one concludes $u = v$ from $3u = 3v$. A monic arrow is one that can be cancelled when it is done last.

::live cat-cancel/probe show=mono

:::pause
And when it is done first? Suppose that $u \circ f = v \circ f$ implies $u = v$, for all sets $Y$ and all maps $u, v : B \to Y$. What does this say about a map $f : A \to B$ between sets?
+++
That $f$ reaches every element of $B$. Suppose it missed some $b$. [Paint all of $B$ blue. Then paint it again, blue wherever $f$ arrives and gold everywhere else.][^paint] The two paintings are maps from $B$ to a set of two colours. They are different, but after $f$ nobody can tell.

Conversely, let $f$ reach everything, and let $u \circ f = v \circ f$. Each $b$ is $f(a)$ for some $a$, so $u(b) = u(f(a)) = v(f(a)) = v(b)$.
:::

[^paint]: ![paint]
  The second painting. In the first one all of $B$ is blue.

:::atom cat.cancel.epi | Epic arrows
An arrow $f : A \to B$ of a category is *epic* if for every object $Y$ and all arrows $u, v : B \to Y$

$$u \circ f = v \circ f \quad\text{implies}\quad u = v .$$
:::

:::atom cat.cancel.surjective | Reaching everything
A map between sets is epic if and only if it reaches every element.
:::

In words: $f$ is epic if an arrow out of $B$ is decided by what it does after $f$. The game with the fractions was of this kind, though not with sets and arbitrary maps. We shall come back to it.

::live cat-cancel/probe show=epi

::drills cancel

## The mirror

"One-to-one" and "reaches everything" never looked like two halves of one idea. One says something about pairs of elements of $A$, the other about single elements of $B$. Seen through arrows they are the same sentence, once read forwards and once backwards.

This can be made exact. From a category one gets another one by turning all its arrows round.

:::atom cat.square.opposite | The opposite category
The *opposite* of a category $K$ has the same objects. For each arrow $f : A \to B$ of $K$ it has one arrow $f^\star : B \to A$, and no others. They are composed by $f^\star \circ g^\star = (g \circ f)^\star$.
:::

:::aloud
$f^\star$ | f star
:::

The [laws hold again](/atom/cat.square.opposite-laws), because they too can be read in both directions. And $f$ is epic in $K$ exactly when $f^\star$ is monic in the opposite of $K$, because $u \circ f = v \circ f$ says the same as $f^\star \circ u^\star = f^\star \circ v^\star$. So [whatever is proved about monic arrows in all categories][^mirror] gives a theorem about epic arrows. Apply it to the opposite category and translate back. Nobody has to write a second proof.

[^mirror]: ![mirror]
  Above, $f$ is tested by two arrows that come before it. Below, all arrows are turned round, and the two arrows come after $f^\star$.

Here is a first case.

:::atom cat.cancel.monic-rules | Composites of monic arrows
Let $f : A \to B$ and $g : B \to C$ be arrows of a category. If both are monic, so is $g \circ f$. If $g \circ f$ is monic, so is $f$.
:::

:::atom cat.cancel.monic-rules.proof | Cancel, or multiply
First let $f$ and $g$ be monic and $g \circ f \circ u = g \circ f \circ v$. Cancel $g$, and then cancel $f$.

Now let $g \circ f$ be monic and $f \circ u = f \circ v$. We may not cancel $f$ yet. But we may do $g$ afterwards on both sides, and get $g \circ f \circ u = g \circ f \circ v$. So $u = v$.
:::

:::pause
Read this in the mirror. What does it say about epic arrows? If $g \circ f$ is epic, which of the two must be epic?
+++
If $f$ and $g$ are epic, so is $g \circ f$. If $g \circ f$ is epic, then $g$ is epic, the arrow that is done *last*. In the mirror $g \circ f$ becomes $f^\star \circ g^\star$, and there $g^\star$ is done first. For sets one sees it directly: if every element of $C$ is reached by way of $B$, then it is reached from $B$.
:::

Exchanging the direction of all arrows is called *duality*. You will meet it again when a vector space is replaced by the linear functions on it, and there [a map that is one-to-one becomes one that reaches everything](/read/dev.lin.dual.transpose.all-lamps-on).

:::note
*What the mirror cannot do.* It turns a statement about *all* categories into another one. A statement about sets alone becomes a statement about the opposite of the category of sets, and that is a different category. So "epic means reaching everything" needed its own proof, with colours.
:::

::drills mirror

## Where the paint does not hold

Let us go back to the fractions. Take [monoids][^monoid] as objects, and as arrows the maps $u$ with $u(xy) = u(x)\,u(y)$ and $u(1) = 1$. The positive whole numbers and the positive fractions are monoids with multiplication, and the inclusion of the first in the second is an arrow $i$. The function $F$ was an arrow too, from the positive fractions to the integers with addition.

[^monoid]: A set with a product such that $(xy)z = x(yz)$ and with an element $1$ such that $1x = x = x1$. Unlike in a group, elements need not have inverses.

:::atom cat.cancel.epic-not-surjective | Must an epic arrow reach everything?
*"If the arrows of a category are maps, then every epic arrow reaches every element."*

The inclusion $i$ of the positive whole numbers in the positive fractions is an arrow between monoids. It misses $\tfrac12$. But it is epic.
:::

Let $u$ and $v$ be arrows from the positive fractions to some monoid, and let them agree at the whole numbers. Do they agree at $\tfrac1n$? The element $u(\tfrac1n)$ undoes $u(n)$, for $u(\tfrac1n)\,u(n) = u(1) = 1$. And $v(\tfrac1n)$ undoes $v(n)$ from the other side, for $v(n)\,v(\tfrac1n) = 1$. But $u(n)$ and $v(n)$ are the same element. [One inverse on each side: then they are equal.][^sides] So $u(\tfrac1n) = v(\tfrac1n)$, and hence $u(\tfrac mn) = u(m)\,u(\tfrac1n) = v(\tfrac mn)$ for all $m$ and $n$.

[^sides]: If $lx = 1$ and $xr = 1$, then $l = l(xr) = (lx)r = r$. This was the way to show that [an inverse is unique](/read/dev.cat.iso.concrete.there-and-back).

What has become of blue and gold? One may still paint $\tfrac12$ gold. But the paintings have to be *arrows* now, and an arrow out of the fractions has no freedom at $\tfrac12$. Its value there must undo its value at $2$.

So to be epic means that what one reaches is enough to decide the rest. For sets, nothing ever decides anything about another element. So there one has to reach everything. In other categories one has to look again.

- A continuous function from the real numbers to the real numbers is decided [by its values at the fractions](/read/dev.top.base.construct.countable-lists). Here a small part is enough.
- The linear maps from a space to all other spaces are decided by their values on [a set of vectors](/read/dev.lin.bases.maps.any-values) exactly if this set spans the space. But the image of a linear map is itself a subspace. If it spans the space, it is the space. So here again one has to reach everything.
- For groups the image $K$ of a homomorphism is closed under products and inverses. Do the elements of $K$ decide more than themselves? They do not: [for groups, epic arrows reach everything](/atom/cat.group.epis). But simple paint does not show it. One has to build [two homomorphisms that agree exactly on $K$][^cosets].

[^cosets]: *The idea.* Let the group permute the left cosets of $K$, together with one more point that never moves. That is one homomorphism to a group of permutations. For the other, let this point and the coset $K$ first change places. An element $g$ acts in the same way both times exactly if $gK = K$, that is, if $g$ is in $K$.

One-to-one has a similar fate. In a category with few objects, the two arrows that would show the difference may be missing. [An example with fractions and whole turns](/atom/cat.cancel.monic-not-injective.witness) is worth a detour.

::drills paint

## What is still missing for an isomorphism?

The inclusion $i$ can be cancelled on both sides. It is monic, because it is one-to-one (the proof for sets works whenever arrows are maps), and it is epic. For sets such a map would be a bijection and could be undone. But $i$ cannot be [undone][^iso]: there is no arrow back that sends $\tfrac12$ to something that $i$ sends to $\tfrac12$. So *monic and epic together do not make an isomorphism.* What does?

[^iso]: An arrow $f : A \to B$ is an *isomorphism* if there is a $g : B \to A$ with $g \circ f = 1_A$ and $f \circ g = 1_B$. [More about it](/read/dev.cat.iso.concrete.there-and-back).

To undo $f$ on one side is more than to cancel it.

:::atom cat.cancel.retraction | What can be undone can be cancelled
Let $r \circ f = 1_A$. Then $f$ is monic.
:::

For $f \circ u = f \circ v$ gives $r \circ f \circ u = r \circ f \circ v$, which is $u = v$. In the mirror: if $f \circ s = 1_B$, then $f$ is epic. For the whole numbers among the fractions neither $r$ nor $s$ exists. For $r(\tfrac12)$ would be a whole number with $r(\tfrac12) \cdot 2 = r(\tfrac12)\,r(2) = r(1) = 1$. And with $s$ the inclusion would reach $\tfrac12 = i(s(\tfrac12))$. What must one add to monic, or to epic, to get an isomorphism?

:::atom cat.cancel.iso-criteria | One side undone, the other cancelled
For an arrow $f : A \to B$ of a category the following say the same:

1. $f$ is an isomorphism;
2. $f$ is monic, and there is an $s : B \to A$ with $f \circ s = 1_B$;
3. $f$ is epic, and there is an $r : B \to A$ with $r \circ f = 1_A$.
:::

An isomorphism has all these properties, as we have just seen. Now let $f$ be monic and $f \circ s = 1_B$. We want $s \circ f = 1_A$. We do not know it, but [we know it after $f$][^after]:

$$f \circ (s \circ f) = (f \circ s) \circ f = 1_B \circ f = f = f \circ 1_A .$$

Cancel $f$. That the third statement implies the first is the same proof in the mirror.

[^after]: *A trick to remember.* To show that two arrows are equal, show that they become equal after a monic arrow, or that they are equal when an epic arrow is done first.

::drills criteria

:::write whole-proof proof | Without a mirror
Let $f : A \to B$ be an arrow of a category. Prove that $f$ is an isomorphism if it is epic and there is an $r : B \to A$ with $r \circ f = 1_A$. Do it without a mirror, from the definitions.
+++ hint
You want $f \circ r = 1_B$. What do you know about $f \circ r \circ f$?
+++
We have $(f \circ r) \circ f = f \circ (r \circ f) = f \circ 1_A = f = 1_B \circ f$. Since $f$ is epic, it can be cancelled when it is done first, and $f \circ r = 1_B$. Together with $r \circ f = 1_A$ this says that $f$ is an isomorphism.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A property of elements may become a property of arrows. Ask what two arrows would show that it fails.
- A theorem about all categories has a mirror image, which needs no new proof. The mirror image of a theorem about one category speaks of the opposite category.
- An arrow is epic if what it reaches decides the rest. How much a part decides depends on which arrows are admitted.
- When an argument fails in another category, look for the arrow that has gone missing.
- To show that two arrows are equal, make them equal with something that can be cancelled.
:::

## Problems

:::write even proof | The even numbers
Let $E$ be the group of even integers with addition, and $i : E \to \mathbb{Z}$ the inclusion in the integers. Take groups and homomorphisms. Is $i$ monic? Is there a homomorphism $r : \mathbb{Z} \to E$ with $r \circ i = 1_E$? Is $i$ epic?
+++ hint
What could $r(1)$ be?
+++
It is monic: if $i \circ u = i \circ v$, then $u(x) = v(x)$ for every $x$, since $i$ changes nothing.

There is no $r$. We would have $r(1) + r(1) = r(2) = 2$, so $r(1) = 1$, and this is not an even number. There is no $s$ with $i \circ s = 1$ either, since $i$ misses $1$. So a monic arrow need not be one that can be undone, not even on one side.

It is not epic. Let $u$ send every integer to $1$, and let $v$ send even integers to $1$ and odd integers to $-1$. Both are homomorphisms from $\mathbb{Z}$ to the group of $1$ and $-1$ with multiplication, and they agree on $E$. So here one may paint after all: the two colours form a group, and both paintings are homomorphisms.
:::

:::write dense proof | The fractions among the real numbers
Take as objects the sets with a distance, and as arrows the continuous maps. Show that the inclusion of the fractions in the real numbers is epic. Now admit all [topological spaces](/read/dev.top.limits.continuity.open-sets-only) as objects, with the continuous maps. Is it still epic?
+++ hint
If $u$ and $v$ differ at $x$, look at fractions that converge to $x$.
+++ hint
For the second question you need a space in which one can paint as one likes.
+++
Let $u$ and $v$ be continuous maps from the real numbers to a set $Y$ with a distance, and let them agree at all fractions. Let $x$ be a real number, and choose fractions $q_1, q_2, \dots$ that converge to $x$. Then $u(q_n)$ converges to $u(x)$, and $v(q_n)$ to $v(x)$. These are the same sequence, and in a set with a distance a sequence has at most one limit. So $u(x) = v(x)$.

With all spaces it is no longer epic. Let $Y$ consist of two points, blue and gold, with only the empty set and $Y$ open. Then every map to $Y$ is continuous. Paint all numbers blue, or only the fractions. Both paintings are arrows, and they agree at the fractions. So whether an arrow is epic is not a matter of the arrow alone. The more objects there are, the more tests it has to pass.
:::

:::write mirror-rules proof | Straight from the definition
Let $f : A \to B$ and $g : B \to C$ be arrows of a category, and let $g \circ f$ be epic. Prove straight from the definition that $g$ is epic. Then find monoids, or sets, for which $g \circ f$ is epic and $f$ is not.
+++ hint
Let $u \circ g = v \circ g$, and do something first.
+++
Let $u$ and $v$ be arrows from $C$ with $u \circ g = v \circ g$. Then $u \circ g \circ f = v \circ g \circ f$, and since $g \circ f$ is epic, $u = v$.

For sets let $f$ send $0$ to $0$, from $\{0\}$ to $\{0, 1\}$, and let $g$ be the only map from $\{0, 1\}$ to $\{0\}$. Then $g \circ f$ is an identity, and $f$ misses $1$.
:::
