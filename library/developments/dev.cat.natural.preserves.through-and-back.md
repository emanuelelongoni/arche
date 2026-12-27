---
id: dev.cat.natural.preserves.through-and-back
title: What must a construction do to maps?
status: draft
commission: the reading "what-functor" of the inquiry "same-everywhere" in docs/proposals/levels, lane categories of docs/commissions/first-readings/README.md
checks: dev.cat.natural.preserves.through-and-back/checks/
mathematics: dev.cat.natural.preserves.through-and-back/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Let $C$ be the group of the two numbers $1$ and $-1$ with multiplication. Send it into the group $S_3$ of all rearrangements of three things: $1$ becomes the rearrangement that changes nothing, and $-1$ becomes the exchange of the first two. Then come back by the [sign][^sign].

Both steps are homomorphisms. And after both of them nothing has happened, $1$ is $1$ again and $-1$ is $-1$.

Now every group has a [centre][^centre]. The centre of $C$ has two elements. The centre of $S_3$ has only one. [Go the same way with the centres][^centres], from $C$ to $S_3$ and back. In the end nothing should have happened. But where were the two elements on the way?

[^sign]: The homomorphism from $S_3$ to $C$ that sends each exchange of two things to $-1$, and the other three rearrangements to $1$.

[^centre]: The elements that commute with all elements of the group.

[^centres]: ![centres]
  First row: the groups, one dot for each element, filled if it is in the centre. Second row: the centres. Can one choose maps for the two dashed arrows so that in the end nothing has happened?

:::write come-along line
The groups went there and came back. Why can the centres not do the same? Write down your first idea.
:::

Nothing is wrong with the groups. It was wrong to expect that the centre comes along. Which constructions do come along, and what must they be able to do for this?

## What to do with a map

Many constructions make a new thing from a given one. From a group one gets the set of its elements, or its centre, or [its largest commutative quotient](/atom/grp.solvable.abelianisation). From a set one gets the set of all pairs of its elements. To follow a chain of maps, a construction must also say what becomes of each map. And two things must be right: what changes nothing must become something that changes nothing, and the composite of two maps must become the composite of what the two have become.

:::atom cat.forget.functor | Functors
Let $\mathcal C$ and $\mathcal D$ be [categories][^category]. A *functor* $F : \mathcal C \to \mathcal D$ gives for each object $A$ of $\mathcal C$ an object $F(A)$ of $\mathcal D$, and for each arrow $f : A \to B$ an arrow $F(f) : F(A) \to F(B)$, such that always

$$F(1_A) = 1_{F(A)}, \qquad F(g \circ f) = F(g) \circ F(f) .$$
:::

[^category]: Objects and arrows, with a composite for arrows that fit together. Brackets do not matter, and for each object $A$ there is an arrow $1_A$ that changes nothing. [More about it](/read/dev.cat.products.arrows.one-after-another).

The set of elements is the easiest example. A homomorphism $f : G \to H$ is a map between the sets of elements, and one takes this very map. [Both equations hold](/atom/cat.forget.laws), since each map stays the same map.

:::aloud
$F(f)$ | F of f
$F(g \circ f)$ | F of g after f
:::

:::pause
Send each group $G$ to itself, and each homomorphism $G \to H$ to the one that sends everything to the neutral element of $H$. Is this a functor?
+++
No, and only one of the two laws fails. Two steps in a row are right: on both sides everything goes to the neutral element. But the identity of $G$ is not sent to the identity of $G$, except if $G$ has a single element. So the first law does not follow from the second.
:::

::drills laws

## One word in three places

An ordered set is a category, and so is a group. Functors that begin at such a category are often something that you have known for a long time.

**From order to order.** Read an ordered set as a category, with one arrow $a \to b$ if $a \le b$ and none otherwise. A functor to another ordered set sends elements to elements, and if there is an arrow $a \to b$ there must be one $F(a) \to F(b)$. So it is a map that keeps the order. The two equations hold by themselves, since two arrows with the same ends are equal here.

**From group to group.** Read a group as [a category with one object](/read/dev.cat.maps.isomorphisms-torsor.which-does-nothing), whose arrows are the elements.

:::atom cat.group.functors | Homomorphisms are functors
Between two groups, read as categories with one object, the functors are the homomorphisms.
:::

The second law says $F(gh) = F(g)F(h)$. For groups the first follows from it, because $e$ is the only element with $x x = x$.

**From a group to the sets.** Now let the group be a category with one object, and let the sets be the category of all sets and maps. A functor chooses *one* set $X$ for the one object. And each element $g$ of the group becomes a map $F(g) : X \to X$.

:::atom grp.actions.action-as-functor | An action is a functor
Let a group $G$ act on a set $X$. Then the one object goes to $X$, and $g$ to the map $x \mapsto g \cdot x$. This is a functor from $G$ to the sets, because $e \cdot x = x$ and $(gh) \cdot x = g \cdot (h \cdot x)$.
:::

Conversely each such functor is an action, for its two laws are the two laws of an action. A map that keeps the order, a homomorphism and an action: they are the same idea in three places.

::drills places

## What every functor keeps

Which properties of an arrow survive a functor, whatever functor it is?

:::atom cat.natural.preserves | Equations survive
Take any functor $F$.

- If $s : A \to B$ and $r : B \to A$ satisfy $r \circ s = 1_A$, then $F(r) \circ F(s) = 1_{F(A)}$.
- If $f$ is an isomorphism, then so is $F(f)$, and $F(f)^{-1} = F(f^{-1})$. So if $A$ and $B$ are isomorphic, $F(A)$ and $F(B)$ are isomorphic too.
:::

The proof is one line:

$$F(r) \circ F(s) = F(r \circ s) = F(1_A) = 1_{F(A)} .$$

For an isomorphism use it twice, for $f^{-1} \circ f$ and for $f \circ f^{-1}$. More generally a functor keeps every equation between composites.

This is why functors are useful. Suppose that $F(A)$ and $F(B)$ are *not* isomorphic. Then neither are $A$ and $B$. And if there is no way $F(A) \to F(B) \to F(A)$ on which nothing happens, then there is no such way $A \to B \to A$. So one may look for a simpler place in which the answer is easy to see.

The other direction is not true. The groups $\mathbb{Z}/4$ and $\mathbb{Z}/2 \times \mathbb{Z}/2$ are not isomorphic, since in the second every element is its own inverse. But their sets of elements are isomorphic.

::drills kept

## Making a group commutative

Let us look at a functor that does more. In a group $G$ let $G'$ be the [derived subgroup][^derived]. The quotient $G^{\mathrm{ab}} = G/G'$ is commutative, and it is the largest commutative quotient: every homomorphism from $G$ to a commutative group sends all $x y x^{-1} y^{-1}$ to the neutral element. So it is the projection $G \to G^{\mathrm{ab}}$, followed by exactly one homomorphism from $G^{\mathrm{ab}}$.

[^derived]: The subgroup generated by all $x y x^{-1} y^{-1}$. It is normal.

:::aloud
$G^{\mathrm{ab}}$ | G ab
:::

:::atom cat.natural.abelianisation | A functor from groups to commutative groups
For each homomorphism $f : G \to H$ there is exactly one homomorphism $f^{\mathrm{ab}} : G^{\mathrm{ab}} \to H^{\mathrm{ab}}$ that sends the class of $x$ to the class of $f(x)$. With $G \mapsto G^{\mathrm{ab}}$ and $f \mapsto f^{\mathrm{ab}}$ one gets a functor.
:::

Go from $G$ to $H$, and then to $H^{\mathrm{ab}}$. The end is commutative, so there is exactly one homomorphism on $G^{\mathrm{ab}}$ that does the same. This is $f^{\mathrm{ab}}$. And "exactly one" does the rest. For $g : H \to K$ the composite $g^{\mathrm{ab}} \circ f^{\mathrm{ab}}$ sends the class of $x$ to the class of $g(f(x))$, and there is only one homomorphism that does this, namely $(g \circ f)^{\mathrm{ab}}$. For the identity it is the same.

::drills commutative

What becomes of $S_3$? All $x y x^{-1} y^{-1}$ have the sign $1$, so they lie in $A_3$, the group of the three rearrangements with sign $1$. And not all of them are the identity, since $S_3$ is not commutative. If a subgroup of $A_3$ contains one of the two elements other than the identity, it contains the other too, which is its inverse. So the derived subgroup is $A_3$. So $S_3^{\mathrm{ab}}$ has two elements, and only the sign is left.

:::atom cat.natural.false-monic | Does a functor keep what is one-to-one?
*"Let $F$ be a functor from groups to groups. If $f$ is one-to-one, then so is $F(f)$."*

This is false. $A_3$ lies in $S_3$, and the inclusion $i$ is one-to-one. $A_3$ is commutative, so $A_3^{\mathrm{ab}}$ still has three elements. But $i^{\mathrm{ab}}$ sends all of them to the neutral element, because $A_3$ is the derived subgroup of $S_3$.
:::

To be one-to-one is not an equation between a few composites. It says something about *all* pairs of elements, or, in the language of arrows, about all arrows into the thing. A functor does not promise to keep this.

:::pause
Is there a homomorphism $r : S_3 \to A_3$ that leaves every element of $A_3$ where it is?
+++
No. It would satisfy $r \circ i = 1$. Then also $r^{\mathrm{ab}} \circ i^{\mathrm{ab}}$ would be the identity of $A_3^{\mathrm{ab}}$, which has three elements. But $i^{\mathrm{ab}}$ sends everything to one element, and from there no way leads back to three.
:::

## Why the centre does not come along

The first idea is to restrict. If $f : G \to H$ is a homomorphism, let it work on the centre of $G$ only. But does it arrive in the centre of $H$? Let $z$ be in the centre of $G$. Then $f(z)$ commutes with every $f(x)$. This is not enough, because $H$ may have elements that are not of the form $f(x)$. The element $-1$ is in the centre of $C$, and the exchange that it becomes is not in the centre of $S_3$.

So this idea fails. Perhaps there is a better one?

:::atom cat.natural.false-centre | Is the centre a functor?
*"With some clever choice for the homomorphisms, there is a functor $F$ from groups to groups for which $F(G)$ is always isomorphic to the centre of $G$."*

This is false.
:::

No choice helps, and you have known the reason since the beginning. There are $s : C \to S_3$ and $r : S_3 \to C$ with $r \circ s = 1$. So $F(r) \circ F(s)$ would be the identity of a group with two elements. But it goes through $F(S_3)$, which has only one.

One way there and back has excluded every choice of maps for the centre. We did not have to look at any of them.

:::write onto proof | When the centre does come along
Take as arrows only the homomorphisms $f : G \to H$ that reach every element of $H$. Show that then the restriction to the centre gives a functor. Why does the argument from above say nothing against it?
+++ hint
Every element of $H$ is now an $f(x)$.
+++
The composite of two such homomorphisms reaches everything again, and the identity does too. So we have a category.

Let $z$ be in the centre of $G$, and let $y$ be in $H$. Then $y = f(x)$ for some $x$, and $f(z) y = f(zx) = f(xz) = y f(z)$. So $f(z)$ is in the centre of $H$, and $f$ gives a homomorphism between the centres. For the identity this is the identity, and for a composite it is the composite, because in each case the values are the same as before.

In the argument from above $s : C \to S_3$ reaches only two of six elements. It is not an arrow here.
:::

There are other obstacles. Perhaps a single arrow has nowhere to go, whatever one chooses. Think of this too.

::drills impossible

::live cat-natural/come-along

## What can be read back

A functor may forget something. How much does it forget about the arrows?

:::atom cat.forget.tests | Faithful and full
Let $F : \mathcal C \to \mathcal D$ be a functor. For any two objects $A$ and $B$ it sends the arrows $A \to B$ to arrows $F(A) \to F(B)$.

$F$ is *faithful* if, for all $A$ and $B$, different arrows $A \to B$ become different arrows. $F$ is *full* if, for all $A$ and $B$, every arrow $F(A) \to F(B)$ comes from an arrow $A \to B$.
:::

The functor that sends a group to the set of its elements is faithful, since a homomorphism is known by its values. But it is not full. Exchange the two elements of $C$. This is a map of the set, and no homomorphism, because $1$ does not go to $1$.

From a faithful functor one can read something back.

:::pause
Let $F$ be faithful, and suppose that $F(f)$ can be [cancelled][^cancelled] on the left. Show that $f$ can be cancelled on the left too.
+++
Let $f \circ g = f \circ h$. Then $F(f) \circ F(g) = F(f) \circ F(h)$. So $F(g) = F(h)$, and since $F$ is faithful, $g = h$.
:::

[^cancelled]: From $f \circ g = f \circ h$ always follows $g = h$. Such an $f$ is called *monic*. [More about it](/read/dev.cat.cancel.iso-criteria.what-decides).

Among sets the maps that are one-to-one are monic. So a homomorphism that is one-to-one is monic among the groups. One does not have to think about groups for this.

::drills back

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A construction comes along if it does something to maps too, and keeps the identities and the composites. Then it is a functor.
- Orders, groups and actions give examples that were there before the word.
- A functor keeps every equation between composites. So it keeps isomorphisms, and ways there and back on which nothing happens.
- To be one-to-one need not be kept. But if $F$ is faithful and $F(f)$ can be cancelled on the left, then so can $f$.
- To show that a construction can never be a functor, look for one well chosen way there and back, or for one arrow that has nowhere to go.
:::

## Problems

:::write subsets proof | Forwards and backwards
For a set $X$ let $P(X)$ be the set of its subsets. A map $f : X \to Y$ can do two things with subsets. It sends $A \subseteq X$ to $f(A) \subseteq Y$, the set of all $f(a)$ with $a$ in $A$. And it sends $B \subseteq Y$ to $f^{-1}(B) \subseteq X$, the set of all $x$ with $f(x)$ in $B$.

Is either of them a functor from sets to sets? What becomes of $g \circ f$, for a map $g : Y \to Z$? And which of the two keeps the intersection of two subsets?
+++ hint
In which direction does the second one go?
+++
For the first, $1(A) = A$ and $(g \circ f)(A) = g(f(A))$. So it is a functor.

The second leads from $P(Y)$ to $P(X)$, against the direction of $f$. The identity does nothing here too. But for $D \subseteq Z$ we have $(g \circ f)^{-1}(D) = f^{-1}(g^{-1}(D))$, since both sides consist of all $x$ with $g(f(x))$ in $D$. So the order of the two steps is exchanged as well. This is no functor in our sense, but it becomes one if one turns all arrows of the first category round.

The second keeps intersections: $f(x)$ lies in $B$ and in $B'$ exactly if $x$ lies in $f^{-1}(B)$ and in $f^{-1}(B')$. The first does not always. If $f$ sends two different elements $a$ and $b$ to the same $y$, then $\lbrace a \rbrace$ and $\lbrace b \rbrace$ have nothing in common, but both go to $\lbrace y \rbrace$. [What goes backwards behaves better](/read/dev.set.maps.there-and-back.questions-at-a-distance).
:::

:::write automorphisms proof | The symmetries do not come along either
For a group $G$ let $\mathrm{Aut}(G)$ be the group of the isomorphisms from $G$ to itself. Show that no functor $F$ from groups to groups has $F(G)$ isomorphic to $\mathrm{Aut}(G)$ for every $G$.

You may use this. Let $V_n$ be the group of the rows of $n$ entries $0$ or $1$, with addition modulo $2$. Then $\mathrm{Aut}(V_2)$ has $6$ elements. And $\mathrm{Aut}(V_3)$ has $168$ elements and is simple: it has no normal subgroups but itself and the one with a single element.
+++ hint
Look for a way from $V_2$ to $V_3$ and back. If $r$ is the way back, what can the kernel of $F(r)$ be?
+++
Let $s : V_2 \to V_3$ add a $0$ at the end, and let $r : V_3 \to V_2$ leave the last entry out. Then $r \circ s = 1$. Suppose that there were such a functor $F$. Then $F(r) \circ F(s)$ would be the identity of a group with $6$ elements. So $F(r)$ reaches all $6$ elements.

The kernel of $F(r)$ is a normal subgroup of $F(V_3)$, which is isomorphic to $\mathrm{Aut}(V_3)$. So it has one element or $168$. In the first case $F(r)$ reaches $168$ elements, in the second case only one. It never reaches exactly $6$.
:::
