---
id: dev.grp.order.every-set-a-group.some-operation
title: Can every set be made into a group?
status: draft
commission: every-set in docs/proposals/levels/designs/group-laws.yaml
purpose: >-
  For a reader who knows groups and the sizes of infinite sets: how a group structure is carried from one set to
  another, why every set that is not empty can be made into a group with the axiom of choice, and why this axiom
  cannot be avoided.
assumes:
  - {atom: grp.foundations.group, capability: apply}
  - {atom: grp.foundations.translations-are-bijections, capability: apply}
  - {atom: set.size.square, capability: read}
  - {atom: set.size.hartogs, capability: read}
---

Take the set $\lbrace \text{sun}, \text{moon}, \text{star} \rbrace$. Can one define a product on it, so that it is a group?

Number the elements: sun is $0$, moon is $1$, star is $2$. Then add modulo $3$. So moon times moon is star, and moon times star is sun.

:::pause
Do the same with the set of all integers, but so that $5$ is the identity.
+++
Give the number $x$ the label $x - 5$, and add the labels. So $x * y = (x - 5) + (y - 5) + 5 = x + y - 5$. Then $5 * y = y$. The inverse of $x$ is $10 - x$.
:::

What have we done? We had a set, a group, and a bijection between them. Recall that two groups are *isomorphic* if there is a bijection between them that carries products to products.

:::atom grp.foundations.transport-of-structure | Carrying a group to a set
Let $G$ be a group and $f : G \to X$ a bijection. For $x = f(a)$ and $y = f(b)$ put

$$x * y = f(ab) .$$

With this operation $X$ is a group, and it is isomorphic to $G$. The identity is $f(e)$.
:::

There is nothing to check, except that every element of $X$ has exactly one name $f(a)$. Every law of $G$ holds in $X$ because it holds for the names.

So every finite set that is not empty can be made into a group: number its elements and add modulo $n$. The empty set cannot, since a group has an identity. What about an infinite set whose elements nobody can put in a list, such as the set of all sets of real numbers that are not empty?

:::pause
What is needed to make a given infinite set $X$ into a group in this way?
+++
A group with as many elements as $X$: one for which there is a bijection to $X$.
:::

## A monoid is easy

If one asks for less, there is a simple rule for every set. A *monoid* is a set with an associative operation and an identity. Inverses are not asked for.

:::atom grp.foundations.every-nonempty-set-a-monoid | Every set can be a monoid
Let $X$ be a set and $e$ one of its elements. Let $e * y = y$, and let $x * y = x$ if $x \neq e$. Then $X$ is a monoid with the identity $e$.
:::

:::atom grp.foundations.every-nonempty-set-a-monoid.proof-first-factor-that-counts | The first factor that counts
In words: the product of some elements is the first of them that is not $e$, and it is $e$ if there is none. For two factors this is the definition. For three factors $x$, $y$, $z$, both $(x * y) * z$ and $x * (y * z)$ give the first of the three that is not $e$. So the brackets do not matter. And if one puts $e$ before or after $x$, the first factor that counts is still $x$.
:::

This rule makes no difference between small and large sets. But it is far from a group: nothing except $e$ has an inverse. For groups we shall see that there is a price.

## A group made of finite subsets

Is there a construction that makes from any set $X$ a group? There is one, but it gives a group on another set.

Let $X$ be a set, and let $\operatorname{Fin}(X)$ be the set of its finite subsets. For two of them let [$A \triangle B$][^delta] consist of the elements that lie in exactly one of $A$ and $B$.

[^delta]: ![delta]
  Two finite sets $A$ and $B$ of points, each inside its circle. The dark points form $A \triangle B$.

:::pause
Show that $\operatorname{Fin}(X)$ is a group with this operation. What is the identity, and what is the inverse of $A$? For the brackets, ask which elements lie in $(A \triangle B) \triangle C$.
+++
The set $A \triangle B$ is finite. The identity is the empty set. And $A \triangle A$ is empty, so every $A$ is its own inverse.

An element lies in $(A \triangle B) \triangle C$ if it lies in exactly one of $A$ and $B$ and not in $C$, or if it lies in $C$ and in both or neither of $A$ and $B$. So it lies in exactly one of the three sets, or in all three. The same is true for $A \triangle (B \triangle C)$.
:::

For a finite set $X$ with $n$ elements, $\operatorname{Fin}(X)$ has $2^n$ elements. This is too many. But infinite sets behave differently. With the *axiom of choice* it is known that an infinite set $X$ has as many finite subsets as elements: there is a bijection from $\operatorname{Fin}(X)$ to $X$. We use this fact here without proof.

The axiom of choice says: if a family of sets is given, none of them empty, one can choose an element from each of them at once, even if there is no rule for the choice.

:::atom grp.order.every-set-a-group | Groups on every set, and choice
1. With the axiom of choice, every set that is not empty can be made into a group.
2. Conversely, assume the usual axioms of set theory without the axiom of choice. If every set that is not empty can be made into a group, then the axiom of choice holds.
:::

:::atom grp.order.every-set-a-group.proof-finite-subsets-under-symmetric-difference | The first part: borrow a group
If $X$ is finite, number its elements. If $X$ is infinite, take a bijection from $\operatorname{Fin}(X)$ to $X$. As $\operatorname{Fin}(X)$ is a group, this makes $X$ a group.
:::

If $X$ is infinite, every element is its own inverse in this group. The proof does not tell us the product of two given elements, since we do not know the bijection. We know only that there is one.

## Why choice cannot be avoided

The second part is the surprise. How can a group help to choose?

A *well-ordering* of a set is an order in which every subset that is not empty has a least element. The positive integers are well-ordered, the integers are not in their usual order.

:::pause
Suppose that every set has a well-ordering. How does one choose an element from each set of a family?
+++
Take a well-ordering of the union of all the sets. From each set choose the least element. This is a rule, and no further choice is needed.
:::

So it is enough to find a well-ordering for a given set $X$. We use that for every set $X$ there is a well-ordered set $W$ that is too large for $X$: there is no injective map from $W$ to $X$. This is known, and it does not need the axiom of choice.

We may take $X$ and $W$ without common elements. Put them together into one set $Y = X \cup W$. By assumption $Y$ can be made into a group. Forget about $X$ and $W$ what they were, and use only the product.

:::pause
Let $x$ be in $X$. Why can the products $xw$, for $w$ in $W$, not all lie in $X$?
+++
In a group $xw = xw'$ gives $w = w'$. So $w \mapsto xw$ is injective. If all values were in $X$, this would be an injective map from $W$ to $X$. There is none.
:::

So for each $x$ in $X$ there are elements $w$ of $W$ for which [$xw$ is also in $W$][^land]. As $W$ is well-ordered, there is a least such $w$. No choice is needed. Call it $w_x$, and call the product $v_x = xw_x$.

[^land]: ![land]
  Above, some elements of $W$, the least at the left. Multiplication by $x$ sends them to different places below. Not all of them can land in $X$. The first that lands in $W$ is $w_x$, the green point.

:::pause
Show that $x$ is determined by the two elements $w_x$ and $v_x$ of $W$.
+++
In the group $x = v_xw_x^{-1}$.
:::

:::atom grp.order.every-set-a-group.proof-multiply-into-a-well-ordered-part | The second part: read off an order
Send each $x$ in $X$ to the pair $(w_x, v_x)$. Different elements have different pairs.

The pairs of elements of $W$ are well-ordered: compare first the first entries, and if these are equal, the second ones. For in a set of pairs that is not empty, look at the least first entry, and among the pairs with this first entry take the one with the least second entry.

So the elements of $X$ can be ordered by their pairs, and every subset of $X$ that is not empty has a least element. So every set $X$ has a well-ordering, and the axiom of choice follows.
:::

A group on $X$ alone would not have helped. The group on the larger set $Y$ makes it possible to compare $X$ with a set that is already ordered.

The statement is about all sets at once. For a single set the axiom may not be needed. The integers are a group by their usual addition, and the real numbers too. And a set for which we have a list, finite or infinite, borrows its group from numbers.

## What to take with you

- To give a set a structure, look for an object that has the structure and for a bijection. Then nothing remains to be checked.
- If one has to show that something can be chosen, look for an order in which there is always a least element. Then "the least" is a rule.
- To learn something about a set, put it together with another one that is better known, and use a structure on both.
- Ask of a proof of existence whether it tells how to find the thing.

## Problems

The set of the numbers $0, 1, 2, \ldots$ is written $\mathbb{N}$. In the last problem a *choice function* for a family of sets sends each set of the family to one of its elements. For two of the eight families it is known that no proof without the axiom of choice exists. Find the two for which you have no rule.

::problem x.grp.order.zorn-equivalents.02

::problem x.grp.order.zorn-equivalents.05

::problem x.grp.order.zorn-equivalents.04
