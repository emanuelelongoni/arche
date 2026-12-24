---
id: dev.grp.foundations.one-sided-axioms.how-little
title: How little must one assume to have a group?
status: draft
commission: less in docs/proposals/levels/designs/group-laws.yaml
purpose: >-
  For a reader who knows the laws of a group and cancelling: which shorter lists of laws give the same thing, what
  finiteness can replace, and which lists that look just as good do not suffice.
assumes:
  - {atom: grp.foundations.group, capability: apply}
  - {atom: grp.foundations.cancellation-left, capability: apply}
  - {atom: grp.foundations.translations-are-bijections, capability: apply}
---

On the set $\lbrace p, q \rbrace$ let $xy = y$ for all $x$ and $y$. So the first factor never matters.

Brackets do not matter, for $(xy)z$ and $x(yz)$ are both $z$. The element $p$ does nothing from the left: $px = x$ for all $x$. And every element has something like an inverse: $xp = p$ for all $x$.

:::pause
Is this a group?
+++
No. In a group one can cancel. Here $pp = qp$, but $p \neq q$. One can also say: there is no identity, for $xp = p$ shows that $p$ does not leave $q$ alone from the right, and $q$ does not leave $p$ alone.
:::

The laws of a group speak of two sides: $ea = a = ae$ and $ab = e = ba$. In the example one half of each seems to hold. How many of these halves are needed, and which?

A set with an associative operation is called a *semigroup*. Nothing else is asked, neither an identity nor inverses. We look for conditions under which a semigroup is a group.

## One side is enough

:::atom grp.foundations.one-sided-axioms | Everything from the left
Let $S$ be a semigroup with an element $e$ such that

- $ex = x$ for all $x$ in $S$, and
- for each $a$ in $S$ there is a $b$ in $S$ with $ba = e$.

Then $S$ is a group with the identity $e$.
:::

In a group we would show $ab = e$ from $ba = e$ by multiplying with inverses. But inverses are what we want to have. All that is allowed is to put $e$ in front of something, and to replace $e$ by a product $ba$.

:::pause
Let $ba = e$. We want $ab = e$. The element $b$ also has a left inverse, say $cb = e$. Begin with $ab = e(ab)$ and go on.
+++
We replace $e$ by $cb$ and move the brackets: $e(ab) = (cb)(ab) = c\big((ba)b\big) = c(eb) = cb = e$.
:::

:::atom grp.foundations.one-sided-axioms.proof-left-inverse-of-the-left-inverse | The left inverse of the left inverse
We have just seen that $ba = e$ gives $ab = e$. So the left inverse is also a right inverse. It remains to show that $e$ does nothing from the right. For any $a$ take $b$ with $ba = e$. Then

$$ae = a(ba) = (ab)a = ea = a .$$
:::

In a mirror one sees that the right side is also enough: a semigroup is a group if there is an $e$ with $xe = x$ for all $x$, and for each $a$ a $b$ with $ab = e$.

:::atom grp.foundations.false-left-identity-with-right-inverses | One half from each side
*"If $ex = x$ for all $x$, and for each $a$ there is a $b$ with $ab = e$, then the semigroup is a group."*

This is the example from the beginning, with $e = p$: there $px = x$ for all $x$, and $ap = p$ for each $a$.
:::

So the two halves must be taken from the same side. One can also write down a proof for the mixture that looks quite like the one above. The first problem asks where it breaks.

## No identity mentioned

One can describe groups without speaking of an identity at all.

:::atom grp.foundations.division-characterisation | A group is where one can divide
Let $S$ be a semigroup that is not empty. It is a group exactly when for all $a$ and $b$ in $S$ the equations

$$ax = b \quad\text{and}\quad ya = b$$

have solutions in $S$.
:::

That a group has this property we know. For the converse we must find an identity.

:::pause
Choose some $a$, and let $e$ be a solution of $ya = a$. So $ea = a$. Why is $eb = b$ for every $b$?
+++
The equation $ax = b$ has a solution $x$. So $eb = e(ax) = (ea)x = ax = b$.
:::

Now for each $b$ the equation $yb = e$ has a solution, and this is a left inverse. So everything is there from the left, and $S$ is a group.

Both kinds of equations are needed, and the brackets too:

:::atom grp.foundations.false-one-sided-division | Only one of the equations
*"If $ax = b$ always has a solution, the semigroup is a group."*

In the example from the beginning $x = b$ always is a solution. But $yp = q$ has none, since $yp = p$.
:::

With subtraction of integers both equations have solutions: $a - x = b$ and $y - a = b$ can always be solved. But subtraction is not associative, and the integers with subtraction are not a group.

## What finiteness can do

In a group each element can be cancelled: $ax = ay$ gives $x = y$, and $xa = ya$ gives $x = y$. Is this enough for a semigroup to be a group?

:::atom grp.foundations.false-cancellative-semigroup-is-group | Cancelling is not dividing
*"If one can cancel on both sides in a semigroup that is not empty, it is a group."*

The positive integers with addition refute this. From $a + x = a + y$ we get $x = y$. But there is no identity.
:::

To cancel says that the map $x \mapsto ax$ takes no value twice. To divide says that it [reaches everything][^shift]. For a finite set these are the same: if $n$ elements have $n$ different images in a set with $n$ elements, nothing is left out.

[^shift]: ![shift]
  Above, a map that takes no value twice, from the positive integers to themselves: add $1$. It does not reach $1$. Below, such a map on five elements. It must reach all of them.

:::atom grp.foundations.finite-cancellative-semigroup | Finite, and cancelling on both sides
A finite semigroup that is not empty and in which one can cancel on both sides is a group.
:::

:::atom grp.foundations.finite-cancellative-semigroup.proof-translations-injective-hence-surjective | From cancelling to dividing
For each $a$ the maps $x \mapsto ax$ and $x \mapsto xa$ take no value twice, since one can cancel. As the set is finite, they reach every element. So $ax = b$ and $ya = b$ have solutions for all $a$ and $b$, and the semigroup is a group.
:::

:::atom grp.foundations.false-one-sided-cancellation-suffices | Cancelling on one side
*"A finite semigroup that is not empty and in which one can cancel on the left is a group."*

The example from the beginning refutes this too. There $ax = ay$ says $x = y$. The maps $x \mapsto ax$ change nothing, but each map $x \mapsto xa$ sends [everything to one element][^two].
:::

[^two]: ![two]
  The example $xy = y$. At the left multiplication by $p$ from the left, at the right multiplication by $p$ from the right.

But if there is an identity, one side suffices again. A semigroup with an identity is called a *monoid*.

:::atom grp.foundations.finite-cancellative-monoid | With an identity
A finite monoid in which one can cancel on the left is a group.
:::

:::pause
Prove it.
+++
The map $x \mapsto ax$ takes no value twice, so it reaches every element, also $e$. So for each $a$ there is a $b$ with $ab = e$. And $xe = x$ for all $x$. So everything is there from the right.
:::

This explains something about history. The first groups to be studied were finite collections of permutations. For a collection that is not empty it was enough to ask that the product of any two be again in the collection. Permutations can be cancelled, so the rest came free. For infinite collections it does not, and so the definition mentions the identity and the inverses.

## What to take with you

- When a list of laws has two halves, ask whether one half gives the other. Then test the lists that take one half from here and one from there, on a set with two elements.
- To find an identity, solve an equation that the identity would have to satisfy for one element. Then show that the solution works for all.
- For a map from a finite set to itself, to take no value twice and to reach everything are the same. If a proof uses this, ask what happens for infinite sets.
- If a proof is to be read in a mirror, exchange left and right everywhere, not only in one place.

## Problems

In the problems a *left identity* is an element $e$ with $ex = x$ for all $x$, a right inverse of $a$ is a $b$ with $ab = e$, and the operation is sometimes written $x \ast y$ instead of $xy$.

::problem x.grp.foundations.first-consequences.07

::problem x.grp.foundations.first-consequences.13

::problem x.grp.foundations.first-consequences.14
