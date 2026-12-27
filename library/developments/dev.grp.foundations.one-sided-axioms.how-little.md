---
id: dev.grp.foundations.one-sided-axioms.how-little
title: How little must one assume to have a group?
status: draft
commission: less in docs/proposals/levels/designs/group-laws.yaml
purpose: >-
  For a reader who knows the laws of a group and cancelling: which shorter lists of laws give the same thing, what
  finiteness can replace, and which lists that look just as good do not suffice.
raised: 2026-12-27
assumes:
  - {atom: grp.foundations.group, capability: apply}
  - {atom: grp.foundations.cancellation-left, capability: apply}
  - {atom: grp.foundations.translations-are-bijections, capability: apply}
---

On the set $\lbrace p, q \rbrace$ let $xy = y$ for all $x$ and $y$. So the first factor never matters.

Brackets do not matter, for $(xy)z$ and $x(yz)$ are both $z$. The element $p$ does nothing from the left: $px = x$ for all $x$. And every element has something like an inverse: $xp = p$ for all $x$.

:::pause no
Is this a group?
+++
In a group one can cancel. Here $pp = qp$, but $p \neq q$. One can also say: there is no identity. It would have to do nothing from the right too, but $qp = p$ and $pq = q$, so neither $p$ nor $q$ does.
:::

The laws of a group speak of two sides: $ea = a = ae$ and $ab = e = ba$. In the example one half of each seems to hold. How many of these halves are needed, and which?

:::write guess short | A guess
There are four halves: $ea = a$, $ae = a$, $ba = e$ and $ab = e$. Which choices of two of them would you trust to be enough for a group?
:::

A set with an associative operation is called a *semigroup*. Nothing else is asked, neither an identity nor inverses. We look for conditions under which a semigroup is a group.

An element $e$ with $ex = x$ for all $x$ is called a *left identity*, and one with $xe = x$ for all $x$ a *right identity*. If $ba = e$, then $b$ is a *left inverse* of $a$ with respect to $e$, and $a$ is a *right inverse* of $b$.

## One side is enough

:::atom grp.foundations.one-sided-axioms | Everything from the left
Let $S$ be a semigroup with an element $e$ such that

- $ex = x$ for all $x$ in $S$, and
- for each $a$ in $S$ there is a $b$ in $S$ with $ba = e$.

Then $S$ is a group with the identity $e$.
:::

In a group we would show $ab = e$ from $ba = e$ by multiplying with inverses. But inverses are what we want to have. We may move brackets, put $e$ in front of something or take it away there, and replace $e$ by a product that equals it.

:::pause
Let $ba = e$. We want $ab = e$. The element $b$ also has a left inverse, say $cb = e$. Begin with $ab = e(ab)$ and go on.
+++
We replace $e$ by $cb$ and [move the brackets][^trick]: $e(ab) = (cb)(ab) = c\big((ba)b\big) = c(eb) = cb = e$.
:::

[^trick]: ![trick]
  The four factors $c$, $b$, $a$, $b$. Below they are bracketed as $(cb)(ab)$, which is $e(ab)$. Above as $c(ba)b$, which is $c(eb) = cb$.

:::atom grp.foundations.one-sided-axioms.proof-left-inverse-of-the-left-inverse | The left inverse of the left inverse
We have just seen that $ba = e$ gives $ab = e$. So the left inverse is also a right inverse. It remains to show that $e$ does nothing from the right. For any $a$ take $b$ with $ba = e$. Then

$$ae = a(ba) = (ab)a = ea = a .$$
:::

Exchange left and right everywhere, as in a mirror: the law of brackets remains the same. So the right side is also enough: a semigroup is a group if there is an $e$ with $xe = x$ for all $x$, and for each $a$ a $b$ with $ab = e$.

:::atom grp.foundations.false-left-identity-with-right-inverses | One half from each side
*"If $ex = x$ for all $x$, and for each $a$ there is a $b$ with $ab = e$, then the semigroup is a group."*

This is the example from the beginning, with $e = p$: there $px = x$ for all $x$, and $ap = p$ for each $a$. It is not a group.
:::

In the mirror $xy = x$ refutes the other mixture. So the two halves must be taken from [the same side][^halves]. One can also write down a proof for the mixture that looks quite like the one above. The first problem asks where it breaks.

[^halves]: ![halves]
  An identity from the right or from the left, and inverses from the right or from the left. A dark dot: these two halves suffice. A hollow dot: they do not.

:::recall guess
Compare your choices with the four fields. The two choices that are missing there come next.
:::

Two halves of the same kind do not help either. The positive integers with multiplication have an identity from both sides, but $2$ has no inverse. And on a set with two elements let all products be the same element $e$. The operation is associative, and $ab = e = ba$ for all $a$ and $b$. But $e$ is not an identity.

::live grp-foundations/own-table

::drills one-half-each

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

Now for each $b$ the equation $yb = e$ has a solution, and this is a left inverse. So there are a left identity and left inverses, and $S$ is a group.

Both kinds of equations are needed, and the brackets too:

:::atom grp.foundations.false-one-sided-division | Only one of the equations
*"If $ax = b$ always has a solution, the semigroup is a group."*

In the example from the beginning $x = b$ is always a solution. But $yp = q$ has none, since $yp = p$.
:::

With subtraction of integers both equations have solutions: $a - x = b$ and $y - a = b$ can always be solved. But subtraction is not associative, and the integers with subtraction are not a group.

::drills which-lists

## What finiteness can do

In a group each element can be cancelled: $ax = ay$ gives $x = y$, and $xa = ya$ gives $x = y$. Is this enough for a semigroup to be a group?

:::atom grp.foundations.false-cancellative-semigroup-is-group | Cancelling is not dividing
*"If one can cancel on both sides in a semigroup that is not empty, it is a group."*

The positive integers with addition refute this. From $a + x = a + y$ we get $x = y$. But there is no identity.
:::

To cancel $a$ on the left says that the map $x \mapsto ax$ takes no value twice. To solve $ax = b$ for all $b$ says that it [reaches everything][^shift]. On the other side the same is true for $x \mapsto xa$. In a finite set the first gives the second: if $n$ elements have $n$ different images in a set with $n$ elements, nothing is left out.

:::aloud
$x \mapsto ax$ | x goes to a x
:::

[^shift]: ![shift]
  Above, a map that takes no value twice, from the positive integers to themselves: add $1$. It does not reach $1$, the hollow point. Below, such a map on five elements. It must reach all of them.

:::atom grp.foundations.finite-cancellative-semigroup | Finite, and cancelling on both sides
A finite semigroup that is not empty and in which one can cancel on both sides is a group.
:::

:::atom grp.foundations.finite-cancellative-semigroup.proof-translations-injective-hence-surjective | From cancelling to dividing
For each $a$ the maps $x \mapsto ax$ and $x \mapsto xa$ take no value twice, since one can cancel. As the set is finite, they reach every element. So $ax = b$ and $ya = b$ have solutions for all $a$ and $b$, and the semigroup is a group.
:::

:::atom grp.foundations.false-one-sided-cancellation-suffices | Cancelling on one side
*"A finite semigroup that is not empty and in which $ax = ay$ always gives $x = y$ is a group."*

The example from the beginning refutes this too. There $ax = ay$ says $x = y$. The maps $x \mapsto ax$ change nothing, but each map $x \mapsto xa$ sends [everything to one element][^two].
:::

[^two]: ![two]
  The example $xy = y$. The left picture shows $x \mapsto px$, the right one $x \mapsto xp$. The hollow point is not reached.

::live grp-foundations/own-table show=cancel

But if a finite semigroup has an identity, one side suffices again. A semigroup with an identity is called a *monoid*.

:::atom grp.foundations.finite-cancellative-monoid | With an identity
A finite monoid in which one can cancel on the left is a group.
:::

:::pause
Prove it.
+++
The map $x \mapsto ax$ takes no value twice, so it reaches every element, also $e$. So for each $a$ there is a $b$ with $ab = e$. And $xe = x$ for all $x$. So there are a right identity and right inverses, and this suffices.
:::

::drills where-finite-enters

This explains why the laws are sometimes stated so briefly. Take a finite collection of permutations. For a collection that is not empty it is enough to ask that the product of any two is again in the collection. Permutations can be cancelled, so the rest comes free. For infinite collections it need not. The shifts $n \mapsto n + k$ of the integers with $k \ge 1$ are closed under products, but the identity is not among them. This is one reason why the definition of a group mentions the identity and the inverses.

## What to take with you

- When a list of laws has two halves, ask whether one half gives the other. Then test the lists that take one half from here and one from there, on a set with two elements.
- To find an identity, solve an equation that the identity would have to satisfy for one element. Then show that the solution works for all.
- For a map from a finite set to itself, to take no value twice and to reach everything are the same. If a proof uses this, ask what happens for infinite sets.
- If a proof is to be read in a mirror, exchange left and right everywhere, not only in one place.

:::write whole-proof proof | A proof from memory
A set $S$ has an associative operation and an element $e$ with $ex = x$ for all $x$. For each $a$ in $S$ there is a $b$ in $S$ with $ba = e$. Prove that $S$ is a group.
+++ hint
Let $ba = e$, and let $cb = e$. Write $ab = e(ab)$ and replace $e$.
+++
Let $a$ be in $S$, and take $b$ with $ba = e$ and $c$ with $cb = e$. Then

$$ab = e(ab) = (cb)(ab) = c((ba)b) = c(eb) = cb = e .$$

So $b$ is an inverse of $a$ on both sides, if $e$ is an identity on both sides. This is so, for

$$ae = a(ba) = (ab)a = ea = a .$$

So brackets may be moved, there is an identity, and every element has an inverse.
:::

## Problems

In the problems the operation is sometimes written $x \ast y$ instead of $xy$. A *witness* is an example that shows that a statement is false. The *cancellation laws* say that one can cancel on the left and on the right.

::problem x.grp.foundations.first-consequences.07

::problem x.grp.foundations.first-consequences.13

::problem x.grp.foundations.first-consequences.14
