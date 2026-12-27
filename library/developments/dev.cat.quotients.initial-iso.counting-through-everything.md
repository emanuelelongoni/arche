---
id: dev.cat.quotients.initial-iso.counting-through-everything
title: What is an end of a category?
status: draft
commission: the reading "what-end-category" of the inquiry "uniqueness" in docs/proposals/levels, lane categories of docs/commissions/first-readings/README.md
checks: dev.cat.quotients.initial-iso.counting-through-everything/checks/
mathematics: dev.cat.quotients.initial-iso.counting-through-everything/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

Give me a place to start and a rule for the next step. Start with Monday, and go to the next day. Or start with $1$, and double. Or start with the pair $(0, 1)$, and make $(b, a + b)$ out of $(a, b)$.

You need not tell me more. I know what comes at the fifth step, or at the hundredth. While I apply your rule again and again, I count: nought, one, two, three. To each number belongs a weekday, or a power of two, or a pair. And I have [no choice][^count]. Nought must go to your start. And if a number goes somewhere, the next number must go to the next place.

[^count]: ![count]
  The numbers above, a start and a rule below, and so on without end. The first arrow is forced, and each one forces the next.

So there is exactly one way from the counting numbers into anything that has a start and a rule. Weekdays do not have this property: after seven steps Monday comes again, and the powers of two never repeat, so no week fits into them. The numbers can be told from all things of this kind that are not mere copies of them, without saying what a number is.

How far does this go? What is known of a thing if one knows only that it has exactly one arrow to everything?

::drills count

:::write guess line
Somebody has invented things to count with, and they also have exactly one way into anything that has a start and a rule. How much may these things differ from our numbers? Guess in one line.
:::

## Two ends

A set $X$ with an element $x$ to start and a map $s : X \to X$ is called here a *system*. An arrow from the system $(X, x, s)$ to the system $(Y, y, t)$ is a map $f$ with $f(x) = y$ and $f(s(z)) = t(f(z))$ for all $z$: the start goes to the start, and a step to a step. This is a [category][^category]. The numbers $0, 1, 2, \dots$ with the start $0$ and the step $n \mapsto n + 1$ sit at one end of it, and look out at everything.

[^category]: Objects and arrows. If $f$ ends where $g$ begins, there is a composite $g \circ f$, first $f$ and then $g$. Brackets do not matter, and each object $A$ has an identity $1_A$. [More about it](/read/dev.cat.products.arrows.one-after-another).

::live cat-quotients/two-systems

:::atom cat.cancel.initial | Initial and terminal objects
An object $I$ of a category is *initial* if for every object $X$ there is exactly one arrow $I \to X$. An object $T$ is *terminal* if for every object $X$ there is exactly one arrow $X \to T$.
:::

We call both of them the *ends* of the category.

Each of the two is the other in the category with all arrows turned round. So we prove things for one of them, and get them for both.

:::pause
Which sets are initial, and which are terminal, among all sets with all maps?
+++
The empty set is initial. There is one map from it to each set, since there is nothing to choose. A set with one element is terminal, since everything must go to this element. There are no others. An initial set has a map to the empty set, and only the empty set has one. A terminal set $T$ receives one map from a set with one element, and such a map is the choice of an element of $T$.
:::

In an order draw one arrow from $a$ to $b$ if $a \le b$, and none otherwise. An initial object is then an element that lies below all others, a least one. A terminal object is a greatest one.

:::atom cat.ends-examples.preorder | Least and greatest
Let $\preccurlyeq$ be a relation on a set such that $a \preccurlyeq a$ always holds, and $a \preccurlyeq b \preccurlyeq c$ gives $a \preccurlyeq c$. In the category with one arrow $a \to b$ if $a \preccurlyeq b$, and none otherwise, $a$ is initial if and only if $a \preccurlyeq x$ for all $x$, and terminal if and only if $x \preccurlyeq a$ for all $x$.
:::

So an end may be missing, as among the integers with $\le$. And there may be several, if $a \preccurlyeq b \preccurlyeq a$ is possible for different $a$ and $b$.

::drills ends

## Only one way

Now to the invented numbers. Let $P$ and $Q$ be two initial objects. There is an arrow $u : P \to Q$, because $P$ is initial, and an arrow $v : Q \to P$, because $Q$ is. Go there and back: $v \circ u$ is an arrow $P \to P$. But $1_P$ is one as well, and there is only one. So $v \circ u = 1_P$, and in the same way $u \circ v = 1_Q$.

:::atom cat.quotients.initial-iso | Two of them are the same, in one way
Let $P$ and $Q$ be initial objects of a category. Then there is exactly one isomorphism from $P$ to $Q$.
:::

If you know [the proof that two products agree](/read/dev.cat.products.comparison.known-by-arrows), you have seen this argument with much more around it.

So whoever invents numbers, with strokes or in base two, and gets things that have exactly one way into every system, has invented ours. More than this: there is only one way to translate the one into the other that respects the start and the steps. Here one need not even agree on a dictionary. For most things that are isomorphic this is not so. [Three cups can be matched with three saucers in six ways](/read/dev.cat.maps.isomorphisms-torsor.which-does-nothing), and none is preferred. An initial object has only one symmetry.

:::pause
And if we know only that $Q$ is isomorphic to an initial object $P$?
+++
Then $Q$ is initial too. Let $j : P \to Q$ be an isomorphism. An arrow $g : Q \to X$ gives the arrow $g \circ j : P \to X$. So $g \circ j = f$, where $f$ is the only arrow $P \to X$, and $g = f \circ j^{-1}$. And this is indeed an arrow $Q \to X$. The initial objects are therefore [all the copies of one of them](/atom/cat.terminal.closed-under-iso), and nothing else.
:::

## An end among the rings

Take [rings][^ring] with their homomorphisms. We write $0$ also for the ring with a single element. A homomorphism from the integers to a ring $R$ sends $1$ to $1_R$. Then $2 = 1 + 1$ goes to $1_R + 1_R$, and $-1$ to $-1_R$, and so on. Again nothing can be chosen.

[^ring]: A set with an addition and a multiplication for which the usual rules hold, and with a $1$. The multiplication need not be commutative. Homomorphisms respect sums, products and $1$.

:::atom cat.ends-examples.algebras | Where rings begin and end
The ring $\mathbb{Z}$ is initial among rings: the only homomorphism to $R$ sends $n$ to $n \cdot 1_R$. A ring is terminal if and only if it has exactly one element.
:::

:::aloud
$n \cdot 1_R$ | n times the one of R
:::

One has to check that $n \mapsto n \cdot 1_R$ respects products. This holds because the product of a sum of $m$ ones and a sum of $n$ ones is a sum of $mn$ ones, by the distributive law. For negative numbers use $(-a)b = a(-b) = -(ab)$.

So the integers can be found among all rings, and nobody has to mention a number. And every ring has been given a map without asking for it. Its [kernel][^kernel] says how the ring counts: in some rings $1 + 1 + \dots + 1$ is never $0$, and in others it is $0$ after $n$ steps, for the first time. That $n$ is the *characteristic* of the ring.

[^kernel]: The integers $n$ with $n \cdot 1_R = 0$. They are the multiples of one of them. If only $0$ is among them, one says that the characteristic is $0$.

The two ends of the rings lie [far apart][^far]. If $1 = 0$ in a ring, the same holds in every ring to which it has an arrow. So from a ring with one element there is no way back to the integers.

[^far]: ![far]
  From $\mathbb{Z}$ one arrow leads to each ring, and from each ring one arrow leads to $0$. No arrow leads from $0$ to a ring with more than one element.

::drills rings

## When the two ends meet

Among groups it is different. A group with one element has exactly one homomorphism to each group $G$, for its only element is the neutral one and must go to the neutral element of $G$. And it receives exactly one from each group.

:::atom cat.terminal.null | Null objects
An object that is both initial and terminal is called a *null object*.
:::

:::atom cat.terminal.trivial-group | The groups with one element
A group is initial among all groups if and only if it has exactly one element, and terminal if and only if it has exactly one element.
:::

What does one gain if both ends meet? [An arrow between any two objects][^zero], without a choice: from $G$ to the null object $O$, and on to $H$. For groups it is the homomorphism that sends everything to the neutral element. It does not matter which null object one takes. If $O'$ is another, go from $G$ to $O$, on to $O'$, and then to $H$. The first two arrows together are the only arrow $G \to O'$, and the last two together are the only arrow $O \to H$. So the ways through $O$ and through $O'$ are the same. With such an arrow one can ask, in the language of arrows, *what an arrow $f$ makes trivial*, and speak of its kernel. Among sets there is in general no such arrow. In a set with two or more elements none is distinguished, and from a non-empty set to the empty one there is no map at all.

[^zero]: ![zero]
  The arrow $G \to O$ is the only one, and so is $O \to H$. The arrow drawn heavily is their composite. There may be others from $G$ to $H$.

If one marks an element in each set, and admits only maps that send the mark to the mark, then the ends meet as well, in the set with only a marked element. So this is decided by [the objects and arrows that one admits](/atom/cat.ends-examples.null-objects).

::drills meeting

## Every good thing is an end

An initial object is a rare thing, one might think, and has little to do with the rest of a category. But one may change the category.

Take all rings $R$ in which an element $r$ has been marked, and those homomorphisms that send the mark to the mark. What is initial here? One needs a ring with an element that satisfies no equation that it does not have to satisfy, and in which everything is made from this element and $1$. These are the polynomials with integer coefficients, with $x$ as the marked element, and the arrow to $(R, r)$ is [the evaluation at $r$](/read/dev.ring.free.universal.what-goes-for-x). So $\mathbb{Z}[x]$ is the integers of another category.

Or take two sets $X$ and $Y$, and let the objects be all sets $S$ with a map to $X$ and a map to $Y$. Admit only those maps $S \to S'$ that respect the maps to $X$ and to $Y$. Terminal among them is [the set of pairs](/read/dev.cat.products.comparison.known-by-arrows) with its two projections.

This is how the theorem on initial objects is used. Someone describes a thing by saying that it has exactly one arrow of a certain kind to every competitor, or from it. We find the category in which these are the arrows. Then the thing is an end of it. So any two things that fit the description are matched by exactly one isomorphism that respects everything that was described, and nobody needs to prove this again. What the theorem does not say is that there *is* such a thing. This needs a proof of its own, and often one gives it by building the thing.

:::pause
Let $n \ge 1$. Find a condition on rings, as weak as you can, such that $\mathbb{Z}/n$ is initial among the rings that satisfy it.
+++
Among the rings in which $n \cdot 1 = 0$. From $\mathbb{Z}$ there is exactly one homomorphism to such a ring $R$, and it sends all multiples of $n$ to $0$. So it depends only on the remainder, and gives a homomorphism $\mathbb{Z}/n \to R$. There is no other, since each element of $\mathbb{Z}/n$ is a sum of ones. The ring $\mathbb{Z}/n$ satisfies the condition itself. And no weaker condition will do: a homomorphism $\mathbb{Z}/n \to R$ sends $n \cdot 1 = 0$ to $n \cdot 1_R$, so $n \cdot 1_R = 0$ in every ring $R$ to which there is one.
:::

::drills change

:::write whole-proof proof | Two beginnings
A category has two initial objects $P$ and $Q$. Prove that there is exactly one arrow from $P$ to $Q$, and that it is an isomorphism. Then say in one sentence what this gives for terminal objects.
+++ hint
How many arrows $P \to P$ are there?
+++
Since $P$ is initial, there is exactly one arrow $u : P \to Q$. Since $Q$ is initial, there is an arrow $v : Q \to P$. Both $v \circ u$ and $1_P$ are arrows $P \to P$, and there is only one. So $v \circ u = 1_P$. In the same way $u \circ v = 1_Q$. So $u$ is an isomorphism.

For terminal objects turn all arrows round: between two of them there is exactly one arrow in each direction, and it is an isomorphism.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- "Exactly one arrow to everything" determines a thing up to one isomorphism.
- To define by recursion is to use that the counting numbers are initial among the things with a start and a rule. If the rule depends on $n$, carry $n$ along: for the factorials start with $(0, 1)$, and let the step be $(n, a) \mapsto (n + 1, (n + 1)a)$. The second entry is $n!$.
- An end depends on the objects and on the arrows that are admitted. If it is missing, look at both.
- When a thing is described by the arrows to its competitors, look for the category in which it is an end.
- That there is an end needs a proof of its own.
:::

## Problems

:::write peano proof | What a beginning of counting must look like
Let $(X, x, s)$ be a set with an element $x$ and a map $s : X \to X$. Suppose that $s$ is one-to-one, that $s$ never takes the value $x$, and that no part of $X$ other than $X$ itself contains $x$ and with each $z$ also $s(z)$. Show that the only arrow from the numbers $0, 1, 2, \dots$ to $(X, x, s)$ is a bijection. Why is $(X, x, s)$ then initial, and why does every initial system have these three properties?
+++ hint
The arrow sends $n$ to $s^n(x)$, that is, $s$ applied $n$ times to $x$. Which part of $X$ does it reach?
+++ hint
If $s^m(x) = s^n(x)$ with $m < n$, undo $s$ as often as you can.
+++
The arrow is $f(n) = s^n(x)$. What it reaches contains $x$, and with $z$ also $s(z)$. So it is all of $X$. Suppose that $s^m(x) = s^n(x)$ with $m < n$. Since $s$ is one-to-one, we may take away $m$ steps on both sides, and $x = s^{n-m}(x)$. But this is a value of $s$, and $x$ is none. So $f$ is one-to-one.

The inverse map sends $x$ to $0$ and steps to steps. So $f$ is an isomorphism, and a copy of an initial object is initial. Conversely, an initial system is a copy of the numbers by exactly one isomorphism. The numbers have the three properties, the third by induction, and an isomorphism carries them over.

These three conditions are named after Giuseppe Peano. The last one is induction. Alone it is not enough: a clock satisfies it too. All three together say exactly that the system is initial, that is, that one can define by recursion on it.
:::

:::write into-the-integers proof | Against the stream
From $\mathbb{Z}$ there is one homomorphism to every ring. How many homomorphisms are there *to* $\mathbb{Z}$ from $\mathbb{Z}/6$, from $\mathbb{Z} \times \mathbb{Z}$, and from $\mathbb{Z}[x]$? All homomorphisms send $1$ to $1$.
+++ hint
In $\mathbb{Z} \times \mathbb{Z}$ the element $u = (1, 0)$ satisfies $u^2 = u$. Where can it go?
+++
*From $\mathbb{Z}/6$ none.* There $1 + 1 + 1 + 1 + 1 + 1 = 0$, and in $\mathbb{Z}$ this would say $6 = 0$.

*From $\mathbb{Z} \times \mathbb{Z}$ two.* Let $g$ be a homomorphism. From $u^2 = u$ one gets $g(u)^2 = g(u)$, so $g(u)$ is $0$ or $1$. Since $(1, 0) + (0, 1)$ is the $1$ of the ring, $g(0, 1) = 1 - g(u)$. And $g(m, n) = m\,g(u) + n\,(1 - g(u))$, which is $m$ or $n$. Both are homomorphisms.

*From $\mathbb{Z}[x]$ one for each integer $k$*, the evaluation at $k$. For $g$ is known as soon as $k = g(x)$ is known.

That there is exactly one arrow *from* an object to every other does not tell how many arrows come in. Here there are none, two, or infinitely many.
:::

:::write graphs proof | The two ends of the graphs
A directed graph has points and arrows, and each arrow has a point at which it begins and one at which it ends. There may be several arrows between two points, and arrows that end where they begin. A map of graphs sends points to points and arrows to arrows, so that beginnings go to beginnings and ends to ends. Which graphs are initial, and which are terminal? Why is a single point without an arrow not terminal?
+++ hint
For each point and each arrow of any graph there must be exactly one possible image.
+++
*Initial* is the empty graph, and no other. From it there is exactly one map to each graph. An initial graph is isomorphic to it, and so has no points.

*Terminal* is a graph with one point and one arrow from this point to itself, and only a graph of this form. All points must go to the point, and all arrows to the arrow. This is a map of graphs, and the only one. Every terminal graph is a copy of it.

To a single point without an arrow there is no map from a graph that has an arrow, for this arrow has no place to go.
:::
