---
id: dev.top.filters.first-countable.a-lamp-for-every-number
title: What can sequences see?
status: draft
commission: the reading "what-can-sequences-see" of the inquiry "convergence" in docs/proposals/levels, lane topology of docs/commissions/first-readings/README.md
checks: dev.top.filters.first-countable.a-lamp-for-every-number/checks/
mathematics: dev.top.filters.first-countable.a-lamp-for-every-number/mathematics.yaml
raised: 2026-12-28
mathematics-changed: yes
assumes: []
---

Imagine a lamp for every real number. You are asked to switch on [all of them][^lamps]. But you are allowed only pictures in which *countably many* lamps are on, that is, no more than one can put on a list.

[^lamps]: ![lamps]
  A full dot is a lamp that is on. Above, an allowed picture. Below, every lamp is on. The inspector looks only at the lamps with a mark and sees no difference.

An inspector comes to see whether you have done your work. The inspector cannot look at every lamp. They name finitely many, as many as they like, and look at these. That is no problem at all. You show a picture in which exactly these lamps are on, and the inspector leaves content. Whichever lamps an inspector names, you have a picture that they cannot tell from the state in which every lamp is on.

So your pictures come as near to "all on" as can be. Now try to go there step by step. Show a first picture, a second, a third, and so on, so that each single lamp is on from some step on.

It cannot be done. Whatever pictures you choose, all lamps that are ever on can be put on [one list][^union]. The real numbers cannot. So there is a lamp that is off in every one of your pictures.

[^union]: Let the $n$-th picture have the list $a_{n1}, a_{n2}, a_{n3}, \dots$ Go through all these entries along the diagonals, $a_{11}, a_{12}, a_{21}, a_{13}, a_{22}, a_{31}, \dots$, and skip what is missing if a list comes to an end. So countably many lists make one list. That the real numbers cannot be listed is [a theorem of Cantor](/atom/top.trace.interval-uncountable).

You are as near as can be, and there is no way there. How is that possible?

## The space of all pictures

Let us say it with open sets. A picture is a function $x$ that gives each real number $t$ a value $x(t)$, which is $1$ if the lamp $t$ is on and $0$ if it is off. The set $X$ of all pictures is a product, with one coordinate for each lamp. [An open set around a picture][^open] $x$ always contains, for some finite list of lamps, all pictures that agree with $x$ at these lamps. This is [the inspector][^elsewhere].

[^elsewhere]: *For those who know dual spaces.* The same inspector visits [the second dual](/read/dev.lin.dual.second.baskets-and-prices). For each $\Phi$ in it and any finitely many linear functions $f_i$ there is a vector $v$ with $f_i(v) = \Phi(f_i)$ for all of them. But in infinite dimension some $\Phi$ comes from no vector.

[^open]: More exactly: a set $U$ of pictures is open if for each $x$ in $U$ there are finitely many lamps such that every picture that agrees with $x$ at these lamps is in $U$. This is the product topology. [How many coordinates may an open set restrict?](/read/dev.top.built.product-map.all-coordinates)

Let $A$ be the set of all pictures with countably many lamps on, and let $u$ be the picture with all lamps on. We have seen two things.

- Every open set around $u$ contains a picture from $A$. So $u$ [touches][^touch] the set $A$, or in other words, it lies in the closure of $A$.
- No sequence in $A$ converges to $u$. For a sequence of pictures converges if and only if [each lamp][^each] finally stays as it is in the limit.

[^touch]: A point touches a set if every open set around the point contains a point of the set. The *closure* consists of all points that touch it. [Which points does a set touch?](/read/dev.top.nearness.touching.from-outside)

[^each]: A sequence in a product converges if and only if all its coordinates do. A sequence of $0$s and $1$s converges if and only if it is constant from some place on.

The second argument shows even more. If a sequence in $A$ converges to any picture $x$ at all, then only lamps of the one common list can be on in $x$. So $x$ is in $A$ again. Sequences in $A$ never lead out of $A$. But $A$ is not closed.

:::pause
Suppose that there are lamps only for the numbers $1, 2, 3, \dots$, and that only finitely many may be on. Is there a sequence of allowed pictures that converges to "all on"?
+++
Yes. In the $n$-th picture let the lamps $1, 2, \dots, n$ be on. The lamp $k$ is on from the $k$-th step on.
:::

::drills lamps

## Where a sequence is enough

With a lamp for every whole number a sequence is enough. What is the difference? A sequence has a first step, a second step, and so on. It can satisfy a list of inspectors, one after the other. So it will help if there is a *list* of open sets around the point that is good enough: every open set around the point contains one of the list.

Such a list is called [a countable local base][^local]. With lamps for $1, 2, 3, \dots$ it exists. Its $n$-th member is the set of all pictures that agree with the given one at the lamps $1, \dots, n$.

[^local]: *Countable* means that it can be put on a finite or infinite list. A *local base* at $x$ is a family of open sets around $x$ such that every open set around $x$ contains one of them. In a space with a distance the balls with the radii $1, \frac 12, \frac 13, \dots$ around $x$ form one. [What do countable lists buy?](/read/dev.top.base.construct.countable-lists)

In any space the two words that we need are explained by open sets. A sequence [converges](/atom/top.infinity.tail) to $x$ if every open set around $x$ contains all its terms from some place on. A function $f$ is [continuous at](/atom/top.nearness.at-a-point) $x$ if for every open set $W$ around $f(x)$ some open set around $x$ is sent into $W$.

:::atom top.filters.first-countable | Where sequences suffice
Let $X$ be a space in which every point has a countable local base.

1. A point $x$ lies in the closure of a set $A$ if and only if some sequence in $A$ converges to $x$.
2. A function $f$ from $X$ to any space is continuous at $x$ if and only if $f(x_n)$ converges to $f(x)$ for every sequence $(x_n)$ that converges to $x$.
3. A set is closed if and only if it contains every limit of every sequence of its points.
:::

The proof has a single idea, and we shall need it again, so let us take it out and look at it alone. Let $B_1, B_2, \dots$ be a countable local base at $x$. (If it has only finitely many members, repeat the last one.) Make the sets [shrink][^shrink]:

$$V_1 = B_1, \qquad V_2 = B_1 \cap B_2, \qquad V_3 = B_1 \cap B_2 \cap B_3, \quad \dots$$

*Choose a point $x_n$ in each $V_n$, in whatever way. Then the sequence converges to $x$.* For an open set around $x$ contains some $B_k$, so it contains $V_k$, and then all later $V_n$ too. Hence it contains all $x_n$ with $n \ge k$.

[^shrink]: ![shrink]
  Each set lies in the one before. A point is chosen from each, and the points have no choice but to arrive.

::live top-filters/own-choice

Now the three statements are quickly shown.

*Closure.* If $x$ touches $A$, each $V_n$ contains a point of $A$. Choose these points. Conversely, if a sequence in $A$ converges to $x$, then every open set around $x$ contains points of it, and so points of $A$.

*Continuity.* If $f$ is continuous at $x$ and $x_n \to x$, let $W$ be an open set around $f(x)$. Some open set around $x$ is sent into $W$, and it contains all $x_n$ from some place on. Conversely suppose that $f$ is *not* continuous at $x$. Then there is an open set $W$ around $f(x)$ such that no open set around $x$ is sent into $W$. In particular no $V_n$ is. So each $V_n$ contains a point $x_n$ with $f(x_n)$ outside $W$. The $x_n$ converge to $x$, and the $f(x_n)$ do not converge to $f(x)$.

*Closed sets.* A set is closed if and only if it is equal to its closure. By the first statement the closure consists of all limits of sequences in the set.

:::pause
Which half of the second statement holds in every space, with or without countable local bases? And which half of the first?
+++
If $f$ is continuous at $x$, then $f(x_n) \to f(x)$ whenever $x_n \to x$, in every space. And the limit of a sequence in $A$ lies in the closure of $A$, in every space. In both proofs no point had to be chosen. The list is used only for the way back, where a sequence must be *found*.
:::

::drills lists

## A function that deceives every sequence

In the space with a lamp for every real number there is no countable local base at $u$. This follows from the proof of the first statement. It uses the list only at the point $x$ itself, so with a list at $u$ some sequence in $A$ would converge to $u$. It is good to see it directly as well. Suppose that somebody gives you a list $B_1, B_2, \dots$ of open sets around $u$. For each $B_n$ there are finitely many lamps such that $B_n$ contains all pictures in which these are on. All these lamps together can be listed. So there is a lamp $t$ that is not among them. The pictures in which the lamp $t$ is on form an open set around $u$. But it contains none of the $B_n$. For in $B_n$ there is a picture in which only the finitely many lamps for $B_n$ are on, and there the lamp $t$ is off.

::proofs two-proofs

This makes it possible to deceive all sequences at once. Take only the pictures in $A$ and the one picture $u$, as a part $Y$ of $X$. Define a real function $f$ on $Y$ by

$$f(x) = 0 \; \text{ for } x \text{ in } A, \qquad f(u) = 1 .$$

Let $x_n \to x$ in $Y$. If $x$ is in $A$, then only finitely many $x_n$ can be $u$: some lamp is off in $x$, so it is off in $x_n$ from some step on. So $f(x_n) = 0$ from there on, and $f(x_n) \to f(x)$. If $x = u$, then $x_n = u$ from some step on. Otherwise infinitely many $x_n$ would be in $A$, and they would form a sequence in $A$ that converges to $u$. So $f(x_n) = 1$ from some step on.

[Every sequence that one tries][^calculus] says that $f$ is continuous. But every open set around $u$ contains a point of $A$, where $f$ is $0$. So $f$ is not continuous at $u$. It has a jump that no sequence can find.

[^calculus]: In calculus it is a theorem that such a function is continuous. The proof there chooses a point nearer than $\frac 1n$ for each $n$. This is the countable local base at work, though nobody mentions it.

:::note
*Enough, but not necessary.* A space may have a point without a countable local base, and sequences may still see everything there. The star among the problems at the end has such a point. So do not read the theorem backwards.
:::

::drills deceive

What shall we do in the spaces where sequences are blind? The trouble was not the idea of approaching. It was that a sequence has only countably many steps. The inspectors were finite sets of lamps, and there are far too many of these for a list. So let the inspectors themselves be the steps. This leads to nets, and [we have met them][^nets]. Or let us forget the steps altogether, and keep only a record of the sets in which one finally stays. This leads to filters, and to [the next page][^next].

[^next]: [What does a limit remember of a family?](/read/dev.top.filters.filters-suffice.close-enough)

[^nets]: [What replaces sequences when sequences are not enough?](/read/dev.top.net.recover.stages)

:::write whole-proof proof | One point from each set
Let $x$ be a point with a countable local base in a space $X$, and $f$ a function from $X$ to a space $Z$. Without looking back, prove: if $f(x_n) \to f(x)$ for every sequence $x_n \to x$, then $f$ is continuous at $x$. Mark the place where the proof breaks down if there is no countable local base.
+++ hint
Suppose that $f$ is not continuous at $x$, and build a sequence that shows it.
+++ hint
Before you choose points, make the sets of the local base shrink.
+++
Let $B_1, B_2, \dots$ be a local base at $x$, with the last set repeated if there are only finitely many, and let $V_n = B_1 \cap \dots \cap B_n$. Each $V_n$ is an open set around $x$, and $V_{n+1} \subseteq V_n$. Suppose that $f$ is not continuous at $x$. Then there is an open set $W$ around $f(x)$ such that every open set around $x$ contains a point that is not sent into $W$. For each $n$ choose such a point $x_n$ in $V_n$.

The sequence converges to $x$: if $U$ is an open set around $x$, then $B_k \subseteq U$ for some $k$, and for $n \ge k$ we have $x_n \in V_n \subseteq V_k \subseteq B_k \subseteq U$. But no $f(x_n)$ lies in $W$, so $f(x_n)$ does not converge to $f(x)$. This contradicts the assumption.

Without a countable local base one can still choose a point for *each* open set around $x$. But these choices do not form a sequence, and a sequence of some of them need not converge to $x$, because an open set around $x$ need not contain any set of the list.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A sequence can meet a list of demands, one after the other. If there are too many demands for a list, there may be no sequence that meets them all.
- If each point has a countable local base, then sequences find the closure of every set and test every function for continuity.
- The proof: make the sets of the base shrink, and choose one point from each.
- In some other spaces a point can touch a set without being the limit of any sequence in it.
- In every space the limit of a sequence in $A$ lies in the closure of $A$, and a continuous function respects limits of sequences. For the converse of each, a countable local base at the point is enough. Without one, each converse can fail.
:::

## Problems

:::write fan proof | A star with infinitely many arms
Let $S$ be the set of the numbers $0, 1, \frac 12, \frac 13, \dots$, as a part of the line. Take infinitely many copies $S_1, S_2, S_3, \dots$ of it side by side, and glue all the zeros to one point $p$, and nothing else. A set is open if its part in each arm is open in this arm. Show that $p$ has no countable local base. Show that nevertheless each point in the closure of a set $A$ is the limit of a sequence in $A$.
+++ hint
What does an open set around $p$ look like in each arm? Given a list $U_1, U_2, \dots$ of such sets, take away one point from each $U_k$, in the $k$-th arm.
+++ hint
If $p$ touches $A$ and is not in $A$, can every arm have an open set around $0$ without points of $A$?
+++
In one arm each point $\frac 1n$ is open by itself, and an open set around $0$ contains all but finitely many of the $\frac 1n$. So a set $U$ that contains $p$ is open if and only if it contains in each arm all but finitely many of the numbers $\frac 1n$. How many are missing may be different in each arm. Every set without $p$ is open.

Let $U_1, U_2, \dots$ be open sets around $p$. For each $k$ choose a point $x_k \ne p$ of $U_k$ in the $k$-th arm. Let $U$ be the whole space without all $x_k$. In each arm one point is missing, so $U$ is an open set around $p$. It contains no $U_k$, because $x_k$ lies in $U_k$. So the $U_k$ do not form a local base.

Let $x$ lie in the closure of $A$. If $x$ is in $A$, the constant sequence $x, x, \dots$ converges to it. If $x \ne p$, then $\lbrace x \rbrace$ is open, so $x$ is in $A$. Let $x = p$, and let $p$ not be in $A$. If $A$ contained only finitely many points of each arm, then the whole space without $A$ would be an open set around $p$ without a point of $A$. So some arm contains infinitely many points $\frac 1{n_1}, \frac 1{n_2}, \dots$ of $A$ with $n_1 < n_2 < \dots$ These converge to $p$, since every open set around $p$ contains all but finitely many points of this arm.
:::

:::write finitely-many proof | Finitely many lamps
There is a lamp for every real number. Let $F$ be the set of all pictures in which only finitely many lamps are on. Which pictures lie in the closure of $F$? Which pictures are limits of sequences in $F$? And which are limits of sequences of such limits?
+++ hint
For the closure, think of the inspector. For the sequences, collect all lamps that are ever on.
+++
Every picture $x$ lies in the closure. Given finitely many lamps, take the picture in which those of them are on that are on in $x$, and no other lamps. It is in $F$ and agrees with $x$ at the given lamps.

The limits of sequences in $F$ are exactly the pictures in $A$, those with countably many lamps on. If $x_n \to x$ with $x_n$ in $F$, then each lamp that is on in $x$ is on in some $x_n$, and all these lamps can be put on one list. Conversely let the lamps that are on in $x$ be $t_1, t_2, \dots$ Let $t_1, \dots, t_n$ be on in $x_n$, and no others. Then $x_n \to x$. (If only finitely many lamps are on in $x$, then $x$ is in $F$, and a constant sequence will do.)

Limits of sequences in $A$ are in $A$ again. So the second step gives nothing new. Sequences get from the finite to the countable, and there they stay.
:::

:::write dirichlet proof | Limits of limits
Let $X$ be the set of all functions from the real numbers to the real numbers, with the product topology, one coordinate for each real number. So $f_n \to f$ means that $f_n(t) \to f(t)$ for each $t$. Let $C$ be the set of the continuous functions in $X$. Show that every function whatever lies in the closure of $C$. Let $g(t) = 1$ if $t$ is rational, and $g(t) = 0$ if not. Show that for each $m$ the functions $\bigl(\cos(m!\,\pi t)\bigr)^{2n}$ converge for $n \to \infty$, and that their limits converge to $g$ for $m \to \infty$.
+++ hint
How can one find a continuous function with given values at finitely many places?
+++ hint
When is $\cos(m!\,\pi t)$ equal to $1$ or $-1$?
+++
Let $f$ be any function. An open set around $f$ contains, for some finitely many places $t_1, \dots, t_k$, all functions that have the same values there as $f$. There is a continuous function with these values, for example a polynomial. So every open set around $f$ contains a continuous function.

The number $\cos(m!\,\pi t)$ is $1$ or $-1$ if $m!\,t$ is an integer, and otherwise its absolute value is smaller than $1$. So for $n \to \infty$ the powers converge to $g_m(t)$, where $g_m(t) = 1$ if $m!\,t$ is an integer, and $g_m(t) = 0$ if not.

If $t = \frac pq$ with an integer $p$ and a positive integer $q$, then $m!\,t$ is an integer for all $m \ge q$, since $q$ divides $m!$. So $g_m(t) = 1$ from there on. If $t$ is not rational, then $m!\,t$ is never an integer, and $g_m(t) = 0$ for all $m$. So $g_m \to g$.

So $g$ is reached from the continuous functions in two steps. But [no single sequence of continuous functions converges to $g$](/atom/top.most.false-one-limit.witness): the limit of such a sequence is continuous at some point, and $g$ is continuous nowhere. With sequences it can make a difference whether one goes once or twice. With the closure it makes none: the closure of a closure is the closure.
:::
