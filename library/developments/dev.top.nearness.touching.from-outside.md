---
id: dev.top.nearness.touching.from-outside
title: Which points does a set touch?
status: draft
commission: the reading "what-a-set-touches" of the inquiry "without-distance" in docs/proposals/levels, lane topology of docs/commissions/first-readings/README.md
checks: dev.top.nearness.touching.from-outside/checks/
mathematics: dev.top.nearness.touching.from-outside/mathematics.yaml
raised: 2027-01-02
mathematics-changed: yes
assumes: []
---

Take all real numbers between $0$ and $2$, without the two ends, and take out $1$ as well. This set $U$ is made of [two open intervals with a slit between them][^thrice], and the slit is only one number wide.

[^thrice]: ![thrice]
  The set $U$, and below it the outside, the outside of the outside, and the outside of that. Strong lines and full points belong to the set, empty points do not.

The number $3$ has nothing to do with $U$: there is an open interval around $3$ without a single number of $U$. Let the *outside* of a set consist of all numbers around which there is such an interval. What is the outside of $U$? All numbers below $0$ and all numbers above $2$ are in it. The number $0$ is not, since every open interval around it reaches into $U$. And $1$ is not either. It doesn't belong to $U$, but $U$ comes close to it from both sides.

Now do the same with this outside. Around which numbers is there an open interval without numbers below $0$ or above $2$? Around all numbers between $0$ and $2$, and $1$ is one of them. The slit has closed. Do it a third time, and you get all numbers below $0$ and above $2$ again. *The third outside is the first.*

:::pause
Does this always happen? Begin with the set that contains only the number $0$, and take the outside three times.
+++
First come all numbers except $0$. Around every number, $0$ too, each open interval contains numbers other than $0$. So the second outside is empty. And around every number there is an interval without a number of the empty set. So the third outside is the whole line.
:::

It doesn't. For a single number, the third outside is the whole line, and the first one has a hole.

::live top-nearness/own-set

:::write third line
For which sets is the third outside the first one again? Guess in one line what decides.
:::

## Touching

The numbers $0$, $1$ and $2$ do not belong to $U$, but they are not outside either. There is a third way for a point to stand to a set, and it needs a word. We say it in any [space][^space]. The *outside* $oA$ of a set $A$ consists of all points that have a neighbourhood without points of $A$. All other points *touch* $A$.

[^space]: A set with certain subsets, called open. A *neighbourhood* of a point $x$ is a set that contains an open set around $x$. A set is *closed* if its complement is open. [Which sets lie all around a point?](/read/dev.top.nearness.axioms.all-around)

:::atom top.nearness.closure-interior | Closure and interior
Let $A$ be a subset of a space $X$. A point $x$ of $X$ *touches* $A$ if every neighbourhood of $x$ contains a point of $A$.

- The *closure* $\overline A$ is the set of all points that touch $A$.
- The *interior* $A^\circ$ is the set of all points of which $A$ is a neighbourhood.
- The *boundary* of $A$ is the set of all points that are in $\overline A$ and not in $A^\circ$.
:::

Each point of $A$ touches $A$, since it lies in all its neighbourhoods itself. So [$A^\circ \subseteq A \subseteq \overline A$][^region]. The closure is what the outside leaves over. The interior is an outside too: $A$ is a neighbourhood of $x$ exactly if $x$ has a neighbourhood without points of the complement of $A$. So the interior of $A$ is the outside of the complement. And the boundary consists of the points that are outside neither $A$ nor its complement.

[^region]: ![region]
  A region with a part of its rim. The interior has none of the rim, the closure has all of it, and the rim is the boundary. The outside, which is also called the *exterior*, begins behind the rim.

Say that one set *misses* another if they have no point in common.

:::pause no
An open set $W$ misses $A$. Can a point of $W$ touch $A$?
+++
No. Let $x$ be in $W$. Since $W$ is open, it is a neighbourhood of $x$, and it contains no point of $A$. So $x$ is outside $A$.
:::

*An open set that misses $A$ also misses everything that touches $A$.* For an open set lies all around each of its points, and so [it keeps $A$ away from all of them][^shield] at once.

[^shield]: ![shield]
  One open set $W$ is the neighbourhood that each of its points needs.

The word "open" is needed. All $x$ with $0 \le x \le 1$ form a set that misses the numbers between $1$ and $2$, and yet it contains $1$, which touches them.

So every open set that misses $A$ lies in $oA$. Conversely, each point of $oA$ has a neighbourhood that misses $A$, and there is an open set around the point in this neighbourhood. So $oA$ is the union of all open sets that miss $A$. In short, *the outside of $A$ is the largest open set that misses $A$.*

Now the closure is the complement of an open set, so it is closed. And let $F$ be any closed set that contains $A$. Its complement is open and misses $A$, so it lies in $oA$. Hence $\overline A \subseteq F$. For the interior, take the complement of $A$ in place of $A$: the largest open set that misses the complement is the largest open set inside $A$.

:::atom top.nearness.touching | The smallest closed set
The closure of $A$ is the smallest closed set that contains $A$. The interior of $A$ is the largest open set that $A$ contains. In particular, $A$ is closed if and only if it contains every point that touches it.
:::

It can happen that nothing at all is outside a set, as for the fractions (the rational numbers) on the line, since every open interval contains one of them. Then the closure is the whole space, and the set is called *dense*.

::drills touch

## Three are one

Let $U$ and $V$ be open sets in any space, and let them miss each other. Then $V$ is an open set that misses $U$, so $V \subseteq oU$. But $U$ is also an open set that misses $V$, so $U \subseteq oV$. And each of the two inclusions says again that the sets miss each other. So for open sets

$$V \subseteq oU \iff U \text{ misses } V \iff U \subseteq oV .$$

*Between open sets, lying outside is mutual.*

The sets $U$ and $oU$ are both open, and they miss each other. Hence $U \subseteq ooU$. The second outside of an open set never loses a point. It may win some, as it won the number $1$.

:::pause
We have $U \subseteq ooU$ for every open set $U$. Why is $oooU = oU$?
+++
A larger set has a smaller outside, for a set that misses the larger one misses the smaller one too. So from $U \subseteq ooU$ follows $oooU \subseteq oU$. And $oU$ is itself an open set. What holds for every open set holds for this one: $oU \subseteq oooU$.
:::

The same inclusion is used twice. For $U$ it says that the second outside contains $U$. A larger set has a smaller outside, so the third outside lies in the first. For the open set $oU$ it says that the third outside contains the first.

> **The third outside.** If $U$ is an open set in a space, then ${oooU = oU}$.

For a set $A$ that is not open we can begin one step later, because $oA$ is open. So $ooooA = ooA$, whatever $A$ is, and from the first outside on at most three different sets come up.

And when is $oooA = oA$? We know $oA \subseteq oooA$ for every $A$. The set $oooA$ is open, and $oA$ is the largest open set that misses $A$. So the two are equal exactly if no point of $A$ is outside $ooA$. That means: *the third outside is the first exactly if every point of $A$ touches the second outside of $A$.* For a single number the second outside is empty, and nothing touches the empty set. For the fractions it is the whole line, so they pass the test, although they aren't an open set.

:::recall third
This was your guess. That the set is open is enough, but it is not necessary. Does your guess allow the fractions?
:::

:::note
*The third answer is the first.* Ask which languages some people all speak, then who speaks all of these, then which languages those people all speak. [There too one inclusion is used from both sides.](/read/dev.alg.closure.from-relation.who-speaks-what) There it holds for any group of people. Here it holds for every open set, but not for every set.
:::

::drills twice

:::write whole-proof proof | The same closure
Let $U$ be an open set in a space. Let $V$ be the interior of the closure of $U$. Prove that $U$ and $V$ have the same closure. Then find an open set $U$ of real numbers for which $V \ne U$.
+++
The interior of a set is the outside of its complement, and the complement of $\overline U$ is $oU$. So $V = ooU$. Since $oV = oooU = oU$, the complements of $oV$ and $oU$ are equal too, and these are the closures of $V$ and $U$.

In the words of closures this reads as follows. The set $U$ is open and lies in $\overline U$, so $U \subseteq V$. And $V$ lies in the closed set $\overline U$. So $\overline U \subseteq \overline V \subseteq \overline U$.

For the second part let $U$ consist of all numbers between $0$ and $2$ except $1$. Its closure is the interval from $0$ to $2$ with its ends, and $V$ is this interval without its ends. It contains $1$.
:::

## How many sets from one?

With the outside alone we get at most four different sets, $A$, $oA$, $ooA$ and $oooA$. Let us allow a second move, the *swap*: $sA$ consists of all points that are not in $A$. Now the closure is $soA$, first the outside and then the swap, and the interior is $osA$. We may make the two moves as often as we like, in any order.

:::write guess line
How many different sets can one get from a single set, if one chooses it well? Guess a number, or "infinitely many".
:::

A row of moves can often be shortened. Read the letters from right to left, as for maps.

- $ss$ does nothing.
- $oso$ does the same as $o$. For $osB$ is the interior of $B$, and $oA$ is open, so it is its own interior.
- $oooo$ does the same as $oo$.

:::pause
Which rows of moves cannot be shortened in this way? Count them, and count the row without any move too.
+++
Between two letters $o$ there can be no $s$, for $ss$ goes away and a single $s$ makes $oso$. So all letters $o$ stand together, and there are at most three of them. There may be one $s$ before them and one behind. That gives $4$ rows with one $o$, $4$ with two and $4$ with three. Without any $o$ there are two rows, the empty one and $s$. Together these are $2 + 3 \cdot 4 = 14$.
:::

What remains is a block of at most three letters $o$, with or without an $s$ at each end. So from $A$ we get only these seven sets and their swaps:

$$\begin{gathered} A, \\ oA, \quad ooA, \quad oooA, \\ osA, \quad oosA, \quad ooosA . \end{gathered}$$

Since the outside is made from closure and swap, and the closure from outside and swap, both pairs of moves give the same sets.

:::atom top.nearness.fourteen | At most fourteen
In any space, closure and complement together make at most fourteen different sets from one set.
:::

Kazimierz Kuratowski proved this [in 1922][^source]. Is there a set of real numbers that really gives fourteen? Then no two of these sets may agree, and it is not easy to keep all of them apart.

[^source]: *Sur l'opération Ā de l'Analysis Situs*, Fundamenta Mathematicae 3, pages 182 to 199. The question is known as *Kuratowski's closure-complement problem*.

::live top-nearness/own-set show=fourteen

:::pause
What must a set of real numbers contain, so that all fourteen sets are different?
+++
Three kinds of pieces are enough, and each one keeps two of the sets apart.

- *A slit.* If $A$ contains all numbers near $1$ but not $1$ itself, then $1$ is in $ooosA$ and not in $osA$.
- *A single number.* If $3$ is in $A$ and no other number near it is, then $3$ is in $oooA$ and not in $oA$.
- *Dust.* If $A$ has only the fractions between $4$ and $5$, then this whole interval is in $ooA$, and nothing of it is in $ooosA$.

So let $A$ consist of the numbers between $0$ and $1$, those between $1$ and $2$, the number $3$, and all fractions $x$ with $4 \le x \le 5$. [All fourteen sets are different][^seven].
:::

[^seven]: ![seven]
  The seven sets that are bounded, all different. The dotted piece has only fractions. The other seven are their swaps, and these are not bounded.

So a single set on the line can reach fourteen. A slit keeps $ooosA$ apart from $osA$, a lone number keeps $oooA$ apart from $oA$, and the fractions of an interval keep $ooA$ apart from $ooosA$.

::drills game

:::recall guess
This was your guess. In a space it is never infinitely many, and one reason is that touching twice brings no more there than touching once. Where it does bring more, there can be infinitely many.
:::

## What makes it a space

What did we use? Write $cA$ for the set of all points that touch $A$. We needed three things: that $A \subseteq cA$, that $A \subseteq B$ gives $cA \subseteq cB$, and that $ccA = cA$. [What we have found about outsides so far follows from these three][^operator].

[^operator]: Call a set open if its swap $F$ has $cF = F$, and let $oA = scA$. Then $oA$ is open by the third property and misses $A$ by the first. If $W$ is open and misses $A$, then $A \subseteq sW$, so $cA \subseteq csW = sW$ by the second, and $W \subseteq oA$. So $oA$ is the largest open set that misses $A$, and nothing else was used.

The third one cannot be left out. Take a strip of [pixels][^pixels], one for each integer, and let a pixel touch a set if it is in the set or next to a pixel of the set. Then $\lbrace 0 \rbrace$ is touched by $-1, 0, 1$, and these are touched by $-2$ and $2$ as well. [Each time two more are added][^spread], and there is no end to the sets that one gets from $\lbrace 0 \rbrace$.

[^pixels]: They were [the first try at a space without distance](/read/dev.top.nearness.axioms.all-around). The set $\lbrace -1, 0, 1 \rbrace$ was to lie all around $0$. It misses $\lbrace 2 \rbrace$, but it contains $1$, which touches $\lbrace 2 \rbrace$.

[^spread]: ![spread]
  Above, $\lbrace 0 \rbrace$ on the strip of pixels grows each time. Below, an interval on the line: the second time adds nothing.

An operation with the three properties is called a *closure operator*, and not every one of them comes from a space. To a set of integers add all integers that one can make from them by sums and differences, and $0$. This has the three properties. But from the multiples of $2$ and the multiples of $3$ together one makes $1 = 3 - 2$, which comes from neither of the two sets alone. Could a point of a space touch a union of two sets, and touch neither of them?

It could not. Let $x$ be outside $A$ and outside $B$. Then $x$ has a neighbourhood that misses $A$ and another one that misses $B$. Their intersection is a neighbourhood of $x$ too, and it misses both. So $x$ is outside $A \cup B$. Since a point that touches $A$ also touches the larger set $A \cup B$, this gives

$$o(A \cup B) = oA \cap oB .$$

For infinitely many sets the intersection of the neighbourhoods may be no neighbourhood any more. On the line $0$ is outside each of the sets $\lbrace 1 \rbrace, \lbrace \tfrac12 \rbrace, \lbrace \tfrac13 \rbrace, \dots$, but it touches their union. For intersections even two sets are too many. What touches $A \cap B$ touches both, but $1$ touches the numbers between $0$ and $1$ and also those between $1$ and $2$, and no number lies in both intervals.

So this rule on unions is what a closure in a space has beyond the three properties, together with the trivial one that nothing touches the empty set. And there is nothing more to ask for.

:::atom top.nearness.kuratowski | Four rules for the closure
In every space, for all sets $A$ and $B$:

1. $\overline{\varnothing} = \varnothing$;
2. $A \subseteq \overline A$;
3. the closure of $\overline A$ is $\overline A$;
4. $\overline{A \cup B} = \overline A \cup \overline B$.

Conversely, let $c$ be any operation on the subsets of a set $X$ with these four properties. Then there is exactly one topology on $X$ in which $c(A)$ is the closure of $A$ for every $A$.
:::

That a larger set has a larger closure need not be said, for it [follows from the fourth rule][^monotone]. For the converse, call a set $F$ closed if $c(F) = F$. We check that the complements of these sets are the open sets of a space.

[^monotone]: If $A \subseteq B$, then $B = A \cup B$, so $c(B) = c(A) \cup c(B)$, and this contains $c(A)$.

- *Any intersection of closed sets is closed.* Let $D$ be the intersection of closed sets $F_i$. Then $c(D) \subseteq c(F_i) = F_i$ for each $i$, so $c(D) \subseteq D$. By the second rule $D \subseteq c(D)$.
- *The union of two closed sets is closed*, by the fourth rule. The empty set is closed by the first one, and $X$ because $X \subseteq c(X)$.

In this space $c(A)$ is closed, by the third rule, and it contains $A$. If $F$ is closed and contains $A$, then $c(A) \subseteq c(F) = F$. So $c(A)$ is the smallest closed set that contains $A$, and that is the closure. There is no other such topology, for the closure tells which sets are closed.

*So one can begin with touching, and say what a space is without the word "open".* Kuratowski did so in the paper of 1922.

::drills closures

## What a continuous map keeps

If spaces can be described by touching, so should the maps between them that matter. A map $f : X \to Y$ is [continuous][^continuous] if for every open set $V$ of $Y$ the points that $f$ sends into $V$ form an open set. Let $A$ be a set in $X$, and let $f(A)$ be the set of all values $f(a)$ with $a$ in $A$.

[^continuous]: For spaces with a distance this says the same as the definition with $\varepsilon$ and $\delta$. [Why this is so](/read/dev.top.limits.continuity.open-sets-only).

Suppose that $f$ is continuous and that $f(x)$ is outside $f(A)$. Then some open set $V$ around $f(x)$ misses $f(A)$. The points sent into $V$ form an open set. It contains $x$, and it misses $A$. So $x$ is outside $A$. In other words, [if $x$ touches $A$, then $f(x)$ touches $f(A)$][^torn].

[^torn]: ![torn]
  This map is not continuous. The point $x$ touches the piece $A$ to its left. After the jump $f(x)$ does not touch $f(A)$.

:::atom top.nearness.continuous-closure | Continuous maps preserve touching
A map $f : X \to Y$ between spaces is continuous if and only if the following holds for every point $x$ and every subset $A$ of $X$: if $x$ touches $A$, then $f(x)$ touches $f(A)$.
:::

:::pause
For the converse, suppose that $f$ keeps touching in this sense, and let $V$ be an open set of $Y$. We want to show that the points sent into $V$ form an open set. To which set $A$ should one apply the assumption?
+++
To the set $A$ of all points that are *not* sent into $V$. Then $V$ misses $f(A)$.
:::

Let $A$ consist of all points that are not sent into $V$, and let $x$ be a point that is. Then $V$ is an open set around $f(x)$ that misses $f(A)$, so $f(x)$ does not touch $f(A)$. By assumption $x$ does not touch $A$. So $x$ has a neighbourhood without points of $A$, and that means that all its points are sent into $V$. The set of the points sent into $V$ is a neighbourhood of each of its points, so it is open.

::drills torn

Touching also says how much one has to know of a continuous map. Let $f$ and $g$ be continuous maps from a space $X$ to the real line, and let them agree at all points of a dense set $D$. Suppose that they differ at some point $x$, say $f(x) < g(x)$. Take a number $t$ between the two values. [Around $x$ there is an open set][^between] on which $f$ stays below $t$, and one on which $g$ stays above $t$. Their intersection is an open set around $x$, and $D$ is dense, so there is a point $d$ of $D$ in it. Then $f(d) < t < g(d)$. But $f$ and $g$ agree at $d$.

[^between]: ![between]
  Near $x$ the one function is below $t$ and the other above it. So they can't agree at any point there, and every open set around $x$ contains points of $D$.

*So a continuous map to the real line is known everywhere as soon as it is known on a dense set.*

:::pause
A continuous function $f$ on the real line has the property $f(x + y) = f(x) + f(y)$ for all $x$ and $y$, and $f(1) = 5$. What is $f(\sqrt2)$?
+++
From the rule $f(0) = 0$ and $f(-x) = -f(x)$, and $f$ of a sum of $n$ equal numbers is $n$ times the value of one of them. So $n f(\tfrac mn) = f(m) = 5m$, and $f(q) = 5q$ for every fraction $q$. The function $5x$ is continuous too, and it agrees with $f$ on a dense set. So $f(x) = 5x$ for all $x$, and $f(\sqrt2) = 5\sqrt2$.
:::

One value and a rule on sums [determine the whole function][^additive], because every number touches the set of the fractions.

[^additive]: It is enough that $f$ is continuous at one point. [What happens without any continuity](/read/dev.ana.cont.continuous-at-irrationals.marks-everywhere).

## Three noes

You can measure an unknown number $x$ as exactly as you like, but never without an error. So a measurement gives an open interval in which $x$ lies. Let a statement about $x$ be such that, whenever it is true, a good enough measurement shows it. [Then the numbers for which it is true form an open set $U$.][^confirm] "$x$ is greater than $0$" is of this kind.

[^confirm]: Every $x$ in $U$ has an open interval around it that lies in $U$. [Which properties can be confirmed by measuring?](/read/dev.top.sierpinski.restore.two-point-maps)

When does a measurement show that the statement is *false*? When the interval around $x$ contains no number of $U$. This is possible for the numbers in $oU$. So let $oU$ stand for "no". Two noes are not always a yes. The statement "$x$ is not $1$" can never be refuted, because every open interval contains numbers other than $1$. So its "no" is the empty set, and its "no, no" is the whole line, with the number $1$, for which the statement is false.

Here "no, no" goes wrong at one number only. Can it go wrong at more? Write all fractions between $0$ and $1$ in a row, $\tfrac12, \tfrac13, \tfrac23, \tfrac14, \tfrac34$ and so on, with growing denominators. Put an open interval of length $\tfrac1{2000}$ around the first one, an interval of length $\tfrac1{4000}$ around the second, and go on like this, each time with half the length. All the lengths together make $\tfrac1{1000}$. Now a number $x$ between $0$ and $1$ is chosen at random, with the same chance for any two parts of the same length, and somebody says: "It lies in one of these intervals." If this is true, a good enough measurement shows it.

:::pause
You bet against it. How good is your bet? And if you have won, which measurement shows it?
+++
The chance that $x$ lies in one of the intervals is at most the sum of their lengths, and that is $\tfrac1{1000}$. So you win with a chance of at least $\tfrac{999}{1000}$. To show it, a measurement must leave no number of these intervals possible. But each open interval around $x$ contains fractions between $0$ and $1$, and each of these lies in its own interval. So there is no such measurement.
:::

*You will hardly ever lose this bet, and no measurement will ever show that you have won.* The intervals cover at most a thousandth of the way from $0$ to $1$, but every measurement leaves some fraction possible, and each fraction has its interval. If you lose, a measurement can show it. So between $0$ and $1$ [the "no" is empty, and "no, no" is everything][^bet]. There "no, no" goes wrong at every number that lies in none of the intervals.

[^bet]: ![bet]
  The set $U$ of the bet and its three outsides, among the numbers between $0$ and $1$. Here the lengths make $\tfrac1{10}$ together and not $\tfrac1{1000}$, or one would see nothing. Most of the intervals are too short for the eye even so.

*But three noes are always one no.* This is $oooU = oU$.

[Nor must the answer be yes or no.][^silent] For "$x$ is greater than $0$" it is yes if $x > 0$ and no if $x < 0$, but at $0$ no measurement will ever decide. Can at least a measurement show that there is no answer?

[^silent]: ![silent]
  Two measurements that decide whether $x > 0$, and one around $0$ that leaves it open. Each smaller one around $0$ will do the same.

:::pause
For an open set $U$, which points are outside $U \cup oU$?
+++
None. By the rule for unions $o(U \cup oU) = oU \cap ooU$, and a set misses its outside.
:::

So $U \cup oU$ need not be everything, and yet nothing is ever outside it, because $oU$ and its outside miss each other. "Yes or no" is a statement that may fail to be shown but can never be refuted.

There is a logic that reasons in this way, in which only what has been shown counts as true. It is called *intuitionistic*. Its founder L. E. J. Brouwer proved in the 1920s that "absurdity of absurdity of absurdity is equivalent to absurdity" [(as quoted in the Stanford Encyclopedia)][^brouwer]. The open sets of the line [obey its laws](/atom/logic.typed.heyting), with the outside for "not". So the slit at the beginning has shown more than a picture: whoever allows only what can be confirmed has to do without the step from "not not" to "yes".

[^brouwer]: Joan Moschovakis, [Intuitionistic Logic](https://plato.stanford.edu/entries/logic-intuitionistic/).

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To find a closure, go through the points that are not in the set. For each one ask for an open set around it that misses the set.
- One open set speaks for all its points at once. A neighbourhood that is not open may speak for a single one.
- If you have proved something for all sets of a kind, apply it also to the sets that you have just made.
- If operations can be repeated for ever, look for rules that shorten a row of them, before you look for examples.
- Two open sets around a point have an open intersection. That is why two things that hold near a point hold together near it. With infinitely many things, look again.
- To show that a map is not continuous, find a point and a set that it tears apart.
:::

## Problems

:::write finite proof | On a finite set, points are enough
Let $X$ be a space with finitely many points. Somebody has written down, for any two points $x$ and $y$, whether $x$ touches the set $\lbrace y \rbrace$. Show that this list determines all open sets. Does such a list determine the open sets of a space with infinitely many points?
+++
Every set $A \subseteq X$ is finite, so it is a union of finitely many sets $\lbrace a \rbrace$. By the rule for the union of two sets, used again and again, the closure of $A$ is the union of the closures of these sets. So a point $x$ touches $A$ exactly if $x$ touches $\lbrace a \rbrace$ for some $a$ in $A$. (For $A = \varnothing$ there is no such $x$ and no such $a$.) The list tells this. So it tells which sets contain all points that touch them, that is, which sets are closed, and the open sets are their complements.

With infinitely many points it doesn't. On the line $x$ touches $\lbrace y \rbrace$ only if $x = y$, because there is an open interval around $x$ without $y$. The same list belongs to the space of all real numbers in which every set is open. The proof breaks where the union becomes infinite: $0$ touches the set of all numbers $\tfrac1n$, and none of the sets $\lbrace \tfrac1n \rbrace$.
:::

:::write two-dense proof | Two dense sets
Two sets are dense in the same space. Is their intersection dense? If it need not be, find a condition under which it is.
+++
It need not be. On the line the fractions are dense, and so are the numbers that are not fractions. Their intersection is empty.

It is enough that *one* of the two is open. A set is dense if and only if each open set that is not empty contains a point of it: if an open set $W$ with a point $x$ misses the set, then $x$ is outside. Now let $D$ and $G$ be dense, and let $G$ be open. Let $W$ be open and not empty. Then $W \cap G$ is open, and it is not empty, because $G$ is dense. So it contains a point of $D$, because $D$ is dense. This point lies in $W$ and in $D \cap G$. So $D \cap G$ is dense.

If one repeats this, finitely many dense open sets have a dense intersection, in every space. For infinitely many open sets the argument ends, and it needs more than a space. [Can countably many thin sets fill the plane?](/read/dev.top.most.baire.keep-some-room)
:::

:::write agree proof | Another target
Two continuous maps from a space $X$ to the real line that agree on a dense set are equal. Is this still true if the real line is replaced by any other space $Y$?
+++
No. One should look for a space $Y$ in which two points cannot be kept apart, because the proof has kept $f(x)$ and $g(x)$ apart by the number $t$. One such space is $Y = \lbrace 0, 1 \rbrace$ with the open sets $\varnothing$, $\lbrace 1 \rbrace$ and $Y$. A map from the line to $Y$ is continuous if the numbers sent to $1$ form an open set. Let $f$ be $1$ everywhere, and let $g$ be $1$ everywhere except at $0$, where it is $0$. Both are continuous, and they agree on the dense set of all numbers other than $0$. But they are not equal.

The proof works for each $Y$ in which any two different points lie in two open sets that miss each other. Suppose that $f(x) \ne g(x)$, and let $f(x) \in V$ and $g(x) \in W$ with such $V$ and $W$. The points that $f$ sends into $V$ form an open set, and so do those that $g$ sends into $W$. The intersection of the two is an open set around $x$. It contains a point $d$ of the dense set, and $f(d) = g(d)$ would be in $V$ and in $W$. Spaces of this kind are called *Hausdorff spaces*.
:::

:::write subgroup proof | The closure of a subgroup
A set $H$ of real numbers contains $0$, with $x$ also $-x$, and with $x$ and $y$ also $x + y$. Show that its closure has the same three properties. For this use no intervals, but only that for each number $a$ the maps $x \mapsto x + a$ and $x \mapsto -x$ are continuous. For the second question intervals are allowed: suppose that $H$ contains positive numbers as small as you like. What is its closure now?
+++
The closure $\overline H$ contains $H$, so it contains $0$. Let $x$ touch $H$. The map $t \mapsto -t$ is continuous, so $-x$ touches the set of all $-h$ with $h \in H$, and this set is $H$.

For sums one would like to add two points of the closure at once, but only one of them may move. So one goes in two steps. Let $h \in H$. The map $t \mapsto t + h$ is continuous and sends $H$ into $H$. So for each $x$ in $\overline H$ also $x + h$ is in $\overline H$. Now fix $x$ in $\overline H$. We have just seen that the map $t \mapsto x + t$ sends $H$ into $\overline H$. If $y$ touches $H$, then $x + y$ touches a subset of $\overline H$. So it touches $\overline H$, and since $\overline H$ is closed, $x + y$ lies in it.

No interval was used. So the same proof works for every group that is also a space, if taking inverses is continuous and so are the products with a fixed element, from the left and from the right.

If $H$ contains positive numbers as small as you like, its closure is the whole line. Take any open interval, and let $h$ be a positive number in $H$ that is smaller than the length of the interval. All integer multiples of $h$ are in $H$, and they follow each other in steps of $h$, so one of them lies in the interval. So every open interval contains a number of $H$.
:::

:::write boundary proof | The boundary of a boundary
The boundary of the set of all fractions is the whole line, and the boundary of the whole line is empty. In this way a set can change each time. Begin with any subset of any space, and take the boundary again and again. After how many steps does nothing new come any more?
+++
After two. For every set $A$ the third boundary is equal to the second. And two steps can be needed, as the fractions show.

Write $\partial A$ for the boundary of $A$. It consists of the points that are outside neither $A$ nor its complement, so it is the intersection of two closed sets, and it is closed. So from the first step on we have a closed set $F$. Then $\partial F$ consists of the points of $F$ that are not in the interior of $F$. Can $G = \partial F$ contain an open set that is not empty? Such a set would lie in $F$, so in the interior of $F$, and no point of $G$ is there. So the interior of $G$ is empty. Since $G$ is closed, $\partial G$ consists of all points of $G$ that are not in the interior of $G$, and that is all of $G$. So $\partial(\partial F) = \partial F$ for every closed set $F$. Take $F = \partial A$.

This is again a case in which something holds for sets of one kind, here the closed ones, and the first step already makes such a set.
:::

:::write generated proof | Another game with a swap
Let $G$ be a group. For a subset $A$ let $cA$ be the smallest subgroup of $G$ that contains $A$, and let $sA$ be the set of all elements of $G$ that are not in $A$. Begin with one subset and use $c$ and $s$ as often as you like, in any order. What is the greatest number of different sets that one can get, over all groups and all subsets?
+++
It is $8$. The operation $c$ is a closure operator, so there are at most $14$. First one would look for a subset that reaches this number, as on the line, with a hole, a single element and so on. But in each example the sets $G$ and $\varnothing$ come up after a few steps, and then little can follow. So one asks why $c$ so often gives all of $G$.

Let $H$ be a subgroup of $G$ and $H \ne G$. *Then the elements outside $H$ generate $G$.* For take $g$ outside $H$. If $h$ is in $H$, then $hg$ is outside $H$ too, and $h = (hg)g^{-1}$.

Now let $H = cA \ne G$. All elements that are not in $H$ are in $sA$, so $c(sA) = G$, and also $c(sH) = G$. So we have $A$, $sA$, $H$, $sH$, $G$ and $\varnothing$. The smallest subgroup that contains $\varnothing$ is $\lbrace e \rbrace$, and the complement of $\lbrace e \rbrace$ generates $G$, since $\lbrace e \rbrace \ne G$. This adds $\lbrace e \rbrace$ and $s\lbrace e \rbrace$, and nothing more can come. These are at most $8$ sets.

If $c(sA) \ne G$, the same holds with $sA$ in place of $A$. And if both $cA$ and $c(sA)$ are $G$, there are only $A$, $sA$, $G$, $\varnothing$, $\lbrace e \rbrace$ and $s\lbrace e \rbrace$. (If $G$ has only the element $e$, there are two sets.)

Eight is reached by the remainders $0, 1, 2, 3$ with addition modulo $4$ and $A = \lbrace 2 \rbrace$. The sets are $\lbrace 2 \rbrace$, $\lbrace 0, 1, 3 \rbrace$, $\lbrace 0, 2 \rbrace$, $\lbrace 1, 3 \rbrace$, $G$, $\varnothing$, $\lbrace 0 \rbrace$ and $\lbrace 1, 2, 3 \rbrace$.
:::
