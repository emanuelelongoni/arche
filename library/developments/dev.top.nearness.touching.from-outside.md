---
id: dev.top.nearness.touching.from-outside
title: Which points does a set touch?
status: draft
commission: the reading "what-a-set-touches" of the inquiry "without-distance" in docs/proposals/levels, lane topology of docs/commissions/first-readings/README.md
checks: dev.top.nearness.touching.from-outside/checks/
mathematics: dev.top.nearness.touching.from-outside/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Here is a game for one player. Take any set $A$ of real numbers. There are two moves.

- *Add* all numbers that touch the set. A number $x$ *touches* a set if every open interval with $x$ inside contains a number of the set.
- *Swap*: take the complement, that is, all real numbers that are not in the set.

Begin with the numbers between $0$ and $1$, without $0$ and $1$. Adding gives $0$ and $1$ as well. Swapping gives all numbers less than $0$ or greater than $1$. Adding puts $0$ and $1$ in again. And so it goes on. How many different sets come up?

[^game]: ![game]
  Dark lines are in the set. A full point belongs to it, an empty one does not. The fourth set is the complement of the first, so the next move leads back to the beginning.

:::pause
Count them, and do not forget that one may also begin with a swap.
+++
[There are four][^game]: the interval without its ends, the interval with its ends, and their two complements. If we begin with a swap, we get the fourth set at once. Adding does not change it, and swapping leads back. So nothing new comes up.
:::

This was a simple set. One can begin with a much wilder one, made of points and dust and intervals with holes. Surely the game can then go on for a long time.

:::write guess line
How many different sets can one get from a single set, if one chooses it well? Guess a number, or "infinitely many".
:::

## Touching

A number that is in $A$ touches $A$, for it lies itself in every interval around it. The number $0$ touches the set of the numbers $1, \tfrac12, \tfrac13, \dots$ too, from outside so to speak. In a [space][^space] we say the same with neighbourhoods.

[^space]: A set with certain subsets, called open. A *neighbourhood* of a point $x$ is a set that contains an open set around $x$. A set is *closed* if its complement is open. [Which sets lie all around a point?](/read/dev.top.nearness.axioms.all-around)

:::atom top.nearness.closure-interior | Closure and interior
Let $A$ be a subset of a space $X$. A point $x$ of $X$ *touches* $A$ if every neighbourhood of $x$ contains a point of $A$.

- The *closure* $\overline A$ is the set of all points that touch $A$.
- The *interior* $A^\circ$ is the set of all points of which $A$ is a neighbourhood.
- The *boundary* of $A$ is the set of all points that are in $\overline A$ and not in $A^\circ$.
:::

So [$A^\circ \subseteq A \subseteq \overline A$][^region], and the boundary is what lies between the smallest and the largest of the three. A point is on the boundary if every neighbourhood of it contains a point of $A$ and a point that is not in $A$.

:::aloud
$\overline A$ | the closure of A, or A bar
$A^\circ$ | the interior of A
$\varnothing$ | the empty set
:::

[^region]: ![region]
  A region with a part of its rim. The interior has none of the rim, the closure has all of it, and the rim is the boundary.

When does $x$ not touch $A$? If some neighbourhood of $x$ contains no point of $A$. Then this neighbourhood lies in the complement of $A$, so the complement is a neighbourhood of $x$. Conversely, if the complement is a neighbourhood of $x$, it is one without points of $A$. In short:

$$\begin{aligned} &x \text{ does not touch } A \\ \iff\; &x \text{ is in the interior of the complement of } A \end{aligned}$$

First, an interior is always open. For if $A$ contains an open set around $x$, then $A$ is a neighbourhood of every point of this open set. So $A^\circ$ is the union of all open sets in $A$, and it is the largest of them. By the little sentence above, the complement of $\overline A$ is an interior. So $\overline A$ is always closed. And let $F$ be any closed set that contains $A$. Its complement is open and contains no point of $A$, so no point outside $F$ touches $A$. That means $\overline A \subseteq F$.

:::atom top.nearness.touching | The smallest closed set
The closure of $A$ is the smallest closed set that contains $A$. The interior of $A$ is the largest open set that $A$ contains. In particular, $A$ is closed if and only if it contains every point that touches it.
:::

::live top-nearness/own-set

::drills touch

## Rules once more

In a space one can say which points touch a set. Can one also begin with the touching, and get the space from it? That worked with neighbourhoods. There were [four rules][^four], and the pixels broke the last one.

[^four]: A set was around a pixel if it contained the pixel and the two next to it. Three rules held. The fourth said that a neighbourhood of $x$ is also a neighbourhood of all points close enough to $x$.

Let us ask the pixels again. A pixel touches a set of pixels if it is in the set or next to a pixel of the set. So $\lbrace 0 \rbrace$ is touched by $-1, 0, 1$. And the set of these three is touched by $-2$ and $2$ as well. Here [whoever adds twice gets more][^spread] than whoever adds once.

[^spread]: ![spread]
  On the strip of pixels the set $\lbrace 0 \rbrace$ grows each time. On the line the second time adds nothing.

In a space this cannot happen: $\overline A$ is closed, so it contains all points that touch it. And no point touches the empty set. The other rules are quickly found too.

:::atom top.nearness.kuratowski | Four rules for the closure
In every space, for all sets $A$ and $B$:

1. $\overline{\varnothing} = \varnothing$;
2. $A \subseteq \overline A$;
3. the closure of $\overline A$ is $\overline A$;
4. $\overline{A \cup B} = \overline A \cup \overline B$.

Conversely, let $c$ be any operation on the subsets of a set $X$ with these four properties. Then there is exactly one topology on $X$ in which $c(A)$ is the closure of $A$ for every $A$.
:::

The fourth rule needs a thought. A point that touches $A$ also touches the larger set $A \cup B$. Conversely, let $x$ touch neither $A$ nor $B$. Then $x$ has one neighbourhood without points of $A$ and another one without points of $B$. [Their intersection][^both] is a neighbourhood with neither. So $x$ does not touch $A \cup B$.

[^both]: Here one uses that two neighbourhoods have an intersection that is a neighbourhood. For infinitely many sets the argument breaks, and the rule can fail. On the line each set $\lbrace \tfrac1n \rbrace$ is touched only by its own point. But their union is touched by $0$.

For the converse, call a set $F$ closed if $c(F) = F$. Does this give a topology? From the rule for unions we first see that [$c$ respects inclusion][^monotone]. Now let $D$ be the intersection of closed sets $F_i$. Then $c(D) \subseteq c(F_i) = F_i$ for each $i$, so $c(D) \subseteq D$. Since always $D \subseteq c(D)$, they are equal, and intersections of closed sets are closed. The union of two closed sets is closed by the rule for unions, the empty set by the first rule, and the whole because $c$ takes nothing away. The complements are the open sets of a topology.

[^monotone]: If $A \subseteq B$, then $B = A \cup B$, so $c(B) = c(A) \cup c(B)$, and this contains $c(A)$.

In this topology $c(A)$ is closed, since doing it twice adds nothing, and it contains $A$. If $F$ is closed and contains $A$, then $c(A) \subseteq c(F) = F$. So $c(A)$ is the smallest closed set that contains $A$, and that is the closure. There is no other such topology, for the closure tells which sets are closed: those with $c(F) = F$.

::drills closures

:::pause yes
Must every point that touches $A \cap B$ touch $A$ and touch $B$?
+++
Yes, for $A \cap B$ is contained in both. But the converse is false. The numbers between $0$ and $1$ and the numbers between $1$ and $2$ are both touched by $1$, and their intersection is empty. Two sets may be touched at the same place from different sides.
:::

:::pause no
In a set with a distance, take the points at a distance *less than* $1$ from $x$. Is the closure of this set always the set of all points at a distance *at most* $1$ from $x$?
+++
On the line and in the plane it is. But take the integers with the usual distance. Only $0$ itself is at a distance less than $1$ from $0$, and the set $\lbrace 0 \rbrace$ is closed. At a distance of at most $1$ there are three integers. A point at the distance $1$ touches the ball only if points of the ball come as near to it as one likes.
:::

:::note
*You have met such operations before.* A set of elements of a group generates a subgroup. The subgroup contains the set, generating again gives nothing new, and if a set contains another, so do the subgroups. But the empty set generates $\lbrace e \rbrace$, and unions are not respected: the multiples of $2$ and those of $3$ together are not a subgroup of the integers. So this operation shares some rules with the closure, but it comes from no topology.
:::

## Nothing is torn off

What does a continuous map do with a set and a point that touches it?

:::atom top.nearness.continuous-closure | Continuous maps preserve touching
A map $f : X \to Y$ between spaces is continuous if and only if the following holds for every point $x$ and every subset $A$ of $X$: if $x$ touches $A$, then $f(x)$ touches $f(A)$.
:::

In other words, [what touches is not torn apart][^torn]. Here $f(A)$ is the set of all values $f(a)$ with $a$ in $A$.

[^torn]: ![torn]
  The point $x$ touches the piece $A$ to its left. After the jump $f(x)$ does not touch $f(A)$.

Recall that $f$ is continuous if, for every $x$ and every neighbourhood $N$ of $f(x)$, the points that $f$ sends into $N$ form a neighbourhood of $x$. Let $f$ be continuous and let $x$ touch $A$. If $N$ is a neighbourhood of $f(x)$, then the points that $f$ sends into $N$ form a neighbourhood of $x$. It contains a point $a$ of $A$, and $f(a)$ lies in $N$. So $f(x)$ touches $f(A)$.

Conversely, suppose that $f$ is not continuous. Then there are a point $x$ and a neighbourhood $N$ of $f(x)$ such that the points sent into $N$ do not form a neighbourhood of $x$. Let $A$ be the set of all points that are *not* sent into $N$. Every neighbourhood of $x$ contains a point of $A$, for otherwise it would lie among the points sent into $N$, and these would form a neighbourhood of $x$. So $x$ touches $A$. But $N$ contains no point of $f(A)$, so $f(x)$ does not touch $f(A)$.

::drills torn

## The end of the game

Back to the two moves. Write $kA$ for the closure of $A$, and $sA$ for its complement. How long can new sets appear? Read the letters from right to left: $skA$ is what one gets by first adding and then swapping.

Two moves of the same kind in a row are useless: $kkA = kA$ and $ssA = A$. So one plays the two moves by turns:

$$A, \quad kA, \quad skA, \quad kskA, \quad skskA, \quad \dots$$

The third set, $U = skA$, is open, since it is the complement of a closed set. Let us see what comes after an open set $U$. The move $sks$, swap, add, swap, gives the [interior][^sks]. So if we play $k$, then $sks$, then $k$, we get the closure of the interior of $kU$. Now $U$ is open and lies in $kU$, so it lies in the interior of $kU$. Therefore

[^sks]: By the little sentence above: what does not touch the complement of $B$ is the interior of $B$. So $sksB = B^\circ$.

$$kU \subseteq k\,sks\,kU .$$

On the other hand the interior of $kU$ lies in $kU$, and $kU$ is closed. So the closure of the interior is no more than $kU$. Both together give $kskskU = kU$. After $kU$ come $skU$, $kskU$, $skskU$, and then we are back at $kU$. Whatever the set $A$ is, [there are at most seven][^orbit] in this row:

[^orbit]: ![orbit]
  The row that begins with $A$. From $kU$ on it goes round in a circle of at most four different sets.

$$A, \quad kA, \quad U = skA, \quad kU, \quad skU, \quad kskU, \quad skskU .$$

If one begins with a swap, one gets such a row for $sA$, and again at most seven sets.

:::atom top.nearness.fourteen | At most fourteen
In any space, closure and complement together make at most fourteen different sets from one set.
:::

Not infinitely many, and not even fifteen, however wild the set is. This holds on the line, in the plane, and in spaces that nobody has ever imagined.

::live top-nearness/own-set show=game

:::pause
Is fourteen possible on the line? Try to build a set. What must it contain, so that closure and interior, done by turns, give something new as often as possible?
+++
[One such set][^bars] consists of four pieces: the numbers between $0$ and $1$, those between $1$ and $2$, the number $3$, and all fractions $x$ with $4 \le x \le 5$. The hole at $1$ is filled by the closure, and the interior does not open it again. The number $3$ is lost in the interior. The fractions are lost in the interior too, but closure turns them into a whole interval. One gets the seven sets of the picture and their seven complements. The seven are different and bounded, and their complements are not bounded, so these are fourteen sets. All of them come up in the game, because the interior is the move $sks$.
:::

[^bars]: ![bars]
  Here $k$ stands for the closure and $i$ for the interior. The dotted piece consists of the fractions only.

::drills game

:::recall guess
This was your guess. If it was "infinitely many", you are in good company.
:::

:::write whole-proof proof | The same closure
Let $U$ be an open set in a space. Let $V$ be the interior of the closure of $U$. Prove that $U$ and $V$ have the same closure. Then find an open set $U$ of real numbers for which $V \ne U$.
+++ hint
Show $U \subseteq V \subseteq \overline U$.
+++
The set $U$ is open and lies in $\overline U$. The interior of $\overline U$ is the largest open set in $\overline U$, so $U \subseteq V$. And $V \subseteq \overline U$, because the interior of a set lies in the set. A larger set has a larger closure. So $\overline U \subseteq \overline V$, and $\overline V$ lies in the closure of $\overline U$, which is $\overline U$. Hence $\overline V = \overline U$.

For the second part let $U$ consist of all numbers between $0$ and $2$ except $1$. Its closure is the interval from $0$ to $2$ with its ends, and $V$ is this interval without its ends. It contains $1$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- "Does not touch $A$" means "has a neighbourhood in the complement of $A$". Swap sides when one side is awkward.
- To find a closure, look for the points outside the set. For each one ask for a neighbourhood that avoids the set.
- What holds for two sets may fail for infinitely many. Look for the step that combines finitely many neighbourhoods.
- To show that a map is not continuous, find a point and a set that it tears apart.
- If operations can be repeated for ever, look for a relation between them before you look for examples.
:::

## Problems

:::write boundary proof | The boundary of a boundary
Write $\partial A$ for the boundary of a set $A$ in a space. Show that $\partial A = \varnothing$ if and only if $A$ is open and closed. Show that $\partial A$ is closed. What is $\partial A$ if $A$ is the set of all fractions, on the line, and what is $\partial(\partial A)$? Finally show that always $\partial(\partial(\partial A)) = \partial(\partial A)$.
+++ hint
$\partial A$ is the intersection of $\overline A$ with the complement of $A^\circ$.
+++ hint
Let $F$ be closed and $G = \partial F$. Which open sets can lie in $G$?
+++
We have $A^\circ \subseteq A \subseteq \overline A$. So nothing lies between $A^\circ$ and $\overline A$ exactly if all three are equal, that is, if $A$ is open and closed.

The boundary is the intersection of two closed sets, $\overline A$ and the complement of $A^\circ$, so it is closed.

Every open interval contains fractions and other numbers. So every number is on the boundary of the set of all fractions, and $\partial A$ is the whole line. The whole line is open and closed, so $\partial(\partial A) = \varnothing$.

For the last claim let $F$ be closed. Then $G = \partial F$ consists of the points of $F$ that are not in $F^\circ$. An open set that lies in $G$ lies in $F$, so it lies in $F^\circ$. But no point of $G$ does. So the interior of $G$ is empty. Since $G$ is closed, $\partial G$ consists of all points of $G$ that are not in its interior, and that is $G$. Now apply this to $F = \partial A$, which is closed: $\partial(\partial F) = \partial F$.
:::

:::write subgroup proof | The closure of a subgroup
Let $H$ be a subgroup of the real numbers with addition. Show that its closure is a subgroup as well. For this use only the following: for each number $a$ the maps $x \mapsto x + a$ and $x \mapsto -x$ are continuous. Then suppose that for every $r > 0$ there is an $h$ in $H$ with $0 < h < r$. What is the closure now?
+++ hint
Let $x$ touch $H$ and let $h$ be in $H$. What does $x + h$ touch?
+++ hint
Now let $y$ touch $H$ too, and fix $x$ in the closure. The map $t \mapsto x + t$ sends $H$ into the closure.
+++
The closure $\overline H$ contains $H$, so it contains $0$. Let $x$ touch $H$. The map $t \mapsto -t$ is continuous, so $-x$ touches the set of all $-h$ with $h \in H$, and this set is $H$.

Let $h \in H$. The map $t \mapsto t + h$ is continuous and sends $H$ into $H$. So for each $x$ in $\overline H$ also $x + h$ is in $\overline H$. Now fix $x$ in $\overline H$. We have just seen that the map $t \mapsto x + t$ sends $H$ into $\overline H$. If $y$ touches $H$, then $x + y$ touches a subset of $\overline H$. So it touches $\overline H$, and since $\overline H$ is closed, $x + y$ lies in it.

If $H$ contains arbitrarily small positive numbers, the closure is the whole line. Let an open interval of length $\ell$ be given, and take $h$ in $H$ with $0 < h < \ell$. Among the integer multiples of $h$, which all lie in $H$, one lies in the interval, because they follow each other in steps shorter than $\ell$. So every number touches $H$.
:::

:::write finite proof | On a finite set, points are enough
Let $X$ be a finite space. For points $x$ and $y$ write $x \leftarrow y$ if $x$ touches the set $\lbrace y \rbrace$. Show that $x \leftarrow x$, and that $x \leftarrow y$ and $y \leftarrow z$ imply $x \leftarrow z$. Show that the closure of any set $A$ consists of all $x$ with $x \leftarrow a$ for some $a$ in $A$. Where did you use that $X$ is finite?
+++ hint
Write $A$ as a union of sets with one point.
+++
Each point touches a set that contains it, so $x \leftarrow x$. Suppose that $x \leftarrow y$ and $y \leftarrow z$. Then $y$ is in the closure of $\lbrace z \rbrace$, so $\lbrace y \rbrace$ is contained in this closed set, and its closure is as well. It contains $x$. So $x \leftarrow z$.

Since $X$ is finite, so is $A$, and it is the union of finitely many sets $\lbrace a \rbrace$. By the rule for the union of two sets, used again and again, the closure of $A$ is the union of the closures of the sets $\lbrace a \rbrace$. (For $A = \varnothing$ both sides are empty.) This is the claim. It was used that $A$ is finite. On the line it is false: there $x \leftarrow a$ only if $x = a$, but $0$ touches the set of all $\tfrac1n$.
:::
