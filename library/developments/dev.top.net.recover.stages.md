---
id: dev.top.net.recover.stages
title: What replaces sequences when sequences are not enough?
status: draft
commission: the reading "what-replaces-sequences-when-sequences" of the inquiry "opens" in docs/proposals/levels, lane topology of docs/commissions/first-readings/README.md
checks: dev.top.net.recover.stages/checks/
mathematics: dev.top.net.recover.stages/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

How long is a circle? Put some points on it and join each to the next. [The polygon has a length][^polygons] that can be computed. Put in more points, and it can only become longer. If the points crowd together all round the circle, the lengths tend to the length of the circle.

But where is the sequence? You may begin with three points and I with four others, and then there is no first polygon, no second and no third. Neither yours comes after mine, nor mine after yours. Still nobody doubts that all these lengths together point to one number.

[^polygons]: ![polygons]
  Yours, mine, and the one with all seven points.

What saves us is small. If we disagree about which polygon comes next, we put our points together. This polygon comes after yours *and* after mine.

:::pause no
Suppose that somebody adds points to a polygon one by one without end, always a new one. Do the lengths of these polygons then tend to the length of the circle?
+++
The points may all lie on one half of the circle. Then the lengths are at most the length of this half and its diameter together, however many points there are. The polygons tend to the circle as a whole. That does not mean that [every road through them][^half] leads there.
:::

[^half]: ![half]
  Many points, all of them above. Below nothing changes any more.

:::write guess line
A sequence has a first, a second and a third term, and so on. Which of its properties does one really need when one speaks of "from some place on" and wants to have one limit only? Guess in one line.
:::

## Stages

For the polygons a *stage* is a finite set $F$ of points on the circle, not empty. A stage $G$ is later than $F$ if $F \subseteq G$. At each stage $F$ we have a number $\ell(F)$, the length of the polygon. (For two points it is the chord there and back, for one point it is $0$.) And that $\ell(F)$ tends to $c$ shall mean: for each $\varepsilon > 0$ there is a stage $F$ such that $|\ell(G) - c| < \varepsilon$ for *every* stage $G$ later than $F$.

:::aloud
$\ell(F)$ | l of F
$F \subseteq G$ | F is contained in G
$\varepsilon$ | epsilon
:::

Is it true here? Yes, if $c$ is the length of the circle, for [this length is][^length] the least number that is not smaller than any $\ell(F)$. So some $\ell(F)$ is greater than $c - \varepsilon$, and all later ones lie between $\ell(F)$ and $c$.

::live top-net/polygons

[^length]: This is how one defines the length of a curve. A polygon becomes no shorter when a point is added, because the way over the new point is no shorter than the direct one.

Which order do we need among the stages? They need not form a line. A stage shall be later than itself, and later than whatever its earlier stages are later than. Is this enough?

Try it with two sequences side by side. Let the stages be $a_1, a_2, \dots$ and $b_1, b_2, \dots$, where nothing on one side is later than anything on the other. [Give the value $0$ to each $a_n$ and the value $1$ to each $b_n$][^fork]. From the stage $a_1$ on, all values are $0$. From the stage $b_1$ on, all values are $1$. So the family would tend to $0$ and to $1$, among the ordinary real numbers. We cannot want that. What is missing is what saved us with the polygons.

[^fork]: ![fork]
  Arrows lead to later stages. Left: two roads that go on upwards and never meet. Right: the non-empty subsets of a set with three elements, where any two have a common later one.

:::atom top.net.stages | Directed sets and nets
A *directed set* is a non-empty set $I$ of stages with a relation $i \le j$, read "$j$ is later than $i$", such that

- $i \le i$, and if $i \le j$ and $j \le k$, then $i \le k$;
- for all $i$ and $j$ there is some $k$ with $i \le k$ and $j \le k$.

One also writes $j \ge i$. A *net* in a set $X$ is a point $x_i$ of $X$ for each stage $i$ of a directed set.
:::

A sequence is a net whose stages are $1, 2, 3, \dots$ The lengths of the polygons are a net whose stages are finite sets of points.

::drills directed

In a [space][^space] we say what it means to arrive as we did for sequences.

[^space]: A set in which certain subsets are called *open*, so that the empty set and the whole are open, and with them every union of open sets and the intersection of any two. [Where this comes from](/read/dev.top.limits.continuity.open-sets-only).

:::atom top.net.limits | Convergence
Let $X$ be a space and $x$ a point. A net *converges* to $x$ if for every open set $U$ that contains $x$ there is a stage $i$ such that $x_j$ lies in $U$ for all $j \ge i$.
:::

Now we can check that the common later stage does what we wanted. In a [Hausdorff space][^hausdorff] a net has at most one limit. For suppose that it converges to two different points $x$ and $y$, and let $U$ and $V$ be open sets around $x$ and $y$ without a common point. From a stage $i$ on, the net is in $U$, and from a stage $j$ on in $V$. Take $k$ later than both. Then $x_k$ is in $U$ and in $V$, which cannot be.

[^hausdorff]: Any two different points have disjoint open sets around them. [Where this is needed](/read/dev.top.separation.compact.enough-opens).

::drills pairs

## Stages made to measure

Why should one take such trouble, outside the length of a circle? Because sequences can be blind. Take the real numbers, and call a set open if it is empty or if one can list the numbers that are missing from it, in a finite or infinite sequence. (Two lists can be joined into one, and a part of a list can again be listed. The first gives the intersection of two open sets and the second the unions, so this is a topology.) Let $A$ be the set of all numbers except $0$. Every open set around $0$ contains numbers from $A$, since [the real numbers cannot be listed](/atom/top.trace.interval-uncountable). So $A$ comes as near to $0$ as can be. But no sequence in $A$ converges to $0$. For if $x_1, x_2, \dots$ are in $A$, then what remains after taking them away is an open set around $0$ that contains none of them.

Whatever sequence $U_1, U_2, \dots$ of open sets around $0$ we take, some open set around $0$ contains none of them. For we can choose a number $x_n \ne 0$ in each $U_n$ and take all these numbers away from the line. What remains is an open set around $0$, and no $U_n$ lies in it. The places $1, 2, 3, \dots$ are not enough. So let us use [the open sets themselves as stages][^nested].

[^nested]: ![nested]
  A smaller set is a later stage. The intersection of $U$ and $V$, here shaded, is later than both.

Let $X$ be any space, let $p$ be a point, and let $A$ be a set such that every open set around $p$ contains a point of $A$. The stages are the open sets around $p$, and $V$ is later than $U$ if $V \subseteq U$. This is a directed set, since $U \cap V$ is again an open set around $p$. For each stage $U$ choose a point $x_U$ of $A$ in $U$. This net converges to $p$: if $V$ is later than $U$, then $x_V \in V \subseteq U$, so from the stage $U$ on all points lie in $U$.

> If every open set around $p$ meets $A$, then some net in $A$ converges to $p$.

One need not think of a clever sequence. The question itself has supplied the stages.

## What does a net remember?

The stages may be of any kind, and most of what they are is of no importance. If two nets have quite different stages, when should we say that they do the same?

Look at the definition of convergence. It asks of each open set only whether the net is in it from some stage on. So let us collect all sets for which this is true, the open ones and the others.

:::atom top.net.record | The record of a net
The *record* of a net in $X$ consists of all subsets $S$ of $X$ for which there is a stage $i$ with $x_j \in S$ for all $j \ge i$. One says that the net is *finally in* $S$. (Many books say *eventually*, and speak of the filter of the net.)
:::

A net converges to $x$ exactly if every open set around $x$ belongs to its record. The sequences $1, \tfrac12, \tfrac13, \tfrac14, \dots$ and $\tfrac12, 1, \tfrac14, \tfrac13, \dots$, in which neighbours have changed places, are different. But they have the same record: both consist of the sets that contain all $\tfrac1n$ with finitely many exceptions.

::drills record

What kind of family is a record? The whole set $X$ belongs to it, since there is a stage. If a net is finally in $S$, then also in every larger set. If it is finally in $S$ and finally in $T$, then it is finally in $S \cap T$, since there is a stage later than both of the stages from which this holds. And it is never finally in the empty set, since at each stage it has a value.

:::atom top.net.filter | Filters
A *filter* on a set $X$ is a non-empty family $\mathcal F$ of subsets of $X$ such that

- if $S$ is in $\mathcal F$ and $S \subseteq T \subseteq X$, then $T$ is in $\mathcal F$;
- if $S$ and $T$ are in $\mathcal F$, then $S \cap T$ is in $\mathcal F$.

It is *proper* if the empty set does not belong to it.
:::

:::aloud
$x_i$ | x sub i, or simply x i
$\mathcal F$ | the filter F, or script F
:::

:::atom top.net.proper | Records are filters
The record of every net is a proper filter.
:::

## And back again

Is every proper filter the record of a net? If so, then we have not two notions of arriving but one, told in two languages.

Let $\mathcal F$ be a proper filter on $X$. We have just made a net out of the open sets around a point, so let us try the same: the stages are the sets in $\mathcal F$, a smaller set is later, and for each $S$ we choose a point in $S$. This net is finally in each $S$ of $\mathcal F$. Is it finally in other sets as well?

:::pause
Let $X = \lbrace 1, 2 \rbrace$, and let $\mathcal F$ have only one member, $X$ itself. What does this construction give? Does its record agree with $\mathcal F$?
+++
There is one stage. We have to choose a point, say $1$. The net has only this value, and its record contains $\lbrace 1 \rbrace$, which is not in $\mathcal F$. The net claims to know more than the filter does. It is our choice that has got into the record.
:::

If a choice does harm, then let us [not choose, and take all points][^stages].

[^stages]: ![stages]
  A row for each set, and in it a stage for each of its points. Every stage in the upper row is later than all stages in both rows.

:::atom top.net.recover | Every proper filter comes from a net
Let $\mathcal F$ be a proper filter on $X$. The stages are the pairs $(S, a)$ with $S$ in $\mathcal F$ and $a$ in $S$. Call $(T, b)$ later than $(S, a)$ if $T \subseteq S$. At the stage $(S, a)$ the net has the value $a$. The record of this net is $\mathcal F$.
:::

First, this is a directed set. There is a stage, because $\mathcal F$ has a member and no member is empty. The first rule holds because it holds for inclusion. And $(S, a)$ and $(T, b)$ have the common later stage $(S \cap T, c)$, where $c$ is any point of $S \cap T$. There is such a point, because $\mathcal F$ is proper.

Let $S$ be in $\mathcal F$, and choose $a$ in $S$. If $(T, b)$ is later than $(S, a)$, then $b \in T \subseteq S$. So the net is finally in $S$.

Conversely, let the net be finally in a set $R$, say from the stage $(S, a)$ on. Now comes the point. For *every* $c$ in $S$ the stage $(S, c)$ is later than $(S, a)$, for the second entry does not count in the order. So $c$ lies in $R$. Hence $S \subseteq R$, and $R$ is in $\mathcal F$.

:::note
*Later than each other.* The stages $(S, a)$ and $(S, c)$ are different, and each is later than the other. That looks like a fault. But it is what makes this proof work, and so it is good that the definition of a directed set does not forbid it.
:::

::drills recover

If one says that a filter *converges* to $x$ when every open set around $x$ belongs to it, then a proper filter and its net [converge to the same points](/atom/top.net.agree). The two languages have the same things to say, and different strengths. A net has points, and one can calculate with them, for example add two nets of numbers with the same stages. A filter needs no choices, and nets that do the same have the same filter.

:::recall guess
This was your guess. Compare it with the definition of a directed set.
:::

Would sequences have been enough for this? No. Take a set $X$ that cannot be listed, such as the real numbers, and the filter whose only member is $X$. The values of a sequence form a set that can be listed, and [this set belongs to its record][^list]. So the record of a sequence contains a set other than $X$.

[^list]: More on this in [Does every proper filter come from a sequence?](/atom/top.net.list) Sequences do suffice for closeness to a point that has [a countable local base](/read/dev.top.base.construct.countable-lists).

:::write whole-proof proof | From a filter to a net, with nothing in front of you
Let $\mathcal F$ be a proper filter on $X$. Find a net in $X$ whose record is $\mathcal F$, and prove it. Say where you use that $\mathcal F$ is proper.
+++ hint
If you choose one point from each set in $\mathcal F$, the record may be too large. What could be a stage instead?
+++ hint
Suppose the net is finally in $R$, from $(S, a)$ on. Which other stages have the same $S$?
+++
The stages are the pairs $(S, a)$ with $a \in S \in \mathcal F$, with $(S, a) \le (T, b)$ if $T \subseteq S$. The net has the value $a$ at $(S, a)$. The relation is reflexive and transitive, because inclusion is. A filter is not empty, and **its members are not empty, because $\mathcal F$ is proper**, so there is a stage. Given $(S, a)$ and $(T, b)$, the set $S \cap T$ is in $\mathcal F$, and **so it has a point $c$**. The stage $(S \cap T, c)$ is later than both.

If $S \in \mathcal F$, choose $a \in S$. For all $(T, b) \ge (S, a)$ we have $b \in T \subseteq S$. So $S$ is in the record. Conversely let $R$ be in the record: there is $(S, a)$ with $b \in R$ for all $(T, b) \ge (S, a)$. For each $c \in S$ we have $(S, c) \ge (S, a)$, so $c \in R$. Hence $S \subseteq R$ and $R \in \mathcal F$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To say "from some stage on" one needs no counting. That any two stages have a common later one makes sure that two such statements hold together.
- If a proof takes the larger of two numbers, ask whether "a common later stage" would do.
- Where a sequence has too few places, let the conditions themselves be the stages.
- Ask of a construction what it remembers. Two things that leave the same record do the same.
- If a choice spoils the result, make all choices at once.
:::

## Problems

:::write union proof | Subgroups that grow together
Let $G$ be a group, and let a non-empty family of subgroups of $G$ be given such that any two of them are contained in one member of the family, which may be one of the two. Show that the union of the family is a subgroup. Give two subgroups of the integers whose union is not a subgroup. Then show that every group is the union of such a family of subgroups, each of which is generated by finitely many elements.
+++ hint
Where do two elements of the union lie?
+++
Let $a$ and $b$ be in the union, $a \in H$ and $b \in K$. Some member $L$ of the family contains $H$ and $K$. So $a$ and $b$ lie in $L$, and with them $ab$ and $a^{-1}$. The union is not empty, because each subgroup contains the identity. So it is a subgroup.

The even numbers and the multiples of $3$ are subgroups of the integers. Their union contains $2$ and $3$ and not $5$.

For each finite subset $F$ of $G$ let $H_F$ be the subgroup generated by $F$. Then $H_F$ and $H_{F'}$ are contained in $H_{F \cup F'}$, and each $g$ lies in the subgroup generated by $\lbrace g \rbrace$. The finite sets are again the stages, as for the polygons.
:::

:::write rising proof | Rising nets
Let $(x_i)$ be a net of real numbers with $x_i \le x_j$ whenever $i \le j$, and let some number be at least as large as all $x_i$. Show that the net converges to the least such number. Did you use that any two stages have a common later one?
+++ hint
Let $c$ be this least number, and $\varepsilon > 0$. Is $c - \varepsilon$ at least as large as all $x_i$?
+++
Let $c$ be the least number with $x_i \le c$ for all $i$. For $\varepsilon > 0$ the number $c - \varepsilon$ does not have this property, so $x_i > c - \varepsilon$ for some $i$. For all $j \ge i$ we get $c - \varepsilon < x_i \le x_j \le c$. So the net converges to $c$.

It was not used at all. The definition of convergence makes sense without it, as the two roads side by side have shown. It is used for the statement that there is no *other* limit.
:::

:::write subnets proof | More than leaving out
Let $(x_i)$ be a net with the stages $I$. A *subnet* is given by a directed set $J$ and a map $\varphi : J \to I$ such that $j \le k$ implies $\varphi(j) \le \varphi(k)$, and such that for each $i$ in $I$ there is a $j$ with $i \le \varphi(j)$. Its values are $x_{\varphi(j)}$. Show that a subnet of a net that converges to $x$ converges to $x$. Then show that $1, 1, \tfrac12, \tfrac12, \tfrac13, \tfrac13, \dots$ is a subnet of $1, \tfrac12, \tfrac13, \dots$ Can it be obtained from this sequence by leaving out terms?
+++ hint
For the first part let $U$ be an open set around $x$, let $i$ be a stage from which on the net is in $U$, and take $j$ with $i \le \varphi(j)$.
+++
Let $U$ be an open set around $x$, and $x_k \in U$ for all $k \ge i$. Take $j$ with $i \le \varphi(j)$. If $m \ge j$, then $\varphi(m) \ge \varphi(j) \ge i$, so $x_{\varphi(m)} \in U$. So the subnet converges to $x$.

For the example let $J$ be $1, 2, 3, \dots$, and let $\varphi$ have the values $1, 1, 2, 2, 3, 3, \dots$ It never falls, and it becomes as large as one likes. So this is a subnet. If one only leaves out terms, one gets each number $\tfrac1n$ at most once. In the new sequence each stands twice.
:::
