---
id: dev.top.finite.standing-still.every-question-answered
title: How many new points does it take until every bounded sequence extends?
status: draft
commission: the reading "what-if-every-function-extends" of the inquiry "compact" in docs/proposals/levels
mathematics: dev.top.finite.standing-still.every-question-answered/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes: []
---

Put [one new point](/read/dev.top.finite.new-point.over-the-top) behind the numbers $1, 2, 3, \dots$, such that every open set around it contains all numbers from some place on. Then every convergent sequence of real numbers gets its limit as its value there, and nothing jumps.

The sequence $0, 1, 0, 1, \dots$ does not converge. It needs *two* new points, one behind the odd places and one behind the even ones. The last three digits of $n$, for $n = 1, 2, 3, \dots$, form a bounded sequence that needs a *thousand* new points.

::live top-compact/questions

:::write guess line | All at once
Is there a compact space in which *every* bounded sequence gets values at the new points, and nothing jumps? If there is, can it have only a list of new points, or must there be more?
:::

## Not by a list

Let us fix the rules. We look for a compact Hausdorff space $Y$ that contains the numbers $1, 2, 3, \dots$ as a dense part, and [each number alone is an open set][^alone]. The other points of $Y$ are the *new points*. A bounded sequence $a_1, a_2, \dots$ *extends* if there is a continuous function on $Y$ with the value $a_n$ at each number $n$.

[^alone]: So the numbers have their usual topology, in which every set is open. That they are open in $Y$ too follows from this, because they are dense.

One could begin with the sequence $0, 1, 0, 1, \dots$ and add its two points. The next sequence may need that these are split, and the next one that the parts are split again. Does one get to the end of this? *Ten questions may need a thousand points. How many do all questions need?*

Here is a way to count without knowing the space. Take a set $A$ of numbers, and look at the sequence that is $1$ on $A$ and $0$ elsewhere.

- If $A$ is infinite, [some new point $y$ is reached by $A$][^accumulate], in the sense that each open set around $y$ contains numbers of $A$. There the extended sequence, if there is one, has the value $1$.
- Let $A$ and $B$ be two infinite sets that have only *finitely many* numbers in common. The product of the two sequences is $0$ from some place on. If both sequences extend, the product of the extensions is $0$ at all new points, for there are late numbers in every open set around a new point. Hence no new point has the value $1$ for both sets.

[^accumulate]: Otherwise each point of $Y$ would have an open set around it with only finitely many numbers of $A$, for a number is an open set by itself. Finitely many of these sets cover $Y$, and $A$ would be finite.

So suppose that we find many infinite sets, any two of which have only finitely many numbers in common. If the sequences of all these sets extend, there are *at least as many new points as sets*.

:::pause
How many such sets can there be? Pairs without *any* common number: at most a list of them, for each set can be named by its first number. Now a few common numbers are allowed.
+++
As many as there are real numbers. This is a surprise, and the next lines show it.
:::

:::atom set.size.almost-disjoint | Many sets that hardly meet
There are as many infinite sets of natural numbers as there are real numbers, such that any two of them have only finitely many numbers in common.
:::

It does not matter which list of things we use in place of $1, 2, 3, \dots$ Take the fractions. For each real number $x$ choose a sequence of different fractions that [tends to $x$][^tends], and let $A_x$ be the set of these fractions. If $x \ne y$, the sets $A_x$ and $A_y$ have only finitely many common elements. For there are two disjoint intervals around $x$ and $y$, and each of the two sequences finally stays in its own interval. So a common element is among the first terms of one sequence or of the other. Now number the fractions.

[^tends]: ![approach]
  Two sequences of fractions with different limits. From some place on they are separate.

**If every bounded sequence extends to $Y$, there are at least as many new points as real numbers.** In particular no list contains them all. This is only a lower bound, and how many new points there are exactly we leave open here.

::drills how-many-points

## When all splitting is done

Now we look for such a space. What *is* a new point when all splitting has been done, so that the sequence of every set extends? The numbers are dense, and at the numbers the sequence of a set $A$ is $0$ or $1$. So its value at a new point is $0$ or $1$ too. The new point has decided about every set of numbers, whether it lies behind this set or not. These decisions fit together, because an equation or an inequality $\le$ between continuous functions that holds at all numbers holds everywhere:

- It lies behind the set of all numbers, and not behind the empty set.
- If it lies behind $A$ and behind $B$, it lies behind $A \cap B$. If it lies behind $A$, then behind every larger set.
- It lies behind $A$ or behind the complement of $A$, and not behind both.

But this is [an ultrafilter](/read/dev.top.filters.compact-tests.every-set-decided). So let us turn it around, and *take the ultrafilters themselves as points*. The number $n$ is the ultrafilter of all sets that contain $n$. The others contain no finite set, and they are called *free*. They are the new points. And a set $A$ of numbers should give an open set, namely [everything that lies behind $A$][^hat]:
$$\widehat A = \lbrace \mathcal U : A \in \mathcal U \rbrace.$$

[^hat]: ![hat]
  $\widehat A$ contains the numbers of $A$ and all new points that have chosen $A$. The complement of $A$ gives the other part.

Since each $\mathcal U$ contains exactly one of the sets $A$ and $D \setminus A$, each question cuts the space into two open parts without common points. (One of them is empty if $A$ is empty or all of $D$.) The same works for any set $D$ in place of the numbers.

:::atom top.metrisation.ultrafilters | The space of all ultrafilters
Let $D$ be a set, and let $\beta D$ be the set of all ultrafilters on $D$, with the unions of sets $\widehat A$ as open sets. Then $\beta D$ is a compact Hausdorff space. The points of $D$ are open in it, and they are dense.

For each map $f$ from $D$ to a compact Hausdorff space $K$ there is exactly one continuous map $\bar f : \beta D \to K$ with $\bar f = f$ on $D$.
:::

The space $\beta D$ is called the *Stone-Čech compactification* of $D$.

*Two ultrafilters can be separated.* If they are different, some set $A$ belongs to one and not to the other. Then $\widehat A$ and $\widehat{D \setminus A}$ separate them.

*The space is compact.* Every open set is a union of sets $\widehat A$, so it is enough to look at coverings by such sets. Suppose that some sets $\widehat{A_i}$ cover $\beta D$, and no finitely many of them do. Take finitely many. Some ultrafilter lies in none of these $\widehat{A_i}$, so it contains the complements of all these $A_i$, and therefore their intersection. So the intersection is not empty. *Any finitely many of the sets $D \setminus A_i$ have a common point.* Then some ultrafilter contains all of them. It lies in none of the sets $\widehat{A_i}$. This is a contradiction.

*Maps extend.* Here is the main idea. A map $f : D \to K$ carries an ultrafilter $\mathcal U$ along: call a subset $B$ of $K$ large if $f^{-1}(B) \in \mathcal U$. The large sets form an ultrafilter on $K$. Since $K$ is compact, it converges, and since $K$ is a Hausdorff space, only to one point. This point is $\bar f(\mathcal U)$. In other words, *every open set around $\bar f(\mathcal U)$ contains $f(d)$ for a set of $d$ that belongs to $\mathcal U$.*

It remains to see that $\bar f$ does not jump. Let $V$ be an open set around $\bar f(\mathcal U)$. In a compact Hausdorff space there is [a smaller open set $W$ around this point whose closure lies in $V$][^regular]. Let $A = f^{-1}(W)$. This set belongs to $\mathcal U$. If $\mathcal U'$ is any point of $\widehat A$, then $f(d) \in W$ for a set of $d$ in $\mathcal U'$, so $\bar f(\mathcal U')$ lies in the closure of $W$, and so in $V$. So $\bar f$ sends the whole open set $\widehat A$ into $V$.

[^regular]: The complement of $V$ is compact, and [a point can be separated from a compact set](/read/dev.top.separation.compact.enough-opens).

:::pause
What does the theorem say for a bounded sequence of real numbers? And where did we use that it is bounded?
+++
Take for $K$ a closed interval that contains all $a_n$. The sequence extends to $\beta \mathbb N$, and its value at $\mathcal U$ is the limit of the sequence along $\mathcal U$. If the sequence is not bounded, there is no compact interval. An extension would have to be bounded, as each continuous real function on a compact space is.
:::

## The largest and the smallest

Let $Y$ be any compact Hausdorff space in which $D$ is dense and has its usual topology, with every subset open. Take for $f$ the inclusion of $D$ in $Y$. It extends to a continuous map $\beta D \to Y$ that fixes the points of $D$. Its image is compact, so it is closed, and it contains the dense set $D$. *So it is all of $Y$.*

Each such space arises from $\beta D$ by gluing new points together. For no new point goes to a point $d$ of $D$: the set $\lbrace d \rbrace$ is open in $Y$, and what goes there is an open set that contains no point of $D$ except $d$. Since $D$ is dense, it contains nothing else. And the open sets of $Y$ are those whose preimages are open. For the map sends closed sets to closed sets, as every continuous map from a compact space to a Hausdorff space does.

Now let $D$ be infinite. Then there are new points, since $D$ alone is not compact. If one glues *all* new points of $Y$ together, one gets the space $D^*$ with one new point.

:::note
![stages]
Each arrow leaves the numbers fixed and glues new points together. The questions are "odd or even?", and then "which remainder modulo $4$?".
:::

:::atom top.finite.least-most | Between one new point and all ultrafilters
Let $D$ be an infinite set, and let $Y$ be a compact Hausdorff space that contains $D$, with every subset of $D$ open in $D$, as a dense part. There is exactly one continuous map $\beta D \to Y$ and exactly one continuous map $Y \to D^*$ that fix the points of $D$. Both reach every point.
:::

:::pause
Why is the map $Y \to D^*$ continuous? What must be checked for an open set around $\infty$?
+++
An open set around $\infty$ is the complement of a finite subset $F$ of $D$. Its preimage is $Y \setminus F$. This is open, because finite sets are closed in a Hausdorff space. The other open sets of $D^*$ are subsets of $D$, and the points of $D$ are open in $Y$.
:::

::drills between

## Can one walk there?

The new points are near to the numbers. Each open set around a new point contains infinitely many numbers. So can one walk to a new point through a sequence of numbers, or at least through a sequence of *other new points*?

Look at the sequence $1, 2, 3, \dots$ in $\beta \mathbb N$. If it had a limit $\mathcal U$, the even numbers would have to decide: if they belong to $\mathcal U$, all late terms would be even, and if not, all late terms would be odd. Neither is the case. This argument is much stronger than it seems.

:::atom top.finite.standing-still | Only what stands still converges
A sequence of ultrafilters $\mathcal U_1, \mathcal U_2, \dots$ converges to $\mathcal U$ in $\beta D$ if and only if $\mathcal U_k = \mathcal U$ for all large $k$.
:::

Suppose that $\mathcal U_k \to \mathcal U$ and that infinitely many $\mathcal U_k$ are different from $\mathcal U$. Keep only these. We want a question to which infinitely many terms answer yes, and infinitely many no. For this we choose [sets that tell the terms apart][^apart].

[^apart]: ![apart]
  Some of the terms lie behind disjoint sets. The union of every second set is a question whose answers do not settle.

Let $\mathcal U_{k_1}, \dots, \mathcal U_{k_{j-1}}$ and disjoint sets $A_1, \dots, A_{j-1}$ be found that do not belong to $\mathcal U$. Their complements belong to $\mathcal U$, and so does the set $B$ of all points outside $A_1 \cup \dots \cup A_{j-1}$. So $B$ belongs to all late terms. Choose a late term $\mathcal U_{k_j}$. It is different from $\mathcal U$, so some set $C$ belongs to it and not to $\mathcal U$. Let $A_j = B \cap C$. This set belongs to $\mathcal U_{k_j}$, not to $\mathcal U$, and it is disjoint from the earlier ones.

Now let $E = A_2 \cup A_4 \cup A_6 \cup \cdots$. The terms $\mathcal U_{k_2}, \mathcal U_{k_4}, \dots$ contain $E$. The terms $\mathcal U_{k_1}, \mathcal U_{k_3}, \dots$ contain a set disjoint from $E$, so they do not contain $E$. But $\mathcal U$ contains $E$ or its complement, and all late terms would have to agree with it. This is a contradiction.

:::pause
The space $\beta \mathbb N$ is compact. In the interval $[0, 1]$ each sequence has a convergent subsequence. Has the sequence $1, 2, 3, \dots$ one in $\beta \mathbb N$?
+++
No. A subsequence consists of different points, so it never stands still. In spaces with a distance, compact means that every sequence has a convergent subsequence. This is false in general, and so the open sets in $\beta \mathbb N$ do not come from any distance. [When do they?](/read/dev.top.functions.countable-distance.half-of-the-half)
:::

:::recall guess
There is such a space, and it has at least as many new points as there are real numbers. No list of new points is enough. If you said "infinitely many", you were right, and it was not enough yet.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If every bounded sequence is to extend, there must be at least as many new points as real numbers. For there are so many infinite sets of which any two hardly meet.
- A new point after all splitting is a decision about every set, so an ultrafilter. The space of all ultrafilters is compact, and every map to a compact Hausdorff space extends to it, by limits.
- Every other space of this kind arises from it by gluing new points. If the set is infinite and all new points are glued to one, one gets the smallest. A finite set is compact already and has no new points.
- In the largest space, the space of all ultrafilters, a sequence converges only if it finally stands still.
:::

## Problems

:::write many proof | How many points are added?
(a) Show that every infinite set of natural numbers belongs to a free ultrafilter.

(b) Conclude from the theorem on sets that hardly meet, without the argument on extended sequences, that there are at least as many free ultrafilters on $\mathbb N$ as real numbers.

(c) Show that a free ultrafilter is not the limit of a sequence of numbers, although each open set around it contains infinitely many numbers.
+++ hint
For (a) you need a family of sets, any finitely many of which have a common point. It should contain $A$, and it should make all finite sets small.
+++ hint
For (b), can one free ultrafilter contain two sets of the family?
+++
(a) Take $A$ and all sets with a finite complement. Finitely many of them have a common point, because $A$ is infinite and only finitely many numbers are left out. So some ultrafilter contains them all. It contains no finite set, since it contains the complement.

(b) Choose for each set of the family a free ultrafilter that contains it. If two different sets $A$ and $B$ had the same one, it would contain the finite set $A \cap B$. So different sets have different ultrafilters.

(c) A number $n$ is an ultrafilter that contains the finite set $\lbrace n \rbrace$. So it is different from the free ultrafilter $\mathcal U$. A sequence of numbers would never stand still at $\mathcal U$, so it does not converge to it. An open set around $\mathcal U$ contains some $\widehat A$ with $A \in \mathcal U$. The set $A$ is infinite, and all its numbers lie in $\widehat A$.
:::

:::write memory proof | From memory
Let $D$ be a set and $f$ a map from $D$ to a compact Hausdorff space $K$. Define $\bar f(\mathcal U)$ for an ultrafilter $\mathcal U$ on $D$, and prove that $\bar f$ is well defined and continuous on $\beta D$, and that no other continuous map agrees with $f$ on $D$. You may use that ultrafilters in compact spaces converge.
+++ hint
For the last part, on which set do two such maps agree?
+++
The sets $B \subseteq K$ with $f^{-1}(B) \in \mathcal U$ form an ultrafilter on $K$. It converges to a point, since $K$ is compact. If it converged to two points, disjoint open sets around them would both belong to it, and so would the empty set. So there is exactly one limit, $\bar f(\mathcal U)$. For the ultrafilter of all sets that contain $d$ it is $f(d)$.

Let $V$ be open with $\bar f(\mathcal U) \in V$. Choose an open $W$ around $\bar f(\mathcal U)$ with $\overline W \subseteq V$, and let $A = f^{-1}(W) \in \mathcal U$. Let $\mathcal U' \in \widehat A$, and let $V'$ be any open set around $\bar f(\mathcal U')$. Then $f^{-1}(V')$ and $f^{-1}(W)$ belong to $\mathcal U'$, so $V' \cap W$ is not empty. So $\bar f(\mathcal U') \in \overline W \subseteq V$. This shows that $\bar f$ is continuous.

Two continuous maps to a Hausdorff space agree on a closed set. Here it contains $D$, and $D$ is dense. So the maps are equal.
:::

:::write arrow proof | When is there a map?
Let $Y$ and $Z$ be compact Hausdorff spaces that both contain the set $D$ as a dense part, with every subset of $D$ open in $D$. Show that the following are equivalent.

1. There is a continuous map $Y \to Z$ that fixes the points of $D$.
2. If the closures of two subsets $A$ and $B$ of $D$ are disjoint in $Z$, they are disjoint in $Y$.

Say in one sentence what (2) means in terms of splitting.
+++ hint
From 1 to 2: where does a continuous map send the closure of $A$?
+++ hint
From 2 to 1: there are maps $p : \beta D \to Y$ and $q : \beta D \to Z$. Show that $q$ is constant where $p$ is constant.
+++ hint
If $q(\mathcal U) \ne q(\mathcal V)$, choose open sets around these two points whose closures are disjoint.
+++
*From 1 to 2.* Let $h$ be the map. A common point $y$ of the closures of $A$ and $B$ in $Y$ goes to a point $h(y)$ in the closures of $A$ and of $B$ in $Z$, because $h$ is continuous and fixes $A$ and $B$.

*From 2 to 1.* Let $p : \beta D \to Y$ and $q : \beta D \to Z$ be the continuous maps that fix $D$. Suppose $q(\mathcal U) \ne q(\mathcal V)$. In a compact Hausdorff space there are open sets $S$ and $T$ around these points with disjoint closures. Let $A = S \cap D$ and $B = T \cap D$. Then $A \in \mathcal U$ and $B \in \mathcal V$, by the way $q$ is defined. Every open set around $p(\mathcal U)$ contains a set of points of $D$ that belongs to $\mathcal U$, so it meets $A$. Hence $p(\mathcal U)$ lies in the closure of $A$ in $Y$, and in the same way $p(\mathcal V)$ in that of $B$. By 2 these closures are disjoint. So $p(\mathcal U) \ne p(\mathcal V)$.

So there is a map $h : Y \to Z$ with $h \circ p = q$, for $p$ reaches every point of $Y$. It fixes $D$. It is continuous: if $C$ is closed in $Z$, then $q^{-1}(C)$ is closed in $\beta D$, so it is compact, and $h^{-1}(C) = p(q^{-1}(C))$ is compact and therefore closed.

In words: one can go from $Y$ to $Z$ exactly if $Y$ separates all sets that $Z$ separates.
:::
