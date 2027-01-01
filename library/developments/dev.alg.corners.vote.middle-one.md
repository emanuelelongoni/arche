---
id: dev.alg.corners.vote.middle-one
title: When is it enough to check two at a time?
status: draft
commission: the reading "when-two-at-a-time-enough" of the inquiry "varieties" in docs/proposals/levels/designs/varieties.yaml
mathematics: dev.alg.corners.vote.middle-one/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

Three people are each free for one unbroken stretch of the day. Any two of them can meet. Then all three can meet at once.

Now three others. Ada comes on Monday and Tuesday, Ben on Tuesday and Wednesday, Cleo on Monday and Wednesday. Any two of them can meet, and all three never.

:::write guess line
Is it the unbroken stretch that makes the difference? Here is a case without days. Of two lamps somebody says: the first is off; the second is off; exactly one is on. Any two of the three sentences can be true together, and all three cannot. What have the stretches that the lamps have not?
:::

## The one in the middle

Let the first two people agree on a time $a$, the last two on $b$, and the first and the last on $c$. Nobody asks for a time that suits all three. *Take the one of $a, b, c$ that lies in the middle.*

:::pause
Why does it suit everybody?
+++
Each person is free at two of the three times. The middle time is one of these two or lies between them. And whoever is free at two times is free at all times between, since the stretch is unbroken.
:::

So there is a *rule*: from three times it makes one, and this lies in every stretch that contains [two of the three][^middle]. Where such a rule exists for finitely many sets, at least two, it is enough to look at two of them at a time.

[^middle]: ![middle]
  Three stretches. Each one contains at least two of the three points, and so the middle one.

:::atom alg.corners.common-point | The middle one belongs to all
Let $X$ be a set and $m$ any map that assigns an element of $X$ to any three elements of $X$. Let $C_1, \dots, C_n$ with $n \ge 2$ be subsets of $X$ such that $m(a, b, c)$ belongs to $C_i$ whenever at least two of $a, b, c$ do. If any two of the sets have a common point, then all of them have one.
:::

For three sets this was the proof. For more of them one goes on in the same way.

:::pause
Let there be $n \ge 4$ sets, and suppose that any $n - 1$ of them have a common point. Find a point in all of them.
+++
Leave out the first set, and take a point $p_1$ in all others. Leave out the second, and take $p_2$ in all others. Do the same with the third, and get $p_3$. Each of the three points misses at most one set, and they do not miss the same one. So each set contains at least two of them. Hence $m(p_1, p_2, p_3)$ belongs to every set.
:::

*Three candidates, and each set is missed by at most one of them. So their vote lies in every set.*

And the lamps? There are four states, $00$, $01$, $10$, $11$. The three sentences allow $\{00, 01\}$, $\{00, 10\}$ and $\{01, 10\}$. For the states $00, 01, 10$ a rule would have to name a state that lies in all three sets. There is none. *So for the lamps no rule can exist, however clever.*

::drills meet

## A vote in each place

Now let us calculate. A row of zeros and ones has several places. Three rows vote: in each place the value wins that occurs at least twice.

$$\begin{array}{r} 0\,1\,1\,0\,1 \\ 1\,1\,0\,0\,1 \\ 0\,1\,0\,1\,1 \\ \hline 0\,1\,0\,0\,1 \end{array}$$

Let $R$ be a set of rows, closed under this vote. Somebody shows us a row $a$ and asks whether it belongs to $R$. We may only look at two places at a time. *For any two places there is a row in $R$ that agrees with $a$ in these two.* Does this suffice?

:::pause
Try it with three places. Which three rows of $R$ do you get, and what is their vote?
+++
One row agrees with $a$ in the places $1$ and $2$, one in $1$ and $3$, one in $2$ and $3$. In each place two of the three rows have the value of $a$. So their vote is $a$, and $a$ belongs to $R$.
:::

So such a set is known completely from its *shadows* on two places each. (The rows have finitely many places, and at least two.) With $x + y + z = 0$ modulo $2$ it is otherwise. The rows are $000$, $011$, $101$, $110$. On any two places [all four pairs occur][^cube], as if there were no condition. But $111$ is missing.

[^cube]: ![cube]
  The four rows with an even sum are four corners of the cube. On each of the three faces that one sees, the shadow is full.

:::pause
So this set cannot be closed under the vote. Find three of its rows whose vote is outside.
+++
$011$, $101$ and $110$. Their vote is $111$.
:::

::live alg-corners/cube

A set of rows of zeros and ones, all of the same finite length $n \ge 2$, is given by conditions on two places each [exactly if it is closed under the vote](/atom/alg.corners.eg-two-values). [Conditions of this kind are easy to solve together][^twosat].

[^twosat]: Write a condition on the places $i$ and $j$ as a list of the pairs $(a, b)$ that it forbids. To forbid $(a, b)$ means "$x_i \ne a$ or $x_j \ne b$". So one gets at most four such sentences for each condition, and for these [there is a quick procedure](/atom/x.logic.complexity.two-sat). For conditions on three places nobody knows one, and most people believe that there is none. [Problems of this kind](/atom/logic.complexity.three-sat).

## When does a class have a vote?

The rows had entries $0$ and $1$. But the argument only used the rule for three entries. Now we ask that a term follows it. Call a term $m$ a *majority term* if

$$m(x, x, y) = m(x, y, x) = m(y, x, x) = x$$

always holds: whoever is there twice wins. If all three are different, nothing is asked.

For lattices there is one. With $\wedge$ for the infimum and $\vee$ for the supremum take

$$m(x, y, z) = (x \wedge y) \vee (y \wedge z) \vee (z \wedge x) .$$

:::pause
Check $m(x, x, y) = x$. And what does $m$ do with three numbers, where $\wedge$ is the smaller and $\vee$ the larger?
+++
$m(x, x, y) = x \vee (x \wedge y) \vee (y \wedge x) = x$, since $x \wedge y \le x$. The other two are the same, because $m$ does not change if one permutes its letters.

For three numbers it gives the middle one. So the vote of the people with their stretches was a lattice term.
:::

:::pause
Does the vote always pick one of the three? For the numbers $1, 2, 3, \dots$ let $\wedge$ be the greatest common divisor and $\vee$ the least common multiple. Calculate $m(6, 10, 15)$. Then look at the exponents of $2$, $3$ and $5$.
+++
The greatest common divisors are $2$, $5$ and $3$, and their least common multiple is $30$. This is none of the three numbers. But the exponents of $2$ in them are $1, 1, 0$, those of $3$ are $1, 0, 1$, those of $5$ are $0, 1, 1$. For each prime the middle one wins. For $2$, $3$ and $5$ this is $1$, and for all other primes it is $0$. So it is a vote in each place, as with the rows. [Zeros and ones decide such equations](/read/dev.alg.structures.distributive.eight-cases).
:::

:::atom alg.corners.pairs | When two places at a time are enough
For a class of algebras that is described by laws the following are equivalent.

(a) There is a term $m$ with $m(x, x, y) = m(x, y, x) = m(y, x, x) = x$ in all members.

(b) Let $n \ge 2$, let $A_1, \dots, A_n$ be members, let $R$ be a part of $A_1 \times \cdots \times A_n$, and let $a$ be an element of this product. If for any two places some element of $R$ agrees with $a$ in both, then $a$ belongs to $R$.
:::

That (a) implies (b) is what we did with the rows. For more than three places one goes on [as with the sets][^more]. For the other direction we know what to do since [three corners forced a fourth](/read/dev.alg.corners.fourth.missing-corner). *We ask the free algebra.*

[^more]: By induction there are elements $r^1$, $r^2$, $r^3$ of $R$, where $r^k$ agrees with $a$ in all places except perhaps the $k$-th. Their vote is $a$.

:::pause
Let $F$ be the free algebra on two letters $x$ and $y$. Which three triples should generate $R$ in $F \times F \times F$? Which triple must then belong to $R$?
+++
$(x, x, y)$, $(x, y, x)$ and $(y, x, x)$. For any two places one of the three has $x$ in both. So by (b) the triple $(x, x, x)$ belongs to $R$. Hence there is a term $m$ that makes $(x, x, x)$ from the three. In the three places this says $m(x, x, y) = x$, $m(x, y, x) = x$ and $m(y, x, x) = x$.
:::

Put the two questions side by side. Write what stands in one place as a row.

| | the three generators, place by place | the answer |
|---|---|---|
| the fourth corner | $xxy$, $\ xyy$ | $y$, $\ x$ |
| two at a time | $xxy$, $\ xyx$, $\ yxx$ | $x$, $\ x$, $\ x$ |

In the first case the one that stands alone wins, if the two equal ones are neighbours. For $xyx$ nothing is asked. In the second case the majority wins. *For $x \ne y$ the two rules contradict each other at $xxy$, and yet a class can have both*, with two different terms. Take the subsets of a set with the operations $\cap$, $\cup$ and complement. Let $x + y$ consist of the elements that lie in $x \cup y$ and not in $x \cap y$. This is a term. So $x + y + z$ does the one, and the vote does the other.

::drills terms

## Who has no vote

Groups have a formula for the fourth corner. Have they a vote?

:::pause
Let $G$ be a commutative group with an element $g \ne 0$. Look at the triples $(a, b, c)$ with $a + b + c = 0$, and at $(g, 0, 0)$. What follows for groups?
+++
The triples form a subgroup $R$ of $G \times G \times G$. In the first two places $(g, 0, 0)$ agrees with $(g, 0, -g)$, in the first and third with $(g, -g, 0)$, in the last two with $(0, 0, 0)$. All these are in $R$, but $(g, 0, 0)$ is not. So (b) fails, and *no class of groups that is described by laws has a majority term*, unless all its members have one element. For if a member has an element $g \ne e$, the powers of $g$ are a commutative group in the class.
:::

And yet sometimes two at a time are enough for groups too. If one asks for a whole number with finitely many given remainders, it suffices that [any two of the conditions can be satisfied together][^crt]. No majority term is behind this, for groups have none. (For given moduli there can be a formula, but its coefficients depend on the moduli. For example $3a - 2b$ has the remainder of $a$ modulo $2$ and that of $b$ modulo $3$.) *A term is a reason that works for all members and all parts at once. Single cases may have other reasons.*

[^crt]: Split each condition modulo $m$ into conditions modulo the powers of primes in $m$. Look at one prime at a time. Any two conditions agree, so the one with the highest power implies the others. What is left are conditions for coprime moduli, and [these can always be satisfied together](/read/dev.nt.division.linear-congruence.what-remainders-keep).

## What a vote does to the congruences

One consequence will be important. For the [congruences](/read/dev.alg.structures.quotient.what-one-may-forget) on an algebra let $\beta \vee \gamma$ be the smallest congruence that contains $\beta$ and $\gamma$. It relates $a$ and $b$ if [a chain leads from $a$ to $b$](/atom/alg.closure.congruences) in which any two neighbours are related by $\beta$ or by $\gamma$.

:::atom alg.corners.distributive-congruences | A majority makes congruences distributive
Let $A$ be an algebra with a majority term. Then for all congruences on $A$
$$\alpha \cap (\beta \vee \gamma) = (\alpha \cap \beta) \vee (\alpha \cap \gamma) .$$
:::

*From right to left* it is always true. For the other direction let $a$ and $b$ be related by $\alpha$, and let there be a chain $a = c_0, c_1, \dots, c_k = b$ with steps of $\beta$ and $\gamma$. The chain may leave the class of $a$ under $\alpha$. We must find one that stays inside.

:::pause
Let $a$ and $b$ vote together with each point of the chain: $d_j = m(a, c_j, b)$. Where does [the new chain][^chain] begin and end? Why does it stay in the class of $a$?
+++
$d_0 = m(a, a, b) = a$ and $d_k = m(a, b, b) = b$. If $c_j$ and $c_{j+1}$ are related by $\beta$, then so are $d_j$ and $d_{j+1}$, and the same holds for $\gamma$.

As $b$ is related to $a$ by $\alpha$, the element $d_j = m(a, c_j, b)$ is related to $m(a, c_j, a) = a$. So all $d_j$ are related to $a$ by $\alpha$. So each step is one of $\alpha \cap \beta$ or of $\alpha \cap \gamma$.
:::

[^chain]: ![chain]
  The chain leaves the class of $a$ and $b$. After the vote with $a$ and $b$ it stays inside.

For normal subgroups of a group the corresponding rule fails in general. In the group $\{0, 1\} \times \{0, 1\}$ with addition modulo $2$ take the three subgroups with two elements. Any two of them generate everything, and any two meet only in $0$. So the left side is the first subgroup, and the right side is $\{0\}$.

:::write whole-proof proof | Two at a time, from memory
Let $m$ be a map with $m(x, x, y) = m(x, y, x) = m(y, x, x) = x$ for all $x, y$ in a set $S$. Let $R$ be a set of rows of length $n \ge 2$ with entries in $S$, and suppose that with three rows also the row belongs to $R$ that one gets by applying $m$ in each place. Let $a$ be a row such that for any two places some row in $R$ agrees with $a$ in both. Prove that $a$ belongs to $R$.
+++ hint
Use induction on $n$. Leave out one place.
+++
For $n = 2$ some row in $R$ agrees with $a$ in both places, so it is $a$.

Let $n \ge 3$, and suppose that the claim is true for rows of length $n - 1$. Let $k$ be $1$, $2$ or $3$. Leave out the $k$-th place in all rows. The shortened rows of $R$ are again closed under $m$ in each place, and for any two of the remaining places one of them agrees with the shortened $a$. So by assumption the shortened $a$ is one of them. This means that some $r^k$ in $R$ agrees with $a$ in all places except perhaps the $k$-th.

Look at $m(r^1, r^2, r^3)$, which belongs to $R$. In each place at most one of the three rows can differ from $a$. So at least two entries are those of $a$, and the value of $m$ is the entry of $a$. So $m(r^1, r^2, r^3) = a$.
:::

:::recall guess
This was your answer about the lamps:
:::

The stretches have a vote: from any three points a rule makes one that lies wherever two of the three do. The sets of states of the lamps allow no such rule. Did you look for a difference between line and lamps, or between two sets and three?

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If a rule finds for any three points one that lies in each of the given sets that contains two of them, then finitely many of these sets, at least two, have a common point as soon as any two do.
- For intervals the rule is "the one in the middle". For lattices it is a term.
- A class that is described by laws has a majority term exactly if, in products of finitely many members, at least two, every part is known from its shadows on two places.
- A group with more than one element has no majority term. The triples with sum $0$ in a commutative part show it.
- With a majority term the congruences on an algebra form a distributive lattice.
:::

## Problems

::problem x.alg.corners.meetings

:::write boxes-and-trees proof | Boxes and trees
1. A *box* in space consists of the points $(x, y, z)$ with $x$, $y$, $z$ each in a given interval. At least two, but finitely many boxes are given, and any two of them have a common point. Show that all of them have one.
2. Let $T$ be a finite tree, that is, a connected graph without cycles. Let $a, b, c$ be three of its vertices. Show that there is a vertex that lies on the path from $a$ to $b$, on the one from $b$ to $c$, and on the one from $a$ to $c$.
3. Finitely many subtrees of $T$, at least two, are given, and any two of them have a common vertex. Show that all of them have one.
4. For cycles this is false. Give an example.
+++ hint
For the second part follow the path from $c$ to $a$ until it meets the path from $a$ to $b$ for the first time.
+++
1. Let $m$ take the middle one in each of the three coordinates. If a box contains two of three points, then in each coordinate its interval contains two of the three numbers, and so the middle one. So the box contains the value of $m$. The theorem on the common point applies.
2. The path from $c$ to $a$ ends in $a$, which lies on the path $P$ from $a$ to $b$. Let $v$ be its first vertex on $P$. Follow it from $c$ to $v$, and then go along $P$ to $b$. No vertex is repeated, since before $v$ no vertex lies on $P$. So this is the path from $c$ to $b$, for in a tree there is only one. In the same way, going along $P$ to $a$, one gets the path from $c$ to $a$. So $v$ lies on all three paths.
3. Let $m(a, b, c)$ be such a vertex $v$. A subtree is connected, so with two vertices it contains the path between them. If it contains two of $a, b, c$, it contains $v$. So the theorem applies.
4. In a cycle with three vertices take the three edges, each with its two ends. Any two have a common vertex, and all three have none.
:::

:::write no-polynomial proof | No polynomial votes
1. Is there a polynomial $m(x, y, z)$ with integer coefficients such that $m(x, x, y) = m(x, y, x) = m(y, x, x) = x$ for all *integers* $x, y$?
2. Is there one for which this holds for all $x, y$ modulo $2$?
+++ hint
For the first part look at the terms of degree one.
+++
1. No. If two polynomials with integer coefficients have the same values for all integers, [they have the same coefficients](/atom/ring.poly.identity), since there are infinitely many integers. We use this for the unknowns $x$ and $y$. Let $\alpha x + \beta y + \gamma z$ be the part of degree one of $m$. In $m(x, x, y)$ the part of degree one is $(\alpha + \beta) x + \gamma y$, and this must be $x$. So $\alpha + \beta = 1$ and $\gamma = 0$. In the same way $m(x, y, x) = x$ gives $\alpha + \gamma = 1$ and $\beta = 0$, and $m(y, x, x) = x$ gives $\beta + \gamma = 1$ and $\alpha = 0$. Then $\alpha + \beta = 0$, a contradiction.
2. Yes, $xy + yz + zx$. If two of the three are $1$, or all three, then it is $1$ or $3$, so $1$ modulo $2$. If at most one is $1$, all products are $0$.
:::
