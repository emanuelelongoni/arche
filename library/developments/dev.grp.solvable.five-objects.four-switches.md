---
id: dev.grp.solvable.five-objects.four-switches
title: What can five objects compute?
status: draft
commission: the reading "what-can-five-objects-compute" of the inquiry "solvable" in docs/proposals/levels/designs/solvable.yaml
mathematics: dev.grp.solvable.five-objects.four-switches/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

Four switches are hidden in four rooms. On your shelf stand five books. You have no paper, and you do not trust your memory. So you plan a tour in advance, with sixteen visits. For each visit you fix the room and how you will rearrange the books if the switch there is on. If it is off, you leave the books alone. At the end one look at the shelf shall tell you whether *all four* switches are on. The books shall stand in a new order in this one case only.

:::write guess line
Begin with two switches and four visits. Can you find a plan?
:::

A first idea is to count. Put the books in a circle, and move them one step on for each switch that is on. Four steps show that all four are on. But one switch alone already moves the books, and one had wanted that they move in one case only.

## Undo what you have done

If only one switch is on, the books shall be back. So all the visits to its room together must do nothing, and at least one of them has to do something. With four visits this leaves two for each room, and the second one undoes the first. So visit the first room twice, once for a rearrangement $\alpha$ and once for $\alpha^{-1}$. In between visit the second room, for $\beta$, and after that again, for $\beta^{-1}$.

:::pause
The plan is $\alpha, \beta, \alpha^{-1}, \beta^{-1}$ for the rooms $1, 2, 1, 2$. Where do the books stand in the four cases?
+++
If both switches are off, nothing happens. If only the first is on, one does $\alpha$ and undoes it. If only the second is on, one does $\beta$ and undoes it. If both are on, all four rearrangements are carried out, and this is a commutator. The books have moved exactly if $\alpha$ and $\beta$ do not commute.
:::

*So the commutator of two rearrangements that do not commute is an “and”.* [It is $e$ as soon as one of its entries is $e$][^and], and only then in this plan. Two rearrangements that do not commute exist already with three books, for example two exchanges with one book in common.

[^and]: ![and]
  The plan for two rooms, in the four cases, if $\alpha$ and $\beta$ do not commute.

A note on the order. We write products so that the factor on the right acts first. So a tour carries out a product from its last factor to its first. In what follows a *list* is a product written down, and [who walks takes it from the end][^walk].

[^walk]: One may also write the list down in the reverse order and walk from the left. This is the same tour.

## Join two plans

For four switches take two plans, $P$ for the first two switches and $Q$ for the other two. Each moves the books in one case only. Let $P^{-1}$ be the same list backwards, with every rearrangement undone.

:::pause
What does the list $P, Q, P^{-1}, Q^{-1}$ do? And what must be true of the values of $P$ and $Q$ so that it works?
+++
It is the same idea with plans in place of single visits. If one of the first two switches is off, $P$ gives $e$, and $Q$ and $Q^{-1}$ cancel. If one of the other two is off, $P$ and $P^{-1}$ cancel. If all are on, the value is the commutator of the values of $P$ and $Q$. These two must not commute.
:::

So everything depends on the values. They are commutators themselves. With three books [every commutator is $e$ or a cycle of all three books](/read/dev.grp.solvable.commutators.order-of-factors), and these commute with each other. So the second join fails. With five books [every cycle of three books is a commutator of two such cycles](/read/dev.grp.solvable.rounds.four-books):

$$\begin{gathered} (a\,b\,c) = \alpha\beta\alpha^{-1}\beta^{-1} \\ \text{with}\quad \alpha = (a\,b\,d),\ \ \beta = (a\,c\,e) . \end{gathered}$$

So one decides which cycle one wants at the end, and calculates backwards which cycles the smaller plans must have. This never stops working. Here is the plan for the cycle $(1\,2\,3)$, four visits in a line. In front stands the number of the first of them. Then you see for each visit the room and the cycle.

$$\begin{array}{r|l}
1 & 3\,(1\,2\,3),\ 4\,(1\,4\,5),\ 3\,(1\,3\,2),\ 4\,(1\,5\,4) \\
5 & 1\,(1\,3\,2),\ 2\,(1\,5\,4),\ 1\,(1\,2\,3),\ 2\,(1\,4\,5) \\
9 & 4\,(1\,4\,5),\ 3\,(1\,2\,3),\ 4\,(1\,5\,4),\ 3\,(1\,3\,2) \\
13 & 2\,(1\,5\,4),\ 1\,(1\,3\,2),\ 2\,(1\,4\,5),\ 1\,(1\,2\,3)
\end{array}$$

The numbers in a cycle are the names of the books. $(1\,2\,3)$ means that $2$ is put where $1$ stood, $3$ where $2$ stood, and $1$ where $3$ stood.

::live grp-solvable/tour

If all switches are on, the four blocks rearrange the books by $(1\,5\,3)$, $(1\,4\,2)$, $(1\,3\,5)$ and $(1\,2\,4)$, one after the other. If one is off, two of the blocks do nothing and the other two undo each other.

:::atom grp.layers.five-objects | Five objects can compute an and
(a) Let $n = 2^k$, and let $\sigma$ be a cycle of three of five letters. There is a list of $n^2$ steps, each of which looks at one switch and carries out an even permutation of the five letters if it is on, whose product is $\sigma$ if all $n$ switches are on, and $e$ otherwise.

(b) For every $n \ge 1$ there is a list of this kind with fewer than $4n^2$ steps.

(c) In a commutative group there is no such list for two switches: if the product is $e$ whenever a switch is off, it is $e$ also if both are on.
:::

:::pause
Why does joining give $n^2$ steps? And what does one do for five switches?
+++
Each join doubles the number of switches and makes the list four times as long. One begins with one step for one switch. So for $2^k$ switches one gets $4^k = (2^k)^2$ steps.

For five switches take the plan for eight, and let three of the eight be copies of the first switch. In general let $2^k$ be the smallest power of two with $2^k \ge n$. Then $2^k < 2n$, so $4^k < 4n^2$.
:::

There are shorter lists. For four switches $14$ steps are enough. Let the switches stand for $x = (2\,3)(4\,5)$, $b = (1\,3\,2)$, $c = (1\,4\,5)$ and $d = (1\,3\,4)$, and take the product $\bigl[x[b, c]x^{-1},\, d\bigr]$. If all are on, then $[b, c] = (1\,3\,4)$, and $x$ turns it into $(1\,2\,5)$, and the result is $(1\,2\,3)$. If only $x$ is off, one has the commutator of $d$ with itself, which is $e$. If $b$ or $c$ is off, then $[b, c] = e$, so the first entry of the outer commutator is $e$. If $d$ is off, its second entry is $e$. How short a list can be is not a question for us here.

::drills lists

## Where the order does not matter

Why can no clever plan work with rearrangements that commute? Then the steps of a list may be sorted by the switch. So the result is $u \cdot v$, where $u$ depends only on the first switch and $v$ only on the second. Write $u_1, v_1$ for on and $u_0, v_0$ for off. Then

$$u_1v_1 \cdot u_0v_0 = u_1v_0 \cdot u_0v_1 .$$

:::pause
Finish the proof.
+++
On the right both factors are results with one switch off, so they are $e$. The factor $u_0v_0$ on the left is the result with both off, and it is $e$. So $u_1v_1 = e$.
:::

This holds [even if one may also act when a switch is off][^off]. *Four results are tied together by one equation. So one of them cannot be the only one that is different.*

[^off]: This is what one needs in order to ask whether a switch is *off*. One rearranges the books if it is off, and does nothing if it is on.

:::write tied line
A friend has a plan with rearrangements that all commute. The books are back if only the first switch is on, and if only the second is on, and if both are off. What do you tell them about the case where both are on, and why?
:::

::drills shifts

## How much can one do in this way?

With the plan for “and” one also gets “or”: some switch is on exactly if not all are off. So one asks for off instead of on. At the end one undoes the cycle in any case, whatever the switches say. Then the books have moved exactly if some switch is on. So one can build up more complicated questions. David Barrington found [what one gets in the end][^barr]. He presented it in $1986$, and the full article appeared in $1989$.

[^barr]: The yes-or-no questions that lists with five letters answer, if the length may grow like a power of $n$, are the same as those that circuits answer whose depth grows like the logarithm of $n$ and whose gates have two inputs. For each $n$ one may choose a list or a circuit. This is quoted and not proved here.

And smaller groups? One must not say that they fail altogether.

:::write four-books line
With four books there are also rearrangements that do not commute. And the commutators of two such pairs need not commute either: $[(1\,2), (1\,3)] = (1\,2\,3)$ and $[(1\,2), (1\,4)] = (1\,2\,4)$, and the commutator of these two is $(1\,2)(3\,4)$. For how many switches would you expect that joining halves works? Recall how many rounds of commutators one needs until all four books are back.
:::

It works for four switches, but not for eight. For with four books the third round of joining two halves always gives $e$. *What the group of the four books lacks is not the “and” but the possibility to join halves again and again.* Every solvable group lacks this: after a fixed number of such rounds the result is always $e$. With four books one can still reach every number of switches by adding them one at a time. But then the lists grow like $2^n$ and not like $n^2$.

::problem x.grp.layers.three-books

:::write whole-proof proof | The join, with nothing in front of you
Let there be, for each cycle of three of five letters and for $m$ switches, a list with $L$ steps whose product is this cycle if all $m$ switches are on, and $e$ otherwise. Prove that for each such cycle and $2m$ switches there is one with $4L$ steps.
+++ hint
Write $\sigma = (a\,b\,c)$ as a commutator.
+++
Let $\sigma = (a\,b\,c)$, and let $d, e$ be the other two letters. Put $\alpha = (a\,b\,d)$ and $\beta = (a\,c\,e)$. Then $\alpha\beta\alpha^{-1}\beta^{-1} = \sigma$: from the right, $a \to e \to e \to a \to b$, $b \to b \to a \to c \to c$, $c \to a \to d \to d \to a$, $d \to d \to b \to b \to d$ and $e \to c \to c \to e \to e$.

Let $P$ be a list for the first $m$ switches and $\alpha$, and $Q$ one for the other $m$ switches and $\beta$. Reverse $P$ and replace each permutation by its inverse. This list $P^{-1}$ has as product the inverse of that of $P$, for the same positions of the switches. In the same way form $Q^{-1}$. The list $P, Q, P^{-1}, Q^{-1}$ has $4L$ steps.

If all switches are on, its product is $\alpha\beta\alpha^{-1}\beta^{-1} = \sigma$. If one of the first $m$ is off, $P$ and $P^{-1}$ have the product $e$. Then $Q$ and $Q^{-1}$ are left, and their products are inverse to each other. So the product is $e$. If one of the other $m$ is off, $Q$ and $Q^{-1}$ have the product $e$, and $P$ and $P^{-1}$ cancel.
:::

:::recall guess
This was your plan for two switches:
:::

If it works, both switches occur in it, and with four visits each of them twice. For a switch that you ask only once would move the books alone, or do nothing at all. Three books would have been enough. Take it as the plan $P$ for the first two switches, and look for a plan $Q$ for the other two. When can you join them?

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- $\alpha\beta\alpha^{-1}\beta^{-1}$ is $e$ as soon as $\alpha$ or $\beta$ is $e$. If they do not commute, it is $e$ only then. So it says “and”.
- Plans can be joined like single steps. This needs values that do not commute, again and again.
- With five letters it goes on for ever, because a cycle of three is a commutator of two such cycles.
- For $n$ switches fewer than $4n^2$ steps are enough. Joining halves need not give the shortest list. For four switches it gives $16$ steps, and $14$ are enough.
- In a commutative group it is impossible for two switches, because one equation ties the four results together.
:::
