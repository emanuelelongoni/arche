---
id: dev.grp.actions.lucas-congruence.rings-of-beads
title: What do rings of beads know about prime numbers?
status: draft
commission: the entry "numbers" in docs/vision/maps/orbit-sums.md (inquiry "orbit sums", a tangent)
checks: dev.grp.actions.lucas-congruence.rings-of-beads/checks/
purpose: >-
  Turn a ring of p beads, turn the columns of a table with p rows, turn a tour through p points on a
  circle. Each time a group of order p acts and one can see what it leaves unchanged. The fixed-point
  congruence then gives three theorems about whole numbers: Fermat's, Lucas's congruence for binomial
  coefficients, and Wilson's.
raised: 2026-12-27
mathematics-changed: yes
assumes:
  - {atom: grp.actions.fixed-point-congruence, capability: apply}
  - {atom: grp.actions.orbit-stabiliser-finite-count, capability: state}
mathematics: dev.grp.actions.lucas-congruence.rings-of-beads/mathematics.yaml
---

Thread five beads on a ring, each red, white or blue. How many different rings are there, if a ring may be turned but not turned over?

:::write guess line
There are $3^5 = 243$ ways to put colours on five places. Guess how many different rings there are, and why $243/5$ cannot be the answer.
:::

Turning puts these arrangements into families, the orbits, and [a family usually has five members][^five], one for each position of the ring. The exceptions are the rings of one colour, and there are three of those. So there are

$$\frac{243 - 3}{5} + 3 = 48 + 3 = 51$$

rings. The division came out even. It had to, because the $240$ arrangements really were sorted into fives.

:::recall guess
Did you see that the rings of one colour have to be counted apart? They are what a turn leaves unchanged. Each is a family of one, not of five, and so one may not simply divide by five.
:::

[^five]: ![five]
  One ring in its five positions. As $5$ is prime, no smaller turn brings it back, unless all the beads have one colour.

## Fermat's congruence

There was nothing special about three colours. With $a$ colours and $p$ beads, where $p$ is a prime, a group of order $p$ turns the $a^p$ arrangements. Those that do not change are the $a$ arrangements of one colour. So the fixed-point congruence gives a theorem.

:::atom grp.actions.fermat-congruence-by-rotating-words | Fermat's congruence
If $p$ is a prime and $a$ is a whole number, then

$$a^p \equiv a \pmod p .$$
:::

One usually meets this theorem as a fact about multiplication modulo $p$. Here it says that $a^p - a$ things can be sorted into heaps of $p$. (We counted colours, so $a$ was not negative. But if a multiple of $p$ is added to $a$, neither side changes modulo $p$. So the congruence holds for negative $a$ too.)

::drills count-rings

We did use that $p$ is a prime. Try it with four beads.

::drills four-beads

With four beads [half a turn can bring a ring back][^four].

[^four]: ![four]
  Two colours in turn. This family has only two members, although there are four positions.

## Turning the columns of a table

The method asks for a set whose size is the number we care about, a group of order $p$ that acts on it, and a clear view of what does not change. Let us see what it says about the binomial coefficient $\binom{pa}{pb}$ with $a \ge b \ge 0$, the number of ways to choose $pb$ things from $pa$.

Put the $pa$ things into a table with $p$ rows and $a$ columns, and [turn every column at once][^columns]: each thing moves down one place, and the one at the bottom goes to the top. A choice of $pb$ things is carried to a choice of $pb$ things again.

[^columns]: ![columns]
  Six things out of fifteen, with $p = 3$. Filled dots are chosen. When the columns turn, the choice on the left moves and the one on the right stays.

:::pause
Which choices does this leave unchanged, and how many are there?
+++
If a thing is chosen and the choice does not change, then everything in its column is chosen. So the choice consists of whole columns, and every choice of whole columns stays. With $pb$ things that makes $b$ columns out of $a$, and there are $\binom{a}{b}$ such choices.
:::

:::atom grp.actions.lucas-congruence | A congruence for binomial coefficients
Let $p$ be a prime, and let $a \ge b \ge 0$ be whole numbers. Then

$$\binom{pa}{pb} \equiv \binom{a}{b} \pmod p .$$
:::

So a common factor $p$ [can be struck out][^elsewhere] above and below, as long as one only asks for the remainder modulo $p$. And one can do it again. If $m$ is any positive whole number and $n \ge 1$, then striking out $p$ a total of $n$ times gives

[^elsewhere]: Polynomials know this too. With coefficients modulo $p$ one has [$(1 + X)^p = 1 + X^p$](/read/dev.ring.cancel.power-additive.a-lost-mark), so $(1 + X)^{pa} = (1 + X^p)^a$. Compare the coefficients of $X^{pb}$. Each factor $1 + X^p$ is a column, chosen as a whole or not at all.

$$\binom{p^n m}{p^n} \equiv \binom{p^{n-1} m}{p^{n-1}} \equiv \cdots \equiv \binom{m}{1} = m \pmod p .$$

This is worth remembering. It says that when $p$ does not divide $m$, it does not divide the number of ways to choose $p^n$ things from $p^n m$ either, although that number may be enormous.

::live grp-actions/columns

::drills columns

## Tours of a circle

Place $p$ points at equal distances round a circle. A *tour* starts at one of the points, visits each of the others once, and returns. We count two tours as the same when they pass through the points in the same cyclic order, wherever they start. So we may start at the top, and then the other $p - 1$ points can come in any order: there are $(p-1)!$ tours.

Turn the circle by one place. Every tour becomes a tour. [Which ones come out the same?][^stars]

[^stars]: ![stars]
  Tours of five points. The first two are unchanged by the turn, and so are the same two run backwards. The third moves, and it has five positions.

If a tour does not change when the circle is turned, then all its steps are alike. Number the points round the circle, modulo $p$. The turn carries the step from $i$ to $i + k$ to the step from $i + 1$ to $i + 1 + k$. An unchanged tour contains this step too, and only one step of the tour leaves the point $i + 1$. So if one step goes $k$ places round, in the direction of the turn, all do. So the tour is determined by the number $k$, which is one of $1, 2, \dots, p-1$. And each of these does give a tour that stays. After $j$ steps one is $jk$ places from the start. One is back only when $p$ divides $jk$, and since $p$ is a prime that does not divide $k$, the first $j > 0$ for which this happens is $j = p$. [For six points this is not so.][^sixpoints] For five points these are the pentagon and the star, each in two directions.

::live grp-actions/tour

[^sixpoints]: ![six]
  Six points. With steps of one place one comes everywhere, with steps of two places only to every second point. The hollow points are left out.

So there are $(p-1)!$ tours, and $p - 1$ of them stay. So $(p-1)!$ leaves the same remainder modulo $p$ as $p - 1$, or as $-1$.

:::atom grp.foundations.wilson-theorem | Wilson's theorem
If $p$ is a prime, then

$$(p-1)! \equiv -1 \pmod p .$$
:::

In the language of groups, a tour is a cycle of length $p$ in $S_p$, and [turning the circle is conjugation][^conj] by the cycle that goes round it. The tours that stay are the ones that commute with it, and we have just seen that they are its own powers, except the identity.

[^conj]: To conjugate a cycle by $g$ is to replace each entry $i$ by $g(i)$, that is, to move the tour by $g$.

::drills tours

## What to take with you

- To prove a congruence modulo $p$, look for a set whose size is one side and a group of order $p$ that acts on it. The other side is the number of things that do not change.
- A thing that a turn by one place leaves alone is made of equal parts: one colour, whole columns, equal steps.
- For a number that is not prime, a smaller turn may already bring something back. Then there can be heaps of other sizes besides $1$ and the full number.

:::write whole-proof proof | Two congruences from memory
Let $p$ be a prime, and let $a \ge b \ge 0$ be whole numbers. Prove that $a^p$ leaves the same remainder modulo $p$ as $a$, and that $\binom{pa}{pb}$ leaves the same remainder modulo $p$ as $\binom{a}{b}$. Use a group of order $p$ both times.
+++ hint
For the first, colour a ring of $p$ beads. For the second, put $pa$ things into a table with $p$ rows. What does a turn leave unchanged?
+++
A cyclic group of order $p$ turns a ring with $p$ places. It acts on the $a^p$ ways to colour the places with $a$ colours. A colouring that a turn by one place leaves unchanged has the same colour at every place, and every colouring of one colour is unchanged. So there are $a$ fixed points, and the fixed-point congruence gives $a^p \equiv a \pmod p$.

Put $pa$ things into a table with $p$ rows and $a$ columns. Let the group turn all columns at once. It acts on the choices of $pb$ things, and there are $\binom{pa}{pb}$ of these. An unchanged choice that contains a thing contains the whole column of this thing. So it consists of whole columns, and there are $b$ of them. Conversely, every choice of $b$ columns gives an unchanged choice. So there are $\binom{a}{b}$ fixed points, and the congruence follows.
:::

## Problems

The second turns the question round, and asks which finite groups obey the fixed-point congruence for every action.

::problem x.grp.sylow.existence.01

::problem x.grp.actions.fixed-point-congruence.14
