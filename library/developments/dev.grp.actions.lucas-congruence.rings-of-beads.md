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
assumes:
  - {atom: grp.actions.fixed-point-congruence, capability: apply}
  - {atom: grp.actions.orbit-stabiliser-finite-count, capability: state}
---

Thread five beads on a ring, each red, white or blue. How many different rings are there, if a ring may be turned but not turned over?

If the ring could not be turned there would be $3^5 = 243$. Turning puts these arrangements into families, and [a family usually has five members][^five], one for each position of the ring. The exceptions are the rings of one colour, and there are three of those. So there are

$$\frac{243 - 3}{5} + 3 = 48 + 3 = 51$$

rings. The division came out even. It had to, because the $240$ arrangements really were sorted into fives.

[^five]: ![five]
  One ring in its five positions. As $5$ is prime, no smaller turn brings it back, unless all the beads have one colour.

## Fermat's congruence

There was nothing special about three colours. With $a$ colours and $p$ beads, where $p$ is a prime, a group of order $p$ turns the $a^p$ arrangements. Those that do not change are the $a$ arrangements of one colour.

:::atom grp.actions.fermat-congruence-by-rotating-words | Fermat's congruence
If $p$ is a prime and $a$ is a whole number, then

$$a^p \equiv a \pmod p .$$
:::

One usually meets this theorem as a fact about multiplication modulo $p$. Here it says that some things can be sorted into heaps of $p$.

We did use that $p$ is a prime. Try it with four beads.

::check check-01

## Turning the columns of a table

The method asks for a set whose size is the number we care about, a group of order $p$ that acts on it, and a clear view of what does not change. Let us see what it says about the binomial coefficient $\binom{pa}{pb}$, the number of ways to choose $pb$ things from $pa$.

Put the $pa$ things into a table with $p$ rows and $a$ columns, and [turn every column at once][^columns]: each thing moves down one place, and the one at the bottom goes to the top. A choice of $pb$ things is carried to another choice of $pb$ things.

[^columns]: ![columns]
  Six things out of fifteen, with $p = 3$. On the left the choice moves when the columns turn. On the right it consists of whole columns, and stays.

:::pause
Which choices does this leave unchanged, and how many are there?
+++
If a thing is chosen and the choice does not change, then everything in its column is chosen. So the choice consists of whole columns. With $pb$ things that makes $b$ columns out of $a$, and there are $\binom{a}{b}$ such choices.
:::

:::atom grp.actions.lucas-congruence | A congruence for binomial coefficients
Let $p$ be a prime, and let $a \ge b \ge 0$ be whole numbers. Then

$$\binom{pa}{pb} \equiv \binom{a}{b} \pmod p .$$
:::

So a common factor $p$ can be struck out above and below, as long as one only asks for the remainder modulo $p$. And one can do it again. If $m$ is any positive whole number, then striking out $p$ a total of $n$ times gives

$$\binom{p^n m}{p^n} \equiv \binom{p^{n-1} m}{p^{n-1}} \equiv \cdots \equiv \binom{m}{1} = m \pmod p .$$

This is worth remembering. It says that when $p$ does not divide $m$, it does not divide the number of ways to choose $p^n$ things from $p^n m$ either, although that number may be enormous.

::check check-02

## Tours of a circle

Place $p$ points at equal distances round a circle. A *tour* starts at one of the points, visits each of the others once, and returns. We count two tours as the same when they pass through the points in the same cyclic order, wherever they start. So we may start at the top, and then the other $p - 1$ points can come in any order: there are $(p-1)!$ tours.

Turn the circle by one place. Every tour becomes a tour. [Which ones come out the same?][^stars]

[^stars]: ![stars]
  Tours of five points. The first two are unchanged by the turn, and so are the same two run backwards. The third moves, and it has five positions.

If a tour does not change when the circle is turned, then all its steps are alike. If the first step goes $k$ places round, so does the next, and the next. So the tour is determined by the number $k$, which is one of $1, 2, \dots, p-1$. And each of these does give a tour, because $p$ is a prime: steps of $k$ places come back to the start only after they have been everywhere. For five points these are the pentagon and the star, each in two directions.

So there are $(p-1)!$ tours, and $p - 1$ of them stay.

:::atom grp.foundations.wilson-theorem | Wilson's theorem
If $p$ is a prime, then

$$(p-1)! \equiv -1 \pmod p .$$
:::

In the language of groups, a tour is a cycle of length $p$ in $S_p$, and [turning the circle is conjugation][^conj] by the cycle that goes round it. The tours that stay are the ones that commute with it, and we have just seen that they are its own powers.

[^conj]: To conjugate a cycle by $g$ is to replace each entry $i$ by $g(i)$, that is, to move the tour by $g$.

::check check-03

## What to take with you

- To prove a congruence modulo $p$, look for a set of that size and a group of order $p$ that acts on it. The other side of the congruence is what does not change.
- A thing that a turn leaves alone is made of equal parts: one colour, whole columns, equal steps.
- For a number that is not prime, a smaller turn may already bring something back. Then the heaps are no longer all of one size.

## Problems

The second turns the question round, and asks which groups obey the congruence.

::problem x.grp.sylow.existence.01

::problem x.grp.actions.fixed-point-congruence.14
