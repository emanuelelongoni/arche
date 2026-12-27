---
id: dev.top.choices.classes.paper-rings
title: What do all local solutions together make?
status: draft
commission: the reading "what-local-choices-make" of the inquiry "sheaves" in docs/proposals/levels, asked for in issue 1582
checks: dev.top.choices.classes.paper-rings/checks/
mathematics: dev.top.choices.classes.paper-rings/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes:
  - {atom: top.sheaves.sheaf, capability: apply}
  - {atom: top.sheaves.cech, capability: apply}
  - {atom: top.sheaves.exact, capability: apply}
---

Cut a paper ring into three strips, and mark on each strip its upper side. Now glue them together again, so that neighbouring strips overlap a little. At each of the [three joints][^ring] there are two ways. You can glue the strip on as it was, so that the marked sides fit. Or you can give its end a half turn first, so that the marked side of the one meets the unmarked side of the other. That makes eight ways in all.

[^ring]: ![ring]
  A ring of three strips, seen from above, with its three joints.

But the marks were our own idea. If you turn over a whole strip before you glue, the ring is the same, and only the mark of this strip is on the other side. So let us count two ways as the same if one can get from one to the other by turning over whole strips.

:::write guess line
How many of the eight ways are left?
:::

## Eight ways, and what remains of them

Write $1$ at a joint where the marks fit and $-1$ at a joint where they do not. Turn over one strip. It has two joints, and at both of them the sign changes. So the number of joints with $-1$ changes by $2$ or by $0$. *Even* remains even, and *odd* remains odd.

:::pause
So at least two ways are left. Why are there not more?
+++
Number the strips $0$, $1$, $2$. Turn strip $1$ if it does not fit to strip $0$. Then turn strip $2$ if it does not fit to strip $1$. Now two joints have the sign $1$, and only the joint between $2$ and $0$ can have the sign $-1$. So each way becomes one of these two.
:::

The even ways give the plain ring: one can choose an upper side for the whole ring. The odd ways give the [*Möbius strip*][^mobius]. Each part of it has an upper side, if one takes only a short part. But no choice of an upper side fits everywhere.

::live top-sheaves/own-ring

[^mobius]: ![mobius]
  A strip whose two ends are to be glued so that the arrows fit. One end needs a half turn. If one walks along the strip once around, one comes back on the other side of the paper.

:::note
*What we do not count.* A paper ring can also be given two half turns before it is closed. Then one can again choose an upper side for the whole, though the ring lies differently in space. Here we ask only how the strips are joined, and not how the ring lies in space.
:::

::drills strips

We have counted *signs up to corrections*, as with [the friends around the lamp](/read/dev.top.sheaves.exact.around-the-lamp). Only the group has changed: instead of whole turns there are the signs $1$ and $-1$, with multiplication. And there is no longer a direction that we want to lift. There is only a ring and the question how to choose a side. What do we need for such a question?

## A problem and its solutions

Take the ring, and an open part $U$ of its middle line. Let $T(U)$ be the set of all ways to choose an upper side over $U$ without a jump. Restrict a choice to a smaller part, and it is a choice there. Choices on several parts that agree wherever two of them meet are together one choice. So $T$ is a [sheaf][^sheaf], but a sheaf of *sets*. One cannot add two choices of an upper side.

[^sheaf]: *Recall.* A sheaf gives each open set $U$ its sections, and sections over open sets that agree wherever two of the sets meet come from exactly one section over the union. [Which properties can be checked near each point?](/read/dev.top.sheaves.sheaf.near-each-point) For sets instead of groups the definition is the same, word for word.

But two choices $s$ and $t$ over the same $U$ can be compared. At each place they say the same or the opposite. So one of them arises from the other by a sign at each place, and this sign does not jump. The signs without jumps are a sheaf of groups $F$. This situation has a name. We write the group with $+$ and $0$. For the signs one has to read multiplication and $1$ instead.

:::atom top.choices.torsor | Solutions that differ by sections
Let $F$ be a sheaf of abelian groups on a space $X$. An *$F$-torsor* is a sheaf of sets $T$ on $X$ on which $F$ acts: from $t$ in $T(U)$ and $a$ in $F(U)$ one gets an element $t + a$ of $T(U)$, with $t + 0 = t$ and $(t + a) + b = t + (a + b)$, and this fits with restriction. Moreover

- for any two $s$ and $t$ in $T(U)$ there is exactly one $a$ in $F(U)$ with $t = s + a$, which is written $t - s$;
- near each point of $X$ there is a solution, that is, $X$ is a union of open sets $U$ for which $T(U)$ is not empty.
:::


:::aloud
$t + a$ | t plus a, or t moved by a
$t - s$ | t minus s, what leads from s to t
$c(T)$ | c of T, the class of T
:::
:::note
*Without a space.* A non-empty set on which a group acts in this way is a [torsor](/read/dev.grp.actions.torsor.points-without-origin): the points of a plane under shifts, or the hours of the day. There one point is as good as any other, but there is always one. Here there is one near each point, and perhaps none for the whole space.
:::

You know several of these. The [continuous angles around the lamp](/read/dev.top.sheaves.exact.around-the-lamp) are a torsor under the whole turns. More generally, the lifts of a section $h$ in an exact sequence $0 \to F \to G \to H \to 0$ are a torsor under $F$. The functions whose derivative is a given continuous function $f$, on open sets of the line, are a torsor under the functions that are constant near each point.

When is there an element of $T(X)$, a solution for the whole? If there is one, call it $s$. Then every solution over $U$ is $s + a$ for exactly one $a$ in $F(U)$. So $T$ looks exactly like $F$ itself. Such a torsor is called *trivial*.

::drills torsors

## The class of a problem

Two $F$-torsors $T$ and $T'$ are *isomorphic* if there are bijections $T(U) \to T'(U)$ for all open $U$ that fit with restriction and with the action of $F$. Then the solutions of both are related to each other in the same way. They can be quite different things: on the line, the functions with derivative $0$ and those with derivative $1$ give isomorphic torsors.

Now let $X$ be covered by finitely many open sets $U_1, \dots, U_m$, and let there be a solution $t_i$ over each $U_i$. We do as before. The differences
$$f_{ij} = t_j - t_i \quad \text{on } U_i \cap U_j$$
satisfy $f_{ij} + f_{jk} = f_{ik}$. They are a [cocycle][^cocycle] with values in $F$. If one chooses other solutions $t_i + b_i$, then $b_j - b_i$ is added to $f_{ij}$. So for this cover the class of $f$ in $\check H^1(\mathcal U, F)$ depends only on $T$. Call it $c(T)$.

[^cocycle]: *Recall.* A cocycle is a family of sections $f_{ij}$ of $F$ over $U_i \cap U_j$ with $f_{ij} + f_{jk} = f_{ik}$ where three sets meet. The families $b_j - b_i$, with $b_i$ in $F(U_i)$, are the corrections. $\check H^1(\mathcal U, F)$ is the group of the cocycles modulo the corrections. [Where is surjectivity lost?](/read/dev.top.sheaves.exact.around-the-lamp)

In the class we have thrown away almost everything: what the solutions are, and what the problem was. What did we lose?

:::atom top.choices.classes | What the class knows
Let $\mathcal U$ be a finite open cover of $X$ and $F$ a sheaf of abelian groups on $X$. We look at the $F$-torsors that have solutions over each set of $\mathcal U$.

- $T$ has a solution over $X$ if and only if $c(T) = 0$.
- $T$ and $T'$ are isomorphic if and only if $c(T) = c(T')$.
- Each element of $\check H^1(\mathcal U, F)$ is the class of such a torsor.
:::

So the class still knows how the solutions are related to each other. Only what they are is lost. For the signs on a ring of three strips the group has two elements, and there are two problems: the plain ring and the Möbius strip.

The first statement is proved as for the lifts. If there is a solution $s$ over $X$, take $t_i = s$, and all differences are $0$. If $f_{ij} = b_j - b_i$, then the solutions $t_i - b_i$ agree and are put together. In the second statement one direction is clear: an isomorphism sends the $t_i$ to solutions of $T'$ with the same differences. For the other one suppose that $T$ and $T'$ have the same class. If we replace the $t'_i$ by suitable $t'_i + b_i$, then $t_i$ and $t'_i$ have *the same* differences $f_{ij}$. Send $t_i$ to $t'_i$, and $t_i + a$ to $t'_i + a$.

:::pause
Why do these bijections on the sets $U_i$ fit together to one isomorphism?
+++
Take a solution $t$ of $T$ over a part of $U_i \cap U_j$. It is $t_i + a$ and also $t_j + b$. Since $t_j = t_i + f_{ij}$, we have $a = f_{ij} + b$. Seen from $U_i$ it is sent to $t'_i + a$, and seen from $U_j$ to $t'_j + b = t'_i + f_{ij} + b$. This is the same. So over each open set the images of the parts of a solution agree and are put together to one solution of $T'$. If one exchanges $T$ and $T'$, one gets the inverse map.
:::

## From the differences back to the problem

The third statement is the most surprising one. Somebody gives you a table of differences $f_{ij}$ that satisfies the rule for three sets, and nothing else. You are to find a problem whose solutions have these differences. Where should the solutions come from?

Take what is there. A solution over $U$ shall be a family $(s_i)$ of sections of $F$, one over each $U \cap U_i$, with
$$s_i - s_j = f_{ij} \quad \text{on } U \cap U_i \cap U_j .$$
A section $a$ of $F$ over $U$ acts by being added to all $s_i$. Think of $s_i$ as the name that somebody in $U_i$ gives to a solution $s$: it says how far $s$ is from their own solution $t_i$. From $s = t_i + s_i = t_j + s_j$ one gets $s_i - s_j = t_j - t_i$. This is why the indices stand in this order. The table says how the names used in $U_i$ and in $U_j$ are translated into each other.

:::pause
Why is the difference of two such families one section of $F$ over $U$? And can you find a family over $U_k$?
+++
For two families $(s_i)$ and $(s'_i)$ we have $s'_i - s_i = s'_j - s_j$ on the overlaps, since both have the differences $f_{ij}$. So these differences are put together to one section $a$ over $U$, and $s'_i = s_i + a$ for all $i$.

Over $U_k$ take $s_i = f_{ik}$, the table itself. By the rule for three sets $f_{ik} - f_{jk} = f_{ij}$. So the rule is exactly what is needed.
:::

::drills names

:::note
*Mind the sign.* If somebody moves their own solution $t_i$ one way, the names $s_i$ move the other way. It is the same with a length and its unit: if the unit is doubled, the number of units is halved.
:::

So a table that passes the test for three always comes from a problem, and one builds the problem out of the table. The same question arises in [another place](/read/dev.grp.sections.cocycle.square-roots): there one chooses an element in each coset of an abelian normal subgroup, and writes down by how much the products come out wrong. The test for such a table has three factors of a product in it, and here it has three sets of a cover. The answer has the same form there, but neither theorem is a case of the other.

## Which corrections are allowed?

Now draw on each of the three strips a scale across it, with $0$ on the middle line. At a joint, compare the two scales. Let $c_{ij}$ be the factor by which one multiplies the reading on strip $i$ to get the reading on strip $j$. If one of the two strips is turned over, the factor is $-1$. If the units on strip $j$ are half as large as those on strip $i$, the factor is $2$. Let the three factors be
$$c_{01} = 1, \qquad c_{12} = 1, \qquad c_{02} = 2 .$$

No place lies on all three strips, so any three factors other than $0$ are allowed. You may change scales. If the readings on strip $i$ are multiplied by $b_i \ne 0$, then $c_{ij}$ becomes $c_{ij} \, b_j / b_i$. Can you make all three factors $1$?

:::write stretch line
Try it. Which number does not change?
:::

With a constant $b_i$ on each strip it is impossible. The number $c_{01} c_{12} / c_{02}$ does not change, and here it is $\frac 12$. One is tempted to conclude that such a ring is twisted in some way, like the Möbius strip.

But who said that $b_i$ has to be constant? Let the unit on strip $2$ [change slowly][^stretch] from one end to the other. Then $b_2$ is $1$ at the joint with strip $1$ and $\frac 12$ at the joint with strip $0$. Now all three factors are $1$. The obstruction has disappeared.

[^stretch]: ![stretch]
  Strip $2$, laid out flat, with lines that join equal readings; the middle line is red. Above, the old scale. Below, the new one: at the left end, the joint with strip $1$, the unit is the old one. At the right end, the joint with strip $0$, it is twice as large.

:::pause
Can one remove a factor $-1$ in the same way, if the other two are $1$?
+++
No. Each $b_i$ is continuous and never $0$, so it has the same sign on its whole strip. If it is negative, the factors at both joints of the strip change their signs. So the sign of $c_{01} c_{12} c_{02}$ never changes. Here it is negative, and for $1$, $1$, $1$ it is positive.
:::

So the question "is there a solution for the whole?" has no answer as long as one does not say which corrections are allowed. In both cases the corrections are real functions without zeros. In the first case they are constant near each point, in the second they are only continuous. The cocycle is the same, but the sheaf is not. With the first sheaf its class is not trivial, and with the second it is.

:::note
*Only the sign counts.* On a metric space and for any finite open cover the classes for the continuous real functions without zeros are the same as [the classes for the signs](/atom/top.choices.signs). What the scales on the strips describe is a family of lines, one for each place of the middle line. It is called a real [line bundle](/atom/top.sheaves.line-bundles). On the circle there are exactly two of them, up to isomorphism, and they belong to our two paper rings.
:::

::drills scales

:::recall guess
Did you find two? Which ways did you count as the same?
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Look at all solutions of a problem together. If any two differ by exactly one element of a group, or by one section of a sheaf, then study the differences.
- On a cover with local solutions, the differences up to corrections determine such a problem up to isomorphism.
- To build an object with given differences, take the families of names that have these differences. This works if the differences satisfy the rule for three sets.
- An obstruction belongs to a problem *and* to the corrections that are allowed. Before you say that something is impossible, say what may be changed.
:::

:::write whole-proof proof | The construction, in full
Let $U_1, \dots, U_m$ be open sets with the union $X$, let $F$ be a sheaf of abelian groups on $X$, and let $(f_{ij})$ be a cocycle. Write out the construction of an $F$-torsor that has solutions over all $U_k$ and whose class is the class of $(f_{ij})$.
+++ hint
Let $T(U)$ be the set of all families $(s_i)$ of sections of $F$ over $U \cap U_i$ with $s_i - s_j = f_{ij}$.
+++ hint
There are four things to show: $T$ is a sheaf, two families differ by exactly one section of $F$, there are solutions over $U_k$, and their differences are the $f_{ij}$.
+++
Let $T(U)$ be the set of all families $(s_i)$ with $s_i$ in $F(U \cap U_i)$ and $s_i - s_j = f_{ij}$ on $U \cap U_i \cap U_j$ for all $i$ and $j$. Families are restricted by restricting each $s_i$. A section $a$ of $F$ over $U$ sends $(s_i)$ to $(s_i + a)$, and the differences do not change.

*A sheaf.* Let families over open sets $V_r$ with the union $U$ agree wherever two of the sets meet. For each $i$ their members with the index $i$ agree, so they come from exactly one section $s_i$ over $U \cap U_i$. The equation $s_i - s_j = f_{ij}$ holds on each $V_r \cap U_i \cap U_j$. So it holds on $U \cap U_i \cap U_j$, since a section of a sheaf is known from its restrictions to the sets of a cover.

*Differences.* For two families over $U$ we have $s'_i - s'_j = s_i - s_j$, so $s'_i - s_i = s'_j - s_j$ on $U \cap U_i \cap U_j$. The sets $U \cap U_i$ cover $U$. So there is exactly one section $a$ of $F$ over $U$ that restricts to $s'_i - s_i$ for each $i$, and it is the only one with $s'_i = s_i + a$ for all $i$.

*Solutions.* Over $U_k$ let $t_k$ be the family with the members $f_{ik}$, which is a section over $U_k \cap U_i$. From $f_{ij} + f_{jk} = f_{ik}$ we get $f_{ik} - f_{jk} = f_{ij}$. So $t_k$ lies in $T(U_k)$. The $U_k$ cover $X$, so $T$ is a torsor.

*The class.* On $U_k \cap U_l$ the family $t_l - t_k$ has the members $f_{il} - f_{ik}$. Since $f_{ik} + f_{kl} = f_{il}$, this is $f_{kl}$ for each $i$. So $t_l = t_k + f_{kl}$, and the class of $T$ is the class of $(f_{ij})$.
:::

## Problems

::problem x.top.choices.roots

:::write many-discs proof | Discs and joints
Take $n$ paper discs with a marked side each. Join them by $e$ narrow paper bridges, so that each bridge joins two different discs and one can get from each disc to each other one along bridges. Two discs may be joined by several bridges. At each bridge the marked sides fit or do not fit. Two ways to join are the same if one becomes the other by turning over whole discs. Show that $2^{e - n + 1}$ ways are left. For which of them can one choose an upper side for the whole?
+++ hint
The signs at the bridges form a group with $2^e$ elements. Which signs can be made by turning over discs?
+++ hint
When do two choices of discs to be turned over have the same effect?
+++
Write a sign at each bridge. All families of signs form a group with $2^e$ elements, with multiplication at each bridge. A choice of the discs that are turned over is a family of $n$ signs $b_i$, with $b_i = -1$ if disc $i$ is turned over. These form a group with $2^n$ elements. The sign at a bridge between $i$ and $j$ is multiplied by $b_i b_j$. This is a homomorphism $\delta$ from the second group to the first, and two ways are the same exactly if they lie in the same coset of its image.

In the kernel of $\delta$ are the families with $b_i b_j = 1$, that is $b_i = b_j$, for every bridge. Since one can get from each disc to each other one along bridges, all $b_i$ are equal then. So the kernel has two elements, all $1$ or all $-1$. The image has $2^n / 2 = 2^{n - 1}$ elements, and there are $2^e / 2^{n - 1} = 2^{e - n + 1}$ cosets.

One can choose an upper side for the whole exactly if one can turn over discs so that all marks fit. This is the coset of the family in which all signs are $1$, the image of $\delta$. So it is exactly one of the ways. For the ring of three strips $n = e = 3$, and there are two ways.
:::

:::write sum-of-problems proof | The sum of two problems
Let $X$ be a space with a finite open cover, and let $h$ and $h'$ be continuous functions on $X$ whose values are directions, that is, degrees up to multiples of $360$. Let each of them have continuous angles over the sets of the cover, and let $T_h$ and $T_{h'}$ be the torsors of their continuous angles, under the sheaf of whole turns. Show that $c(T_{h + h'}) = c(T_h) + c(T_{h'})$. Now cover the plane without $0$ by the three sectors from the lamp, and let $u$ be the class for the direction of $z$. What is the class for the direction of $z^n$, for a whole number $n$?
+++ hint
If $g$ is an angle for $h$ and $g'$ one for $h'$, for what is $g + g'$ an angle?
+++
Over the set $U_i$ let $g_i$ be a continuous angle for $h$ and $g'_i$ one for $h'$. Then $g_i + g'_i$ is a continuous angle for $h + h'$. Let $f_{ij}$ and $f'_{ij}$ be the differences of the $g_i$ and of the $g'_i$, in whole turns. The differences of the sums are $f_{ij} + f'_{ij}$. So the class of $T_{h + h'}$ is the sum of the two classes.

If complex numbers are multiplied, their angles are added. So the direction of $z^n$ is $n$ times that of $z$, for negative $n$ too, and for $n = 0$ it is the constant direction $0$. So its class is $nu$. We have seen at the lamp that the group of this cover is $\mathbb{Z}$, in which $u$ is $-1$. So for $n \ne 0$ there is no continuous angle of $z^n$ on the plane without $0$, and different $n$ give different problems.
:::
