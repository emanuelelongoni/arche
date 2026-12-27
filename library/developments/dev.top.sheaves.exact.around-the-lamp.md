---
id: dev.top.sheaves.exact.around-the-lamp
title: Where is surjectivity lost?
status: draft
commission: the reading "where-surjectivity-lost" of the inquiry "sheaves" in docs/proposals/levels, asked for in issue 1582
checks: dev.top.sheaves.exact.around-the-lamp/checks/
mathematics: dev.top.sheaves.exact.around-the-lamp/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes:
  - {atom: top.sheaves.sheaf, capability: apply}
  - {atom: top.sheaves.stalks, capability: apply}
  - {atom: grp.cosets.quotient-group, capability: apply}
---

A lamp stands on a square. At each place around it we want to write its direction, seen from the lamp, as a number of degrees: $0$ in the east, $90$ in the north, and so on. Places close to each other are to get numbers close to each other. No jumps!

[Three friends][^lamp] share the work. Each takes a little more than a third of the way around. The first writes the numbers from $-75$ to $75$, the second those from $45$ to $195$, and the third those from $165$ to $315$, always without the two ends. None of them has a jump. Then they compare the places where two of them have written. The first and the second agree. The second and the third agree. The third and the first do not: where the one wrote $300$, the other wrote $-60$.

[^lamp]: ![lamp]
  The square from above, with the lamp in the middle. Each friend has written numbers in one sector. The arcs have different sizes only to keep them apart. In the shaded overlaps two friends have written.

:::write guess line
Which of the three has made a mistake? How would you correct it?
:::

## The mistake that moves

The difference between $300$ and $-60$ is $360$, one full turn. The two numbers belong to the same direction. So let the third friend subtract $360$ everywhere. Now they agree with the first. But the second wrote $180$ in the west, and the third now has $-180$ there. The mistake has moved.

What is each friend allowed to do? The direction of a place fixes its number only up to whole turns. If a friend writes other numbers, also without a jump, then the new number minus the old one is a whole number of turns at each place. It cannot jump, and [the sector is in one piece][^piece]. So it is the same whole number everywhere in the sector. The first friend can add $n_0$ turns, the second $n_1$ and the third $n_2$, and that is all.

[^piece]: Walk from one place of the sector to another. A continuous function along this way that has only whole numbers as values is constant, by the intermediate value theorem.

Let $c_{01}$ be what the second friend wrote minus what the first wrote, counted in turns, at the places which they share. In the same way let $c_{12}$ be the third minus the second, and $c_{02}$ the third minus the first. At the beginning
$$c_{01} = 0, \qquad c_{12} = 0, \qquad c_{02} = 1 .$$

:::aloud
$c_{01}$ | c zero one
$\pi \colon G \to H$ | pi from G to H
$0 \to F \to G \to H \to 0$ | zero to F to G to H to zero
$\check H^1(\mathcal U, F)$ | H one check of the cover U with values in F
:::

:::pause
By how much do $c_{01}$, $c_{12}$ and $c_{02}$ change if the friends add $n_0$, $n_1$ and $n_2$ turns? Can they all become $0$?
+++
They change by $n_1 - n_0$, by $n_2 - n_1$ and by $n_2 - n_0$. Add the first two changes, and you get the third. So the number $c_{01} + c_{12} - c_{02}$ does not change at all. At the beginning it is $-1$. If all three were $0$, it would be $0$. So they can never all become $0$.
:::

So nobody has made a mistake. Each friend has done the work as well as it can be done, and the work as a whole [cannot be done][^unrolled]. We have shown a theorem: *there is no continuous function on the square without the lamp that gives each place an angle of its direction from the lamp.* For if there were one, the friends could copy it, and all differences would be $0$.

[^unrolled]: ![unrolled]
  The way around the lamp, laid out flat. The two upright lines mark the same place. The numbers of the three friends lie on one rising line; its three parts are drawn a little apart. At the second upright line it is one turn higher than at the first.

:::note
*You have met this before.* On [a square tower](/read/dev.comb.heights.loops.which-sign-is-wrong) four stairs lead from corner to corner, and a sign on each says that it goes up. No single sign was the wrong one. The friends are like the corners of a tower with three corners, and the $c_{ij}$ are like the signs. We shall see that this is more than a likeness.
:::

::drills friends

## What the friends have in common

Three things played a part: directions, numbers, and whole turns. Each of them gives a [sheaf][^sheaf] on the space $X$ of all places except the lamp.

[^sheaf]: A rule that gives each open set $U$ an abelian group $F(U)$ of *sections*, with restrictions to smaller open sets, such that sections over open sets that agree wherever two of the sets meet come from exactly one section over the union. The *germ* of a section at a point is what remains of it if one looks only near the point. [Which properties can be checked near each point?](/read/dev.top.sheaves.sheaf.near-each-point)

- $H(U)$ consists of the continuous functions that give each place of $U$ a direction. Directions are numbers of degrees up to multiples of $360$, and they can be added. *Continuous* means that near each point the direction can be given by a continuous number.
- $G(U)$ consists of the continuous functions from $U$ to the real numbers.
- $F(U)$ consists of the functions from $U$ to the whole numbers that are constant near each point.

A number has a direction. This is a map $\pi \colon G \to H$. And $n$ turns are $360n$ degrees. This is a map $\iota \colon F \to G$. A continuous function of numbers has the direction $0$ everywhere exactly if its values are whole turns, and then it comes from $F$. And $\pi$ is surjective in [the sense that is right for sheaves][^surjective], though our $h$ in $H(X)$, the direction seen from the lamp, does not come from $G(X)$.

[^surjective]: A map of sheaves is called *surjective* if each section is, near each point, the image of a section. That is the same as being onto on all germs. It need not be onto on the sections over the whole space.

This pattern occurs again and again. One says that $0 \to F \to G \to H \to 0$, with the maps $\iota$ and $\pi$, is an *exact sequence* of sheaves of abelian groups if the following holds for the germs at each point: $\iota$ is one-to-one, $\pi$ is onto, and $\pi$ sends to $0$ exactly the image of $\iota$. Whole turns, numbers and directions are such a sequence.

From now on let $0 \to F \to G \to H \to 0$ be any exact sequence of sheaves on any space $X$. The condition speaks of germs. What does it say about sections? The map $\iota$ is one-to-one on the sections over each open set $U$, because a section of a sheaf whose germs are all $0$ is $0$. And a section $g$ of $G$ over $U$ with $\pi(g) = 0$ is $\iota(f)$ for exactly one section $f$ of $F$ over $U$.

:::pause
Why does the last sentence hold? You know that near each point $g$ is the image of a section of $F$.
+++
On $U_i$ let $g = \iota(f_i)$, where the $U_i$ cover $U$. On $U_i \cap U_j$ the sections $f_i$ and $f_j$ have the same image $g$. Since $\iota$ is one-to-one, they agree there. So they come from one section $f$ over $U$, because $F$ is a sheaf. And $\iota(f)$ agrees with $g$ on each $U_i$, so $\iota(f) = g$.
:::

So on the left nothing is lost. With $\pi$ one cannot argue like this, because it need not be one-to-one. If something is lost, it is lost there.

## The rule for the differences

Let $h$ be a section of $H$ over $X$. We ask for a section $g$ of $G$ over $X$ with $\pi(g) = h$, a *lift* of $h$. Suppose that $X$ is covered by finitely many open sets $U_1, \dots, U_m$, and that we have found a lift $g_i$ over each $U_i$. On $U_i \cap U_j$ the lifts $g_i$ and $g_j$ have the same image, so $\pi(g_j - g_i) = 0$. So their difference comes from $F$:
$$\iota(f_{ij}) = g_j - g_i \quad \text{with } f_{ij} \text{ in } F(U_i \cap U_j) .$$

:::note
*In a group.* Two elements of the same coset of a normal subgroup $N$ differ by an element of $N$. It is the same thought, on each $U_i \cap U_j$. If one chooses [an element $s(x)$ in each coset $x$](/read/dev.grp.sections.cocycle.square-roots), one compares $s(x)\,s(y)$ with $s(xy)$, and there too a rule for three factors comes out.
:::

:::pause
What can you say about $f_{ij}$, $f_{jk}$ and $f_{ik}$ at places that lie in all three sets $U_i$, $U_j$ and $U_k$? Why did we not see this rule with the three friends?
+++
There $(g_j - g_i) + (g_k - g_j) = g_k - g_i$. Since $\iota$ is one-to-one, $f_{ij} + f_{jk} = f_{ik}$. No place belongs to all three friends. So the rule said nothing about their numbers $0$, $0$, $1$, and they did not break it.
:::

What other lifts are there? On $U_i$ one can replace $g_i$ by $g_i + \iota(s_i)$ with a section $s_i$ of $F$ over $U_i$, and these are all. Then $f_{ij}$ is replaced by $f_{ij} + s_j - s_i$. In this way we have turned a question about $H$ and $G$ into one about $F$ alone.

:::atom top.sheaves.cech | Differences up to corrections
Let $F$ be a sheaf of abelian groups on $X$, and let $\mathcal U$ be a cover of $X$ by finitely many open sets $U_1, \dots, U_m$.

A *cocycle* is a family of sections $f_{ij}$ of $F$ over $U_i \cap U_j$, one for all $i$ and $j$, with
$$f_{ij} + f_{jk} = f_{ik} \quad \text{on } U_i \cap U_j \cap U_k .$$
For sections $s_i$ of $F$ over $U_i$ the family $s_j - s_i$ is a cocycle. Let us call it a *correction*.

The group of all cocycles modulo the subgroup of the corrections is written $\check H^1(\mathcal U, F)$. It is called the *first cohomology group* of the cover (this $\check H$ has nothing to do with a sheaf called $H$), and the coset of a cocycle is its *class*.
:::

:::note
*Two equal indices.* For $i = j = k$ the rule gives $f_{ii} = 0$, and for $k = i$ it gives $f_{ji} = -f_{ij}$. So for three sets it is enough to know $f_{01}$, $f_{12}$ and $f_{02}$. In other books a correction is called a *coboundary*.
:::

::drills rule

## What the class knows

:::atom top.sheaves.exact | The class of a lifting problem
Let $0 \to F \to G \to H \to 0$ be an exact sequence of sheaves of abelian groups on $X$, and let $h$ be a section of $H$ over $X$. Suppose that $h$ has lifts $g_i$ over the sets $U_i$ of a finite open cover $\mathcal U$.

Then the differences of the $g_i$ are a cocycle with values in $F$. Its class $\partial h$ in $\check H^1(\mathcal U, F)$ does not depend on the choice of the lifts. And $h$ has a lift over all of $X$ if and only if $\partial h = 0$.
:::

So for such an $h$ nothing is lost near any point, and nothing over any of the sets $U_i$. If a lift is lost, it is lost between them. And what prevents it is an element of a group that is made from $F$ and the cover alone. Whoever knows that $\check H^1(\mathcal U, F) = 0$ need not look at $h$ any more, nor at $G$: every $h$ that has lifts on the sets of the cover has one on the whole.

:::write whole-proof proof | When the class is zero
Prove the last sentence of the statement: $h$ has a lift over $X$ if and only if the class of the differences $f_{ij}$ is $0$.
+++ hint
If the class is $0$, then $f_{ij} = s_j - s_i$. What does this say about the lifts $g_i$? Which other lifts will agree?
+++
Let $f_{ij} = s_j - s_i$ with sections $s_i$ of $F$ over $U_i$. Then $g_j - g_i = \iota(s_j) - \iota(s_i)$ on $U_i \cap U_j$. So $g_i - \iota(s_i)$ and $g_j - \iota(s_j)$ agree there. Since $G$ is a sheaf, there is a section $g$ of $G$ over $X$ whose restriction to each $U_i$ is $g_i - \iota(s_i)$. On $U_i$ we have $\pi(g) = \pi(g_i) = h$, since $\pi$ sends $\iota(s_i)$ to $0$. Since $H$ is a sheaf, $\pi(g) = h$ on $X$.

Conversely, let $g$ be a lift of $h$ over $X$. On $U_i$ the lifts $g_i$ and $g$ differ by a section of $F$, say $g_i - g = \iota(s_i)$. Then $\iota(f_{ij}) = g_j - g_i = \iota(s_j - s_i)$. Since $\iota$ is one-to-one, $f_{ij} = s_j - s_i$, and the class is $0$.
:::

::drills proof

:::note
*Which cover?* That $\pi$ is surjective says only that $h$ has lifts on the sets of *some* open cover, and perhaps infinitely many sets are needed. The theorem begins with a finite cover on whose sets there are lifts. For the friends we had one.
:::

## The lamp once more

What is the group for the three sectors and the whole numbers? The sectors and their three overlaps are in one piece each. So a section over any of them is one whole number. No place lies in all three sectors, so any three numbers $c_{01}$, $c_{12}$, $c_{02}$ give a cocycle, with $c_{ji} = -c_{ij}$ and $c_{ii} = 0$. And three numbers are a correction exactly if $c_{01} + c_{12} = c_{02}$.

:::pause
You have seen why corrections satisfy this. Why is it enough? And what is $\check H^1(\mathcal U, F)$?
+++
Take $s_0 = 0$, $s_1 = c_{01}$ and $s_2 = c_{02}$. The differences are $c_{01}$, $c_{02} - c_{01} = c_{12}$ and $c_{02}$.

So $c \mapsto c_{01} + c_{12} - c_{02}$ is a homomorphism to $\mathbb{Z}$ that sends exactly the corrections to $0$. It is onto, since $(n, 0, 0)$ goes to $n$. It makes $\check H^1(\mathcal U, F)$ isomorphic to $\mathbb{Z}$. The class of the direction seen from the lamp goes to $-1$.
:::

On a sector every continuous function of directions has a lift, as in the case of the friends. So for each such function on $X$ the obstruction is a single whole number. Up to the sign, which comes from our way of counting, it says how often the direction turns around while one walks once around the lamp against the clock; turns with the clock count as negative. For a function of directions that makes two turns on the way it would be $-2$, and for one that turns forward and then back again it would be $0$.

::live top-sheaves/own-friends

::drills directions

In the group we have found the tower again. Draw a point for each friend, and an edge if two of them share some places. Then the $c_{ij}$ are differences on a triangle, the $s_i$ are heights, and *cocycle modulo correction* means *differences up to those that come from heights*. For every finite graph that is connected and has no loops or double edges there is a space with a cover for which this is [a theorem](/atom/top.choices.heights): for the space take the drawing of the graph, and for each vertex the set of the vertex and its edges without their other ends.

:::note
*For readers who know complex analysis.* The same three sectors show that the function $z$ has no holomorphic logarithm on the plane without $0$. There $G$ consists of the holomorphic functions, $H$ of those without zeros, and $\pi$ sends $g$ to $e^g$: [the exponential sequence](/atom/top.sheaves.exponential).
:::

:::recall guess
Whom did you accuse? And did your correction move the mistake, or remove it?
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If something can be done near each point and not on the whole, do it on the sets of a cover, and compare where two of them meet.
- Two solutions of the same problem differ by something simpler. Go on with the differences, and forget the problem.
- Ask what the allowed corrections do to the differences. What they cannot change is the obstruction.
- That $\iota(f_{ij}) = g_j - g_i$ does not make $f$ a correction, because the $g_i$ need not come from $F$.
:::

## Problems

:::write two-friends proof | Two friends are enough
Two friends share the work around the lamp. The first writes the numbers from $-100$ to $100$, the second those from $80$ to $280$, again without the ends. What is $c_{01}$? Which sections of the sheaf $F$ of whole turns over the overlap can be corrected away, and what is the first cohomology group of this cover for $F$?
+++ hint
At which places have [both written][^two]?
+++
The sectors overlap in two separate pieces, one around the north and one around the south. A section of $F$ over the overlap is constant on each piece, so it is a pair $(a, b)$ of whole numbers, $a$ in the north and $b$ in the south. In the north both friends write the numbers from $80$ to $100$, so $a = 0$. In the south the first writes numbers from $-100$ to $-80$, and the second those from $260$ to $280$. So $b = 1$, and $c_{01} = (0, 1)$.

Each sector is in one piece. So the friends can add $n_0$ and $n_1$ turns, and the pair changes by $(n_1 - n_0, n_1 - n_0)$. So $a - b$ does not change, and $(a, b)$ is a correction if and only if $a = b$. The rule for three sets says nothing new here, since there are only two. So $(a, b) \mapsto a - b$ makes the first cohomology group isomorphic to $\mathbb{Z}$, as for the three friends, and our pair goes to $-1$.
:::

[^two]: ![two]
  The sectors of the two friends.

:::write round-road proof | A slope around a lake
A road of length $3$ runs around a lake. Name its places by the real numbers $x$, where $x$ and $x + 3$ are the same place. At each place a slope $f(x)$ is prescribed, a continuous function with $f(x + 3) = f(x)$. Can the road have a height $g(x)$ whose derivative is $f$? Near each place it can. For $k = 0, 1, 2$ let $U_k$ be the part of the road with $k - \frac 14 < x < k + \frac 54$, and there let $g_k(x) = \int_k^x f(t)\,dt$. Find the three differences and their class. When is there a height for the whole road?
+++ hint
Two heights with the same slope, on a part of the road that is in one piece, differ by a constant. So here $F$ consists of the real functions that are constant near each point, $G$ of the functions with a continuous derivative, $H$ of the continuous functions, and $\pi$ takes the derivative.
+++ hint
Around the place $0$ the first height is $\int_0^{x} f$ with $x$ near $0$, and the third is $\int_2^{x + 3} f$ at the same place.
+++
Around $1$ we have $c_{01} = \int_1^x f - \int_0^x f = -\int_0^1 f$, and around $2$ we have $c_{12} = -\int_1^2 f$. Around $0$, which is also $3$, let $x$ be near $0$. The first height is $\int_0^x f = \int_3^{x + 3} f$, since $f$ repeats after $3$. The third is $\int_2^{x + 3} f$. So $c_{02} = \int_2^3 f$.

The parts and their three overlaps are in one piece each, and no place lies in all three. So, as for the friends, the first cohomology group is the group of the constants, here $\mathbb{R}$, and the class is given by the number
$$c_{01} + c_{12} - c_{02} = -\int_0^3 f(t)\,dt .$$
There is a height for the whole road if and only if this integral is $0$. This is no surprise: whoever walks once around the lake must come back to the same height. But now we also know that nothing else can go wrong.
:::
