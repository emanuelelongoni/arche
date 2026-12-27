---
id: dev.top.sheaves.partition.everybody-gives-way
title: When is there nothing to obstruct?
status: draft
commission: the reading "when-there-nothing-obstruct" of the inquiry "sheaves" in docs/proposals/levels, asked for in issue 1582
checks: dev.top.sheaves.partition.everybody-gives-way/checks/
mathematics: dev.top.sheaves.partition.everybody-gives-way/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes:
  - {atom: top.sheaves.cech, capability: apply}
  - {atom: top.choices.classes, capability: apply}
---

Three friends have written numbers around [a lamp](/read/dev.top.sheaves.exact.around-the-lamp): the direction of each place, in degrees, and without jumps. Where the third and the first have both written, in the south-east, the numbers of the third are greater by $360$. They have understood that no whole turns can remove this. Nobody has made a mistake, and yet the work cannot be done.

The first friend has had enough. In the north-east, where the second has written too, the first leaves the old numbers as they are. Going south, the first adds more and more to them, and at the places of the third friend the full $360$. Nothing jumps. [And now all three agree.][^flat]

[^flat]: ![flat]
  The way around the lamp, laid out flat. Below stands the direction of the place, and the height shows the number that is written there. Between $45$ and $315$ nothing has changed. Between $-45$ and $45$ the first friend has written new numbers.

:::write guess line
On what do they agree? Is it still the direction?
:::

::drills first-friend

It is not the direction. In the east, where $0$ should stand, there is $180$. But it is one continuous function on the whole square, and it has the right differences to what each friend had at the beginning. The obstruction has disappeared, because the first friend was allowed more than whole turns.

We have seen this once before, on [a paper ring](/read/dev.top.choices.classes.paper-rings) whose scales did not fit. Both times we were lucky and saw the correction. Now we look for a recipe that always works.

## Everybody gives way

Let $X$ be covered by the open sets $U_1, \dots, U_m$. Let continuous real functions $f_{ij}$ on $U_i \cap U_j$ be given that satisfy the [rule for three sets][^rule] $f_{ij} + f_{jk} = f_{ik}$. We look for continuous functions $g_i$ on the whole of $U_i$ with
$$f_{ij} = g_j - g_i \quad \text{on } U_i \cap U_j .$$

[^rule]: The rule holds where all three sets meet. For $i = j$ it gives $f_{ii} = 0$, and for $k = i$ it gives $f_{ji} = -f_{ij}$. Such a family is a *cocycle*, and one that has the form $g_j - g_i$ is a *correction*. The class of the cocycle is $0$ if it is a correction.

Think of $f_{ij}$ as the amount by which the numbers of $j$ are greater than those of $i$. One recipe is: *let number $k$ be right, and let all others adapt.* Whoever is in $U_i$ is greater than $k$ by $f_{ki}$. So put $g_i = f_{ki}$.

:::pause
Check that this gives the right differences. Why is the problem not solved?
+++
By the rule for three sets $f_{ki} + f_{ij} = f_{kj}$, so $g_j - g_i = f_{kj} - f_{ki} = f_{ij}$.

But $f_{ki}$ is defined only on $U_k \cap U_i$. Where $k$ has written nothing, one cannot adapt to $k$. So the recipe works only within $U_k$.
:::

So near each point there is somebody to whom all can adapt, but not one person for all points. If we changed from one to the other, there would be a jump. The way out is that *everybody gives way a little*. We take an average, in which each $k$ has a weight $\chi_k(x)$ that depends on the point $x$:
$$g_i = \sum_k \chi_k \, f_{ki} .$$
Where $k$ has written nothing, the weight of $k$ shall be $0$, and the term counts as $0$.

:::pause
Let all weights at each point have the sum $1$. Compute $g_j - g_i$.
+++
At a point of $U_i \cap U_j$ we have
$$\begin{aligned} g_j - g_i &= \sum_k \chi_k \, (f_{kj} - f_{ki}) \\ &= \sum_k \chi_k \, f_{ij} = f_{ij} . \end{aligned}$$
Only those $k$ occur for which the point lies in $U_k$, and for them the rule for three sets holds.
:::


:::aloud
$\chi_k$ | chi sub k, or simply chi k
$\sum_k \chi_k \, f_{ki}$ | the sum over k of chi k times f k i
$\mathbb{R}/\mathbb{Z}$ | R modulo Z
:::
So everything depends on the weights. What do they have to satisfy so that $g_i$ has no jumps?

## Weights

The weight $\chi_k$ is to be continuous, and $0$ outside of $U_k$. One might think that this is enough.

:::pause
Let $X$ be the real line, and let $U_k$ be the set of all $x > 0$. Let $f_{ki} = \frac 1x$ there, and $\chi_k = x$ for $0 < x < 1$ and $0$ for $x \le 0$. What happens at $0$?
+++
For $0 < x < 1$ the product $\chi_k f_{ki}$ is $1$, and for $x \le 0$ it counts as $0$. So it jumps, although $\chi_k$ is continuous. The function $f_{ki}$ may grow without bound at the border of $U_k$, and nothing is known about how fast.
:::

So we demand more: *near each point outside of $U_k$ the weight $\chi_k$ is $0$.* Then $\chi_k f_{ki}$, continued by $0$, is continuous on all of $U_i$. At points of $U_k$ it is a product of continuous functions, and near the other points it is $0$.

Are there such weights? In a space in which one can measure distances, there are.

:::pause
Let $X$ be a metric space. Let $a_k(x)$ be the [distance][^distance] of $x$ from the complement of $U_k$, but at most $1$. (If there is no complement, let $a_k = 1$.) This function is continuous and positive exactly on $U_k$. How can one get weights from the $a_k$ that are $0$ *near* each point outside of $U_k$? *Hint:* compare $a_k$ with the greatest of them, and cut off.
+++
Let $a(x)$ be the greatest of the numbers $a_1(x), \dots, a_m(x)$. Since the $U_k$ cover $X$, it is positive everywhere. Put
$$b_k = \max\left(0,\; a_k - \tfrac12 a\right) .$$
If $x$ lies outside of $U_k$, then $a_k(x) = 0$, and $a_k - \frac12a$ is negative at $x$. As it is continuous, it is negative near $x$, and so $b_k = 0$ [near $x$][^weights]. At each point some $b_k$ is positive, namely the one that belongs to the greatest $a_k$. So the sum $b$ of all $b_k$ is positive, and $\chi_k = \frac{b_k}b$ are weights as we need them.
:::

[^distance]: The distance of $x$ from a non-empty set $A$ is the infimum of the distances from $x$ to the points of $A$. If one moves $x$ by a small amount, it changes by at most this amount. So it is continuous. It is $0$ exactly if each ball around $x$ meets $A$.

[^weights]: ![weights]
  Three intervals that cover a part of the line, and the weights that the recipe gives. Each weight is $0$ already before the end of its interval.

:::atom top.sheaves.partition | Where one can take averages, nothing obstructs
Let $X$ be a metric space with a finite open cover $\mathcal U$, and let $\mathcal C$ be the sheaf of continuous real functions on $X$. Then $\check H^1(\mathcal U, \mathcal C) = 0$.
:::

In words: whenever a problem has solutions over the sets of the cover, and any two solutions over an open set differ by a continuous real function, there is a solution for the whole. One does not even have to look at the problem.

## Where an average is forbidden

We used only two things: sections can be added, and they can be multiplied by the weights. The second is the crucial one. Whole numbers can be added too. But what is a third of one turn and two thirds of another?

::drills which-sheaves

So for whole numbers, for signs and for real numbers that are constant near each point the proof does not work. That a proof does not work does not mean that there is an obstruction. But for these sheaves there can be one. The friends at the lamp have shown it for whole numbers.

Now let the $f_{ij}$ be functions with whole values that are constant near each point. They are also continuous real functions. So we take averages anyway, and get continuous real functions $g_i$ with $g_j - g_i = f_{ij}$. They are not whole. Is everything lost?

:::pause
Look only at what remains of the $g_i$ when whole numbers do not count. What do you see?
+++
On $U_i \cap U_j$ the numbers $g_i(x)$ and $g_j(x)$ differ by a whole number. So up to whole numbers they are the same. Together they give *one* function on $X$ whose values are real numbers up to whole numbers, that is, directions, if one counts in turns.
:::

So we have found a problem from which our differences come! It is the same as at the lamp: a continuous direction is given, and one looks for a continuous angle. Every table of whole numbers belongs to such a problem.

:::atom top.choices.angles | Whole numbers come from directions
Let $X$ be a metric space with a finite open cover $\mathcal U = (U_1, \dots, U_m)$. Look at the continuous functions $\theta$ from $X$ to $\mathbb{R}/\mathbb{Z}$ that have a continuous angle over each $U_i$, that is, a continuous $g_i \colon U_i \to \mathbb{R}$ with $\theta(x) = g_i(x) + \mathbb{Z}$. Send $\theta$ to the class of the differences $g_j - g_i$. This is a homomorphism onto $\check H^1(\mathcal U, \mathbb{Z})$. It sends exactly those $\theta$ to $0$ that have a continuous angle on all of $X$.
:::

Here $\mathbb{Z}$ stands for the sheaf of the functions with whole values that are constant near each point. So for such spaces the obstructions with whole numbers are nothing mysterious. They are the ways to assign directions to the points, with angles over each set of the cover, if one does not count those that come from an angle on the whole. *What the average destroys as a solution, it gives back as a problem.*

::live top-sheaves/own-weights

## The same proof with fractions

Now something quite different, or so it seems. The third friend may write only fractions whose denominators are powers of $15$. The second may use powers of $10$, and the first powers of $6$. There are three given fractions
$$s_{12} = -\tfrac1{15}, \qquad s_{23} = -\tfrac1{30}, \qquad s_{13} = -\tfrac1{10} ,$$
and we have $s_{12} + s_{23} = s_{13}$. We look for fractions $g_1$, $g_2$, $g_3$ with these differences, $s_{ij} = g_j - g_i$, and each with an *allowed* denominator.

Let $6$, $10$ and $15$ be written on three sheets. No two of these numbers are coprime. But all three together have no common prime factor. So there are integers with which one can combine $1$ from them, for example
$$6 + 10 - 15 = 1 .$$

:::pause
Use $6$, $10$ and $-15$ as weights, and take averages as before. Are the denominators allowed?
+++
With $s_{ji} = -s_{ij}$ and $s_{ii} = 0$ the recipe $g_i = 6s_{1i} + 10s_{2i} - 15s_{3i}$ gives
$$\begin{aligned} g_1 &= \tfrac{10}{15} - \tfrac{15}{10} = -\tfrac56 , \\ g_2 &= -\tfrac6{15} - \tfrac{15}{30} = -\tfrac9{10} , \\ g_3 &= -\tfrac6{10} - \tfrac{10}{30} = -\tfrac{14}{15} . \end{aligned}$$
The denominators are $6$, $10$ and $15$. The differences are right, because the weights have the sum $1$. For example $-\frac9{10} + \frac56 = -\frac1{15}$.
:::

Why does it work? A weight that is a multiple of $15$ makes a denominator $15$ harmless, just as a weight that is $0$ near the border makes a function harmless that grows there. For denominators with higher powers one takes higher powers of $6$, $10$ and $15$ as weights. They too have no common prime factor.

:::note
*For two sheets* this is well known. That one can write $\frac1{6}$ as $\frac12 - \frac13$, and every fraction with the denominator $ab$ as a sum of one with $a$ and one with $b$, if $a$ and $b$ are coprime, is the same as [putting remainders together](/read/dev.nt.division.linear-congruence.what-remainders-keep).
:::

This is more than a likeness. There is one theorem about commutative rings of which the fractions are a case: [if finitely many elements $f_1, \dots, f_m$ have a combination equal to $1$, then differences with powers of the $f_i$ as denominators can always be corrected away](/atom/top.choices.fractions). To say that there is such a combination is to say that certain open sets cover a space, which belongs to the ring. In the theorem on continuous functions the sum of the weights is $1$ as well. The two proofs are the same calculation, but the weights have to be found in different ways.

::drills two-sheets

:::recall guess
On what had the three friends agreed? How can you see from their function that it is not a direction?
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If near each point there is somebody to follow, but nobody for all points, let everybody follow an average.
- Weights have to be zero *near* each point at which their function is not defined. Zero at the point itself is not enough.
- For continuous real functions on a metric space with a finite open cover there is no obstruction. For whole numbers, signs or constants there can be one, because their averages are no longer of the same kind.
- If you find a correction that is not allowed, look at what it says up to the allowed ones. It may be the problem behind the differences.
:::

:::write whole-proof proof | Many sheets
Let $n_1, \dots, n_m$ be positive integers without a common prime factor. For each pair let $s_{ij}$ be a fraction whose denominator divides a power of $n_in_j$, and let $s_{ij} + s_{jk} = s_{ik}$ for all $i$, $j$, $k$. Show that there are fractions $g_i$, such that the denominator of $g_i$ divides a power of $n_i$ and $s_{ij} = g_j - g_i$ for all $i$ and $j$.
+++ hint
Which weights make the denominators of the $s_{ki}$ harmless for $i$?
+++ hint
If no prime divides all $n_k$, then no prime divides all $n_k^N$.
+++
There are only finitely many $s_{ij}$. So there is an exponent $N$ such that the denominator of each $s_{ij}$ divides $(n_in_j)^N$. Then the denominator of $n_k^Ns_{ki}$ divides $n_i^N$.

A prime that divides all $n_k^N$ would divide all $n_k$. There is no such prime. So there are integers $w_1, \dots, w_m$ with $\sum_k w_kn_k^N = 1$. Put
$$g_i = \sum_k w_k\,n_k^N s_{ki} .$$
This is a sum of fractions whose denominators divide $n_i^N$, so its denominator divides $n_i^N$ too. And
$$\begin{aligned} g_j - g_i &= \sum_k w_kn_k^N (s_{kj} - s_{ki}) \\ &= \sum_k w_kn_k^N s_{ij} = s_{ij} . \end{aligned}$$
:::

## Problems

::problem x.top.choices.missing-point

:::write positive-scales proof | Scales without a turn
Let $X$ be a metric space with a finite open cover $U_1, \dots, U_m$. On $U_i \cap U_j$ let continuous functions $c_{ij}$ with positive values be given, with $c_{ij} \, c_{jk} = c_{ik}$ where three sets meet. Show that there are continuous functions $b_i$ on $U_i$ with positive values and $c_{ij} = b_j / b_i$. Can one do without the word *positive*, both for the $c_{ij}$ and for the $b_i$?
+++ hint
How can one turn a product into a sum?
+++
Let $f_{ij} = \ln c_{ij}$. These are continuous real functions with $f_{ij} + f_{jk} = f_{ik}$. By our theorem there are continuous $g_i$ with $f_{ij} = g_j - g_i$. Put $b_i = e^{g_i}$. These functions are continuous and positive, and $b_j / b_i = e^{f_{ij}} = c_{ij}$.

If the $c_{ij}$ may be any continuous functions without zeros, the statement is false. On a ring of three strips that meet in pairs, with the middle line as $X$, take $c_{01} = c_{12} = 1$ and $c_{02} = -1$. If there were functions $b_i$ without zeros on the strips, each of them would have one sign on its strip. From $c_{01} = c_{12} = 1$ it follows that all three have the same sign, but $c_{02} = -1$ says that $b_0$ and $b_2$ have different ones. This is the Möbius strip.
:::
