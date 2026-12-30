---
id: dev.top.metrisation.polish.walls-at-the-holes
title: Can a space be made complete without changing which sequences converge?
status: draft
commission: the reading "what-topology-knows-of-completeness" of the inquiry "baire" in docs/proposals/levels
checks: dev.top.metrisation.polish.walls-at-the-holes/checks/
mathematics: dev.top.metrisation.polish.walls-at-the-holes/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

Take the number $0$ out of the line. What is left is not complete. The numbers $1, \frac12, \frac13, \frac14, \dots$ come closer and closer to each other, and they have no limit, for the limit was taken away.

Nobody can put it back. But one can change the distance. Let the way from $x$ to $y$ be longer:

$$d'(x, y) = |x - y| + \left|\frac1{|x|} - \frac1{|y|}\right|.$$

Now $\frac1n$ and $\frac1{n+1}$ are more than $1$ apart, for every $n$. The sequence does not come together any more. It climbs [a wall without end][^wall].

[^wall]: ![wall]
  The new distance is the way along the line and the way up, together. The hole is still there, but it lies infinitely far away.

The irrational numbers have a hole at every fraction. So there is one in every interval, however short.

:::write guess line
Can all these holes be pushed away at once, by one new distance? And the rational numbers have a hole at every irrational number. Can it be done for them?
:::

::live top-most/walls

## One hole

A new distance is worth something only if it does not change what we want to study. Here this means which sequences converge, and to which points. Then the closed sets are the same, for a set is closed if no sequence in it converges to a point outside. And so are the open ones, their complements.

:::pause
Let $x_k$ and $x$ be numbers other than $0$. Show that $d'(x_k, x) \to 0$ if and only if $|x_k - x| \to 0$.
+++
We have $|x_k - x| \le d'(x_k, x)$, which gives one direction. For the other, let $x_k \to x$. Since $x \ne 0$, also $\frac1{|x_k|} \to \frac1{|x|}$. So both parts of $d'(x_k, x)$ tend to $0$.
:::

And with the new distance the line without $0$ is complete. Let $(x_k)$ be [a Cauchy sequence][^cauchy] for $d'$. Then it is one for the usual distance, so it tends to some number $x$. Could this be $0$? The numbers $\frac1{|x_k|}$ are also a Cauchy sequence, so they are bounded, say by $M$. Then $|x_k| \ge \frac1M$ for all $k$, and $|x| \ge \frac1M$. So $x$ is not the hole, and the sequence tends to $x$ in the new distance, too.

[^cauchy]: Its members come as close to each other as you like, from some place on. *Complete* means that each such sequence has a limit.

The proof uses the wall in one place only. A sequence for which the heights are bounded stays away from the hole.

::drills wall

## A hole at every fraction

Let $q_1, q_2, q_3, \dots$ be a list of all rational numbers. Each of them gets a wall. The first idea is to add up everything:

$$|x - y| + \left|\frac1{|x - q_1|} - \frac1{|y - q_1|}\right| + \left|\frac1{|x - q_2|} - \frac1{|y - q_2|}\right| + \cdots$$

But why should this sum be finite? Near $x$ there are fractions everywhere, and some of these numbers are very large.

:::pause
Save the idea. What was it that we needed from each wall?
+++
Only that the heights of a Cauchy sequence at this wall are again a Cauchy sequence. For this, large differences are of no interest. It does no harm to count every difference above $1$ as $1$. And the $n$th wall may count much less than the first, as long as it counts at all. So give the $n$th wall the weight $\frac1{2^n}$.
:::

So let

$$d'(x, y) = |x - y| + \sum_{n=1}^\infty \frac1{2^n} \min\left(1, \left|\frac1{|x - q_n|} - \frac1{|y - q_n|}\right|\right).$$

The sum is at most $\frac12 + \frac14 + \cdots = 1$, and $d'$ is a distance again: each term satisfies the triangle inequality, also after the cut. And [the walls][^walls] still do their work.

[^walls]: ![walls]
  A wall at every fraction. The later ones on the list count less and less. Here only the first eleven are drawn.

:::pause
Two things are to be shown for irrational numbers. First: if $x_k \to x$ in the usual sense, then $d'(x_k, x) \to 0$. Second: a Cauchy sequence for $d'$ has an irrational limit. Try the first. Where is the difficulty?
+++
Each single term tends to $0$, as with one hole. But there are infinitely many terms. The weights help: the terms after the $N$th have a sum of at most $\frac1{2^N}$, whatever $x_k$ and $x$ are. So let $\varepsilon > 0$. Choose $N$ with $\frac1{2^N} < \frac\varepsilon2$. The distance $|x_k - x|$ and the first $N$ terms are finitely many numbers that tend to $0$, so from some $k$ on their sum is less than $\frac\varepsilon2$, and $d'(x_k, x) < \varepsilon$.
:::

For the second, let $(x_k)$ be a Cauchy sequence for $d'$. It is one for the usual distance, so it tends to a real number $x$. Suppose that $x$ is a fraction. Then it stands somewhere on the list, $x = q_n$. Take any $\varepsilon$ with $0 < \varepsilon < 1$. For large $k$ and $l$ the distance $d'(x_k, x_l)$ is less than $\frac\varepsilon{2^n}$. Then the $n$th term is less than this too, so the two heights at the $n$th wall differ by less than $\varepsilon$. Hence the numbers $\frac1{|x_k - q_n|}$ form a Cauchy sequence. They are bounded, and $x_k$ stays away from $q_n$. This is a contradiction. So the irrational numbers are complete with the distance $d'$.

::live top-most/holes

The irrational numbers are the points that lie in all of countably many open sets, the line without $q_1$, the line without $q_2$, and so on. Nothing else was used about them. If open sets $G_1, G_2, \dots$ are given, one puts in the place of $|x - q_n|$ the distance from $x$ to the complement of $G_n$: the greatest number $r$ such that no point outside $G_n$ is closer to $x$ than $r$. (If $G_n$ is the whole space, it needs no wall.) And this is as far as one can go.

This has names. A distance is *complete* if each Cauchy sequence for it has a limit, and a space is *completely metrisable* if some complete distance gives its open sets. If it also has a countable dense subset, it is called a *Polish space*. The common part of countably many open sets is a *$G_\delta$-set*. That each $G_\delta$-set in a Polish space is a Polish space again is known as *Alexandrov's theorem*.

:::atom top.metrisation.polish | Which parts can be made complete
Let $X$ be a space with a countable dense subset, whose open sets come from a complete distance, for instance the line. Let $Y$ be a part of $X$. Its open sets are the common parts of $Y$ with the open sets of $X$. Then $Y$ has a complete distance with just these open sets if and only if there are open sets $G_1, G_2, \dots$ in $X$ such that $Y$ consists of the points that lie in all of them.
:::

:::pause
Why is it as far as one can go? Let $Y$ be a set of real numbers that is not empty, and let $e$ be a complete distance on it with the usual convergent sequences. Find open sets of which $Y$ is the common part.
+++
Let $G_n$ be the union of all open intervals of a length less than $\frac1n$ in which any two points of $Y$ have an $e$-distance of at most $\frac1n$, and which contain at least one point of $Y$. This is an open set. It contains $Y$: around $y$ the points with an $e$-distance of less than $\frac1{2n}$ from $y$ contain all points of $Y$ in a short interval around $y$, since both distances have the same open sets.

Now let $x$ lie in every $G_n$. For each $n$ there is such an interval $I_n$ that contains $x$. The intersection of $I_1, \dots, I_n$ is an open interval around $x$. Does it contain a point of $Y$? Yes, for $x$ has points of $Y$ as near as we like, since $I_m$ contains one and is shorter than $\frac1m$. Choose such a point $y_n$ in the intersection. For $k, l \ge n$ both $y_k$ and $y_l$ lie in $I_n$, so $e(y_k, y_l) \le \frac1n$. So $(y_n)$ is a Cauchy sequence for $e$ and tends to a point $y$ of $Y$. But $y_n$ tends to $x$. So $x = y$, and $x$ lies in $Y$.
:::

::drills holes

## Too many holes

Now the rational numbers. They have a hole at every irrational number, and these do not fit on a list. So with one wall for each hole there is no $n$th wall with the weight $\frac1{2^n}$. Our method fails.

A method that fails proves nothing. Perhaps there is a complete distance of quite another kind, with the same convergent sequences among fractions?

:::pause
There is none. Prove it with [Baire's theorem](/read/dev.top.most.baire.keep-some-room), which holds for *every* complete distance.
+++
Suppose that there were such a distance on the rational numbers. With the convergent sequences it also has the usual open and closed sets. Each single fraction is a closed set. It contains no ball, since in every ball around a fraction there are others: for instance $q + \frac1k$ converges to $q$, also for the new distance. The rational numbers are a union of countably many such sets. In a complete space that is not empty this is impossible.
:::

:::atom top.most.countable-complete | Countable spaces
Let $X$ be a countable space with a distance, not empty and without isolated points. Then there is no complete distance on $X$ with the same open sets. In particular there is none for the rational numbers.
:::

So this is the answer to both questions. The holes of the irrational numbers can be pushed away, though there is one in every interval. Those of the rational numbers cannot. It is not important how close the holes are. It is important whether they can be packed into countably many closed sets, for each closed set needs only one wall. The irrational numbers cannot be packed like this.

A point is *isolated* if there is no other point in some ball around it. The theorem speaks of all countable spaces with a distance that are not empty and have no such points. In truth it speaks of [one space only](/atom/top.characterisations.rationals): each of them is a copy of the rational numbers, with the same convergent sequences.

## A theorem that does not speak of distance

How could one theorem say something about all distances at once? Look at what it claims. *If $D_1, D_2, \dots$ are open and dense, then their common points are dense.* There is no distance in this sentence. Whoever knows the open sets knows also which sets are dense, and two distances with the same convergent sequences have the same open sets. The distance stands only in the hypothesis, and it is enough that *some* complete distance gives these open sets.

So we can turn the question round. In which spaces is the sentence true? In those whose open sets come from a complete distance. But also in others, where nobody has spoken of a distance at all.

:::atom top.second-proofs.baire | Compact pieces instead of a distance
Let $X$ be a Hausdorff space in which every point has a compact neighbourhood, and let $D_1, D_2, \dots$ be open dense subsets of $X$. Then the points that lie in all of them are dense in $X$.
:::

The space is [Hausdorff](/atom/top.sep.pairs) if any two different points lie in open sets without a common point. Together with the compact neighbourhoods this gives more. Each open set around $x$ contains an open set around $x$ whose closure is compact and still lies in the first. [The first step of the proof](/atom/top.second-proofs.baire#proof) shows it. Then all goes as before. Let $U$ be an open set that is not empty. It contains a point of $D_1$, since $D_1$ is dense. Around this point choose an open set $V_1$ whose closure is compact and lies in $U$ and in $D_1$. In $V_1$ there is a point of $D_2$. Around it choose an open set $V_2$ whose closure is compact and lies in $V_1$ and in $D_2$. And so on.

:::pause
With a complete distance the radii went to $0$, and the centres converged. Here there are no radii. Why do the sets $V_1, V_2, \dots$ have a common point?
+++
Their closures are closed sets in a compact one, the closure of $V_1$. Each lies inside the one before, and none is empty. If the closures had no common point, then their complements would cover the closure of $V_1$. Finitely many of them would be enough. But the complements grow, so the last of these finitely many would be enough alone, the complement of the closure of some $V_n$. This cannot be, for the closure of $V_n$ is a part of the closure of $V_1$ and not empty. So the closures have a common point. For every $n$ it lies in the closure of $V_{n+1}$, so in $V_n$. So it lies in $U$ and in all $D_n$.
:::

::proofs two-ways

Does the sentence perhaps hold *only* for spaces with one of these two properties? For a space with a distance, this would say: if the common points of countably many open dense sets are always dense, then some complete distance has the same open sets, or every point has a compact neighbourhood. This is [false](/atom/top.most.false-converse). Take all points of the plane [above the $x$-axis][^axis], and on the axis only the points $(q, 0)$ for which $q$ is a fraction.

[^axis]: ![axis]
  Everything above the axis, and on the axis the fractions.

:::pause
Why has this set no complete distance with the same open sets? Why has a point on the axis no compact neighbourhood? And why does the sentence hold all the same?
+++
The points on the axis form a closed part of the set. With a complete distance on the whole that has the same open sets, this part would be complete as well. But it is a copy of the rational numbers.

Suppose that $(q, 0)$ had a compact neighbourhood. Its points on the axis form a closed part of it, so they would be compact, too. Among them are all $(r, 0)$ with a fraction $r$ close enough to $q$. Take fractions $r_1, r_2, \dots$ among these that tend to an irrational number. Then no subsequence of the points $(r_k, 0)$ has a limit in the set, and in a compact set with a distance some subsequence would have one.

The sentence holds because the part $P$ above the axis is open and dense. If $D_n$ is open and dense in the whole set, then its part in $P$ is open and dense in $P$. For $P$ the sentence is true, since it is an open part of the plane, which our method makes complete. So the common points are already dense in $P$, and near every point of the axis there are points of $P$.
:::

What exactly is it, then, that the sentence describes? There is a good answer for every space, and it is [a game](/atom/logic.games.banach-mazur). Two players choose open sets in turn. None may be empty, and each lies in the one before or is equal to it. The second player wants no common point of all these sets to lie in a given set $A$. This player can force it exactly if $A$ is [meagre](/atom/top.most.meagre), that is, a union of countably many sets whose closures contain no open set except the empty one. So the sentence holds in a space exactly if there is no open set $A$, except the empty one, for which the second player can force it.

::drills without

:::recall guess
This was your guess about the holes. Compare:
:::

One new distance pushes away all holes of the irrational numbers at once, since these holes can be put on a list. For the rational numbers no distance with the usual convergent sequences does it, however it is made.

:::write whole-proof proof | The irrational numbers, with nothing in front of you
Give a distance on the irrational numbers for which they are complete, and which has the usual convergent sequences. Prove both.
+++ hint
List the fractions. Which three things does the formula need: a wall, a cut, and what else?
+++
Let $q_1, q_2, \dots$ be a list of all rational numbers, put $h_n(x) = \frac1{|x - q_n|}$ for irrational $x$, and let
$$d'(x, y) = |x - y| + \sum_{n=1}^\infty \frac1{2^n} \min\bigl(1, |h_n(x) - h_n(y)|\bigr).$$

The sum converges, since its $n$th term is at most $\frac1{2^n}$. This is a distance: it is symmetric, it is $0$ only for $x = y$, and each part satisfies the triangle inequality, since $\min(1, s + t) \le \min(1, s) + \min(1, t)$ for $s, t \ge 0$.

*The same convergent sequences.* Since $|x - y| \le d'(x, y)$, convergence for $d'$ implies the usual one. Let $x_k \to x$ in the usual sense, with $x$ irrational, and let $\varepsilon > 0$. Choose $N$ with $\frac1{2^N} < \frac\varepsilon2$. The terms with $n > N$ have a sum of at most $\frac1{2^N}$. Since $x \ne q_n$, we have $h_n(x_k) \to h_n(x)$ for each $n \le N$. So for large $k$ the rest of $d'(x_k, x)$ is less than $\frac\varepsilon2$, too.

*Complete.* Let $(x_k)$ be a Cauchy sequence for $d'$. Then it is one for $|x - y|$ and tends to a real number $x$. If $x = q_n$, then $h_n(x_k) \to \infty$. So for each $k$ there is an $l > k$ with $|h_n(x_k) - h_n(x_l)| \ge 1$, and then $d'(x_k, x_l) \ge \frac1{2^n}$. This contradicts that the sequence is a Cauchy sequence. So $x$ is irrational, and $x_k \to x$ for $d'$ as well.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Completeness belongs to the distance. Which sequences converge can stay the same while completeness comes or goes.
- To push a hole away, add $|h(x) - h(y)|$, where the function $h$ is continuous at all points that are left and tends to infinity at the hole. For countably many holes cut each such term off at $1$ and give the $n$th the weight $\frac1{2^n}$.
- Baire's theorem speaks of open sets only. So it holds as soon as *some* complete distance gives these open sets, and it can show that none does.
- To show that no complete distance gives the open sets of a space, look for a closed part that is countable, not empty, and has no isolated point.
:::

## Problems

:::write graph proof | Seen from above
Let $X$ be the line without $0$, and let $\Gamma$ be the set of all points $\bigl(x, \frac1{|x|}\bigr)$ with $x$ in $X$. Show that $\Gamma$ is a closed set in the plane. Use this to find once more a complete distance on $X$ with the usual convergent sequences.
+++ hint
In $\Gamma$ the product of $|x|$ and the height is $1$.
+++
A point $(x, y)$ belongs to $\Gamma$ if and only if $|x| \cdot y = 1$. If points $(x_k, y_k)$ of $\Gamma$ tend to $(x, y)$, then $|x_k| \cdot y_k$ tends to $|x| \cdot y$, so $|x| \cdot y = 1$. So $\Gamma$ is closed.

A closed set in the plane is complete with the distance of the plane. So let the distance of $x$ and $x'$ be that of the points $\bigl(x, \frac1{|x|}\bigr)$ and $\bigl(x', \frac1{|x'|}\bigr)$. With it $X$ is complete. And $\bigl(x_k, \frac1{|x_k|}\bigr)$ tends to $\bigl(x, \frac1{|x|}\bigr)$ if and only if $x_k \to x$, since $x \ne 0$.

The hole has gone, since the graph leaves the picture there. The set was not closed in the line. But as a graph it is closed in the plane.
:::

:::write countable-closed proof | A countable closed set
Let $F$ be a countable closed set of real numbers that is not empty. Show that $F$ has an isolated point, that is, a point $x$ such that no other point of $F$ lies in some open interval around $x$. Give an example in which not all points of $F$ are isolated.
+++ hint
A closed part of a complete space is complete.
+++
With the usual distance $F$ is a complete space, since the limit of a sequence in $F$ that converges in the line lies in $F$. If $F$ had no isolated point, it would be a countable space without isolated points, not empty, with a complete distance. That cannot be. In detail: the single points of $F$ would be countably many closed sets, none of which contains a ball of $F$, and together they are $F$, against Baire's theorem.

The set of the numbers $0, 1, \frac12, \frac13, \dots$ is closed and countable, and $0$ is not isolated.
:::

::problem x.top.most.new-distance
