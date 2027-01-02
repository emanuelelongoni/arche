---
id: dev.top.mapping.locally-compact.tents-over-holes
title: Can one always say when functions are close?
status: draft
commission: the reading "which-spaces-refuse" of the inquiry "function-spaces" in docs/proposals/levels
mathematics: dev.top.mapping.locally-compact.tents-over-holes/mathematics.yaml
raised: 2026-12-30
mathematics-changed: yes
assumes: []
---

[For functions on the line](/read/dev.top.mapping.wishes.turning-line) there is exactly one right topology: the continuous families $z \mapsto f_z$ are the films, for every space of parameters. Compact neighbourhoods of the places were used to find it.

Now let the places be the fractions, the rational numbers $\mathbb Q$. No interval of fractions with more than one point is compact. For between two of its points there is an irrational number, and fractions of the interval that tend to this number have no subsequence with a limit in $\mathbb Q$. So that proof is silent. Suppose that somebody has nevertheless found a right topology on $C(\mathbb Q, \mathbb R)$. Watch the [tents over the missing number][^tents] $\sqrt2$,

$$f_n(x) = \max \bigl( 0, \; 2 - n \, |x - \sqrt2| \bigr), \qquad n = 1, 2, 3, \dots$$

They all have the height $2$, and they become narrower and narrower. No inhabitant of $\mathbb Q$ lives at the top. Each fraction sees that the tents, from some number on, are $0$ at its place and all around it.

[^tents]: ![tents]
  Three tents over a number that is not a fraction. Around each fraction the later ones are $0$.

:::write guess line | Two demands on one topology
Do these tents have to come near the function $0$? And can this do any harm to a place far away from $\sqrt2$, for example to the place $0$?
:::

## The tents are a film

Take the numbers $1, 2, 3, \dots$ with one new point $\infty$ as parameters. Each number is open by itself, and a set that contains $\infty$ is open exactly if it contains all but finitely many of the numbers. Put $f_\infty = 0$. Is $(x, n) \mapsto f_n(x)$ a film? Only the points $(x, \infty)$ need a look. The fraction $x$ has a positive distance from $\sqrt2$, say $2 \delta$. For all fractions $y$ closer than $\delta$ to $x$, and for all $n \ge \frac2\delta$, the value $f_n(y)$ is $0$. So the tents are $0$ around $(x, \infty)$, and *this is a film*. A right topology lets it pass, so in it the tents tend to the function $0$.

A right topology must also let *only* films pass, and [this means that the evaluation is continuous](/read/dev.top.mapping.wishes.turning-line): if a function $f$ is near $0$ in $C(\mathbb Q, \mathbb R)$ and a place $x$ is near the place $0$, then $f(x)$ is near $0$. The tents have the height $2$, but only near $\sqrt2$, far away from the place $0$. *So far there is no contradiction.*

:::pause no
Move the missing number closer. Put the tents over the irrational number $\frac{\sqrt2}{1000}$. Is there a contradiction now?
+++
No. Choose the fractions between $-\frac1{1000}$ and $\frac1{1000}$ as the neighbourhood of the place $0$. In it the tents over $\frac{\sqrt2}{1000}$ are small, once they are narrow enough. Whatever irrational number somebody names, one can choose a neighbourhood of $0$ that keeps a positive distance from it.
:::

So one might think that a clever choice of neighbourhoods always helps.

## Who chooses first?

Let us write down precisely what a continuous evaluation gives at the place $0$ and the function $0$. *There is* an open set $U$ of fractions around $0$, and *there is* an open set $\mathcal W$ of functions around the function $0$, such that

$$|f(x)| < 1 \quad \text{for all } x \in U \text{ and all } f \in \mathcal W.$$

The sets $U$ and $\mathcal W$ are chosen once and for all, before anybody speaks of tents. The set $U$ contains all fractions between $-r$ and $r$, for some $r > 0$. *Only now do we choose.* There is an irrational number $a$ between $0$ and $r$. Put the tents over it.

::live top-mapping/tents

They are a film. So they tend to $0$ in our topology, and from some $n$ on they lie in $\mathcal W$. But as near to $a$ as one likes there are fractions between $0$ and $r$. They lie in $U$, and at some of them $f_n$ is greater than $1$. That is the contradiction. *So nobody can have found a right topology on $C(\mathbb Q, \mathbb R)$.*

:::recall guess
The tents have to come near the function $0$, and those over $\sqrt2$ do no harm to the place $0$. The harm is done by other tents. A neighbourhood of $0$ has already been named, it contains all fractions between $-r$ and $r$, and they stand over a missing number of this real interval.
:::

:::pause
For each single number $a$ a smaller $U$ would help, as soon as the tents over $a$ are narrow enough. Why does this not save the topology?
+++
Because $U$ must serve for all functions in $\mathcal W$ at once, and $\mathcal W$ is a neighbourhood of $0$. For each fixed missing number the sequence of the tents over it finally enters $\mathcal W$, sooner or later, also if the number lies between $-r$ and $r$. With a smaller $r$ one keeps away from this one $a$, but there are other missing numbers between $-r$ and $r$.
:::

::drills order-of-choices

## What did we use of the fractions?

Not the irrational numbers. A metric space $X$ does not know what is missing in it. But it notices something: there are fractions $x_1, x_2, \dots$ in $U$ that tend to $a$, and *no subsequence of them has a limit in $\mathbb Q$*. Let us try with such a sequence in any metric space $X$. No point of $X$ is a limit of it, over which all the tents could stand. So let each tent have a place of its own, and put the $n$th over the point $x_n$,

$$f_n(x) = \max \bigl( 0, \; 2 - n \, d(x, x_n) \bigr).$$

:::pause
Show that $f_1, f_2, \dots$ with $f_\infty = 0$ is a film again. What do you know about a place $x$ if no subsequence of $x_1, x_2, \dots$ converges?
+++
There is a $\delta > 0$ such that only finitely many $x_n$ are closer to $x$ than $2 \delta$. Otherwise a subsequence would tend to $x$. If $y$ is closer to $x$ than $\delta$ and $n$ is large, then $d(y, x_n) > \delta \ge \frac2n$, and $f_n(y) = 0$. So near $(x, \infty)$ everything is $0$.
:::

A place $x_0$ of $X$ is *bad* if it has no compact neighbourhood. Then each closed ball around $x_0$ with a positive radius is not compact, and so it contains [a sequence of which no subsequence converges](/read/dev.top.compact.three-forms.one-more-axis). Now everything is as before. Suppose that the evaluation is continuous. It names $U$ and $\mathcal W$ for the place $x_0$ and the function $0$. In $U$ there is a closed ball around $x_0$, and in it there is a sequence without a convergent subsequence. If the topology lets every film pass, the tents over this sequence finally lie in $\mathcal W$. But $f_n(x_n) = 2$ and $x_n \in U$.

:::atom top.mapping.locally-compact | When is there a right topology?
Let $X$ be a metric space. On $C(X, \mathbb R)$ there is a right topology if and only if each point of $X$ has a compact neighbourhood.

So there is none on $C(\mathbb Q, \mathbb R)$, and none on $C(E, \mathbb R)$ for a normed space $E$ of infinite dimension.
:::

The other direction we know. A metric space is a Hausdorff space, and if each point has a compact neighbourhood, the compact-open topology is right. *So the compact sets in that proof were not a matter of taste.* For metric spaces they are exactly what is needed.

In a normed space of infinite dimension [the closed unit ball is not compact](/read/dev.top.compact.three-forms.one-more-axis), and by moving and stretching no closed ball with a positive radius is compact. So every place is bad.

::drills good-and-bad-places

## What is one to do then?

Nothing forbids us to use *some* topology on $C(\mathbb Q, \mathbb R)$. We only have to know which of the two demands it breaks. The compact-open topology still lets every film pass. So on this space it lets something else pass too: families $z \mapsto f_z$ that are continuous although the value is not continuous in place and parameter together.

And one may ask for less, for example only for some of the functions. On a normed space $E$ the continuous linear functions $\varphi : E \to \mathbb R$ have a norm, and for it the evaluation is continuous, in every dimension. The tents are not linear, so the proof above says nothing against this. The last problem looks at the price.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- On the continuous real functions on the fractions there is no right topology.
- For metric spaces a right topology on the real functions exists exactly if each point has a compact neighbourhood.
- Tents over points that run away are a film that ends at $0$, although the tents keep their height.
- A continuous evaluation names its neighbourhoods first. Then the tents are put inside.
:::

## Problems

:::write memory proof | From memory
Prove that on $C(\mathbb Q, \mathbb R)$ there is no topology for which the evaluation is continuous and every film passes. Underline the place in your proof at which it matters what was chosen first.
+++ hint
Begin with the neighbourhoods that belong to the place $0$ and the function $0$.
+++
Suppose that there is such a topology. The evaluation is continuous at the place $0$ and the function $0$, with the value $0$. So there are $r > 0$ and an open set $\mathcal W$ around the function $0$ such that $|f(x)| < 1$ for all fractions $x$ with $|x| < r$ and all $f \in \mathcal W$.

*Now* choose an irrational $a$ with $0 < a < r$. Let $f_n(x) = \max(0, 2 - n|x - a|)$ and $f_\infty = 0$. This is a film with the parameters $1, 2, \dots, \infty$. At a parameter $n \ne \infty$ this is clear, since each number $n$ is open by itself. The open sets around $\infty$ are all sets that contain $\infty$ and all but finitely many numbers. At $(x, \infty)$ let $2 \delta = |x - a| > 0$. For $|y - x| < \delta$ and $n \ge \frac2\delta$ we have $|y - a| > \delta \ge \frac2n$, so $f_n(y) = 0$.

The film passes, so $f_n \in \mathcal W$ for some $n \ne \infty$. There is a fraction $x$ with $|x| < r$ and $|x - a| < \frac1n$. For it $f_n(x) > 1$, a contradiction.
:::

:::write plane-and-point proof | One bad point is enough
Let $X$ be the set of all points $(x, y)$ of the plane with $y > 0$, together with the point $(0, 0)$.

(a) Which points of $X$ have a compact neighbourhood in $X$?

(b) Let $s > 0$. Write down points $q_1, q_2, \dots$ of $X$ closer than $s$ to $(0, 0)$ and continuous functions $f_n$ on $X$ with $f_n(q_n) = 2$, such that $f_1, f_2, \dots$ together with $f_\infty = 0$ is a film.

(c) Is there a right topology on $C(X, \mathbb R)$? Is there one on the continuous real functions on $X$ without the point $(0, 0)$?
+++ hint
Which points that are missing in $X$ can one approach from inside $X$, while one stays closer than $s$ to $(0, 0)$?
+++
(a) All except $(0, 0)$. A point with $y > 0$ has a small closed disc around it that lies in $X$. A neighbourhood of $(0, 0)$ contains all points of $X$ closer to it than some $s > 0$. The points $(\frac s2, \frac1k)$ with large $k$ belong to it. They tend to $(\frac s2, 0)$, which is not in $X$. So no subsequence has a limit in $X$, and the neighbourhood is not compact.

(b) Let $q_n = (\frac s2, \frac s{2n})$ and $f_n(p) = \max(0, 2 - n|p - q_n|)$. Then $f_n(q_n) = 2$, and the distance of $q_n$ from $(0, 0)$ is at most $\frac{s}{\sqrt2} < s$. The points $q_n$ tend to $(\frac s2, 0)$, which is not in $X$, so no subsequence converges in $X$. As on this page, it follows that the tents with $f_\infty = 0$ are a film.

(c) There is none on $C(X, \mathbb R)$, by the theorem, since $(0, 0)$ is a bad point. Without $(0, 0)$ the space is the open upper half plane. Each of its points has a compact neighbourhood, so there is one.
:::

:::write linear proof | Linear functions are better off
Let $E$ be a real normed vector space, $E \ne 0$, and let $E'$ be the vector space of all continuous linear functions $\varphi : E \to \mathbb R$ with the norm $\lVert \varphi \rVert$, the least upper bound of all $|\varphi(x)|$ with $\lVert x \rVert \le 1$. You may use that this is a real number and that $|\varphi(x)| \le \lVert \varphi \rVert \, \lVert x \rVert$.

(a) Show that the evaluation $(x, \varphi) \mapsto \varphi(x)$ is continuous on $E \times E'$.

(b) Let $E$ be the space of all real sequences $x = (x_1, x_2, \dots)$ for which $\sum x_n^2$ is finite, with $\lVert x \rVert^2 = \sum x_n^2$. Let $\varphi_n(x) = x_n$ and $\varphi_\infty = 0$. Show that this is a film. Do the $\varphi_n$ tend to $0$ in the norm?

(c) Which of the two demands does the norm satisfy, if one allows only films whose pictures are linear functions? Why does this not contradict the theorem?
+++ hint
In (a) go from $(x, \varphi)$ to $(x_0, \varphi_0)$ in two steps.
+++
(a) For $x, x_0 \in E$ and $\varphi, \varphi_0 \in E'$
$$\begin{aligned} |\varphi(x) - \varphi_0(x_0)| &\le |(\varphi - \varphi_0)(x)| + |\varphi_0(x - x_0)| \\ &\le \lVert \varphi - \varphi_0 \rVert \, \lVert x \rVert + \lVert \varphi_0 \rVert \, \lVert x - x_0 \rVert. \end{aligned}$$
For $x \to x_0$ and $\varphi \to \varphi_0$ the right side tends to $0$.

(b) At the parameters $n \ne \infty$ there is nothing to show, since $\varphi_n$ is continuous. Let $x \in E$ and $\varepsilon > 0$. Since $\sum x_n^2$ is finite, there is $N$ with $|x_n| < \frac\varepsilon2$ for $n \ge N$. If $\lVert y - x \rVert < \frac\varepsilon2$ and $n \ge N$, then $|\varphi_n(y)| \le |x_n| + |y_n - x_n| < \varepsilon$. So this is a film. But $\lVert \varphi_n \rVert = 1$ for each $n$. For $|x_n| \le \lVert x \rVert$, and at the $n$th unit vector both sides are $1$. So the $\varphi_n$ do not tend to $0$ in the norm.

(c) By (a) the norm lets only films pass. By (b) it does not let every film pass, for this $E$. The theorem speaks about topologies on the set of *all* continuous functions, and about both demands together. Its proof uses tents, and these are not linear.
:::
