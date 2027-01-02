---
id: dev.top.tube.projection.light-from-above
title: Is a limit of solvable problems solvable?
status: draft
commission: the reading "when-limit-solvable" of the inquiry "compact" in docs/proposals/levels
mathematics: dev.top.tube.projection.light-from-above/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes: []
---

The equation $ax = 1$ can be solved for $a = \frac1{10}$, for $a = \frac1{100}$, for $a = \frac1{1000}$, and so on. These numbers tend to $0$. For $a = 0$ there is no solution. So a limit of solvable problems need not be solvable.

Now we make life harder and allow only solutions from $-10$ to $10$, with both ends. Then $\frac1{10}$ is still a good number, since $x = 10$ is allowed. But $\frac1{100}$ and $\frac1{1000}$ no longer are. The good numbers are now all $a$ with $a \ge \frac1{10}$ or $a \le -\frac1{10}$. There are fewer of them. But this smaller set *contains all its limits*.

How can a prohibition bring it about that nothing is lost at the limit?

::live top-compact/shadow

:::write guess line | Who runs away?
Say in one line what happens to the solutions of $ax = 1$ while $a$ tends to $0$, and why this cannot happen when only the numbers from $-10$ to $10$ are allowed.
:::

## Conditions and shadows

Let us call $a$ the *parameter* and $x$ the *unknown*. A condition on both is a set $C$ of pairs $(a, x)$. We draw the parameter to the right and the unknown upwards, and let light fall from above. A parameter $a$ is *good* if there is an $x$ with $(a, x) \in C$. So the good parameters are [the shadow of $C$][^shadow].

[^shadow]: ![shadow]
  The hyperbola $ax = 1$ and its shadow. Only the point $0$ has light. If the curve is cut off at the heights $10$ and $-10$, a whole stretch has light, with its ends in the shadow.

Equations between continuous real functions, and inequalities between them with $\le$, give *closed* conditions: limits of pairs in $C$ belong to $C$. For $f = g$ and $f \le g$ say that $f - g$ has its values in a closed set of numbers. An equation between vectors is one equation for each coordinate. The hyperbola is closed in the plane, and still [its shadow is not closed](/read/dev.top.built.product-map.all-coordinates). What do we need in order that shadows of closed sets are closed?

*A first attempt, with sequences.* Let $a_1, a_2, \dots$ be good, with solutions $x_1, x_2, \dots$, and let $a_n$ tend to $a$. If all $x_n$ lie in $[-10, 10]$, a subsequence of them tends to some $x$ in $[-10, 10]$. The pairs $(a_n, x_n)$ of this subsequence tend to $(a, x)$, and since $C$ is closed, $(a, x) \in C$. So $a$ is good.

This is right, and it shows what happens. The solutions cannot run away, because they have to crowd somewhere. But it speaks only of spaces in which sequences tell everything, as for real numbers. [In other spaces](/read/dev.top.filters.compact-tests.every-set-decided) a compact set may contain a sequence without a convergent subsequence. We want a proof that uses nothing but the word *compact*.

::drills good-parameters

## A tube around a line

Take a parameter $a$ that is *not* good. We want to show that all parameters near $a$ are not good. Above $a$ there stands a vertical line, all pairs $(a, x)$ with $x \in X$, and it does not meet $C$. Since $C$ is closed, each point $(a, x)$ of the line has a rectangle around it that does not meet $C$. Here a rectangle is a set $W \times V$ of all pairs $(a', x')$ with $a' \in W$ and $x' \in V$, where $W$ is an open set around $a$ and $V$ is an open set around $x$.

So each point of the line has some room to both sides. Is there a whole *tube* around the line, one $W$ that serves for all $x$?

:::pause no
Let $X$ be the whole line of real numbers, and let $O$ be the set of all $(a, x)$ with $|a| \, (1 + x^2) < 1$. It is open and contains all $(0, x)$. [Does it contain a tube][^strip] $W \times X$, where $W$ is open and contains $0$?
+++
No. If $a \ne 0$ belongs to $W$, choose $x$ so large that $|a| \, (1 + x^2) \ge 1$. The room at the point $(0, x)$ is only $\frac1{1 + x^2}$, and there is no smallest one.
:::

[^strip]: ![strip]
  The strip becomes thinner and thinner. No tube fits in.

It would be of no use to intersect all the sets $W$ of the single points. There are infinitely many, and only $a$ itself might be left. But two of them can be intersected. That is enough for [a proof by induction on a compact space](/read/dev.top.finite.induction.one-margin-for-all).

Let $X$ be compact, and let $O$ be an open set of pairs that contains the whole line above $a$. Call a subset $A$ of $X$ *good* if there is an open set $W$ around $a$ such that $W \times A \subseteq O$.

- The empty set is good, and subsets of good sets are good.
- If $W$ serves for $A$ and $W'$ for $A'$, then [$W \cap W'$ serves for $A \cup A'$][^two].
- Every point $x$ has a good open set around it, namely the $V$ of a rectangle $W \times V$ around $(a, x)$ inside $O$.

[^two]: ![tube]
  Two rectangles above each other. Where they overlap in width, there is a common tube.

So $X$ is good.

:::atom top.family.tube | The tube lemma
Let $X$ be a compact space, $a$ a point of a space $P$, and $O$ an open subset of $P \times X$ that contains all $(a, x)$ with $x \in X$. Then there is an open set $W$ around $a$ such that $W \times X \subseteq O$.
:::

It is often used in this form: *If a strict inequality $f(a, x) > 0$ holds for all $x$ of a compact space, where $f$ is continuous, then it still holds for all $x$ if $a$ is changed a little.*

:::pause
The polynomial $x^2 - 2x + 2$ is positive for all $x$ in $[0, 3]$. Does this remain so if one changes the coefficients a little? And if one asks for all real $x$?
+++
In $[0, 3]$ yes, for this interval is compact, and $c_2 x^2 + c_1 x + c_0$ depends continuously on $c_0, c_1, c_2$ and $x$. For all real $x$ the argument says nothing. For this polynomial the statement is still true, if only the three coefficients are changed. For $c_2$ stays positive and $c_1^2 - 4 c_0 c_2$, which is $-4$, stays negative. But take the constant polynomial $1$ and change it to $1 - \varepsilon x$ or $1 - \varepsilon x^2$ with $\varepsilon > 0$. For large $x$ it is negative.
:::

::drills tubes

## Shadows of closed sets

Now the answer to our question takes two lines. Let $X$ be compact and $C$ closed, and let $a$ be a parameter that is not good. The complement of $C$ is open and contains the line above $a$. So it contains a tube $W \times X$, and no parameter in $W$ is good.

:::atom top.tube.projection | A compact unknown
Let $C$ be a closed subset of $P \times X$, where $X$ is compact. Then the set of all $a \in P$ for which there is an $x$ with $(a, x) \in C$ is closed.
:::

In words: if the unknown ranges over a compact space, and the condition is closed, a limit of solvable problems is solvable. This is true whatever kind of space the parameters form.

:::recall guess
The solution $\frac1a$ runs away and leaves every bounded interval. If only the numbers from $-10$ to $10$ are allowed, there is a solution only for $|a| \ge \frac1{10}$. So $a$ cannot tend to $0$ through solvable problems.
:::

One can read this as a table on the words *for some* and *for all*. Let $X$ be the space of the unknown.

| | the condition is open | the condition is closed |
| --- | --- | --- |
| for some $x$ | open | closed, if $X$ is compact |
| for all $x$ | open, if $X$ is compact | closed |

The two entries without a condition hold for every space $X$. "For some $x$" means a union of sets, one for each $x$, and unions of open sets are open. "For all $x$" means an intersection, and intersections of closed sets are closed. For the other two entries we have assumed that $X$ is compact. We shall see that this is needed, if they are to hold for every space of parameters.

:::pause
Fix $x$ and an open set $O$ of pairs. Why is the set of all $a$ with $(a, x) \in O$ open?
+++
If $(a, x) \in O$, there is a rectangle $W \times V$ around this point inside $O$. For all $a'$ in $W$ we have $(a', x) \in O$.
:::

## Compactness from outside

So far $X$ was given, and we asked what it does for us. Now turn the question round. Suppose that for *every* space of parameters the shadows of closed conditions on $X$ are closed. Must $X$ be compact?

We first say compactness with closed sets. Let some closed subsets of $X$ be given such that no point lies in all of them. Then their complements are open and cover $X$. If $X$ is compact, finitely many of the complements cover $X$, and so finitely many of the closed sets have no common point. This can be read backwards too.

:::atom top.tube.fip | Closed sets with a common point
A space $X$ is compact if and only if the following holds. If any finitely many sets of a nonempty family of closed subsets have a common point, then all sets of the family have a common point.
:::

If one thinks of the closed sets as wishes, then a point that grants any finitely many of them can be found for each finite choice, each time another point perhaps. In a compact space one point grants them all.

So let a nonempty family $\mathcal F$ of closed subsets of $X$ be given, any finitely many of which have a common point. We look for a common point of all. We have a strange tool, namely that shadows are closed for every space of parameters. So we have to *build* a space of parameters from the family. We want a limit of solvable problems whose solution is the point we look for.

Here is one. The parameters are the points of $X$ and [one more point, $\infty$][^infinity]. For the parameter $z \in X$ we want one solution at least, namely $x = z$. The parameters should tend to $\infty$ if for each set $F$ of $\mathcal F$ they lie in $F$ from some moment on. So we call a set $W$ of parameters open if it does not contain $\infty$, or if it contains $\infty$ and all points of $F_1 \cap \dots \cap F_k$ for some finitely many sets $F_1, \dots, F_k$ of $\mathcal F$.

[^infinity]: ![infinity]
  The family of the sets $x \ge n$ on the line. The parameters tend to $\infty$ if they become larger than each $n$.

:::pause
Is this a topology? And why is the set that contains only $\infty$ not open?
+++
A union of open sets is open, since one that contains $\infty$ is enough. If $W$ and $W'$ contain $\infty$, then $W \cap W'$ contains the intersection of all the finitely many sets that belong to $W$ and to $W'$. The whole space is open, because $\mathcal F$ is not empty.

If $\lbrace \infty \rbrace$ were open, then some $F_1 \cap \dots \cap F_k$ would be empty. But any finitely many sets of $\mathcal F$ have a common point.
:::

Let $C$ be the smallest closed set that contains all pairs $(z, z)$ with $z \in X$. A parameter $z$ may get further solutions in this way, but this does no harm. We only need that it has one. The shadow of $C$ contains all $z \in X$, and by assumption it is closed. If $\infty$ were not in the shadow, the set $\lbrace \infty \rbrace$ would be open, and it is not. So there is a pair $(\infty, x)$ in $C$.

Does $x$ lie in every set $F$ of $\mathcal F$? Let $V$ be an open set around $x$. Then $(F \cup \lbrace \infty \rbrace) \times V$ is an open rectangle around $(\infty, x)$. Since $(\infty, x)$ belongs to the smallest closed set that contains all $(z, z)$, the rectangle contains one of them. For this $z$ we have $z \in F$ and $z \in V$. So every open set around $x$ meets $F$, and since $F$ is closed, $x \in F$. We have found the common point.

:::atom top.compact.closed-projection | Compactness seen from outside
A space $X$ is compact if and only if for every space $P$ the projection of $P \times X$ to $P$ sends closed sets to closed sets.
:::

:::pause
Take for $X$ the line and for $\mathcal F$ the sets of all $x \ge n$, for $n = 1, 2, 3, \dots$ What lies above $\infty$? And which old picture is this, if a parameter $z > 0$ gets the new name $a = \frac1z$?
+++
Nothing lies above $\infty$, for no number is greater than all $n$. With the new names the pairs $(z, z)$ become the pairs $(\frac1z, z)$. This is the right branch of the hyperbola $ax = 1$, and $\infty$ is the place $a = 0$.
:::

So the hyperbola from the beginning is not one example among many. Every space that is not compact has its hyperbola.

::drills common-points

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- "For which $a$ is there an $x$?" asks for a shadow. The shadow of a closed set is closed if the unknown ranges over a compact space. If not, the solutions may run away.
- If an open set contains the whole line above a parameter, and the unknown is compact, then it contains a tube around this line. So if $f$ is continuous and $f(a, x) > 0$ for all $x$ of a compact space, this [survives a small change of $a$](/read/dev.top.mapping.compact-films.bright-ridge).
- "For some" keeps open conditions open. "For all" keeps closed ones closed. The other two hold for every space of parameters exactly if the unknown is compact.
- Compactness can be said with closed sets: if any finitely many have a common point, all have one.
- Compact spaces are exactly the spaces of unknowns for which shadows of closed sets are always closed.
:::

## Problems

:::write memory proof | From memory
Prove the tube lemma, and deduce from it that the shadow of a closed set is closed if the unknown ranges over a compact space. Mark the place where you intersect two sets, and say why you may not intersect infinitely many.
+++ hint
Fix the parameter $a$. Which subsets $A$ of $X$ are good?
+++
Let $O$ be open in $P \times X$ and contain $\lbrace a \rbrace \times X$. Call $A \subseteq X$ good if $W \times A \subseteq O$ for some open $W$ around $a$. The empty set and subsets of good sets are good. If $W$ and $W'$ serve for $A$ and $A'$, then $W \cap W'$ serves for $A \cup A'$. This is the place: a finite intersection of open sets around $a$ is open, and an infinite one need not be. Every $x \in X$ has a good open set around it, since $O$ contains a rectangle around $(a, x)$. As $X$ is compact, it is good.

If $C$ is closed and nothing of $C$ lies above $a$, let $O$ be the complement of $C$. It contains a tube $W \times X$. So nothing of $C$ lies above the points of $W$. Hence the parameters without a solution form an open set.
:::

:::write matrices proof | Matrices, without a determinant
We consider the real $n \times n$ matrices, for some $n \ge 1$, as points of a space with $n^2$ coordinates. The vectors of length $1$ in $\mathbb R^n$ form a compact set. Use no determinants in (a) and (b).

(a) Show that the matrices that have no inverse form a closed set. Where do you use a vector of length $1$, and what goes wrong with the sentence "there is an $x \ne 0$ with $Ax = 0$"?

(b) A symmetric matrix $A$ is called positive definite if $x \cdot Ax > 0$ for all $x \ne 0$. Show that a positive definite matrix remains so if its entries are changed a little (and it stays symmetric).

(c) Show that the matrices that have a real eigenvalue form a closed set. Is this set also open?
+++ hint
A square matrix has no inverse exactly if it sends some $x \ne 0$ to $0$. One may divide $x$ by its length.
+++ hint
In (c) there are two unknowns, the eigenvector and the eigenvalue. Is the space of eigenvalues compact? How large can an eigenvalue be?
+++
(a) A square matrix $A$ has no inverse exactly if $Ax = 0$ for some $x \ne 0$. Then also $Ay = 0$ for $y = \frac{x}{|x|}$, which has length $1$. The condition $Ax = 0$ is an equation between continuous functions of the entries of $A$ and of $x$, so it is closed. The unknown ranges over the compact set of vectors of length $1$. So the good $A$ form a closed set. The vectors $x \ne 0$ do not form a compact set. In a limit $x$ could tend to $0$, and $x = 0$ says nothing about $A$.

(b) It is enough to ask for $x \cdot Ax > 0$ for all $x$ of length $1$, since $(tx) \cdot A(tx) = t^2 \, x \cdot Ax$. This is a strict inequality between continuous functions, for all $x$ of a compact space. So the good $A$ form an open set.

(c) Let $A_0$ be a limit of matrices with a real eigenvalue, and let $M$ be greater than the sum of the absolute values of all entries of $A_0$. For all $A$ near $A_0$ this sum is still less than $M$. If $Ax = \lambda x$ with $|x| = 1$, then $|\lambda| = |Ax|$. No coordinate of $x$ is greater than $1$ in absolute value, so $|Ax|$ is at most the sum of the absolute values of the entries of $A$. Hence $|\lambda| < M$. So for these $A$ we lose nothing if we allow only pairs $(x, \lambda)$ with $|x| = 1$ and $\lambda$ in $[-M, M]$. They form a closed and bounded set in $\mathbb R^{n+1}$, and so a compact one. The condition $Ax = \lambda x$ is closed. Take the $A$ near $A_0$ as the space of parameters. In it the good $A$ form a closed set, and $A_0$ is a limit of good ones. So $A_0$ has a real eigenvalue too.

The set is open for odd $n$, for then every matrix belongs to it: the characteristic polynomial has odd degree. For even $n$ it is not open. The unit matrix has the eigenvalue $1$. Divide the coordinates into $\frac n2$ pairs, and turn each pair by the same small angle. This matrix is as near to the unit matrix as one likes, and it has no real eigenvalue.
:::

:::write best-answer proof | Does the best answer vary continuously?
Let $P$ be a space of questions $a$ and $X$ a nonempty compact space of answers $x$. A continuous real function $f(a, x)$ says how good the answer $x$ to the question $a$ is.

(a) Show that every question has a best answer. Let $M(a)$ be its value, the greatest value of $f(a, x)$ for all $x$. Show that $M$ is continuous.

(b) Show that the pairs $(a, x)$ in which $x$ is a best answer to $a$ form a closed set.

(c) Let $a$ and $x$ range over $[-1, 1]$, and let $f(a, x) = a x$. Can one choose for each $a$ a best answer $b(a)$ such that $b$ is continuous?

(d) Suppose that every question has only one best answer $b(a)$. Show that $b$ is continuous.
+++ hint
For the continuity of $M$ at $a_0$ use a best answer to $a_0$ for one bound, and a tube for the other.
+++ hint
In (d) show that $b$ has closed preimages. The set of all $a$ with $b(a) \in F$ is a shadow.
+++
(a) A continuous function on a nonempty compact space has a greatest value. Let $a_0$ be a question, $x_0$ a best answer to it, and $\varepsilon > 0$. The function $a \mapsto f(a, x_0)$ is continuous. So for all $a$ in some open set around $a_0$ we have $M(a) \ge f(a, x_0) > M(a_0) - \varepsilon$. On the other hand the strict inequality $f(a, x) < M(a_0) + \varepsilon$ holds for $a = a_0$ and all $x$. By the tube lemma it holds for all $a$ in an open set around $a_0$ and all $x$. For these $a$ we get $M(a) < M(a_0) + \varepsilon$. So $M$ is continuous.

(b) The condition is $f(a, x) = M(a)$, an equation between continuous functions.

(c) No. For $a > 0$ the only best answer is $1$, and for $a < 0$ it is $-1$. So $b(\frac1n) = 1$ and $b(-\frac1n) = -1$ for all $n \ge 1$, and no value at $0$ suits both.

(d) Let $F \subseteq X$ be closed. The $a$ with $b(a) \in F$ are those for which there is an $x$ with $x \in F$ and $f(a, x) = M(a)$. This is a closed condition, and $X$ is compact. So these $a$ form a closed set. A map is continuous if all preimages of closed sets are closed.
:::
