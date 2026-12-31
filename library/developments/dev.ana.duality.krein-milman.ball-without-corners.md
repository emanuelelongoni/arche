---
id: dev.ana.duality.krein-milman.ball-without-corners
title: Must a convex set have corners?
status: draft
commission: the reading "what-convex-compact-sets-look" of the inquiry "banach" in docs/proposals/levels
checks: dev.ana.duality.krein-milman.ball-without-corners/checks/
mathematics: dev.ana.duality.krein-milman.ball-without-corners/mathematics.yaml
assumes: []
raised: 2026-12-30
mathematics-changed: yes
---

A point of a convex set is a *corner* if it is not the middle of two other points of the set. A square has four corners. A disc has a whole circle of them. The usual name is [*extreme point*](/atom/geo.convex.extreme).

Now take all endless lists $x_1, x_2, x_3, \dots$ of numbers that tend to $0$ and have no entry larger than $1$ in size. In the space $c_0$ of all lists that tend to $0$, with the largest size of an entry as length, this is the unit ball. Let us look for a corner. Is it perhaps $(1, 1, 1, 0, 0, \dots)$? No, it is the middle of $(1, 1, 1, 1, 0, \dots)$ and $(1, 1, 1, -1, 0, \dots)$.

:::write guess line
Find a corner of this ball, or explain why there is none.
:::

## A ball without corners

:::pause none
Let $x$ be any list of the ball. Its entries tend to $0$. Why is it the middle of two others?
+++
From some place on the entries are less than $\frac12$ in size. Take one such place $n$, and change $x_n$ by $+\frac12$ and by $-\frac12$. Both lists belong to the ball, and $x$ is their middle.
:::

:::recall guess
This was your guess. Perhaps you tried lists that begin with more and more ones, and then have only zeros. At each fixed place such lists are $1$ from some attempt on, so they tend to $(1, 1, 1, \dots)$ there. This is a corner of the ball of $\ell^\infty$, the space of all bounded lists, but it does not tend to $0$, so it is not in $c_0$.
:::

In the plane and in every $\mathbb R^n$ this cannot happen: [a compact convex set is the set of all averages of its corners](/read/dev.geo.helly.corners.rubber-band). What the ball of $c_0$ lacks is compactness.

Every space has its own answer.

:::write balls proof | Is there room to move both ways?
A point $x$ of a ball is no corner if one finds a vector $w \ne 0$ such that $x + w$ and $x - w$ both lie in the ball. Use this for the following unit balls. All sequences and functions here have real values.

1. In $\ell^1$, with $\sum|x_n|$ as length: show that $e_1 = (1, 0, 0, \dots)$ is a corner and that $\bigl(\frac12, \frac12, 0, \dots\bigr)$ is none.
2. For the continuous functions on $[0, 1]$, with $\max|h|$ as length: which functions are corners?
3. For the integrable functions on $[0, 1]$, with $\int|f|$ as length: show that there are no corners.
+++ hint
For the second, how much can you add to $h$ at the place $t$? For the third, cut $[0, 1]$ in two pieces that contribute equally.
+++
1. Let $e_1 = \frac12(u + v)$ with $u, v$ in the ball. The first entries of $u$ and $v$ are at most $1$ and have the mean $1$, so both are $1$. Then nothing is left for the other entries, and $u = v = e_1$. The other point is the middle of $e_1$ and $e_2$.

2. At each $t$ there is room of the size $w(t) = 1 - |h(t)|$. This is a continuous function, and $h \pm w$ lie in the ball. So a corner has $|h| = 1$ everywhere, and since $h$ is continuous it is constant, $1$ or $-1$. Both are corners: at each $t$ the values $u(t), v(t) \le 1$ have the mean $1$ only if both are $1$.

3. Let $\int|f| = 1$. Choose $s$ with $\int_0^s|f| = \frac12$. Let $u = 2f$ on $[0, s]$ and $0$ elsewhere, and $v = 2f - u$. Both have the length $1$, they are different, and their middle is $f$. If $\int|f| < 1$, there is room anyway.
:::

:::atom ana.duality.corners-of-balls | The corners of some unit balls
All spaces are real. The corners of the closed unit ball are

(a) in $\ell^1$: the vectors $e_n$ and $-e_n$,

(b) in $\ell^\infty$: the sequences with $|x_n| = 1$ for all $n$,

(c) for the continuous functions on $[0, 1]$: the constants $1$ and $-1$,

(d) in $L^1([0, 1])$: none,

(e) in a Hilbert space different from $0$: all vectors of length $1$.
:::

For (b) look at each place by itself. An entry with $|x_n| < 1$ can be moved both ways. If all entries are $1$ or $-1$, two lists of the ball with the middle $x$ must both agree with $x$ at each place. For (e) look at the whole vector and use $\|x + w\|^2 + \|x - w\|^2 = 2\|x\|^2 + 2\|w\|^2$: if both points lie in the ball, then $\|x\|^2 + \|w\|^2 \le 1$, and for $\|x\| = 1$ nothing is left for $w$.

::drills find

## Compact means corners

How does one find a corner if one cannot see the set? Begin with a compact convex set in $\mathbb R^n$ that is not empty. As long as it has two different points, take a linear function that has different values at them, and keep only the points of the set where this function is largest. They form a compact convex set of smaller dimension, and it is not empty. In the end a single point is left. In infinitely many dimensions one could go on like this for ever. So one argues in one stroke.

From here on $K$ is a *nonempty compact convex* set in a space in which nearness is given by [seminorms](/read/dev.ana.duality.separation.last-entry) that tell any two points apart. This includes normed spaces, and also weak and weak-star nearness.

Faces make sense for every convex set, compact or not. A *face* of a convex set $K$ is a nonempty closed convex part $F$ with this property: if a point of $F$ is the middle of two points of $K$, both belong to $F$. [A side of a square is a face][^faces], and so is the whole square. *A face that consists of one point is a corner.* And a face of a face of $K$ is a face of $K$: apply the property twice.

[^faces]: ![faces]
  A half disc set on a rectangle, and some of its faces: the lower side, two corners, a point of the arc.

:::pause faces
Let $f$ be a continuous linear function. Why is the set of the points of $K$ at which $f$ is largest a face?
+++
It is not empty, because a continuous function on a nonempty compact set has a largest value $s$. It is closed and convex. If $f\bigl(\frac{x + y}2\bigr) = s$ with $f(x), f(y) \le s$, then $f(x) = f(y) = s$.
:::

Now look for a *minimal* face, one that contains no smaller face. It is compact, as a closed part of $K$. If a face $F$ has two different points $x$ and $y$, some continuous linear $f$ [tells them apart](/read/dev.ana.duality.separation.last-entry), and the points of $F$ where $f$ is largest form a smaller face. *So a minimal face has only one point.* That there is one is given by [Zorn's lemma](/read/dev.ana.measure.hahn-banach.price-of-a-pear) once more, this time downwards.

:::pause down
For this one needs: if faces lie one inside the other, their common part is a face. Where is compactness used?
+++
The common part must not be empty. Nonempty closed sets that lie one inside the other in a compact set always have a common point. In the ball of $c_0$ this fails: the faces with $x_1 = 1$, with $x_1 = x_2 = 1$, with $x_1 = x_2 = x_3 = 1$, and so on, have nothing in common.
:::

:::write hull proof | The corners know everything
Let $K$ be nonempty, compact and convex, in a space as above, and let $A$ be the closure of the set of all averages of corners of $K$. Show that $A = K$.
+++ hint
If a point of $K$ lay outside $A$, there would be [a wall](/read/dev.ana.duality.separation.last-entry) between them. At which points of $K$ does its linear function have the largest value?
+++
$A$ is part of $K$, since $K$ is closed and convex. Suppose that $x$ is in $K$ and not in $A$. There is a wall with a gap between $\{x\}$ and $A$, so a continuous linear $f$ with $f(x) > f(y) + \delta$ for all $y \in A$ and some $\delta > 0$. The points of $K$ where $f$ is largest form a face. A face of this face is a face of $K$, so it contains a corner $e$ of $K$. There $f(e) \ge f(x)$. But $e$ lies in $A$, a contradiction.
:::

:::atom ana.duality.krein-milman | The theorem of Krein and Milman
Let $K$ be a nonempty compact convex subset of a locally convex space.

(a) $K$ is the closure of the set of all convex combinations of its extreme points. In particular there are extreme points.

(b) Let $T$ be a nonempty compact Hausdorff space, and let $P$ be the set of the linear $\varphi : C(T) \to \mathbb R$ with $\varphi(1) = 1$ and $\varphi(f) \ge 0$ for $f \ge 0$, with the weak-star topology. This is a compact convex set. Its extreme points are the evaluations $f \mapsto f(t)$ at the points $t \in T$.
:::

*Locally convex* means that nearness is given by seminorms that tell any two points apart. We allow such spaces, and not only the norm, because in the norm [the closed unit ball is compact only in finite dimension](/atom/top.compact.riesz-ball).

In finite dimension every point is an average of corners, without the word *closure*. Here it can be necessary. Part (b) shows it for $T = [0, 1]$. (Its claim on the corners is proved in a problem at the end.) An average of finitely many evaluations looks at finitely many points, and some continuous $f \ge 0$ is $0$ at all of them and has a positive integral. So $\varphi(f) = \int_0^1f$, which is in $P$, is no such average. It is only a limit of averages, for example [of the sums][^riemann] $\frac1n\sum_{k = 1}^nf\bigl(\frac kn\bigr)$.

[^riemann]: These are the sums of Riemann. By a theorem of Riesz and Markov [each element of $P$][^measures] is the integral with respect to exactly one probability measure on the Borel sets of the interval, that is, one way to distribute a mass of $1$. The evaluation at $t$ belongs to the whole mass at the point $t$.

[^measures]: This is the representation theorem of Riesz and Markov for the compact interval $[0, 1]$. It is quoted here and not proved, and nothing below uses it. The mass is $1$ because $\varphi(1) = 1$.

::drills faces

## Which spaces are dual spaces?

[The ball of a dual space is compact](/read/dev.ana.duality.alaoglu.one-question-at-a-time), if one asks only for nearness in the weak-star sense. So it must have corners, and enough of them.

:::pause predual
What does this say about $c_0$, about the integrable functions, and about the continuous functions on $[0, 1]$?
+++
The balls of $c_0$ and of $L^1([0, 1])$ have no corners. So these spaces, with their usual lengths, are not dual spaces, of whatever space. The ball of the continuous functions has two corners, $1$ and $-1$. Their averages are the constants $c$ with $-1 \le c \le 1$. This set is the image of an interval under the continuous map $c \mapsto c \cdot 1$, so it is compact, and closed in the weak-star sense too. So they would have to be the whole ball, which they are not. The continuous functions on $[0, 1]$ are no dual space either.
:::

Think of what a direct proof would have to do: look at all normed spaces, and show for each that its dual is not $c_0$. The corners do it in a line. *They depend on nothing but the space and its length*, and so they can be compared.

:::pause ell-one
$\ell^1$ is a dual space, that of $c_0$: a sequence $a$ in $\ell^1$ [gives the function][^predual] $x \mapsto \sum a_nx_n$. Does its ball have enough corners?
+++
The corners are $\pm e_n$. For $x$ in the ball $\sum x_ne_n$ is almost an average: for $n \le N$ take $|x_n|$ as the weight of $e_n$ or $-e_n$, with the sign of $x_n$, and distribute what is missing to $1$ equally on $e_1$ and $-e_1$. For $N \to \infty$ these averages tend to $x$, even in the norm.
:::

[^predual]: Part (b) of [the theorem on the dual spaces of sequence spaces](/atom/ana.duality.sequence-spaces). Every continuous linear function on $c_0$ comes from exactly one $a$, and its norm is $\sum|a_n|$.

::drills dual

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A ball in infinitely many dimensions can be without corners. For a corner there must be no room to move both ways.
- A nonempty compact convex set has corners, if nearness is given by seminorms that tell any two points apart. A minimal face is a single point, because a continuous linear function would cut a smaller face out of any other.
- Such a set is the closure of the averages of its corners. In infinite dimension the closure can be necessary.
- The ball of a dual space is the weak-star closure of the averages of its corners. So a space whose ball has too few corners is no dual space.
:::

## Problems

:::write staircase proof | The corners of the falling sequences
Let $K$ be the set of all sequences with $1 \ge x_1 \ge x_2 \ge x_3 \ge \dots \ge 0$.

1. Let $x \in K$. Show that the sequences $u$ with $u_n = x_n^2$ and $v$ with $v_n = 2x_n - x_n^2$ belong to $K$. What is their middle?
2. Find all corners of $K$.
3. Write every $x$ of $K$ as an average of corners, with infinitely many weights if necessary.
+++ hint
For the first part look at the functions $t^2$ and $2t - t^2$ between $0$ and $1$. In the second do not forget the sequence that never falls.
+++
1. Both functions increase from $0$ to $1$ on the interval from $0$ to $1$. So they turn a falling sequence between $1$ and $0$ into another one. The middle of $u$ and $v$ is $x$.

2. If $x$ is a corner, then $u = v = x$, so $x_n^2 = x_n$, and every entry is $0$ or $1$. The sequence falls, so it consists of $N$ ones and then zeros, for some $N \ge 0$, or of ones only. All these are corners, since an entry $0$ or $1$ is not the middle of two different numbers between $0$ and $1$.

3. Let $s_N$ have $N$ ones, and let $s_\infty$ consist of ones. With $a = \lim x_n$
at every place
$$x = (1 - x_1)\,s_0 + \sum_{N \ge 1}(x_N - x_{N + 1})\,s_N + a\,s_\infty .$$
At the place $n$ the terms with $N \ge n$ contribute $x_n - a$, and the last one $a$. The weights are not negative, and their sum is $(1 - x_1) + (x_1 - a) + a = 1$.
:::

:::write evaluations proof | The corners among all ways to average
Let $T$ be a nonempty compact Hausdorff space and $P$ the set of the linear $\varphi : C(T) \to \mathbb R$ with $\varphi(1) = 1$ and $\varphi(f) \ge 0$ for $f \ge 0$. This is the set of part (b) of the theorem. That it is compact and convex is taken from there.

1. Show that each evaluation $f \mapsto f(t)$ is a corner of $P$.
2. Let $\varphi$ be a corner, and let $h$ be continuous with $0 < h < 1$ everywhere. Show that $\varphi(hf) = \varphi(h)\,\varphi(f)$ for all $f$. Why does this then hold for every $h$ in $C(T)$?
3. Show that a corner $\varphi$ is an evaluation.
+++ hint
In the first part apply both halves to $|f - f(t)|$. In the second write $\varphi$ as an average of $f \mapsto \frac{\varphi(hf)}{\varphi(h)}$ and another element of $P$.
+++ hint
In the third suppose that for each $t$ some $f_t$ has $\varphi(f_t) = 0$ and $f_t(t) \ne 0$. What about sums of squares?
+++
1. Let $f(t) = \frac12(\varphi_1(f) + \varphi_2(f))$ for all $f$, with $\varphi_1, \varphi_2$ in $P$. For $g = |f - f(t)|$ the left side is $0$, and both $\varphi_i(g) \ge 0$, so both are $0$. From $-g \le f - f(t) \le g$ follows $\varphi_i(f) - f(t) = 0$.

2. Let $s = \varphi(h)$. By compactness $h$ and $1 - h$ are at least some positive number, so $0 < s < 1$. The functions $\varphi_1(f) = \frac1s\varphi(hf)$ and $\varphi_2(f) = \frac1{1 - s}\varphi((1 - h)f)$ are in $P$, and $\varphi = s\varphi_1 + (1 - s)\varphi_2$. A corner is not inside a segment either, not only not in its middle. So $\varphi_1 = \varphi$. Every other $h$ is $ah_0 + b$ with numbers $a$, $b$ and such an $h_0$, and both sides are linear in $h$.

3. Suppose there are such $f_t$. Near $t$ the function $f_t^2$ is positive, and by compactness a finite sum $g = \sum f_{t_i}^2$ is positive everywhere, so $g \ge \delta > 0$. Then $\varphi(g) \ge \delta$. But by the second part $\varphi(g) = \sum\varphi(f_{t_i})^2 = 0$, a contradiction. So there is a $t$ such that $\varphi(f) = 0$ always implies $f(t) = 0$. Apply this to $f - \varphi(f)$: it gives $f(t) = \varphi(f)$.
:::

:::write maximum proof | The largest value stands at a corner
Let $K$ be a nonempty compact convex set in a locally convex space, and let $\varphi : K \to \mathbb R$ be continuous with $\varphi\bigl(\frac{x + y}2\bigr) \le \frac{\varphi(x) + \varphi(y)}2$. Show that $\varphi$ has its largest value at a corner of $K$, perhaps also elsewhere.
+++ hint
The set where $\varphi$ is largest need not be convex. Does the proof of the theorem use anywhere that faces are convex?
+++
Let $M$ be the set where $\varphi$ takes its largest value $s$. It is closed and not empty. If a point of $M$ is the middle of $x$ and $y$ in $K$, then $s \le \frac{\varphi(x) + \varphi(y)}2 \le s$, so both lie in $M$. Call closed nonempty sets with this property *face-like*. As before, sets of this kind that lie one inside the other have a common point, so by Zorn's lemma $M$ contains one, $F$, that contains no smaller one. If $F$ had two points, a continuous linear $f$ would tell them apart, and the points of $F$ where $f$ is largest would be a smaller set of the same kind. So $F$ is a single point. It is a corner, since it is the middle only of points of $F$.

The convexity of the faces was never needed.
:::

::problem x.ana.duality.no-predual
