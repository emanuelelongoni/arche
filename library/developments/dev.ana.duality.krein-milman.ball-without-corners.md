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
This was your guess. If you looked for a corner with ever more ones, your sequence of attempts tends to $(1, 1, 1, \dots)$ at every place. This would be a corner, but it does not tend to $0$.
:::

In the plane and in every $\mathbb R^n$ this cannot happen: [a compact convex set is the set of all averages of its corners](/read/dev.geo.helly.corners.rubber-band). What the ball of $c_0$ lacks is compactness.

Every space has its own answer.

:::write balls proof | Is there room to move both ways?
A point $x$ of a ball is no corner if one finds a vector $w \ne 0$ such that $x + w$ and $x - w$ both lie in the ball. Use this for the following unit balls.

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
The corners of the closed unit ball are

(a) in $\ell^1$: the vectors $e_n$ and $-e_n$,

(b) in $\ell^\infty$: the sequences with $|x_n| = 1$ for all $n$,

(c) for the continuous functions on $[0, 1]$: the constants $1$ and $-1$,

(d) in $L^1([0, 1])$: none,

(e) in a Hilbert space different from $0$: all vectors of length $1$.
:::

::drills find

## Compact means corners

How does one find a corner if one cannot see the set? In $\mathbb R^n$ one goes to the boundary, from there to an edge, and each time the dimension falls. In infinitely many dimensions one could go on like this for ever. So one argues in one stroke.

A *face* of a convex set $K$ is a nonempty closed convex part $F$ with this property: if a point of $F$ is the middle of two points of $K$, both belong to $F$. [A side of a square is a face][^faces], and so is the whole square. *A face that consists of one point is a corner.*

[^faces]: ![faces]
  A half disc set on a square, and some of its faces: the lower side, two corners, a point of the arc.

:::pause faces
Let $f$ be a continuous linear function, and let $K$ be compact. Why is the set of the points of $K$ at which $f$ is largest a face?
+++
It is not empty, because a continuous function on a compact set has a largest value $s$. It is closed and convex. If $f\bigl(\frac{x + y}2\bigr) = s$ with $f(x), f(y) \le s$, then $f(x) = f(y) = s$.
:::

Now look for a smallest face. If a face $F$ has two different points $x$ and $y$, some continuous linear $f$ [tells them apart](/read/dev.ana.duality.separation.last-entry), and the points of $F$ where $f$ is largest form a smaller face. *So a face that contains no smaller one has only one point.* That there is such a smallest face is given by [Zorn's lemma](/read/dev.ana.measure.hahn-banach.price-of-a-pear) once more, this time downwards.

:::pause down
For this one needs: if faces lie one inside the other, their common part is a face. Where is compactness used?
+++
The common part must not be empty. Closed sets that lie one inside the other in a compact set always have a common point. In the ball of $c_0$ this fails: the faces with $x_1 = 1$, with $x_1 = x_2 = 1$, with $x_1 = x_2 = x_3 = 1$, and so on, have nothing in common.
:::

:::write hull proof | The corners know everything
Let $K$ be compact and convex, and let $C$ be the closure of the set of all averages of corners of $K$. Show that $C = K$.
+++ hint
If a point of $K$ lay outside $C$, there would be a wall. At which points of $K$ does the wall's function have its largest value?
+++
$C$ is part of $K$, since $K$ is closed and convex. Suppose that $x$ is in $K$ and not in $C$. There is a wall with a gap between $\{x\}$ and $C$, so a continuous linear $f$ with $f(x) > f(y) + \delta$ for all $y \in C$ and some $\delta > 0$. The points of $K$ where $f$ is largest form a face. A face of this face is a face of $K$, so it contains a corner $e$ of $K$. There $f(e) \ge f(x)$. But $e$ lies in $C$, a contradiction.
:::

:::atom ana.duality.krein-milman | The theorem of Krein and Milman
Let $K$ be a nonempty compact convex subset of a locally convex space.

(a) $K$ is the closure of the set of all convex combinations of its extreme points. In particular there are extreme points.

(b) Let $T$ be a nonempty compact Hausdorff space, and let $P$ be the set of the linear $\varphi : C(T) \to \mathbb R$ with $\varphi(1) = 1$ and $\varphi(f) \ge 0$ for $f \ge 0$, with the weak-star topology. This is a compact convex set. Its extreme points are the evaluations $f \mapsto f(t)$ at the points $t \in T$.
:::

*Locally convex* means that nearness is given by seminorms, as in weak convergence. This is needed, for in the norm an infinite-dimensional ball is never compact.

In finite dimension every point is an average of corners, without the word *closure*. Here it is necessary. Part (b) shows it: an average of finitely many evaluations looks at finitely many points. But $\varphi(f) = \int_0^1f$ is in $P$ and is only a limit of such averages, for example [of the sums][^riemann] $\frac1n\sum f\bigl(\frac kn\bigr)$.

[^riemann]: These are the sums of Riemann. So the corners of $P$ are the points of the interval, and the averages of corners with all their limits are all ways to distribute a mass of $1$ on it: the *probability measures*.

::drills faces

## Which spaces are dual spaces?

[The ball of a dual space is compact](/read/dev.ana.duality.alaoglu.one-question-at-a-time), if one asks only at the vectors of the space below. So it must have corners, and enough of them.

:::pause predual
What does this say about $c_0$, about the integrable functions, and about the continuous functions on $[0, 1]$?
+++
The balls of $c_0$ and of $L^1([0, 1])$ have no corners. So these spaces are not dual spaces, of whatever space. The ball of the continuous functions has two corners, $1$ and $-1$. Their averages are constants, and the constants of the ball are a closed set, too, in the weak-star sense. So they would have to be the whole ball, which they are not. The continuous functions on $[0, 1]$ are no dual space either.
:::

Think of what a direct proof would have to do: look at all normed spaces, and show for each that its dual is not $c_0$. The corners do it in a line. *They depend on nothing but the space and its length*, and so they can be compared.

:::pause ell-one
$\ell^1$ is a dual space, that of $c_0$. Does its ball have enough corners?
+++
The corners are $\pm e_n$. For $x$ in the ball $\sum x_ne_n$ is almost an average: take $|x_n|$ as the weight of $\pm e_n$ for $n \le N$, and distribute what is missing to $1$ equally on $e_1$ and $-e_1$. For $N \to \infty$ these averages tend to $x$, even in the norm.
:::

::drills dual

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A ball in infinitely many dimensions can be without corners. For a corner there must be no room to move both ways.
- A compact convex set has corners. A smallest face is one, because a continuous linear function makes every larger face smaller.
- Such a set is the closure of the averages of its corners. In infinite dimension the closure is needed.
- A space whose ball has too few corners is no dual space.
:::

## Problems

:::write staircase proof | The corners of the falling sequences
Let $K$ be the set of all sequences with $1 \ge x_1 \ge x_2 \ge x_3 \ge \dots \ge 0$.

1. Let $x \in K$. Show that the sequences $u$ with $u_n = x_n^2$ and $v$ with $v_n = 2x_n - x_n^2$ belong to $K$. What is their middle?
2. Find all corners of $K$.
3. Write every $x$ of $K$ as an average of corners, with infinitely many weights if necessary.
+++ hint
For the first part look at the functions $t^2$ and $2t - t^2$ between $0$ and $1$.
+++
1. Both functions increase from $0$ to $1$ on the interval from $0$ to $1$. So they turn a falling sequence between $1$ and $0$ into another one. The middle of $u$ and $v$ is $x$.

2. If $x$ is a corner, then $u = v = x$, so $x_n^2 = x_n$, and every entry is $0$ or $1$. The sequence falls, so it consists of $N$ ones and then zeros, for some $N \ge 0$, or of ones only. All these are corners, since an entry $0$ or $1$ is not the middle of two different numbers between $0$ and $1$.

3. Let $s_N$ have $N$ ones, and let $s_\infty$ consist of ones. With $a = \lim x_n$
$$x = (1 - x_1)\,s_0 + \sum_{N \ge 1}(x_N - x_{N + 1})\,s_N + a\,s_\infty .$$
At the place $n$ the terms with $N \ge n$ contribute $x_n - a$, and the last one $a$. The weights are not negative, and their sum is $(1 - x_1) + (x_1 - a) + a = 1$.
:::

:::write maximum proof | The largest value stands at a corner
Let $K$ be compact and convex, and let $\varphi : K \to \mathbb R$ be continuous with $\varphi\bigl(\frac{x + y}2\bigr) \le \frac{\varphi(x) + \varphi(y)}2$. Show that $\varphi$ has its largest value at a corner of $K$, perhaps also elsewhere.
+++ hint
The set where $\varphi$ is largest need not be convex. Which sets with the property of a face, but perhaps not convex, does the proof of the theorem need?
+++
Let $M$ be the set where $\varphi$ takes its largest value $s$. It is closed and not empty. If a point of $M$ is the middle of $x$ and $y$ in $K$, then $s \le \frac{\varphi(x) + \varphi(y)}2 \le s$, so both lie in $M$. Call closed nonempty sets with this property *face-like*. As before, sets of this kind that lie one inside the other have a common point, so $M$ contains a smallest one, $F$. If $F$ had two points, a continuous linear $f$ would tell them apart, and the points of $F$ where $f$ is largest would be a smaller set of the same kind. So $F$ is a single point. It is a corner, since it is the middle only of points of $F$.

The convexity of the faces was never needed.
:::

::problem x.ana.duality.no-predual
