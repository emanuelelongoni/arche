---
id: dev.ana.steps.turns.into-the-gap
title: What is lost when two motions take turns?
status: draft
commission: the reading "when-motions-take-turns" of the inquiry "small-steps" in docs/proposals/levels (issue 1645, lane c4)
checks: dev.ana.steps.turns.into-the-gap/checks/
mathematics: dev.ana.steps.turns.into-the-gap/mathematics.yaml
assumes: []
raised: 2026-12-27
mathematics-changed: yes
---

A small robot can do two things. It can drive straight on, forwards or backwards, and it can turn on the spot. It stands beside a gap between two boxes, and it should get into the gap. But it cannot move sideways.

Let it drive forwards by $h$, turn left by the angle $h$, drive backwards by $h$, and turn right by the angle $h$. Everything has been taken back, one should think. The robot looks in the old direction again. But it has [moved to its right by $h\sin h$][^robot], and forwards only by $h - h\cos h$, which for small $h$ is much less.

[^robot]: ![robot]
  The four moves of the robot, with a large $h$. It ends in the old direction beside its old place.

So it can get into the gap after all. What does the order of two motions do, and how large is its effect?

:::write guess line
If you do the four moves with half the size of $h$, how far does the robot move sideways? And how far in all, if you use the same total time?
:::

## At the same time, or in turn

Let a point $x$ in $\mathbb{R}^d$ move by a linear law $x' = Ax$. After the time $t$ it is at $e^{tA}x$, [the exponential of a matrix][^exp]. Now let there be two such laws, with the matrices $A$ and $B$. There are two ways to combine them.

[^exp]: $e^{tA} = 1 + tA + \frac{t^2}{2}A^2 + \cdots$, as in [the reading on operators](/read/dev.ana.operators.exponential.carousel). The law says how the speed depends on the place, and this series solves it.

- *At the same time*: $x' = (A + B)x$, so after the time $h$ one has $e^{h(A + B)}x$.
- *In turn*: first $B$ for the time $h$, then $A$ for the time $h$. This gives $e^{hA}e^{hB}x$.

For numbers the two agree. For matrices expand both up to $h^2$.

:::pause
What are the terms with $h^2$ in $e^{hA}e^{hB}$ and in $e^{h(A + B)}$? What is their difference?
+++
In the first, $\frac{A^2}{2} + AB + \frac{B^2}{2}$. In the second, $\frac12(A + B)^2 = \frac12(A^2 + AB + BA + B^2)$. The difference is $\frac12(AB - BA)$.
:::

So everything depends on the *commutator* $[A, B] = AB - BA$. If it is $0$, the order does not matter. If not, one round of taking turns is wrong by about $\frac{h^2}{2}[A, B]$.

And the whole way? As in every calculation in steps, there are $\frac1h$ rounds up to the time $1$. They use up one power of $h$, and what remains is an error of at most a constant times $h$. So with more and shorter turns the two motions become one.

:::atom ana.steps.two-motions | The price of taking turns
Let $A$ and $B$ be real matrices with $d$ rows and $d$ columns, and let $\|\cdot\|$ be the norm of linear maps. For $n \ge 1$

$$\begin{gathered} \Bigl\|e^{A + B} - \bigl(e^{A/n}e^{B/n}\bigr)^n\Bigr\| \\ \le \frac{1}{2n}\,\bigl\|[A, B]\bigr\|\,e^{\|A\| + \|B\|} . \end{gathered}$$

If $e^{hA}e^{hB} = e^{h(A + B)}$ for all $h$ between $0$ and some $\delta > 0$, then $AB = BA$.
:::

The last sentence says that the commutator is not only an upper bound for the trouble. Where nothing is lost for all small $h$, it is $0$.

:::note
*Where the bound comes from.* The curve $W(s) = e^{sA}e^{sB}$ nearly satisfies the common law: $W' = AW + e^{sA}Be^{sB}$. To get $(A + B)W$ one has to bring $B$ to the front, past $e^{sA}$. On its way it leaves $[e^{sA}, B]$ behind, which is at most of the size $s\,\|[A, B]\|\,e^{s\|A\|}$. The [whole argument](/atom/ana.steps.two-motions) is half a page.
:::

::drills commutator

## A rotation out of two shears

Take the swing $q' = p$, $p' = -q$. Its solutions go round in circles. Cut the law into two:

$$A = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}, \qquad B = \begin{pmatrix} 0 & 0 \\ -1 & 0 \end{pmatrix}.$$

Under $A$ only the place changes, and under $B$ only the speed. Since $A^2 = 0$ and $B^2 = 0$, the exponentials break off:

$$\begin{gathered} e^{hA} = 1 + hA = \begin{pmatrix} 1 & h \\ 0 & 1 \end{pmatrix}, \\ e^{hB} = 1 + hB = \begin{pmatrix} 1 & 0 \\ -h & 1 \end{pmatrix}. \end{gathered}$$

These are shears. Taking turns with them is exactly the step that kept the calculated swing on its ellipse, in [What must a step not lose?](/read/dev.ana.steps.kept.two-planets) Now one sees why it is so natural: *each part of the law is solved exactly, and only the order is wrong*.

:::pause
Calculate $[A, B]$ for these two matrices.
+++
$AB = \begin{pmatrix} -1 & 0 \\ 0 & 0 \end{pmatrix}$ and $BA = \begin{pmatrix} 0 & 0 \\ 0 & -1 \end{pmatrix}$. So $[A, B] = \begin{pmatrix} -1 & 0 \\ 0 & 1 \end{pmatrix}$.
:::

Many laws can be cut like this: into parts that one can solve exactly, although nobody can solve the whole. In a planet's motion the drift is simple, and the push is simple.

## Read it from behind

The first term of the error can be removed for nothing. Do not always let the same motion begin. Do half of $A$, then $B$, then the other half of $A$:

$$e^{\frac h2A}\,e^{hB}\,e^{\frac h2A} .$$

This is a palindrome. It reads the same from both ends, and the step with $-h$ undoes it.

:::pause
What are its terms with $h^2$?
+++
From the two outer factors with $A$: $\frac18A^2 + \frac18A^2 + \frac14A^2 = \frac12A^2$. From the middle: $\frac12B^2$. The mixed ones: $\frac12AB + \frac12BA$. Together this is $\frac12(A + B)^2$, the same as for the common motion.
:::

The commutator has gone. Here are the largest errors of an entry for the two shears, up to the time $1$:

| rounds | in turn | palindrome |
|---|---|---|
| $10$ | $0.0425$ | $0.00128$ |
| $20$ | $0.0211$ | $0.00032$ |
| $40$ | $0.0105$ | $0.00008$ |

And it costs almost nothing. When one round follows another, the two halves of $A$ that meet [can be done as one][^merge].

[^merge]: $e^{\frac h2A}e^{\frac h2A} = e^{hA}$, since $A$ commutes with itself. Only at the very beginning and at the very end does a half step remain.

::drills palindrome

## Sideways

Back to the robot. Place and direction together can be written in [a matrix with three rows][^pose], and each of its two motions is an exponential: $e^{hD}$ for driving and $e^{hT}$ for turning. Its four moves are

$$e^{hD}\,e^{hT}\,e^{-hD}\,e^{-hT} .$$

[^pose]: The matrix has the columns "forwards", "to the left" and "place", with a last row $0, 0, 1$. Since every move is described from the robot's own point of view, it is multiplied from the right. So here the first move stands on the left.

Expand this up to $h^2$. The terms with $h$ cancel, and what remains is $1 + h^2[D, T]$, up to terms of size $h^3$.

:::pause
Turning has the matrix $T = \begin{pmatrix} 0 & -1 & 0 \\ 1 & 0 & 0 \\ 0 & 0 & 0 \end{pmatrix}$ and driving has $D = \begin{pmatrix} 0 & 0 & 1 \\ 0 & 0 & 0 \\ 0 & 0 & 0 \end{pmatrix}$. What is $[D, T] = DT - TD$?
+++
$DT = 0$, and $TD$ has a single entry $1$, in the second row and the last column. So $[D, T]$ has the entry $-1$ there and $0$ elsewhere. This is a motion to the right: the third thing, which the robot could not do.
:::

So the commutator of two motions is itself a motion, and [by taking turns one can go in its direction][^slow]. A car is more complicated, since it cannot turn on the spot. But whoever parks a car by going forwards and backwards with the wheel turned now this way and now that lives on a commutator.

::live ana-steps/own-robot

[^slow]: It is slow. For small $h$ a round of four moves brings one only about $h^2$ to the side. With half the size one needs about four times as many rounds for the same way, and so about twice the total time. In the same total time one comes only about half as far.

The same thought is useful where one looks at all matrices that a few motions can produce together. If one can do $e^{tA}$ and $e^{tB}$ for all times $t$, then one can also come as near as one likes to $e^{t(A + B)}$, by taking turns, and to $e^{t[A, B]}$, by going back and forth. So the directions in which one can go are closed under sums and under commutators.

::drills robot

:::recall guess
What do you say now?
:::

:::write whole-proof proof | Many short turns
Let $X$ and $Y$ be real matrices with $d$ rows and columns and $\|X\| \le c$, $\|Y\| \le c$.

(a) Prove that $\|X^n - Y^n\| \le n\,c^{n-1}\,\|X - Y\|$ for $n \ge 1$.

(b) Let $X = e^{(A + B)/n}$ and $Y = e^{A/n}e^{B/n}$, and suppose that $\|X - Y\| \le \frac{K}{n^2}$ with a number $K$ that does not depend on $n$. Prove that $Y^n \to e^{A + B}$ for $n \to \infty$.
+++ hint
Change one factor at a time: $X^2 - Y^2 = X(X - Y) + (X - Y)Y$.
+++
(a) We have
$$X^n - Y^n = \sum_{j=0}^{n-1}X^j(X - Y)Y^{n-1-j} ,$$
since in the sum all terms but the first and the last cancel. Each term has a norm of at most $c^{j}\,\|X - Y\|\,c^{n-1-j}$. There are $n$ of them.

(b) As $\|e^M\| \le e^{\|M\|}$, both norms are at most $c = e^{(\|A\| + \|B\|)/n}$. So $c^{n-1} \le e^{\|A\| + \|B\|}$, and by (a)
$$\|e^{A + B} - Y^n\| \le n \cdot e^{\|A\| + \|B\|} \cdot \frac{K}{n^2} \to 0 .$$
Here $X^n = e^{A + B}$, since the powers of one exponential add their exponents.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If a law is too difficult, cut it into parts that can be solved exactly, and let them take turns.
- What this costs is measured by the commutator. It is the first thing to calculate for two motions.
- Arrange the parts as a palindrome. The first error then cancels.
- Doing two things and taking them back in the same order need not lead back. What remains can be a new motion.
:::

## Problems

:::write commuting proof | When nothing is lost
Let $AB = BA$. Prove $e^{A}e^{B} = e^{A + B}$ without multiplying series, by looking at the curve $V(s) = e^{-s(A + B)}e^{sA}e^{sB}$.
+++ hint
Differentiate. Why does $B$ commute with $e^{sA}$?
+++
As $B$ commutes with $A$, it commutes with every power of $A$ and so with $e^{sA}$. In the same way $A + B$ commutes with $e^{-s(A + B)}$. So
$$\begin{gathered} V'(s) = e^{-s(A + B)}\,Z(s) , \\ \begin{aligned} Z(s) = {}&-(A + B)e^{sA}e^{sB} \\ &+ Ae^{sA}e^{sB} + e^{sA}Be^{sB} = 0 , \end{aligned} \end{gathered}$$
because $e^{sA}B = Be^{sA}$. Hence $V(1) = V(0) = 1$. For $B = -A$ the same argument shows that $e^{-A}$ is the inverse of $e^{A}$. So $V(1) = 1$ means $e^{A}e^{B} = e^{A + B}$.
:::

:::write three-shears proof | A rotation as three shears
Find numbers $a$ and $b$ such that for a given angle $t$ with $0 < t < \pi$
$$\begin{gathered} \begin{pmatrix} 1 & a \\ 0 & 1 \end{pmatrix} \begin{pmatrix} 1 & 0 \\ b & 1 \end{pmatrix} \begin{pmatrix} 1 & a \\ 0 & 1 \end{pmatrix} \\ = \begin{pmatrix} \cos t & -\sin t \\ \sin t & \cos t \end{pmatrix}. \end{gathered}$$
What does this say about the palindrome $e^{\frac h2A}e^{hB}e^{\frac h2A}$? And how could one turn a picture made of square dots without losing a single dot?
+++ hint
Multiply the three matrices and compare the lower left entries first.
+++
The product is $\begin{pmatrix} 1 + ab & 2a + a^2b \\ b & 1 + ab \end{pmatrix}$. So $b = \sin t$, and $1 + ab = \cos t$ gives $a = \frac{\cos t - 1}{\sin t}$. Then
$$\begin{aligned} 2a + a^2b &= a(2 + ab) = a(1 + \cos t) \\ &= \frac{\cos^2t - 1}{\sin t} = -\sin t . \end{aligned}$$
So a palindrome of two shears can even give a rotation exactly. That palindrome, with $h = -t$, has the amounts $-\frac t2$ and $t$. The exact ones are $a = -\tan\frac t2$ and $b = \sin t$, and for small $t$ they differ from these only by terms of the size of $t^3$.

Each shear moves the rows or the columns of the picture along themselves. If one moves each of them by a rounded whole number of dots, no dot is lost and no two fall together. So the picture turns, a little ruggedly, and can be turned back exactly.
:::
