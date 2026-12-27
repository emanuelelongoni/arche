---
id: dev.ana.contract.converse.what-fixed-points-know
title: What do fixed points know about the space?
status: draft
commission: the reading "what-do-fixed-points-know" of the inquiry "contraction" in docs/proposals/levels, written in the lane "analysis" of docs/commissions/first-readings/README.md
checks: dev.ana.contract.converse.what-fixed-points-know/checks/
mathematics: dev.ana.contract.converse.what-fixed-points-know/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

There are finitely many chairs in a hall, and somebody sits on each. At a signal everybody goes to one of the chairs. Several people may end up on the same chair, and one may stay where one is. Afterwards any two people are closer together than they were before. For example, [let the chairs stand at $0, 1, 3, 7$ on a line][^chairs], and let $7$ go to $3$, let $3$ go to $1$, and let $1$ go to $0$.

[^chairs]: ![chairs]
  Four chairs. Before and after, for each two neighbours: $1$ becomes $0$, $2$ becomes $1$, $4$ becomes $2$.

Here the person at $0$ has not moved. Must there always be somebody who has not moved?

:::pause
Look at the person who has moved *least*. Where did they go, and who sat there?
+++
Suppose that the person who moved least went from $p$ to another chair $c$. Somebody was sitting on $c$. These two were at the distance $d(p, c)$, and now they are closer. But the first one is now at $c$, where the second one came from. So the second one has moved by less than $d(p, c)$. That is less than the least. So the person who moved least has not moved at all.
:::

That was the whole proof. Now let every point of a space be a chair. For a [contraction][^recall] of a complete space that is not empty there is always a fixed point. The proof took many steps and added up their lengths. Here nobody had to walk twice. If distances only become smaller, without a common factor, there may be none: the map $x + \tfrac1x$ on the numbers $x \ge 1$ brings any two different points closer and moves them all. What do the chairs have that these numbers lack?

[^recall]: A map $T$ of a metric space to itself with $d(Tx, Ty) \le q\,d(x, y)$ for all $x$ and $y$, where $q < 1$ is one number for all pairs. If the space is *complete*, which means that every sequence converges in it whose terms, from some place on, are *all* as close to each other as you like (a Cauchy sequence), and not empty, then [there is exactly one $p$ with $Tp = p$](/read/dev.ana.contract.banach.repeating-a-step).

::drills chairs

::live ana-contract/chairs

:::write guess line
What could a space have, so that every map of it to itself that brings any two different points closer leaves some point alone? Guess in one line.
:::

## Somebody moves least

Let $K$ be a metric space that is not empty, and let $T$ be a map of $K$ to itself with

$$d(Tx, Ty) < d(x, y) \quad\text{whenever } x \ne y .$$

Let $f(x) = d(x, Tx)$ be the length of the move that starts at $x$. If $x$ moves at all, then $Tx$ moves less:

$$f(Tx) = d(Tx, T(Tx)) < d(x, Tx) = f(x) .$$

So a point that moves least does not move. The whole question is whether there *is* a point that moves least. For $x + \tfrac1x$ [the move is $\tfrac1x$, and none is the least][^moves].

[^moves]: ![moves]
  The moves for $x + \tfrac1x$. Far out they are as short as you like, but nobody has the shortest.

Let us try to find such a point, and see what we need. The numbers $f(x)$ are not negative, so they have a [greatest lower bound][^inf] $m$. There are points $x_1, x_2, x_3, \dots$ whose moves tend to $m$. If these points converged to some $p$, we would hope for $f(p) = m$. But why should they converge? The space may have many corners, and the $x_n$ may jump from one to the other. It would be enough that *some of them*, infinitely many, converge.

[^inf]: The largest number that is not above any $f(x)$. Every non-empty set of real numbers that are not negative has one. For the moves of $x + \tfrac1x$ it is $0$.

:::atom ana.contract.compact | Compactness
A metric space $K$ is *compact* if every sequence in $K$ has a subsequence that converges to a point of $K$.
:::

Finitely many chairs form a compact space, for a sequence must come back to one of them infinitely often. So does the interval of the numbers from $0$ to $1$, and [every closed and bounded subset][^bolzano] of the line, the plane or ordinary space. The numbers $x \ge 1$ do not: no subsequence of $1, 2, 3, \dots$ converges.

[^bolzano]: Cut the interval in halves. One of them contains infinitely many terms of the sequence. Halve it again, and so on. The halves close in on one point, and some subsequence converges to it. In the plane, do this for one coordinate and then for the other. *Bounded* means that all its points lie in some ball. *Closed* means that no limit is missing: if points of the subset converge to something, it belongs to the subset. See [bounded sequences](/atom/ana.line.bolzano-weierstrass).

In a compact space, then, we may choose from $x_1, x_2, \dots$ a subsequence that converges to some $p$. Is $f(p) = m$? By the triangle inequality, going from $x$ to $Tx$ by way of $y$ and $Ty$,

$$f(x) \le d(x, y) + f(y) + d(Ty, Tx) \le f(y) + 2\,d(x, y) .$$

So the moves of two close points differ by little, and along the subsequence $f(x_n)$ tends to $f(p)$. It also tends to $m$. So $f(p) = m$, and $p$ moves least.

:::atom ana.contract.compact-weak | When any two points come closer
Let $K$ be a compact metric space that is not empty, and let $T : K \to K$ satisfy $d(Tx, Ty) < d(x, y)$ for all $x \ne y$. Then $T$ has exactly one fixed point.
:::

There is only one, because two fixed points would keep their distance.

:::note
*Enough, not necessary.* If any two different points of a space have the distance $1$, a map that brings them closer sends them all to one point, and that point stays. But an infinite space of this kind is not compact.
:::

::drills least

:::note
*When does the walk arrive?* We have found the point without walking. Does $x, Tx, T(Tx), \dots$ lead to it as well? It does, and this is the first problem below.
:::

## Two proofs with one root

For contractions of complete spaces we had another proof. Is it a different idea? Both rest on the same observation: *if a point moves, its image moves less*. And both use that close points move nearly equally far. What they do with this is different.

::proofs one-root

On the left the observation is used again and again. With a common factor $q$ the moves along the walk shrink below every bound, so there are points that hardly move. And the factor holds such points close together. For $d(x, y) \le f(x) + d(Tx, Ty) + f(y)$, and the middle part is at most $q\,d(x, y)$. So

$$d(x, y) \le \frac{f(x) + f(y)}{1 - q} .$$

The points settle by themselves, and the space must only have a place where they settle. On the right the observation is used once, at the point that moves least. Nothing tells us beforehand that points settle, and it is the space that picks out a convergent subsequence. *What the map does not give, the space gives.*

:::pause
Every compact space is complete. Why?
+++
Take a Cauchy sequence in it. Some subsequence converges to a point $p$. But if a part of a Cauchy sequence converges to $p$, [all of it does](/read/dev.ana.near.limits.distances-alone).

The line is complete and not compact. So being compact asks more.
:::

## The converse

We have learnt what to ask of a space so that maps have fixed points. Now let us turn round. Suppose you may not look at the space. You may name a closed subset and a contraction of this subset into itself, and you are told whether it leaves some point alone. What can you find out?

If a point is missing from the space, one would like to walk towards the hole. On the numbers with $0 < x \le 1$ the map $\tfrac12x$ does it. It is a contraction, and it would leave only $0$ alone, which is not there. In a general space there is no "halfway to the hole". What *do* we have? If the space is not complete, there is a Cauchy sequence without a limit. So let the walkers live [on the sequence itself, and jump ahead][^jump].

[^jump]: ![jump]
  The first three terms jump over a neighbour, to a place where all that remains is much closer together. The ring is the missing limit.

Let $x_1, x_2, x_3, \dots$ be such a sequence. No subsequence of it converges, for then the whole sequence would. So no point is repeated infinitely often, and by leaving out terms we can arrange that all are different. Let $A$ be the set of the terms. Nowhere do infinitely many of them pile up, for then a subsequence would converge. So $A$ is closed, and all other terms are at least some $\rho_n > 0$ away from $x_n$.

:::write jump-ahead short | How far to jump?
We want to send $x_n$ to a later term, so that the map $T : A \to A$ is a contraction with $q = \tfrac12$. How far ahead is surely far enough? What do you know about the terms far out?
+++ hint
Compare $x_n$ with a later $x_m$. Their distance is at least $\rho_n$. So how close must their images be?
+++
It is enough that the images of $x_n$ and of all later terms are within $\tfrac12\rho_n$ of each other. The sequence is a Cauchy sequence, so there is a place $k_n$ from which on all terms are within $\tfrac12\rho_n$ of each other. Choose it after $n$ and after all the places chosen before, and send $x_n$ to $x_{k_n}$.
:::

So choose $k_1 < k_2 < k_3 < \cdots$ with $k_n > n$, such that all terms from the place $k_n$ on are within $\tfrac12\rho_n$ of each other, and let $T(x_n) = x_{k_n}$. For $m > n$ both images stand at the place $k_n$ or later, and so

$$d(Tx_n, Tx_m) \le \tfrac12\rho_n \le \tfrac12\,d(x_n, x_m) .$$

So $T$ is a contraction of $A$. And it leaves nobody alone, for everybody has jumped ahead.

:::atom ana.contract.converse | Fixed points detect holes
A metric space is complete if and only if, for each of its closed subsets $A$ that is not empty, every contraction $A \to A$ has a fixed point.
:::

(If the space is complete, so are its closed subsets, and the theorem on contractions applies to them.) So completeness is not one way among others to make the proof work. If the contractions of all closed subsets are to have fixed points, nothing less will do.

:::note
![waves]
*Why all closed subsets?* The curve $y = \sin\frac1x$ with $0 < x \le 1$ is not complete, and yet every contraction of the *whole* curve has a fixed point. If a contraction moved every point, its walks would run towards the missing end. After many steps the image of the curve would be tiny, and would still contain whole waves near that end. That cannot be.
:::

You have met such a map. On the integers with [the halving distance][^halving] the step $1 + 4x$ divides all distances by $4$, and it leaves no integer alone. So this space has a hole. The equation $x = 1 + 4x$ even tells where: at $-\tfrac13$.

[^halving]: If the difference of two integers can be halved exactly $v$ times before it becomes odd, their distance is $\tfrac1{2^v}$. A number has the distance $0$ from itself. In this distance $1 + 4 + 16 + \cdots$ [settles and does not arrive](/read/dev.ana.near.limits.distances-alone).

::drills holes

:::recall guess
This was your guess at the beginning. Does it speak about the space or about the map? Could you now say it with sequences?
:::

## If the first step is not good

The space can be spared nothing. Can we ask less of the map in another way? In the plane, let

$$T(x, y) = \left(10y,\ \tfrac1{20}x\right) .$$

It sends $(0, 1)$ to $(10, 0)$, so it is far from a contraction. But do it twice: $(x, y)$ goes to $\left(\tfrac12x, \tfrac12y\right)$. [Any two steps together halve the distance from the origin][^tilt]. Write $T^n$ for $n$ steps of $T$, the $n$th *power* of $T$. Is it enough that some $T^n$ is a contraction?

[^tilt]: ![tilt]
  The walk from $(0, 1)$ goes far out, to $(10, 0)$. But every two steps halve the distance from the origin. (The two axes have different scales.)

:::aloud
$T^n$ | T to the n
:::

:::pause
Let $T^n$ be a contraction of a complete space that is not empty, and let $p$ be its only fixed point. What does $T^n$ do with the point $Tp$?
+++
$T^n(Tp) = T(T^np) = Tp$, for both are $n + 1$ steps from $p$. So $Tp$ is a fixed point of $T^n$ as well. But there is only one. So $Tp = p$.
:::

:::atom ana.contract.power | It is enough in the end
Let $X$ be a complete metric space that is not empty, and let $T : X \to X$ be any map. If $T^n$ is a contraction for some $n \ge 1$, then $T$ has exactly one fixed point.
:::

::live ana-contract/two-steps

(What $T$ leaves alone, $T^n$ leaves alone, so there is no second one.) To see that $T$ leaves $p$ alone, we used only that $T^n$ has no other fixed point, and that $T$ and $T^n$ may be done in either order. Let us keep only that. Suppose that $S$ has exactly one fixed point $p$, and that some map $U$ satisfies $U(Sx) = S(Ux)$ for all $x$. Then $S(Up) = U(Sp) = Up$, and so $Up = p$.

> If an equation $x = S(x)$ has exactly one solution, then every symmetry of the equation leaves the solution alone.

A symmetry is here a map $U$ that may be exchanged with $S$, as above.

:::note
![mirror]
A step $S$ that looks the same in a mirror. A walk, and in grey its mirror image.
:::

This is worth more than the theorem from which we took it. It speaks of no distance. If a problem looks the same in a mirror and has exactly one solution, that solution looks the same in the mirror too.

::drills symmetry

:::note
*Nothing in front of you.* Begin with the moves $f(x) = d(x, Tx)$. You need two things about $f$.
:::

:::write whole-proof proof | The point that moves least, with nothing in front of you
Let $K$ be a compact metric space that is not empty, and let $T : K \to K$ satisfy $d(Tx, Ty) < d(x, y)$ for all $x \ne y$. Prove that $T$ has a fixed point. Mark the place where you use that $K$ is compact.
+++ hint
Let $m$ be the greatest lower bound of the moves, and take points whose moves tend to $m$.
+++ hint
How much can $f(x)$ and $f(y)$ differ, if $x$ and $y$ are close?
+++
Let $f(x) = d(x, Tx)$, and let $m$ be the greatest lower bound of its values. Choose $x_n$ with $f(x_n) \to m$. **Here compactness is used:** a subsequence converges to some $p$ in $K$. For all $x$ and $y$ we have $f(x) \le d(x, y) + f(y) + d(Ty, Tx) \le f(y) + 2\,d(x, y)$, and the same with $x$ and $y$ exchanged. So along the subsequence $f(x_n) \to f(p)$, and $f(p) = m$.

If $Tp \ne p$, then $f(Tp) = d(Tp, T(Tp)) < d(p, Tp) = m$. But no value of $f$ is below $m$. So $Tp = p$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If something always gets smaller, look at the place where it is smallest.
- Before you speak of the smallest, ask whether there is one. That is what compactness is for.
- To see whether a hypothesis is needed, take an object that lacks it, and build the counterexample out of the very thing that is missing.
- If a map is too wild, look at its powers.
- What is the only one of its kind is left alone by every symmetry.
:::

## Problems

The last one crosses into the whole numbers.

:::write creeping proof | The walk arrives all the same
Let $K$ and $T$ be as in the theorem on compact spaces, let $p$ be the fixed point, and let $x$ be any point of $K$. Show that $x, Tx, T^2x, \dots$ converges to $p$.
+++ hint
The distances $d(T^nx, p)$ never grow. So they tend to some number $a \ge 0$.
+++ hint
Some subsequence of the walk converges to a point $s$. How far are $s$ and $Ts$ from $p$?
+++
Let $a_n = d(T^nx, p)$. Since $Tp = p$, we have $a_{n+1} \le a_n$, so the $a_n$ tend to a number $a \ge 0$. Since $K$ is compact, a subsequence of the walk converges to some $s$, and $d(s, p) = a$. One step later the same terms converge to $Ts$, because $T$ makes no distance larger. Their distances from $p$ also tend to $a$, so $d(Ts, p) = a$. If $s \ne p$, then $a = d(Ts, Tp) < d(s, p) = a$, which cannot be. So $s = p$ and $a = 0$: the whole walk converges to $p$.
:::

:::write even short | A solution that looks the same in the mirror
Let $X$ be the space of continuous functions on the numbers from $-1$ to $1$, where the distance of two functions is the largest value of $|f(t) - g(t)|$. This space [is complete](/atom/ana.contract.sup-norm). Let
$$(Sf)(t) = \tfrac12f(-t) + t^2 .$$
Show, without computing it, that there is exactly one $f$ in $X$ with $Sf = f$, and that $f(-t) = f(t)$ for all $t$.
+++ hint
Let $(Uf)(t) = f(-t)$. What is $S(Uf)$, and what is $U(Sf)$?
+++
If $f$ is continuous, so are $Sf$ and $Uf$, where $(Uf)(t) = f(-t)$. If $f$ and $g$ differ by at most $D$ everywhere, then $Sf$ and $Sg$ differ by at most $\tfrac12D$ everywhere. So $S$ is a contraction and has exactly one fixed point $f$. Both $U(Sf)$ and $S(Uf)$ send $t$ to $\tfrac12f(t) + t^2$, so $U$ and $S$ may be done in either order. Hence $Uf = f$. (Now the solution can be read off: $f = \tfrac12f + t^2$, so $f(t) = 2t^2$.)
:::

:::write even-steps proof | Which steps find a hole?
On the integers with the halving distance, let $T(x) = 1 + mx$ with an even number $m$. Show that $T$ is a contraction. For which even $m$ does it have a fixed point?
+++ hint
$m(x - y)$ can be halved at least once more than $x - y$, if it is not $0$.
+++ hint
Solve $x = 1 + mx$. When is the solution an integer?
+++
$T(x) - T(y) = m(x - y)$. Since $m$ is even, this can be halved at least once more than $x - y$, or it is $0$. So $d(Tx, Ty) \le \tfrac12d(x, y)$.

A fixed point satisfies $(1 - m)x = 1$. So $1 - m$ divides $1$, and $1 - m$ is $1$ or $-1$. For $m = 0$ the fixed point is $1$, and for $m = 2$ it is $-1$. For every other even $m$ there is none. So each even $m$ other than $0$ and $2$ shows once more that the integers with this distance are not complete.
:::
