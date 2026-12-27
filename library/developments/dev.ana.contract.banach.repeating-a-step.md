---
id: dev.ana.contract.banach.repeating-a-step
title: When does repeating a step lead to a solution?
status: draft
commission: the reading "why-has-contraction-fixed-point" of the inquiry "contraction" in docs/proposals/levels, written as one of four sample readings (docs/proposals/courses/README.md)
checks: dev.ana.contract.banach.repeating-a-step/checks/
mathematics: dev.ana.contract.banach.repeating-a-step/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Think of a number. Halve it and add $1$. Do the same to the result, and again.

:::live ana-contract/walk-said
From $10$ you get $6$, then $4$, $3$, $2\tfrac12$, $2\tfrac14$. From $0$ you get $1$, then $1\tfrac12$, $1\tfrac34$. Wherever you begin, you are drawn to $2$.
:::

There is a reason to expect $2$: it is the number that the step leaves alone, because half of $2$, plus $1$, is $2$. In other words, $2$ solves the equation $x = \tfrac12x + 1$, and we have found the solution by walking to it.

Now double a number and subtract $2$. Again $2$ is left alone.

:::live ana-contract/walk-away-said
But start at $3$, right beside it, and you get $4$, $6$, $10$, $18$. The solution is there, and the walk runs away from it.
:::

::live ana-contract/walks

So here is a way of solving equations of the form $x = T(x)$: begin anywhere and repeat $T$. Sometimes it works. We would like to know when, and to know it *before* we have the solution, for otherwise we would not need the walk.

::drills walk

:::note
*A guess costs nothing.* Halving and doubling differ in an obvious way. The hard part is to say it without mentioning the number $2$.
:::

:::write guess line
What must a step $T$ do, so that repeating it leads to a solution from every starting point? Guess in one line, and do not mention the solution.
:::

## Two walkers

Why do we get closer to $2$? If $x$ is at the distance $r$ from $2$, then $\tfrac12x + 1$ is at the distance $\tfrac12r$. That explains everything, and it is useless to us, because it speaks of the solution.

So let two walkers start at different places $x$ and $y$, and compare them with each other. After one step their distance is

$$\left|\left(\tfrac12x + 1\right) - \left(\tfrac12y + 1\right)\right| = \tfrac12\,|x - y| .$$

Any two walkers come closer, and to say so we need no solution. For "double and subtract $2$" the distance doubles.

::live ana-contract/two-walkers

Of numbers we have used only that two of them have a distance. Let us ask for no more than that, since the things we want to find may not be numbers at all.

:::atom top.base.metric | Distance
A *metric* on a set $X$ gives every two points $x$ and $y$ a real number $d(x, y) \ge 0$, their distance, so that

- $d(x, y) = 0$ exactly when $x = y$;
- $d(x, y) = d(y, x)$;
- $d(x, y) \le d(x, z) + d(z, y)$: [a detour is never shorter][^detour].

A set with a metric is a *metric space*.
:::

[^detour]: ![detour]
  This is the *triangle inequality*. Almost every line below rests on it.

:::aloud
$d(x, y)$ | the distance from x to y
$d(x, y) \ge 0$ | the distance from x to y is at least zero
:::

The points of a line, of the plane or of ordinary space, with the usual distance, are metric spaces. So is any subset of them.

:::atom ana.contract.contraction | Contractions
Let $X$ be a metric space, and write $Tx$ for $T(x)$. A map $T : X \to X$ is a *contraction* if there is one number $q$ with $0 \le q < 1$ such that, for all $x$ and $y$ in $X$,

$$d(Tx, Ty) \le q\,d(x, y).$$

A *fixed point* of $T$ is a point $p$ with $Tp = p$.
:::

:::aloud
$T : X \to X$ | T, from X to X
$d(Tx, Ty)$ | the distance from T x to T y
$q\,d(x, y)$ | q times the distance from x to y
$Tp = p$ | T of p is p
:::

Notice the word *one*. A single $q$ must do for all pairs of points. For the moment this looks like a detail.

A step from the numbers between $0$ and $1$ to themselves is a curve in a square. Draw one.

::live ana-contract/own-step

::drills factor

## At most one solution

Suppose two walkers stand on two fixed points $p$ and $p'$. They do not move, so their distance stays the same. But a contraction shrinks it:

$$d(p, p') = d(Tp, Tp') \le q\,d(p, p') .$$

A number that is at most $q$ times itself, with $q < 1$, is not positive. So $d(p, p') = 0$, and $p = p'$. A contraction has at most one fixed point, whatever the space. That was the easy half: it says that solutions do not come in pairs, and nothing about whether there is one.

## Will the walk arrive?

Let one walker start at $x$, and write $x_n$ or $T^n x$ for the place after $n$ steps. Let $c = d(x, Tx)$ be the length of the first step.

:::aloud
$x_n$ | x n
$T^n x$ | T to the n of x: the step T, n times, beginning at x
$q^n c$ | q to the n, times c
:::

Here is a small trick. The walker who is one step ahead is also a walker. The two begin at $x$ and $Tx$, at the distance $c$. So after one step their distance is at most $qc$, after two at most $q^2c$, and

$$d(x_n, x_{n+1}) \le q^n c .$$

Each step of the walk is at most $q$ times as long as the step before.

How far can such a walk go in all? At most $c + qc + q^2c + \cdots$. Call the sum of the first $m$ of these terms $s$. Then $s - qs = c - q^mc \le c$, and so $s \le \frac{c}{1-q}$, no matter how many terms we take. Endlessly many steps, and yet the walker stays within a fixed distance from the start.

::live ana-contract/steps-laid

The same holds from any later point. After $n$ steps the next step is at most $q^nc$ long, so all that is still to come is at most

$$\frac{q^n c}{1 - q} ,$$

and this is as small as we like if $n$ is large. The places $x_n, x_{n+1}, x_{n+2}, \dots$ crowd together.

::drills length

:::note
*Small steps are not enough.* That the steps tend to $0$ would prove nothing. What we have is more: all steps still to come, *added up*, tend to $0$.
:::

A sequence whose places crowd together like this has a name. It is a *Cauchy sequence*: for every $\varepsilon > 0$, from some place on, any two of its points are closer than $\varepsilon$.

So the walk settles. Does it settle *on* something?

## The place may be missing

Take the step $T(x) = 1 + \frac1x$ for the numbers from $\tfrac32$ to $2$. It keeps us there: $\tfrac32$ goes to $\tfrac53$, and $2$ goes to $\tfrac32$, and what lies between goes between. And it is a contraction, for

$$\left|\,\frac1x - \frac1y\,\right| = \frac{|x - y|}{xy} \le \tfrac49\,|x - y| ,$$

because $xy \ge \tfrac32\cdot\tfrac32$. Starting from $2$ we visit

$$2,\quad \tfrac32,\quad \tfrac53,\quad \tfrac85,\quad \tfrac{13}8,\quad \tfrac{21}{13},\ \dots$$

All of these are fractions. Suppose we lived in a world with no other numbers. The walk goes on, and its places crowd together. But at a fixed point $x = 1 + \frac1x$, so $x^2 = x + 1$, and [no fraction satisfies this][^nofraction]. The walk closes in on a hole.

[^nofraction]: Write $x = \frac ab$ in lowest terms. Then $a^2 = ab + b^2 = b(a + b)$. A prime that divides $b$ would divide $a^2$, and so $a$, which it does not. So $b = \pm1$ and $x$ is an integer. But $x^2 - x = x(x - 1)$ is even for every integer $x$, and so is never $1$.

With all real numbers there is something in the hole: $\frac{1 + \sqrt5}2 = 1.618\dots$ The walk was as good in the one world as in the other. The difference is in the world.

::live ana-contract/hole

A metric space is *complete* if every Cauchy sequence in it *converges* to a point of it: the distances to that point tend to $0$. The line, the plane and ordinary space are complete, and so is [every closed part of them][^closed]: the numbers from $\tfrac32$ to $2$, for example, both ends included.

[^closed]: A part is *closed* if it contains the limit of every sequence in it that converges.

::drills hole

## Arrived

Now let $X$ be complete. The walk is a Cauchy sequence, so it converges to some point $p$. We are nearly done, but not quite. We know that the walk comes to $p$. We do not know yet that $T$ leaves $p$ alone.

:::pause
Why should $Tp = p$?
+++
Send a walker from $p$ as well. The distance of $x_{n+1} = Tx_n$ from $Tp$ is at most $q\,d(x_n, p)$, which tends to $0$. So the walk converges to $Tp$. It also converges to $p$. A sequence cannot converge to two different points, since by the triangle inequality they would be at the distance $0$. So $Tp = p$.
:::

And how far is it from $x_n$ to $p$? All later places are within the bound for what is still to come, and they come as near to $p$ as we like. So $p$ is within this bound too.

:::atom ana.contract.banach | Banach’s fixed point theorem
Let $X$ be a complete metric space that is not empty, and let $T : X \to X$ be a contraction with the factor $q$. Then $T$ has exactly one fixed point $p$. From every starting point $x$ the walk converges to $p$, and

$$d(T^n x, p) \le \frac{q^n}{1 - q}\,d(x, Tx) .$$
:::

The formula can be used before the walk begins. For $T(x) = 1 + \frac1x$ from $2$, the first step has the length $\tfrac12$ and $q = \tfrac49$. So after ten steps the error is at most $\tfrac95 \cdot \left(\tfrac49\right)^{10} \cdot \tfrac12$, which is less than $0.0003$.

Here is the whole proof in one place. Each condition of the theorem is used by some line. Take one away, and say which line falls first.

::bench ana.contract.banach carry

:::recall guess
This was your guess. Which of the three does it have: that points come closer, that one factor serves for all, that the space has no holes?
:::

## Must one factor do for all?

It would be pleasant to ask only that every two points come closer: $d(Tx, Ty) < d(x, y)$ whenever $x \ne y$. Our proof that there is at most one fixed point still works. Does the rest?

Try $T(x) = x + \frac1x$ on the numbers $x \ge 1$. This space is complete. For $x \ne y$

$$Tx - Ty = (x - y)\left(1 - \frac1{xy}\right),$$

and the bracket lies between $0$ and $1$. So any two walkers come closer. But a fixed point would need $\frac1x = 0$. There is none.

:::note
![away]
The walk from $1$. Its steps become as short as you like, and it still passes every number.
:::

What does the walker do? The steps $\frac1x$ get shorter and shorter, but not fast enough. Since $(Tx)^2 = x^2 + 2 + \frac1{x^2}$, the square of the place grows by more than $2$ at each step. So the walk leaves every bounded region. And the factor $1 - \frac1{xy}$ is below $1$ for each pair, but far to the right it comes as near to $1$ as you like. No single $q$ serves for all pairs.

:::atom ana.contract.false-weak | Is it enough to come closer?
Let $X$ be a complete metric space that is not empty, and let $T : X \to X$ satisfy $d(Tx, Ty) < d(x, y)$ for all $x \ne y$. Then $T$ has a fixed point.
:::

::drills weak

## A second proof: those who hardly move

The walk gives the solution and a recipe for it. Here is another thought, which does not begin with a walk.

Look for points that $T$ hardly moves. A fixed point is one that it does not move. Suppose $x$ and $y$ both hardly move. Go from $x$ to $y$ by the detour through $Tx$ and $Ty$:

$$d(x, y) \le d(x, Tx) + d(Tx, Ty) + d(Ty, y) .$$

The middle part is at most $q\,d(x, y)$. Take it to the left and divide:

$$d(x, y) \le \frac{d(x, Tx) + d(y, Ty)}{1 - q} .$$

So [points that hardly move are close together][^still]. If neither moves at all, they are equal: there is at most one fixed point.

[^still]: ![still]
  If $x$ and $y$ were far apart, $T$ would bring them visibly closer, and for that one of them would have to move.

There are points that move as little as we like, since $T^n x$ moves by at most $q^n c$. Choose $y_1, y_2, \dots$ so that $y_n$ moves by at most $\frac1n$. By the inequality they crowd together, and in a complete space they converge to a point $p$. The images $Ty_n$ are within $\frac1n$ of the $y_n$, so they converge to $p$ too. But they also converge to $Tp$, as before. So $Tp = p$.

Which proof is better? They need the same things, one factor and no holes. But the second leaves behind an inequality that knows nothing of any walk. Put the fixed point $p$ in place of $x$:

$$d(y, p) \le \frac{d(y, Ty)}{1 - q} .$$

:::note
![verdict]
*Judge the answer, not the way to it.* Whoever hands you $y$ may have guessed, or rounded, or made a mistake that corrected itself.
:::

Someone claims that $\tfrac85$ is nearly a solution of $x = 1 + \frac1x$. One step takes it to $\tfrac{13}8$, which is $\tfrac1{40}$ away. So it is within $\tfrac95 \cdot \tfrac1{40} = 0.045$ of the true solution, however it was found.

::drills stop

## Points that are not numbers

We asked for nothing but a distance. Here is what that buys.

Let the points be the continuous functions $f$ for $0 \le t \le \tfrac12$, and let the distance of two of them be [the largest gap between their graphs][^gap]. This space is complete. Consider the step

$$(Tf)(t) = 1 + \int_0^t f(s)\,ds .$$

:::aloud
$\int_0^t f(s)\,ds$ | the integral from zero to t of f of s, d s
$f'$ | f prime
:::

[^gap]: ![gap]
  That this space is complete is [a theorem of its own](/atom/ana.contract.sup-norm). In its proof one takes any Cauchy sequence of functions. It converges at each $t$, at the same speed everywhere, and so the limit is again continuous.

If two functions differ by at most $D$ everywhere, their integrals from $0$ to $t$ differ by at most $tD \le \tfrac12D$. So $T$ is a contraction with $q = \tfrac12$. Begin with the function $1$, and the walk is

$$1,\ \ 1 + t,\ \ 1 + t + \tfrac{t^2}2,\ \ 1 + t + \tfrac{t^2}2 + \tfrac{t^3}6,\ \dots$$

It converges to the one function with $f(t) = 1 + \int_0^t f(s)\,ds$. This says that $f(0) = 1$ and that $f' = f$: something that grows at a rate equal to its size. We have not guessed the exponential function. We have shown that there must be one, at least for a short time, and only one. The same step works with another law of growth $f' = F(f)$ inside the integral, if $|F(u) - F(v)| \le L\,|u - v|$ for some number $L$. Then [the law of change and the starting point determine what follows](/atom/ana.contract.picard), again for a short time. Without such an $L$ this can fail: for $f' = 2\sqrt{|f - 1|}$ with $f(0) = 1$, both $f = 1$ and $f = 1 + t^2$ are solutions.

::drills beyond

:::note
*Nothing in front of you.* If you get stuck, write down what two walkers do, and let the second be one step ahead of the first.
:::

:::write whole-proof proof | The theorem, with nothing in front of you
Let $T$ be a contraction with the factor $q$ of a complete metric space that is not empty. Prove that $T$ has exactly one fixed point. Then mark the place where completeness is used, and the place where it matters that one $q$ serves for all pairs.
+++ hint
Start anywhere. How long is the $n$th step at most?
+++ hint
Add up the steps from the $n$th on. What does this say about the places visited after $n$ steps?
+++
Take any $x$ and let $x_n = T^nx$ and $c = d(x, Tx)$. Applying $T$ to two points multiplies their distance by at most $q$, so $d(x_n, x_{n+1}) \le q^nc$. **Here one $q$ serves for all the steps.** For $m > n$ the triangle inequality gives $d(x_n, x_m) \le (q^n + \cdots + q^{m-1})c \le \frac{q^n}{1-q}c$, which tends to $0$. So the $x_n$ form a Cauchy sequence, and they converge to a point $p$. **Here completeness is used.**

Since $d(x_{n+1}, Tp) \le q\,d(x_n, p) \to 0$, the sequence converges to $Tp$ too, and $Tp = p$.

If also $Tp' = p'$, then $d(p, p') = d(Tp, Tp') \le q\,d(p, p')$, so $d(p, p') = 0$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To see whether a process settles without knowing where, compare two runs of it. One may be the other, a step ahead.
- That steps become small proves nothing. That all the steps still to come add up to little does.
- "It settles" and "there is something there" are two statements. The first is about the process, the second about the space.
- If you know the factor, one more step tells you how good an answer is, however it was found.
- When a proof uses only distances, look for other things that have distances.
:::

## Problems

The first two need only what stands on this page. The third needs in addition that $|\sin x - \sin y| \le |x - y|$.

:::write two-steps proof | Every second step
Let $X$ be complete and not empty, and let $T : X \to X$ be any map such that $T \circ T$ is a contraction. Show that $T$ has exactly one fixed point.
+++ hint
$T \circ T$ has exactly one fixed point $p$. Where does $T \circ T$ send $Tp$?
+++
Let $p$ be the only fixed point of $T \circ T$. Three steps from $p$ can be bracketed in two ways, so $(T \circ T)(Tp) = T((T \circ T)p) = Tp$. So $Tp$ is a fixed point of $T \circ T$ as well, and $Tp = p$. Conversely, whatever $T$ leaves alone is left alone by $T \circ T$, so it is $p$.
:::

:::write design proof | Build a step
The equation $x^3 + 5x = 1$ has a solution between $0$ and $1$. Find a step $T$ that has the same solution, that maps the numbers from $0$ to $1$ into themselves, and that is a contraction there.
+++ hint
Solve for the $x$ in $5x$.
+++
Let $T(x) = \frac{1 - x^3}5$. Then $T(x) = x$ says $1 - x^3 = 5x$. For $0 \le x \le 1$ we have $0 \le T(x) \le \frac15$. And $|x^3 - y^3| = |x - y|\,(x^2 + xy + y^2) \le 3\,|x - y|$, so $q = \frac35$ serves. Solving for the $x$ in $x^3$ instead gives $x = \sqrt[3]{1 - 5x}$, which is negative for $x > \frac15$ and does not map the interval into itself.
:::

::problem x.ana.contract.kepler
