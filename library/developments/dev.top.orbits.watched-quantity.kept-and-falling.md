---
id: dev.top.orbits.watched-quantity.kept-and-falling
title: How can one know the end without following the way?
status: draft
commission: the reading "what-is-kept" of the inquiry "first-orbits" in docs/proposals/levels
checks: dev.top.orbits.watched-quantity.kept-and-falling/checks/
mathematics: dev.top.orbits.watched-quantity.kept-and-falling/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

Take the numbers $1$ and $2$. Replace them by their ordinary mean, $\frac{1 + 2}2 = \frac32$, and by their *harmonic* mean, twice the product divided by the sum, $\frac{2 \cdot 1 \cdot 2}{1 + 2} = \frac43$. Do the same with $\frac32$ and $\frac43$. You get $\frac{17}{12}$ and $\frac{24}{17}$. And once more: $\frac{577}{408}$ and $\frac{816}{577}$.

The two numbers of the last pair are $1.4142156\dots$ and $1.4142114\dots$

:::write guess line
To which number do both of them tend? How could one have known it before the first step?
:::

## Something that stays

One can guess the number from the decimals. But why should it be this number? Multiply the two numbers of a pair with each other:
$$1 \cdot 2 = 2, \qquad \tfrac32 \cdot \tfrac43 = 2, \qquad \tfrac{17}{12} \cdot \tfrac{24}{17} = 2 .$$
The product does not change. This is no accident: in
$$\frac{u + v}2 \cdot \frac{2uv}{u + v} = uv$$
the sum cancels. So if both numbers tend to the same number $l$, then $l \cdot l = 2$. *The end was fixed at the start.*

:::pause euclid
An older example. Take two positive whole numbers and replace the larger one by the difference, until both are equal: $(84, 36) \to (48, 36) \to (12, 36) \to (12, 24) \to (12, 12)$. What is kept, and what falls? What does this say about the last pair?
+++
The common divisors of the pair are kept: what divides $a$ and $b$ divides $a - b$ and $b$, and conversely. The larger of the two numbers falls or stays, and the sum falls at each step. A sum of positive whole numbers cannot fall for ever, so the steps come to an end, with two equal numbers. They are their own greatest common divisor, and this is the one of the first pair. This is Euclid's way to find it.
:::

In both examples two things are at work. *A quantity that is kept can narrow down the possible ends. A quantity that falls can help to prove that an end is reached.* What is kept holds every point of the orbit on the level of the start. If the quantity is also continuous, every limit point of the orbit lies on this level, too. A quantity of the first kind is called an *invariant*, one of the second kind a *Lyapunov function*. For the positive whole numbers the second part is easy, since they cannot fall for ever. For real numbers something might fall for ever and not reach what one hopes for.

## Something that falls

In our example the difference falls. A short calculation gives
$$\frac{u + v}2 - \frac{2uv}{u + v} = \frac{(u - v)^2}{2(u + v)} .$$
As $|u - v| < u + v$ for positive numbers, the new difference is at most half as large as the old one, and less than half if the two numbers were different. So it tends to $0$.

:::pause two-means
Finish the proof that both sequences converge to $\sqrt2$.
+++
Both numbers are positive and their product is $2$. So $\sqrt2$ lies between them, for if both were larger than $\sqrt2$, or both smaller, the product would not be $2$. Hence each of them is at most as far from $\sqrt2$ as they are from each other, and this distance tends to $0$.
:::

[The pairs run along a curve][^hyperbola], the curve $uv = 2$ with positive $u$ and $v$. On this curve there is only one point with $u = v$.

[^hyperbola]: ![hyperbola]
  The curve $uv = 2$ for positive $u$ and $v$, and the pairs on it. The step cannot leave the curve, and it can rest only on the diagonal.

::live top-orbits/means

:::atom top.orbits.two-means | Two means
Let $a_0, b_0 > 0$, and let $a_{n+1} = \frac{a_n + b_n}2$ and $b_{n+1} = \frac{2a_nb_n}{a_n + b_n}$. Then $a_nb_n$ does not change, and both sequences converge to $\sqrt{a_0b_0}$. The new difference is at most $\frac{(a_n - b_n)^2}{4\sqrt{a_0b_0}}$.
:::

The last line says how fast. In our example, when the difference is a thousandth, the next one is less than a millionth. If the difference is at most $10^{-k}$, the next one is less than $10^{-2k}$. So the number of correct digits roughly doubles. As $b_n = \frac2{a_n}$, the first number of the pair follows the rule $a \mapsto \frac12\bigl(a + \frac2a\bigr)$. This is [Newton's way](/read/dev.ana.deriv.newton.what-was-dropped) to $\sqrt2$.

::drills means

## When no factor is in sight

Here we were lucky: the difference became at most half as large at each step, so of course it tends to $0$. Often one knows only that a quantity falls, but not by how much. It might fall less and less and stop somewhere above.

So let $T : X \to X$ be a continuous step on a metric space, and let $V : X \to \mathbb R$ be a continuous function with $V(T(y)) \le V(y)$ for every $y$. Along an orbit the values $V(T^n(x))$ fall, or at least do not rise. What does this say about [the limit set](/read/dev.top.orbits.limit-set.short-steps-for-ever), the set of the places that the orbit approaches again and again?

:::write constant proof | Level in the end
Show that $V$ has the same value at all points of the limit set $\omega(x)$, and that a step does not change this value there.
+++ hint
A sequence that never rises and has a subsequence with the limit $c$ converges to $c$.
+++
Let $p \in \omega(x)$ and let $T^{n_k}(x) \to p$ with $n_1 < n_2 < \cdots$ As $V$ is continuous, $V(T^{n_k}(x)) \to V(p)$. The whole sequence $V(T^n(x))$ never rises, and a part of it converges to $V(p)$. So the whole sequence converges to $V(p)$. A sequence has only one limit, so $V(p)$ is the same number for all $p \in \omega(x)$.

If $p \in \omega(x)$, then $T(p) \in \omega(x)$, since $T$ is continuous. So $V(T(p)) = V(p)$.
:::

Now the idea is complete. *In the end nothing falls any more. So the end can only be where the step does not lower the quantity.* If the quantity falls at every point that still moves, then all points of the limit set stay where they are.

:::atom top.orbits.watched-quantity | Watching a quantity
Let $T$ be a continuous step on a metric space, and let $V$ be continuous and real, with $V(T(y)) \le V(y)$ for all $y$. Then $V$ is constant on each limit set. If the space is compact, if $V(T(y)) < V(y)$ for each $y$ that is not fixed, and if on each level of $V$ there are only finitely many fixed points, then every orbit converges to a fixed point.
:::

:::pause last-step
The limit set now consists of finitely many fixed points. Why is it only one, and why does the orbit converge to it?
+++
A finite limit set in a compact space is a single cycle, and the orbit runs beside it. A cycle that contains a fixed point has only this point. So the orbit converges to it.
:::

No speed is needed, no formula for the orbit, and no idea of the way.

:::pause many-ends
Do we need that only finitely many resting points lie on one level? Think of [the point that sinks to the rim of a cylinder](/read/dev.top.orbits.limit-set.short-steps-for-ever), and let $V$ be its height.
+++
The height $s$ becomes $\frac s{1 + s}$. So it falls at every point that moves, and the cylinder with its rim is compact. Yet the orbit does not converge: it goes round for ever, and its limit set is the whole rim. The rim consists of resting points, infinitely many on the level $0$. So $V$ says that the orbit approaches resting points, but it cannot choose one of them.
:::

:::pause restrict
Use the theorem for the two means, with $V(u, v) = (u - v)^2$. On which space? What goes wrong if one takes all pairs of numbers from $1$ to $2$?
+++
Among all pairs, each $(c, c)$ is a fixed point, and all of them have $V = 0$. These are infinitely many on one level. So the theorem says only that all limit points lie on the diagonal, and not that the orbit converges. So one uses first what is kept. On the set of all pairs of numbers from $1$ to $2$ with $uv = 2$ there is only one fixed point. This set is closed and bounded, so it is compact, and the step maps it to itself, because both means lie between the two numbers and the product is kept. For another start $a, b$ one takes the numbers between $a$ and $b$, with the ends, and the pairs with $uv = ab$.
:::

That is the right order in general. *First what is kept, to make the space small. Then what falls.*

## A quantity that stands still too early

The theorem also asks that the quantity *really falls* at every point that moves. One cannot simply leave this out. Take the square of all $(x, y)$ with $x$ and $y$ from $-1$ to $1$, which is compact, the step $T(x, y) = (-x, \frac y2)$ and $V(x, y) = x^2 + y^2$. This never rises, and the only fixed point is $(0, 0)$.

:::pause stands-still
Where does $V$ stand still? What is the limit set of $(1, 1)$? What does the first half of the theorem still tell you?
+++
$V(T(x, y)) = x^2 + \frac{y^2}4$. So $V$ stands still on the line $y = 0$, and there the points $(x, 0)$ and $(-x, 0)$ change places if $x \ne 0$. The orbit of $(1, 1)$ is $(1, 1), (-1, \frac12), (1, \frac14), (-1, \frac18), \dots$, and its limit set consists of $(1, 0)$ and $(-1, 0)$. The first half of the theorem says that a step does not change $V$ on the limit set, so this set lies on the line $y = 0$. It also says that $V$ has only one value there. Along the orbit $V$ tends to $1$, so only $(1, 0)$ and $(-1, 0)$ are left. But $V$ cannot show that the orbit comes to rest, and it does not.
:::

So a continuous quantity that never rises can tell *where* the end lies. That the orbit comes to rest there is a second question.

The tool shows a meeting of six people at a round table. Each has a number, and at each step everybody replaces it by a mean, all at the same moment. In one version they take the mean of their own number and that of the right neighbour. In the other they forget their own number and take the mean of their two neighbours.

::live top-orbits/table

In both versions the sum of all numbers is kept, and the sum of the squares never rises. But the two versions can end differently. From the numbers $9, 1, 8, 2, 7, 3$ with which the tool begins, all numbers tend to $5$ in the first version. In the second [the numbers come closer and closer to $8$ and $2$][^parity], which change places at each step. The last problem asks for an example with four people.

[^parity]: Look at every second person, with the numbers $x, y, z$ and their mean $m$. After two steps the first of them has $\frac x2 + \frac y4 + \frac z4 = m + \frac{x - m}4$. So every two steps the mean of these three is kept, and the distance from it is divided by $4$. The means of the two groups are $8$ and $2$, and at each single step the groups exchange them.

::drills watch

:::recall guess
This was your guess about the two means. Compare:
:::

The number is $\sqrt2$, and one can know it from the product of the first two numbers. Would you have looked for a product? It may take some searching to find what is kept. One tries sums, products, squares, common divisors, and one looks at a few steps with this question in mind.

:::write whole-proof proof | The theorem, with nothing in front of you
Let $X$ be a compact metric space, $T : X \to X$ and $V : X \to \mathbb R$ continuous. Suppose that $V(T(y)) < V(y)$ for each $y$ with $T(y) \ne y$, and that $T$ has exactly one fixed point $q$. Prove that every orbit converges to $q$.
+++ hint
Suppose that the orbit of $x$ does not converge to $q$. Then some subsequence stays away from $q$, and some part of it converges.
+++
Suppose that $T^n(x)$ does not converge to $q$. Then there is $\varepsilon > 0$ and there are infinitely many $n$ with $d(T^n(x), q) \ge \varepsilon$. As $X$ is compact, there are times $n_1 < n_2 < \cdots$ of this kind along which $T^{n_k}(x)$ converges to a point $p$. Then $d(p, q) \ge \varepsilon$, so $p$ is not fixed, and $V(T(p)) < V(p)$.

The numbers $V(T^n(x))$ never rise, since at a fixed point $V$ does not change and at all others it falls. By continuity $V(T^{n_k}(x)) \to V(p)$, so the whole sequence $V(T^n(x))$ converges to $V(p)$. Also by continuity $T^{n_k + 1}(x) \to T(p)$, so $V(T^{n_k + 1}(x)) \to V(T(p))$. This is a subsequence of the same sequence, so $V(T(p)) = V(p)$, a contradiction.
:::

For a pendulum with friction the energy never rises as time passes, and nothing happens in steps. How to go from steps to a time that flows, and back, is told in [What changes when time does not come in steps?](/read/dev.top.orbits.flow.three-photographs)

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Look for a quantity that is kept. The orbit stays on one of its levels, and if the quantity is continuous, so do all limit points. This can narrow down the possible ends, sometimes to a single one.
- Look for a quantity that falls. Let the step and the quantity be continuous, and let the quantity never rise. Then it is constant on each limit set.
- If it even falls wherever something still moves, all limit points are resting points. If the space is also compact and there are only finitely many resting points on each level, every orbit converges to one. How much the quantity falls does not matter.
- If it stands still at a point that moves, an orbit may move for ever and never come to rest.
:::

## Problems

:::write opinions proof | Opinions of neighbours
In a village with finitely many people everybody has the opinion *yes* or *no* on some question, and everybody has some friends, always in both directions. Each day at most one person changes the opinion, and only if more of the friends think otherwise than think the same. Show that after some day nobody changes the opinion any more. Is this also true if on each day *all* people change at the same moment whose friends mostly think otherwise?
+++ hint
Count the pairs of friends who disagree.
+++
Let $V$ be the number of pairs of friends who have different opinions. If one person changes, only the pairs with this person are concerned. Those that agreed now disagree, and those that disagreed now agree. More disagreed than agreed, so $V$ falls by at least $1$. As $V$ is a whole number and not negative, this can happen only finitely often.

If all change at the same moment, it is false. Two friends with different opinions and no other friends both change each day, for ever.
:::

:::write agm proof | The mean that Gauss calculated
Let $a_0 > b_0 > 0$, and now replace the two numbers by $a_{n+1} = \frac{a_n + b_n}2$ and $b_{n+1} = \sqrt{a_nb_n}$. Show that both sequences converge to the same number. Why does the theorem on two means not tell you which?
+++ hint
Which of the two is the larger one after a step? What do the larger ones do, and what do the smaller ones do?
+++
We have $a_{n+1} - b_{n+1} = \frac12\bigl(\sqrt{a_n} - \sqrt{b_n}\bigr)^2 \ge 0$. So $a_n \ge b_n$ for all $n$, and both means lie between $b_n$ and $a_n$. Hence the $a_n$ never rise and the $b_n$ never fall, and all of them lie between $b_0$ and $a_0$. So both converge. For the limits $a$ and $b$ the rule gives $a = \frac{a + b}2$, so $a = b$.

Neither the product nor the sum is kept here. The limit depends on $a_0$ and $b_0$, but none of the quantities that one tries first shows how. In fact [an integral is kept](/atom/ana.elliptic.agm), and it gives the limit.
:::

::problem x.top.orbits.round-table
