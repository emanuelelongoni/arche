---
id: dev.ring.gauss.holes.walk-to-infinity
title: Can one walk to infinity on the Gaussian primes with steps of bounded length?
status: draft
commission: the reading "can-one-walk-to-infinity" of the inquiry "gaussian" in docs/proposals/levels/designs/gaussian.yaml (issue 1632)
mathematics: dev.ring.gauss.holes.walk-to-infinity/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

The [Gaussian primes][^primes] lie in the plane like stones in water. You stand on the stone $1 + i$ and want to walk from stone to stone. No step may be longer than $\sqrt2$, so you can reach the eight neighbouring points of the grid, if they are primes. How far do you come?

[^primes]: ![island]
  The Gaussian primes whose norm is at most $1000$. The dark ones can be reached from $1 + i$ with steps of length at most $\sqrt2$.

Not very far. The whole island on which you stand has $100$ stones. The farthest are $11 + 4i$ and its images under turns and reflections. After that there is water on all sides.

If you may jump up to $2$, the island has $720$ stones, and the farthest point is $42 + 17i$, again up to turns and reflections. With jumps up to $\sqrt8$ it has $2996$ stones, and one comes to $84 + 41i$.

::live ring-gauss/walk

:::write guess line
Suppose that you can jump very far, say $1000$. Is there now a way that never ends? Guess, and say what your guess rests on.
:::

A way that never ends must not visit the same stone twice, otherwise one could walk in a circle. This is a [famous question][^history]. What follows here proves only a small part of the answer. But it shows where the difficulty lies.

[^history]: It is usually credited to Basil Gordon, 1962. By computer it was found that the island of $1 + i$ is finite for steps up to $\sqrt{26}$ (Gethner, Wagon and Wick 1998), and up to $6$ (Tsuchimura 2004).

## Which points are stones?

The norm of $x + yi$ is $x^2 + y^2$. If it is a prime number, then $x + yi$ is a Gaussian prime. For in a product $x + yi = \alpha\beta$ one of the factors would have the norm $1$, so [what we have cannot be split][^split].

[^split]: Among the Gaussian integers a number that is not $0$ and not a unit, and that cannot be split, is prime. The units are $1, -1, i, -i$. [What becomes of a prime number when i is admitted?](/read/dev.nt.whole.gaussian-table.when-i-is-admitted)

:::pause no
Is it the other way round too? If $x + yi$ is a Gaussian prime, must $x^2 + y^2$ be a prime number?
+++
No. The number $3$ is a Gaussian prime, and its norm is $9$.
:::

On the axes the norm is a square and never a prime number. There one finds exactly the prime numbers $p$ [that stay prime][^stay], multiplied by units. These are the $p$ with the remainder $3$ modulo $4$. Off the axes the test with the norm is exact.

[^stay]: [Which primes stay prime?](/read/dev.ring.gauss.worlds.three-tables)

:::atom ring.gauss.off-axis | Stones off the axes
Let $x$ and $y$ be integers, both not $0$. Then $x + yi$ is a Gaussian prime exactly if $x^2 + y^2$ is a prime number.
:::

One direction we have. For the other let $z = x + yi$ be a Gaussian prime, and suppose that $z\bar z = mn$ with integers $m, n > 1$. Then $z$ divides one of them, say $m = z\beta$. So $z\bar z = z\beta n$ and $\bar z = \beta n$. With $z$ also $\bar z$ is a prime, and $n$ is not a unit. So $\beta$ is a unit, and $\bar z$ is a unit times the integer $n$. Then $\bar z$ lies on an axis, and so does $z$.

::drills stones

## Large lakes

On the number line one cannot walk to infinity on the prime numbers with bounded steps. For [there are gaps of every length][^gaps]. The numbers $k! + 2,\; k! + 3,\; \dots,\; k! + k$ are divisible by $2, 3, \dots, k$. So none of them is prime.

[^gaps]: ![gap]
  Whoever wants to go from left to right must jump over the gap. [Gaps of every length](/atom/nt.primes.gaps)

Can we make lakes in the plane in the same way? We want a point $w$ such that no Gaussian prime lies near it, say within the distance $R$. The points near $w$ are $w + d$, where $d$ runs through the finitely many Gaussian integers with $|d| \le R$. We give each of them its own divisor. For different $d$ we choose Gaussian primes $\pi_d$ that belong to different prime numbers. And we ask for a $w$ such that

$$\pi_d \text{ divides } w + d \quad \text{for each of these } d .$$

These are finitely many congruences, $w \equiv -d$ modulo $\pi_d$. There is a common solution, because [two of the primes $\pi_d$ never have a common factor][^crt].

[^crt]: Then there are Gaussian integers $u, v$ with $\pi_du + \pi_ev = 1$. This is what is needed to prescribe all remainders at once. [What do many coprime ideals give?](/read/dev.ring.crt.family.many-ideals)

:::pause
Try it with only three points, $w$, $w + 1$ and $w + i$, and the primes $1 + i$, $2 + i$ and $3$. One solution is $w = -3 - i$. Check it. Are the three points really no Gaussian primes?
+++
$w = -3 - i$ has the norm $10$ and is divisible by $1 + i$. $w + 1 = -2 - i$ is divisible by $2 + i$, and $w + i = -3$ by $3$. But $-2 - i$ and $-3$ *are* Gaussian primes. They are divisible by the chosen primes because they are these primes, up to a unit.
:::

So it is not enough to be divisible. The point must also be larger than its divisor. If $\pi_d$ divides $w + d$ and $|w + d| > |\pi_d|$, then the other factor is not a unit, and $w + d$ is no prime.

This is easily repaired. If $w$ is a solution, one may add any common multiple of all the $\pi_d$. So we can go out as far as we like. In the example $w = 8i$ is a solution too: $8i$ is divisible by $1 + i$, $1 + 8i = (2 + i)(2 + 3i)$, and $9i$ is divisible by $3$. None of the three is a prime.

:::atom ring.gauss.holes | Lakes of every size
For every real number $R > 0$ there is a Gaussian integer $w$ such that no Gaussian prime has a distance of at most $R$ from $w$.
:::

::drills lakes

::live ring-gauss/lake

## Does this stop the walker?

:::pause
"There are lakes of every size. So whoever takes bounded steps must stop at some time." Is this a proof?
+++
No. On the number line a gap separates the numbers on its left from those on its right. In the plane [one can walk around a lake][^around]. To stop a walker one needs a ring of water around the place where the walker is. The theorem gives a lake somewhere, and says nothing about a ring.
:::

[^around]: ![around]
  Above, a gap on a line. Below, a lake and a way around it, and a moat that leaves no way.

:::recall guess
Did your guess rest on the lakes, or on how thinly the primes are spread far out? Both are true, and neither is a proof. If the stones become rare, there might still be a chain of them somewhere.
:::

So one would have to show that each island is finite, for each length of steps and wherever one starts. For $\sqrt2$, $2$ and $\sqrt8$ and the start $1 + i$ a computer can do it: it visits all stones that can be reached, and at some time no new one appears. For *all* lengths no computer can do this.

The question was open for more than sixty years. In September 2026 [a proof was published][^proof] that one cannot walk to infinity, whatever bound the steps have. It even says that for each bound all islands have at most a certain number of stones, which depends only on the bound.

[^proof]: OpenAI, *Bounded-Step Walks on Gaussian Primes*, a paper dated 26 September 2026. Its theorem has been checked in the proof assistant Lean, and [MathWorld](https://mathworld.wolfram.com/GaussianMoatProblem.html) reports independent checks of this formal proof. On 26 December 2026 we found no publication in a refereed journal.

This is much more than what we have proved here. We know that there are lakes of every size. That the lakes close up to moats around every island is another matter.

:::write whole-proof proof | A large lake, from memory
Let $R > 0$. Prove that there is a Gaussian integer $w$ such that no Gaussian prime $z$ satisfies $|z - w| \le R$. You may use that there are infinitely many prime numbers, that a Gaussian prime divides only one prime number, and that finitely many congruences $w \equiv c_j$ modulo $\pi_j$ have a common solution if the $\pi_j$ are Gaussian primes that divide different prime numbers.
+++ hint
Give each point of the disc around $w$ its own Gaussian prime as a divisor.
+++ hint
A multiple of $\pi$ may be $\pi$ itself, up to a unit. How can you avoid this?
+++
Let $d_1, \dots, d_m$ be the Gaussian integers with $|d_j| \le R$. Choose different prime numbers $p_1, \dots, p_m$ and for each $j$ a Gaussian prime $\pi_j$ that divides $p_j$. There is a $w$ with $w \equiv -d_j$ modulo $\pi_j$ for all $j$.

If one adds to $w$ a multiple of $p_1 \cdots p_m$, all congruences remain true. So we may choose $w$ so large that $|w| > R + |\pi_j|$ for all $j$.

Let $z$ be a Gaussian integer with $|z - w| \le R$. Then $z = w + d_j$ for some $j$, and $\pi_j$ divides $z$. Moreover $|z| \ge |w| - R > |\pi_j|$. So $z = \pi_jq$ with $|q| > 1$. Neither factor is a unit, so $z$ is not a Gaussian prime.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To make a place without primes, give each of its points a divisor of its own, and then go out so far that no point is equal to its divisor.
- In one dimension a hole separates. In two dimensions one can go around it.
- That something becomes rare does not show that it breaks off.
- A computer can show that one island is finite. It cannot do it for all lengths of steps at once.
:::

## Problems

:::write lake-by-hand proof | A small lake by hand
(a) Show that none of the five points $w$, $w + 1$, $w - 1$, $w + i$, $w - i$ is a Gaussian prime for $w = 20 + 5i$.

(b) Let $x + yi$ be a Gaussian prime other than $\pm1 \pm i$. Show that exactly one of $x$ and $y$ is odd. Conclude that a walker who has left the four points $\pm1 \pm i$ and does not return to them never makes a step of length $1$, or of any length $\sqrt n$ with an odd integer $n$.
+++ hint
In (b), when is $x^2 + y^2$ even?
+++
(a) All five points lie off the axes. So we look at the norms. They are

- $20^2 + 5^2 = 425 = 17 \cdot 25$,
- $21^2 + 5^2 = 466 = 2 \cdot 233$ and $19^2 + 5^2 = 386 = 2 \cdot 193$,
- $20^2 + 6^2 = 436 = 4 \cdot 109$ and $20^2 + 4^2 = 416 = 2 \cdot 208$.

None is a prime number.

(b) If $x$ and $y$ are both not $0$, then $x^2 + y^2$ is a prime number. It is odd, or it is $2$, and in this case the point is one of $\pm1 \pm i$. If one of them is $0$, the other one is, up to its sign, a prime number with the remainder $3$ modulo $4$, so it is odd, and $0$ is even. So exactly one of $x$ and $y$ is odd, and $x + y$ is odd.

Let a step lead from $x + yi$ to $x' + y'i$, and let both be Gaussian primes other than $\pm1 \pm i$. Put $u = x' - x$ and $v = y' - y$. As $x + y$ and $x' + y'$ are both odd, $u + v$ is even. So $n = u^2 + v^2$ is even, because $u^2 + v^2$ and $u + v$ are both even or both odd. The length of the step is $\sqrt n$.
:::
