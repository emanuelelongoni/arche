---
id: dev.ana.operators.dual-norm.stick-in-the-dark
title: Do measurements see all of a vector?
status: draft
commission: the reading "what-measurements-see" of the inquiry "operators" in docs/proposals/levels, written in the lane "analysis" of docs/commissions/first-readings/README.md
checks: dev.ana.operators.dual-norm.stick-in-the-dark/checks/
mathematics: dev.ana.operators.dual-norm.stick-in-the-dark/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

Somewhere in a dark room there is a stick. You cannot see it, but you may ask for [its shadow on a straight rail][^shadow]. Each point of the stick throws its shadow at a right angle to the rail, and you may turn the rail as you like. The shadow is never longer than the stick. Often it is much shorter. How do you find the length of the stick?

[^shadow]: ![shadow]
  One stick and, in red, its shadows on three rails.

::live ana-operators/dark

You turn the rail and take the longest shadow. When the rail is parallel to the stick, the shadow shows the full length.

In this room a miracle has happened that one easily overlooks. No single shadow shows too much. And yet the best one shows the full length.

:::write guess line
Now let the "stick" be a function, or a sequence of numbers, and let its length be measured in some way. A "shadow" is one number that depends linearly on it. Whatever the stick is, the size of this number must not be larger than the length. Do you expect that there is always a shadow that shows the full length? What could go wrong?
:::

## Honest measurements

Let $V$ be a normed space over the real numbers. A *measurement* is a linear map $f$ from $V$ to the numbers [that is bounded][^dual]. Let us call it *honest* if $\|f\| \le 1$. Then it never shows more than there is: $|f(x)| \le \|x\|$ for all $x$.

[^dual]: One calls it a bounded *functional*. $\|f\|$ is the least factor with $|f(x)| \le \|f\|\,\|x\|$ for all $x$. All of them together form the [space $V^*$](/read/dev.ana.operators.exponential.carousel), the *dual space*, which is always complete, because the numbers are.

:::pause
Take the vector $x = (3, -4)$ of the plane. Find an honest measurement that shows its full length, first if the length is the largest size of an entry, and then if it is the sum of the sizes.
+++
In the first case $\|x\| = 4$, and $f(a, b) = -b$ shows $4$. It is honest, because no entry is larger than the largest.

In the second case $\|x\| = 7$, and $f(a, b) = a - b$ shows $7$. It is honest, because $|a - b| \le |a| + |b|$.
:::

In the plane one can see such a measurement. If $f \ne 0$, all places where $f$ shows $1$ form a line. Honest means: this line does not cut into the inside of [the ball of all vectors of length at most $1$][^touch]. And an honest $f$ shows the full length of $x$ if the line meets the ball at the point in the direction of $x$.

::live ana-operators/touch

[^touch]: ![touch]
  The ball for the largest size of an entry is a square. The red line, on which $f$ shows $1$, runs along a side. The point in the direction of $x$ lies on it. At a corner there are many such lines.

:::pause
Let $V$ be the space of the continuous functions $h$ on $0 \le s \le 1$, with $\|h\| = \max|h(s)|$ as length. Find for each $h \ne 0$ an honest measurement that shows $\|h\|$.
+++
Look where $|h|$ is largest, say at $s_0$. Reading off the height at $s_0$ is linear and honest. It shows $h(s_0)$, which is $\|h\|$ or $-\|h\|$. In the second case take the negative of this measurement.
:::

So far we were lucky. Each time we knew the space well enough to guess the measurement. But a space may be given by nothing but its axioms. Who tells us where to look then?

::drills honest

## One direction at a time

Let $x \ne 0$. On the vectors $tx$ there is no choice. The measurement must show

$$g(tx) = t\,\|x\| .$$

There it is honest, too. Now it has to be extended to the whole space, without ever showing too much.

For this let us be modest, and add only one direction. Suppose that $g$ is defined and honest on a subspace $U$, and let $y$ be a vector outside of $U$. We have to choose one number, $c = g(y)$. Then everything else on the larger subspace is fixed: $g(u + ty) = g(u) + tc$.

:::write direction proof | One more direction
1. Show: the extended $g$ is honest if for all $u$ and $v$ in $U$
$$g(u) - \|u - y\| \le c \le \|v + y\| - g(v) .$$
2. Show that every number on the left side is at most as large as every number on the right side.
3. Conclude that there is a suitable $c$. Which property of the real numbers do you use?
4. When does the proof end if $V$ has a finite basis?
+++ hint
For the first part look at $u + ty$ with $t > 0$ and with $t < 0$, and divide by $|t|$. For the second part add $g(u)$ and $g(v)$.
+++
1. For $t = 0$ nothing is new. For $t > 0$ let $v = \frac ut$. The right inequality gives $g(u) + tc = t\,(g(v) + c) \le t\,\|v + y\| = \|u + ty\|$. For $t < 0$ let $w = \frac u{|t|}$. The left inequality gives $g(u) + tc = |t|\,(g(w) - c) \le |t|\,\|w - y\| = \|u + ty\|$. So $g$ never shows more than the length. For the vector $-(u + ty)$ this says that it never shows less than minus the length.
2. $g(u) + g(v) = g(u + v) \le \|u + v\| = \|(u - y) + (v + y)\| \le \|u - y\| + \|v + y\|$. Now bring $g(v)$ to the right and $\|u - y\|$ to the left.
3. The numbers on the left have an upper bound, namely any number on the right. So they have a least upper bound $c$. It is at least as large as all of them, and at most as large as every number on the right. We used that the real numbers have no holes.
4. After finitely many steps $U$ is the whole of $V$.
:::

The heart is the second part, and it is nothing but the triangle inequality. The way from $u$ to $-v$ does not become shorter by a detour over $y$.

::live ana-operators/touch show=extend

In a space without a finite basis finitely many steps from the line of $x$ never reach every vector, and in general not even an infinite sequence of steps is enough. For such spaces there is a theorem which we take over without a proof. It takes our step, and repeats it with [the axiom of choice][^choice] until no direction is left.

[^choice]: It also gives [every vector space a basis](/read/dev.lin.bases.existence.always-a-basis). In general nobody can write the extension down.

:::atom ana.duality.extension | Hahn and Banach
Let $U$ be a subspace of a real normed space $X$, let $C \ge 0$, and let $f$ be a linear map from $U$ to the numbers with $|f(x)| \le C\,\|x\|$ for all $x$ in $U$. Then there is a linear map $F$ from $X$ to the numbers with the same bound $|F(x)| \le C\,\|x\|$ for all $x$ in $X$, and $F = f$ on $U$.
:::

Begin on the line through $x$ with $C = 1$, and extend. The result $f$ is honest, and as it shows $\|x\|$ for $x$, its norm is not smaller than $1$. So we have what we wanted.

:::atom ana.operators.dual-norm | The measurements see everything
Let $V$ be a normed space.

- For every $x \ne 0$ there is a bounded linear map $f$ from $V$ to the numbers with $\|f\| = 1$ and $f(x) = \|x\|$.
- For every $x$ the length $\|x\|$ is the *largest* of the numbers $|f(x)|$ with $\|f\| \le 1$.
- If $f(x) = f(y)$ for all bounded linear maps $f$ from $V$ to the numbers, then $x = y$.
:::

No honest measurement shows more than $\|x\|$, so the second point follows from the first. So does the last one: a vector $x - y \ne 0$ would have a measurement that is not $0$.

::drills extend

## The other way round

There are two sentences here that look like mirror images. For a vector $x$ we look for the measurement that shows the most. For a measurement $f$ we look for the vector on which it shows the most:

$$\|x\| = \max_{\|f\| \le 1}|f(x)|, \qquad \|f\| = \sup_{\|x\| \le 1}|f(x)| .$$

:::aloud
$\sup_{\|x\| \le 1}|f(x)|$ | the supremum of the absolute value of f of x, over all x of norm at most one
$V^*$ | V star
$V^{**}$ | V double star
:::

On the left stands a maximum. The best measurement exists.

:::atom ana.operators.false-attained | And on the right?
Let $V \ne \{0\}$ be a complete normed space, and let $f$ be a bounded linear map from $V$ to the numbers. Then there is a vector $x$ with $\|x\| \le 1$ and $|f(x)| = \|f\|$.
:::

:::pause
Let $V$ be the space of all sequences of numbers that go to $0$, with the largest size of an entry as length. It is complete. Let $f(x) = \frac{x_1}2 + \frac{x_2}4 + \frac{x_3}8 + \cdots$ How large is $\|f\|$? Which $x$ would show it?
+++
$|f(x)| \le \bigl(\frac12 + \frac14 + \frac18 + \cdots\bigr)\|x\| = \|x\|$. For the sequence with $N$ ones and then zeros $f$ shows $1 - \frac1{2^N}$. So $\|f\| = 1$.

To show $1$ with entries of size at most $1$, *all* entries would have to be $1$, or all $-1$. But then they do not go to $0$. The claim is false. The best vector lies outside of the space.
:::

::drills best

## Measuring the measurements

$f(x)$ is a number that depends on two things. Usually one keeps $f$ and changes $x$. Now keep $x$ and change $f$. Then each vector $x$ becomes a measurement [of measurements][^baskets]: it shows for each $f$ in $V^*$ the number $f(x)$. Call it $J(x)$.

[^baskets]: Without lengths we have seen this [with baskets and prices](/read/dev.lin.dual.second.baskets-and-prices): a basket gives a number to every list of prices.

How long is $J(x)$? Its norm is the least upper bound of $|f(x)|$ for $\|f\| \le 1$. And this is $\|x\|$, as we have seen. Also $J$ is linear, because every $f$ is. So $\|J(x) - J(y)\| = \|x - y\|$, and $V$ sits in the space $V^{**}$ of the measurements of its measurements like a true copy.

:::pause
Let $V$ be a space that is not complete. Where do you find the missing points?
+++
$V^{**}$ is complete, whatever $V$ is, because its members are bounded linear maps with numbers as values. So every sequence in the copy of $V$ whose late members are as close to each other as you like has a limit in $V^{**}$. The copy together with all these limits is closed in a complete space, so it is complete, and every point of it is a limit of points of $V$. This is a [completion][^horizon] of $V$.
:::

[^horizon]: [The third one that we meet](/read/dev.ana.near.completion.the-horizon). There a missing point was first a class of sequences, and then a list of distances. Now it is the list of all the numbers that its measurements would show.

## Backwards

Let $T : V \to W$ be bounded and linear. A measurement $g$ on $W$ can be used on $V$, too: first apply $T$, and then measure. This gives $T^*g = g \circ T$. So $T$ carries vectors forwards, and [measurements backwards][^lamps].

[^lamps]: The *transpose* of $T$. For matrices rows and columns change places: [What does a map become among the measurements?](/read/dev.lin.dual.transpose.all-lamps-on)

:::atom ana.operators.transpose | The way back has the same norm
Let $T : V \to W$ be a bounded linear map between normed spaces, and let $T^*g = g \circ T$ for $g$ in $W^*$.

- $T^*$ is a bounded linear map from $W^*$ to $V^*$, and $\|T^*\| = \|T\|$.
- $(TS)^* = S^*T^*$ for a bounded linear map $S : U \to V$.
- $T^{**}(J(x)) = J(Tx)$ for all $x$ in $V$, where $T^{**} = (T^*)^*$ and $J$ is formed in $V$ and in $W$: on the copy of $V$ in $V^{**}$ the map $T^{**}$ does what $T$ does.
:::

The last two points need only be read slowly. $g(TSx)$ is what both sides of the second one show for $x$, and $g(Tx)$ is what both sides of the third one show for $g$. The first one is not so quick.

:::write backwards proof | The same norm
Prove $\|T^*\| = \|T\|$. One direction needs only the definitions. For the other one take a vector $x$ with $Tx \ne 0$. Which measurement do you choose?
+++ hint
$g(Tx)$ is one number with two readings: $g$ measures $Tx$, and $T^*g$ measures $x$.
+++
$|(T^*g)(x)| = |g(Tx)| \le \|g\|\,\|T\|\,\|x\|$. So $\|T^*g\| \le \|T\|\,\|g\|$ for all $g$, and $\|T^*\| \le \|T\|$.

For the other direction choose a $g$ with $\|g\| = 1$ that shows the full length of $Tx$, so $g(Tx) = \|Tx\|$. Then $\|Tx\| = (T^*g)(x) \le \|T^*g\|\,\|x\| \le \|T^*\|\,\|x\|$. For $Tx = 0$ this is true, too. So $\|T\| \le \|T^*\|$.
:::

::proofs measure

:::note
*Rows and columns.* For [the largest size of an entry as length](/read/dev.ana.operators.bounded.hairs-breadth) the norm of a matrix is its largest row sum, taken without signs. For the sum of the sizes it is the largest column sum. Now one sees why the one rule gives the other: the measurements of the one length have the other one as their norm, and the transpose turns rows into columns.
:::

::drills back

:::recall guess
There is always a shadow that shows the full length. Two things could go wrong. All honest shadows might stay well below the length, or they might come as close as one likes without reaching it, as it can happen when one looks for a best vector. For measurements neither happens.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- For every vector $x \ne 0$ there is a measurement of norm $1$ that shows the full length of $x$. So vectors with the same measurements are equal.
- To find it one begins on the line through $x$ and extends. One new direction costs only the triangle inequality and a least upper bound.
- For a vector the best measurement exists. For a measurement the best vector may be missing.
- $V$ sits in $V^{**}$ with all lengths unchanged, and its limits there complete it.
- Measurements travel backwards, and $\|T^*\| = \|T\|$.
:::

## Problems

:::write distance proof | How far away is a subspace?
Let $H$ be a closed subspace of a normed space $V$, and let $x$ be a vector outside of $H$. Its distance from $H$ is the greatest lower bound $d$ of all $\|x - h\|$ with $h$ in $H$.

1. Let $f$ be an honest measurement that shows $0$ on all of $H$. Show that $|f(x)| \le d$.
2. Show that some honest measurement that is $0$ on $H$ shows $d$ for $x$.
3. Describe in words what this says about a point beside a plane.
+++ hint
In the second part you may use the space in which [the vectors of $H$ count as zero](/read/dev.ana.operators.quotient.free-rides). What is the length of $x$ there?
+++
1. For every $h$ in $H$ we have $|f(x)| = |f(x - h)| \le \|x - h\|$. So $|f(x)|$ is a lower bound of these numbers, and $d$ is the greatest one.
2. In $V/H$ the class of $x$ has the length $d$, and $d > 0$ because $H$ is closed. So there is a measurement $g$ of $V/H$ with $\|g\| = 1$ that shows $d$ for this class. Let $f$ first take the class of a vector and then apply $g$. The class of a vector is never longer than the vector, so $f$ is honest. It is $0$ on $H$, and $f(x) = d$.
3. The distance is a minimum over all points of the plane, and also a maximum over all honest measurements that do not see the plane. If you find a point $h$ of the plane and an honest measurement $f$ that is $0$ on the plane, with $\|x - h\| = |f(x)|$, you know that both are the best. (For a closed subspace in general there may be no nearest point. The best measurement still exists.)
:::

:::write weak proof | What all measurements agree on
Let $V$ again be the space of the sequences that go to $0$, with the largest size of an entry as length. Let $e_n$ be the sequence with a $1$ at place $n$ and $0$ everywhere else.

1. Let $f$ be a bounded linear map from $V$ to the numbers. Show that $|f(e_1)| + \dots + |f(e_N)| \le \|f\|$ for every $N$.
2. Conclude that $f(e_n) \to 0$ for *every* such $f$.
3. So every measurement says that the $e_n$ go to $0$. Do they?
4. The measurements see all of a vector. What do they not see of a sequence of vectors? Can this happen in the plane?
+++ hint
Which vector of length $1$ gives $|f(e_1)| + \dots + |f(e_N)|$?
+++
1. Let $x$ have at the places $1$ to $N$ the entries $1$ or $-1$, with the sign of $f(e_n)$ (either one if this is $0$), and then zeros. Then $\|x\| \le 1$, and $f(x) = |f(e_1)| + \dots + |f(e_N)|$.
2. A series of numbers that are not negative and whose sums have a bound converges. So its terms go to $0$.
3. No. $\|e_n\| = 1$ for all $n$.
4. If each single measurement of the vectors goes to $0$, the lengths need not go to $0$. For each $f$ the numbers $f(e_n)$ go to $0$, but not for all honest $f$ [at one pace](/read/dev.ana.exchange.limits.syrup-and-water): for each $n$ there is an honest one that still shows $1$. In the plane it cannot happen. There the two entries are measurements, and if both go to $0$, so does the length.
:::
