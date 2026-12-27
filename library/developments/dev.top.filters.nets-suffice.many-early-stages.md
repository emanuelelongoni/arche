---
id: dev.top.filters.nets-suffice.many-early-stages
title: How does one converge without counting?
status: draft
commission: the reading "how-does-one-converge-without-counting" of the inquiry "convergence" in docs/proposals/levels, lane topology of docs/commissions/first-readings/README.md
checks: dev.top.filters.nets-suffice.many-early-stages/checks/
mathematics: dev.top.filters.nets-suffice.many-early-stages/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Everybody who has met limits has proved this: a convergent sequence of real numbers is bounded. From some place on the terms are nearer than $1$ to the limit, and the first few terms cannot do any harm.

Now let the places be *all* integers, the negative ones too, and put the number $x_n = 2^{-n}$ at the place $n$. As $n$ grows, [these numbers converge to $0$][^early]. For every $\varepsilon > 0$ there is a place from which on they are smaller than $\varepsilon$. But among them are $2, 4, 8, 16, \dots$ They are not bounded at all.

[^early]: ![early]
  The numbers $2^{-n}$. To the right they settle down at $0$; in the shaded strip they are nearer than $1$ to it. To the left there is no first one.

:::pause
Which words in the proof above are to blame?
+++
"The first few". Before each place there are infinitely many others, and their numbers become as large as one likes. That the terms are finally near the limit is still true. That only finitely many are left over is not.
:::

Nothing is wrong with this family. It is a [net][^net], and it converges. So some proofs about sequences survive when the places are no longer $1, 2, 3, \dots$, and others do not. Can one see in advance which?

[^net]: A net has a point $x_i$ for each *stage* $i$. The stages need not form a line. One only asks that each stage is later than itself, that "later" can be passed on, that there is a stage at all, and that *any two stages have a common later one*. We write $j \ge i$ if $j$ is later than $i$. The net converges to $x$ if for every open set $U$ around $x$ there is a stage $i$ with $x_j$ in $U$ for all $j \ge i$. [What replaces sequences when sequences are not enough?](/read/dev.top.net.recover.stages)

## What a proof takes from the numbers

A proof about sequences can use the places $1, 2, 3, \dots$ in three ways.

1. *It takes the larger of two places.* If $a_n$ is near $a$ from the place $N$ on, and $b_n$ is near $b$ from the place $M$ on, then both hold from the larger of $N$ and $M$ on. So $a_n + b_n$ is near $a + b$.
2. *It says that only finitely many places come before.* So a convergent sequence is bounded.
3. *It goes from one place to the next.* So it chooses a point, then another one, and so on, and meets the demands on a list one by one.

Stages give us only the first, in the form: any two stages have a common later one. A proof that uses nothing else remains a proof for nets, word for word. The sum of two convergent nets of real numbers with the same stages converges to the sum of the limits. A net in a [Hausdorff space][^hausdorff] has at most one limit.

[^hausdorff]: Any two different points have open sets around them without a common point. [Where this is needed](/read/dev.top.separation.compact.enough-opens)

A proof that uses the second breaks, and the numbers $2^{-n}$ show that the theorem can break with it.

::drills survive

Something remains of the theorem. A convergent net of real numbers is bounded *from some stage on*.

The third use is the interesting one. It is why sequences find so much on the line and [so little among the lamps][^lamps]. A list of demands can be met one after the other. If no list of demands is enough to take care of all the others, then this way of choosing is closed, and there may be no sequence that does what we want. But who says that we must count?

[^lamps]: A lamp for every real number. Pictures with countably many lamps on come as near as one likes to "all on", and no sequence of them converges to it. [What can sequences see?](/read/dev.top.filters.first-countable.a-lamp-for-every-number)

## The demands are the stages

Here is a proof with sequences. Let $f$ be a function that is not continuous at $x$, and suppose that $x$ has a list of open sets $V_1 \supseteq V_2 \supseteq \dots$ around it such that every open set around $x$ contains one of them. There is an open set $W$ around $f(x)$ such that $f$ sends no $V_n$ into $W$. So choose a point $x_n$ in $V_n$ with $f(x_n)$ outside $W$. Then $x_n \to x$, because $x_m$ lies in $V_m \subseteq V_n$ for all $m \ge n$. But $f(x_n)$ does not converge to $f(x)$.

What did the numbers $n$ do in this proof? They were names of the sets $V_n$, and a later number belonged to a smaller set. The sets themselves can do both.

*The same proof without a list.* Let $f$ be a function that is not continuous at $x$. The stages are **all open sets $U$ around $x$**, and [a smaller set is later][^smaller]. There is an open set $W$ around $f(x)$ such that $f$ sends no $U$ into $W$. So choose a point $x_U$ in $U$ with $f(x_U)$ outside $W$. Then the net converges to $x$: from the stage $U$ on, every point $x_V$ lies in $V \subseteq U$. But $f(x_U)$ does not converge to $f(x)$.

[^smaller]: Two stages $U$ and $V$ have the common later stage $U \cap V$. This is what an intersection of two open sets is good for here.

Only the stages have changed. They now come from the space itself.

:::pause
Suppose that $x$ and $y$ are two points of a space such that every open set around $x$ meets every open set around $y$. We want a net that converges to both. What are the stages?
+++
A demand now has two parts: be in $U$, and be in $V$. So the stages are the pairs $(U, V)$ of an open set around $x$ and an open set around $y$. A pair $(U', V')$ is later than $(U, V)$ if $U' \subseteq U$ and $V' \subseteq V$. At the stage $(U, V)$ choose a point in $U \cap V$. From this stage on the net is in $U$ and in $V$. So it converges to $x$ and to $y$.
:::

:::atom top.filters.nets-suffice | Nets see the whole topology
Let $X$ and $Y$ be spaces.

1. A point $x$ lies in the closure of a set $A$ if and only if some net of points of $A$ converges to $x$.
2. A function $f : X \to Y$ is continuous at $x$ if and only if for every net $(x_i)$ in $X$ that converges to $x$ the net $(f(x_i))$ converges to $f(x)$.
3. $X$ is a Hausdorff space if and only if no net in $X$ converges to two different points.
:::

We have just seen the half of each of the last two statements in which a net must be found. For the first, choose at the stage $U$ a point of $A$ in $U$. The other halves use only that two stages have a common later one, or not even that. For instance let $f$ be continuous at $x$, and let $x_i \to x$. If $W$ is open around $f(x)$, there is an open set $U$ around $x$ that $f$ sends into $W$. From some stage on $x_i$ is in $U$, and then $f(x_i)$ is in $W$.

[Filters say all this too][^filters], without choosing points. But a net has points, and one can calculate with them.

[^filters]: The sets in which a net finally stays form a filter, and every proper filter arises in this way. [What does a limit remember of a family?](/read/dev.top.filters.filters-suffice.close-enough)

::drills along

## Coming back

The sequence $1, -1, 1, -1, \dots$ does not converge. But it does not forget the number $1$ either. However far one has gone, it will come back.

:::atom top.filters.cluster | Cluster points
Let $(x_i)$ be a net in a space $X$. A point $x$ is a *cluster point* of the net if for every open set $U$ around $x$ and every stage $i$ there is a stage $j \ge i$ with $x_j$ in $U$.
:::

To converge to $x$ means: *from some stage on, always* in $U$. To have the cluster point $x$ means: *after each stage, once more* in $U$. A net that converges to $x$ has the cluster point $x$, since any stage and the one from which on it stays in $U$ have a common later one.

::live top-filters/own-return

In the example one can leave out all the $-1$, and what remains converges to $1$. Is that always possible? Let us try it with any net and a cluster point $x$ of it. Take an open set $U$ around $x$. We keep the stages $i$ at which $x_i$ is in $U$, and leave out the others. After each stage there is one that we have kept. But now what remains is always in $U$, and that is all we know. For a smaller open set $V$ we should perhaps have kept fewer stages. If we ask for *all* open sets at once, perhaps no stage is left, for the net need never be exactly at $x$.

For a sequence there is a way out if $x$ has a list $V_1 \supseteq V_2 \supseteq \dots$ as above. Take a place where the sequence is in $V_1$, then a later one where it is in $V_2$, and so on. This is the third use of the numbers again, one demand after the other. And again we can do without it, if we let the demands be part of the stages. We keep a stage $i$ [*together with* an open set $U$][^returns] around $x$ that contains $x_i$.

[^returns]: ![returns]
  Twelve stages of a sequence, and four open sets around $x$, the smaller ones above. A full dot says that $x_i$ is in $U$. The full dots are the new stages.

The new stages are the pairs $(i, U)$ of a stage $i$ and an open set $U$ around $x$ with $x_i \in U$. Let $(j, V)$ be later than $(i, U)$ if $j \ge i$ and $V \subseteq U$: farther to the right *and* higher up. At the stage $(i, U)$ the new net has the value $x_i$.

:::aloud
$(x_i)$ | the net x i
$j \ge i$ | j is later than i
$V_1 \supseteq V_2$ | V one contains V two
:::

*Do two such stages have a common later one?* Let $(i, U)$ and $(j, V)$ be given. Take a stage $k$ later than $i$ and than $j$. Perhaps $x_k$ is not in $U \cap V$. But $x$ is a cluster point, so there is $l \ge k$ with $x_l$ in $U \cap V$. The pair $(l, U \cap V)$ is later than both. So here we need that $x$ is a cluster point.

*Does the new net converge to $x$?* Let $U$ be an open set around $x$. Since $x$ is a cluster point, there is a stage $i$ with $x_i$ in $U$. For each $(j, V)$ later than $(i, U)$ the point $x_j$ lies in $V \subseteq U$.

The new net has all its values from the old one, and with it one gets as late as one likes. Such a net is called a [subnet][^subnet].

[^subnet]: A *subnet* of $(x_i)_{i \in I}$ is given by a set $J$ of stages, again with common later ones, and a function $\varphi : J \to I$. If $k$ is later than $j$, then $\varphi(k)$ is to be later than $\varphi(j)$. And for every $i$ in $I$ there is to be some $j$ with $\varphi(j) \ge i$. Its values are $x_{\varphi(j)}$. Here $\varphi(i, U) = i$. For each $i$ there is the pair $(i, X)$. We have met subnets in [the last problem on stages](/read/dev.top.net.recover.stages).

:::atom top.filters.subnets | Whoever comes back again and again has a subnet that stays
Let $x$ be a point of a space $X$. For a net $(x_i)$ in $X$, the point $x$ is a cluster point of the net if and only if some subnet converges to $x$.
:::

One direction is done. For the other let the subnet with the values $x_{\varphi(j)}$ converge to $x$, and let $U$ be an open set around $x$ and $i$ a stage of the old net. From some stage on the subnet is in $U$, and from some stage on $\varphi(j) \ge i$, since this holds for one $j$ and then for all later ones. Take $j$ later than both. Then $\varphi(j) \ge i$, and $x_{\varphi(j)}$ is in $U$.

:::pause
The numbers $2^{-n}$ from the beginning, for all integers $n$: find a subnet that is bounded. Does every convergent net of real numbers have one?
+++
Take the places $n = 0, 1, 2, \dots$ only, that is, $J = \lbrace 0, 1, 2, \dots \rbrace$ and $\varphi(n) = n$. After each integer there is one of these, and the values lie between $0$ and $1$.

Yes. The net is bounded from some stage $i$ on. Let $J$ consist of all stages later than $i$. Two of them have a common later stage, and it is later than $i$ too. And for every stage there is one that is later than it and later than $i$. So these stages, each sent to itself, give a subnet. One cuts off the beginning, and the limit does not notice.
:::

::drills back

Does a sequence with a cluster point have a sub*sequence* that converges to it? If the point has a list of open sets like the $V_n$ above, yes. In general a subnet of a sequence may need far more stages than $1, 2, 3, \dots$, and then [there may be no such subsequence][^compact].

[^compact]: There are even spaces in which every sequence has a cluster point, and some sequence has no convergent subsequence at all. An example is made of lamps again, one for each real number. The inquiry on convergence comes to it when [filters decide everything](/atom/top.filters.false-subsequence).

:::note
*Where else one goes from stage to stage without counting.* A large thing is often known by its small parts, and any two small parts lie in a common one: finitely generated subgroups of a group, finite sets of points on a circle, finite field extensions inside an infinite algebraic one. Each time "from some part on" makes sense, and nobody counts.
:::

:::write whole-proof proof | Cluster points and subnets
Let $(x_i)_{i \in I}$ be a net in a space $X$. Without looking back, show: if $x$ is a cluster point of the net, then some subnet converges to $x$. Say where you use that $x$ is a cluster point.
+++ hint
A stage of the subnet should remember a stage $i$, and an open set that contains $x_i$.
+++ hint
When is the pair $(j, V)$ later than $(i, U)$? The open sets alone, or the stages alone, are not enough.
+++
Let $J$ be the set of all pairs $(i, U)$ with a stage $i$ in $I$ and an open set $U$ around $x$ such that $x_i \in U$. Let $(j, V) \ge (i, U)$ mean that $j \ge i$ and $V \subseteq U$. Every pair is later than itself, and "later" can be passed on, because both hold in $I$ and for inclusion. For each $i$ in $I$ the pair $(i, X)$ is in $J$, so $J$ is not empty.

Given $(i, U)$ and $(j, V)$, there is a $k$ in $I$ with $k \ge i$ and $k \ge j$. **Since $x$ is a cluster point, there is $l \ge k$ with $x_l \in U \cap V$.** So $(l, U \cap V)$ is in $J$ and is later than both pairs. So any two stages in $J$ have a common later one.

Let $\varphi(i, U) = i$. If one pair is later than another, then so are their first entries. And for each $i$ in $I$ we have $\varphi(i, X) = i$. So the values $x_{\varphi(i, U)} = x_i$ form a subnet.

It converges to $x$. For let $U$ be an open set around $x$. **Since $x$ is a cluster point**, and $I$ is not empty, there is $i$ with $x_i \in U$. If $(j, V) \ge (i, U)$, then $x_j \in V \subseteq U$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Ask of a proof with sequences what it takes from the numbers: the larger of two places, finitely many places before, or one place after the other.
- If it needs only a place that is later than two others, it is a proof for nets.
- A convergent net of real numbers is bounded from some stage on, but it can have infinitely many other stages, with values as large as one likes.
- If points are to be chosen to meet many demands, let the demands be the stages.
- A net has $x$ as a cluster point if and only if some subnet converges to $x$. To build one, let its stages remember the old stage *and* an open set.
:::

## Problems

:::write arrive proof | A net that has to arrive
Let the stages be all countable sets of real numbers. (Finite sets and the empty set count as countable.) A set $D$ is later than $C$ if $C \subseteq D$.

1. Show that any two stages have a common later one.
2. Let $x_C$ be a real number for each stage $C$, and suppose that this net converges to $x$. Show that there is a stage from which on $x_C$ is *equal* to $x$.
3. Give a net with these stages that converges, and whose values are not all equal.
+++ hint
For each $n$ there is a stage $C_n$ from which on $x_C$ is nearer than $\frac 1n$ to $x$. These are countably many stages.
+++
*First part.* The set $C \cup D$ is countable if $C$ and $D$ are, and it contains both.

*Second part.* For each $n = 1, 2, 3, \dots$ there is a stage $C_n$ with $\lvert x_C - x \rvert < \frac 1n$ for all stages $C \supseteq C_n$. Let $E$ be the union of all $C_n$. A union of countably many countable sets is countable, so $E$ is a stage. If $C \supseteq E$, then $C$ contains every $C_n$, so $\lvert x_C - x \rvert < \frac 1n$ for every $n$. Hence $x_C = x$.

*Third part.* Let $x_C = 0$ if $C$ contains the number $5$, and $x_C = 1$ if not. From the stage $\lbrace 5 \rbrace$ on all values are $0$.

Here a list of stages always has a common later stage. A net of real numbers with such stages cannot come nearer and nearer without arriving. The numbers $1, 2, 3, \dots$ do not have this property, and so a sequence can.
:::

:::write two-limits proof | Two limits at once
Let a real number $a_{mn}$ be given for all $m, n = 1, 2, 3, \dots$ The stages are the pairs $(m, n)$, and $(m', n')$ is later than $(m, n)$ if $m' \ge m$ and $n' \ge n$.

1. Let the net converge to $L$, and suppose that for each $m$ the sequence $a_{m1}, a_{m2}, \dots$ converges to a number $r_m$. Show that $r_m \to L$.
2. Does the net $a_{mn} = \frac m{m + n}$ converge?
3. Find a net of this kind that converges to $0$ and is not bounded. Now let a net of this kind converge to any number. How many of the sequences $a_{m1}, a_{m2}, \dots$ can be unbounded at once?
+++ hint
For the first part let $\varepsilon > 0$ and take a stage $(M, N)$ from which on $\lvert a_{mn} - L \rvert < \varepsilon$. Fix $m \ge M$ and let $n$ grow.
+++ hint
For the second part, compute the limit for fixed $m$ and $n \to \infty$, and the limit for fixed $n$ and $m \to \infty$.
+++
*First part.* Let $\varepsilon > 0$, and let $\lvert a_{mn} - L \rvert < \varepsilon$ for all $m \ge M$ and $n \ge N$. Fix $m \ge M$. All members of the sequence $a_{m1}, a_{m2}, \dots$ from the place $N$ on lie between $L - \varepsilon$ and $L + \varepsilon$. So its limit satisfies $\lvert r_m - L \rvert \le \varepsilon$. This holds for all $m \ge M$. So $r_m \to L$.

*Second part.* No. For fixed $m$ we have $\frac m{m + n} \to 0$ for $n \to \infty$. If the net converged to $L$, the first part would give $L = 0$. With the roles of $m$ and $n$ exchanged, the first part holds as well. For fixed $n$ we have $\frac m{m + n} \to 1$ for $m \to \infty$, so $L$ would be $1$. If one takes the two limits one after the other, the result depends on which comes first. That is why the net cannot converge.

*Third part.* Let $a_{1n} = n$, and $a_{mn} = 0$ for $m \ge 2$. From the stage $(2, 1)$ on all values are $0$. As for the numbers $2^{-n}$ at all integers, infinitely many stages are not later than $(2, 1)$. If a net converges to $L$, take $(M, N)$ with $\lvert a_{mn} - L \rvert < 1$ from there on. For $m \ge M$ the sequence $a_{m1}, a_{m2}, \dots$ is then bounded, since only its first $N - 1$ members can lie farther away. So only finitely many of these sequences can be unbounded, but any finite number $k$ of them can: let $a_{mn} = n$ for $m \le k$, and $a_{mn} = 0$ for $m > k$. From the stage $(k + 1, 1)$ on all values are $0$.
:::

:::write divisors proof | A number, seen by its remainders
Let the stages be the numbers $1, 2, 3, \dots$, but let $n$ be later than $m$ if $m$ divides $n$.

1. Show that any two stages have a common later one. How many stages are there of which $12$ is a later one?
2. Let $a$ be an integer, positive, negative or $0$, and let $r_n$ be the remainder of $a$ on division by $n$, so that $0 \le r_n < n$. For which $a$ does this net converge?
3. Let a real number $y_n$ be given for each $n$, and suppose that the *sequence* $y_1, y_2, y_3, \dots$ converges to $y$. Show that the net with the new stages converges to $y$ as well. Is the converse true?
+++ hint
For negative $a$ try $a = -1$.
+++
*First part.* The product $mn$ is a multiple of $m$ and of $n$. The number $12$ is later than its divisors $1, 2, 3, 4, 6, 12$, so these are six stages.

*Second part.* If $a \ge 0$, then for all $n > a$ the remainder is $a$. From the stage $a + 1$ on, $n$ is a multiple of $a + 1$, so $n > a$. The net converges to $a$, and it even arrives. If $a < 0$, then for $n \ge -a$ the remainder is $n + a$. After each stage and beyond each bound there are such $n$, so the net has no limit among the real numbers. It converges exactly for $a \ge 0$.

*Third part.* Let $\varepsilon > 0$, and let $\lvert y_n - y \rvert < \varepsilon$ for all $n \ge N$ in the usual order. Each multiple of $N$ is at least $N$. So from the stage $N$ on, in the new order, the inequality holds.

The converse is false. Let $y_n = 0$ if $n$ is even, and $y_n = 1$ if $n$ is odd. From the stage $2$ on all values are $0$, so the net converges to $0$. The sequence $1, 0, 1, 0, \dots$ does not converge.
:::
