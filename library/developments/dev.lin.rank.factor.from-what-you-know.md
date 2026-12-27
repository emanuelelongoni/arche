---
id: dev.lin.rank.factor.from-what-you-know
title: When can one map be computed from another?
status: draft
commission: the reading "when-map-computed-from-another" of the inquiry "rank" in docs/proposals/levels (issue 1297)
checks: dev.lin.rank.factor.from-what-you-know/checks/
mathematics: dev.lin.rank.factor.from-what-you-know/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

Somebody thinks of three real numbers $x$, $y$, $z$ and tells you only $x + y$ and $y + z$. Can you find $x - z$?

Yes. It is the difference of what you were told.

Can you find $x + y + z$? No, and nobody can. For the numbers might be $0, 0, 0$, or they might be $1, -1, 1$. In both cases you are told $0$ and $0$. But the totals are $0$ and $1$.

So one question was answered by a formula, and the other was settled by two cases that look alike.

:::write guess line
You are told some sums of multiples of unknown numbers, and asked for another one. Is there always either a formula, or such a pair of cases? Guess, and say in one line what else could happen.
:::

## What was forgotten

Put the three numbers into one vector $v = (x, y, z)$. What you are told is a linear map, $T(v) = (x + y, y + z)$. What you are asked is another one, $S(v)$. Say that a map *forgets* a vector if it sends it to $0$. A formula would be a linear map $R$ that takes what you are told and gives the answer: $S(v) = R(T(v))$ for all $v$.

[^triangle]: ![triangle]
  Of a vector $v$ we know only $T(v)$. Is there an $R$, the dashed arrow, that makes the two ways from $V$ to $Z$ the same?

When is there [such an $R$][^triangle]? One thing is necessary. If $T(v) = 0$, then $S(v) = R(0) = 0$. So $S$ must forget everything that $T$ forgets: $\ker T \subseteq \ker S$. In the example $T$ forgets $(1, -1, 1)$ and its multiples. The map $x - z$ forgets them too, and the map $x + y + z$ does not.

This simple test is already enough.

:::atom lin.factor.same-loss | When one map can be computed from another
Let $T : V \to Y$ and $S : V \to Z$ be linear maps between vector spaces over a field, of any dimension. The following are equivalent.

- There is a linear map $R : Y \to Z$ with $S = R \circ T$.
- $\ker T \subseteq \ker S$.

The map $R$ is determined by $S$ and $T$ on $\operatorname{im} T$, and on a complement of $\operatorname{im} T$ it can be chosen freely.
:::

:::aloud
$\ker T \subseteq \ker S$ | the kernel of T is contained in the kernel of S
$S = R \circ T$ | S is R after T
:::

Let $\ker T \subseteq \ker S$. We have to answer: what is $R(y)$?

*First let $y$ be a value of $T$*, say $y = T(v)$. Then we want $R(y) = S(v)$. But perhaps $y = T(v')$ as well, for another $v'$. Which of the two shall we take? It does not matter. The difference $v - v'$ is in $\ker T$, so it is in $\ker S$, and $S(v) = S(v')$. So $R$ is well defined on $\operatorname{im} T$. It is linear there, because $T(v) + rT(v') = T(v + rv')$ is sent to $S(v + rv') = S(v) + rS(v')$.

*Then the rest of $Y$.* Nobody will ever tell you a value outside $\operatorname{im} T$. But a linear map on $Y$ has to say something there too. Choose [a complement](/read/dev.lin.bases.existence.always-a-basis) $C$ of $\operatorname{im} T$ in $Y$, and let $R$ be $0$ on $C$. Each $y$ is $T(v) + c$ in exactly one way, with one value $T(v)$ and one $c$ in $C$, and we put $R(y) = S(v)$. This is linear, since the parts of a sum are the sums of the parts, and the same holds for multiples. Instead of $0$ any linear map on $C$ would do.

And if $S$ does *not* forget all that $T$ forgets? Then there is a $v$ with $T(v) = 0$ and $S(v) \ne 0$. So $v$ and $0$ are a pair of cases: you are told the same, and the answers differ. There is always either a formula or such a pair, and nothing third.

::live lin-rank/own-factor

:::pause
We looked only for *linear* maps $R$. Could a cleverer function, with squares and case distinctions, find $S(v)$ from $T(v)$ where no linear one can?
+++
No. Let $S(v) = \varphi(T(v))$ for all $v$, with any function $\varphi$ whatever. If $T(v) = 0 = T(0)$, then $S(v) = \varphi(0) = S(0) = 0$. So $\ker T \subseteq \ker S$, and then there is a linear $R$. *If it can be done at all, it can be done linearly.*
:::

::drills loss

## What can be reached

Now turn the question round. The map $S$ now starts from a space $Z$ of orders. A workshop has machines that anybody can use, with a dial for each number in $v$. The settings $v$ give the product $T(v)$. Somebody orders: for each $z$ make me the product $S(z)$. Is there a linear plan $R$ that says how to set the dials, so that $T(R(z)) = S(z)$ for all orders $z$?

Again one thing is necessary. What is ordered must be possible: since $S(z) = T(R(z))$, we need $\operatorname{im} S \subseteq \operatorname{im} T$. And again this is enough.

:::atom lin.factor.same-reach | When one map can be steered through another
Let $T : V \to Y$ and $S : Z \to Y$ be linear maps between vector spaces over a field, of any dimension. The following are equivalent.

- There is a linear map $R : Z \to V$ with $S = T \circ R$.
- $\operatorname{im} S \subseteq \operatorname{im} T$.
:::

:::pause
Let $\operatorname{im} S \subseteq \operatorname{im} T$. For each order $z$ there are settings $v$ with $T(v) = S(z)$. So choose one for each $z$, and call it $R(z)$. What is wrong with this proof, and how is it repaired?
+++
There may be many settings for one order. If one chooses separately for each $z$, then the settings for $z + z'$ need not be the sum of the settings for $z$ and for $z'$. So $R$ need not be linear.

Choose only for the members $z_i$ of a *basis* of $Z$: some $v_i$ with $T(v_i) = S(z_i)$. [On a basis a linear map may have any values](/read/dev.lin.bases.maps.any-values). So there is a linear $R$ with $R(z_i) = v_i$. The maps $T \circ R$ and $S$ agree on the basis, so they are equal.
:::

How many plans are there? If $R$ is one, then so is $R + N$, for every linear $N : Z \to V$ with values in $\ker T$. And there are no others, since two plans differ by something that $T$ does not notice.

::live lin-rank/own-factor show=reach

Compare the two theorems. [Turn all arrows round][^partners], exchange the names $V$ and $Y$, and exchange "kernel" with "image" and "is contained in" with "contains". Then one theorem becomes the other. Two theorems for the price of one idea: this is called *duality*, and you will meet it again.

[^partners]: ![partners]
  Left: compute $S$ from $T$. Right: reach $S$ through $T$. The one picture is the other with all arrows turned round, and with $V$ and $Y$ exchanged.

::drills reach

## Undoing

Which linear maps can be undone? Ask both questions with the map $S$ that changes nothing, the *identity*, $\mathrm{id}(v) = v$. It forgets only $0$, and it reaches everything. There are two ways to undo. If $R \circ T = \mathrm{id}$, then $R$ undoes *afterwards* what $T$ did. If $T \circ R = \mathrm{id}$, then $R$ prepares *beforehand* what $T$ will undo.

:::atom lin.factor.one-sided | Injective and surjective linear maps can be undone on one side
Let $T : V \to Y$ be a linear map between vector spaces over a field, of any dimension.

- $T$ is injective if and only if there is a linear map $R : Y \to V$ with $R \circ T = \mathrm{id}_V$.
- $T$ is surjective if and only if there is a linear map $R : Y \to V$ with $T \circ R = \mathrm{id}_Y$.
- If $V$ and $Y$ have the same finite dimension, then each of the equations $R \circ T = \mathrm{id}_V$ and $T \circ R = \mathrm{id}_Y$ implies the other.
:::

:::aloud
$\mathrm{id}_V$ | the identity of V
:::

For the first take $S = \mathrm{id}_V$ in the first theorem: $\ker T \subseteq \{0\}$. For the second take $S = \mathrm{id}_Y$ in the second: $Y \subseteq \operatorname{im} T$. In the third part $T$ is injective or surjective by the first two, so [it is both](/read/dev.lin.dimension.equal.two-for-one). Then compose the equation with $T^{-1}$: this gives $R = T^{-1}$. Here is how the first two parts stand on the two theorems of this page.

::proofs partners

:::pause
Let $T(x) = (x, 2x)$, from $\mathbb{R}$ to $\mathbb{R}^2$. Find all linear $R$ with $R(T(x)) = x$.
+++
A linear map from $\mathbb{R}^2$ to $\mathbb{R}$ is $R(a, b) = \alpha a + \beta b$. The condition is $\alpha x + 2\beta x = x$ for all $x$, so $\alpha + 2\beta = 1$. For example $R(a, b) = a$, or $R(a, b) = \frac b2$, or $R(a, b) = b - a$. All of them agree on the line of the points $(x, 2x)$, and nowhere else do they have to.
:::

In infinite dimension the third part is false. Take the lists $(a_0, a_1, a_2, \dots)$ of real numbers in which only finitely many entries are not $0$. Move every entry one place to the right and write $0$ in front. This can be undone: move everything back to the left. But in the other order, first left and then right, the first entry is lost.

::drills undo

## Where the field was needed

Try the same with whole numbers in place of a field. The map $T(x) = 2x$ from $\mathbb{Z}$ to $\mathbb{Z}$ forgets only $0$. So one would expect to undo it, by a map $R : \mathbb{Z} \to \mathbb{Z}$ that respects sums and has $R(2x) = x$. But then $R(1) + R(1) = R(2) = 1$, and no whole number does this.

The first half of the proof is still good: $R$ is well defined on the even numbers. What fails is the second half. The even numbers have no complement in $\mathbb{Z}$, since it would contain some $c \ne 0$, and then also $2c$, which is even. So our way to *extend* $R$ to the odd numbers is not there, and we have just seen that no other way helps. In the second theorem we needed a basis of the space of orders, and that is the same gift: over a field [there always is one](/read/dev.lin.bases.existence.always-a-basis). For groups and rings, if you have met them, the first half has a life of its own. It leads to [one of the most used theorems there](/read/dev.grp.homs.first-isomorphism.dividing-out-the-kernel).

:::write whole-proof proof | Computing one from the other
Let $T : V \to Y$ and $S : V \to Z$ be linear maps with $\ker T \subseteq \ker S$. Prove without looking back that there is a linear map $R : Y \to Z$ with $S = R \circ T$. Say where you use that the scalars form a field.
+++ hint
Begin with the vectors $y = T(v)$. What must $R(y)$ be, and why is there no contradiction?
+++
On $\operatorname{im} T$ put $R_0(T(v)) = S(v)$. This is well defined: if $T(v) = T(v')$, then $v - v' \in \ker T \subseteq \ker S$, so $S(v) = S(v')$. It is linear: $R_0(T(v) + rT(v')) = R_0(T(v + rv')) = S(v + rv') = R_0(T(v)) + rR_0(T(v'))$.

Now let $C$ be a complement of $\operatorname{im} T$ in $Y$. Here we use that the scalars form a field: the proof that there is a complement completes a basis. Every $y$ in $Y$ is $y_0 + c$ for exactly one $y_0 \in \operatorname{im} T$ and one $c \in C$. Put $R(y) = R_0(y_0)$. This is linear, since the parts of a sum are the sums of the parts, and the same holds for multiples. And $R(T(v)) = R_0(T(v)) = S(v)$.
:::

:::recall guess
This was your guess about the formula and the pair of cases:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- $S$ can be computed from $T$ exactly if $S$ forgets all that $T$ forgets.
- $S$ can be reached through $T$ exactly if $T$ reaches all that $S$ reaches.
- The two are one theorem and its mirror image: all arrows are turned round.
- Injective linear maps can be undone afterwards, and for surjective ones one can prepare beforehand. In equal finite dimension the two are the same.
- If there is any way to compute it, there is a linear one.
:::

## Problems

:::write shares proof | A secret in several hands
A secret is a pair $(x, y)$ of elements of a field $K$. Each of several people gets one number, $a_i x + b_i y$, with coefficients that everybody may know. *Any two* of them together shall be able to find the secret.

(a) What must the vectors $(a_i, b_i)$ satisfy? Give numbers for four people if $K = \mathbb{Q}$.

(b) Suppose that this is so for at least two people, and one of them is alone. For which vectors $(a_i, b_i)$ can this person find $x$? For which can this person not even exclude a single value of $x$?

(c) For how many people does it work if $K$ has $q$ elements? What is the greatest number for the field with two elements?
+++ hint
For (a): the map $T(x, y) = (a_1x + b_1y,\ a_2x + b_2y)$ must be such that the identity can be computed from it.
+++ hint
For (c): how many lines through $0$ are there in $K^2$?
+++
(a) For two people $i$ and $j$ let $T(x, y)$ be the pair of their numbers. The secret can be computed from it exactly if $T$ is injective. If the two vectors are independent, they are a basis of $K^2$. So $(1, 0)$ and $(0, 1)$ are combinations of them, and $x$ and $y$ are the same combinations of the two numbers. If they are dependent, then one of them is a multiple of the other, and one equation $ax + by = 0$ decides what $T$ forgets. This has a solution other than $(0, 0)$, for example $(b, -a)$, or anything if $a = b = 0$. So the condition is that any two of the vectors are independent. So no vector may be $0$, and any two must lie on different lines through $0$. For four people take $(1, 0)$, $(0, 1)$, $(1, 1)$, $(1, 2)$.

(b) By (a) the vector $(a, b)$ is not $(0, 0)$. If $b = 0$, then $a \ne 0$, and the person divides by $a$ and knows $x$. A person with $b \ne 0$ knows $ax + by = t$, and for *every* $x$ there is a fitting $y = \frac{t - ax}b$. Such a person cannot exclude a single value.

(c) The vectors must lie on different lines through $0$. There are $q^2 - 1$ vectors other than $0$, and each line contains $q - 1$ of them, so there are $q + 1$ lines. So it works for up to $q + 1$ people. For two elements there are three: they get $x$, $y$ and $x + y$.

If one wants to hide $x$ from every single person, one leaves out the line with $b = 0$, and $q$ people remain.
:::

:::write slopes proof | Slopes and differences
Let $P$ be the space of all polynomials with real coefficients. Let $D(p) = p'$ be the derivative, and $\Delta p = p(x + 1) - p(x)$. Let $\Delta^2 p = \Delta(\Delta p)$, and so on.

(a) Which linear maps $f$ from $P$ to $\mathbb{R}$ can be computed from $p'$? Is $p(0)$ one of them? And $p(5) - p(2)$?

(b) Show that $\Delta p$ can be computed from $p'$, and also $p'$ from $\Delta p$, by linear maps from $P$ to $P$. Is there only one such map in each case?

(c) Find numbers $r_1, r_2, r_3$ such that $p'(0) = r_1\,(\Delta p)(0) + r_2\,(\Delta^2 p)(0) + r_3\,(\Delta^3 p)(0)$ for all polynomials of degree at most $3$.
+++ hint
What do $D$ and $\Delta$ forget?
+++ hint
For (c): it is enough to test a basis. A good one is $x$, $\frac{x(x - 1)}2$, $\frac{x(x - 1)(x - 2)}6$, together with $1$. The map $\Delta$ sends each of them to the one before, $x$ to $1$, and $1$ to $0$.
+++
(a) $D$ forgets exactly the constants. So $f$ can be computed from $p'$ exactly if $f$ is $0$ on the constants, that is, if $f(1) = 0$. For $p(0)$ this fails. For $p(5) - p(2)$ it is true, and the formula is $\int_2^5 p'(x)\,dx$.

(b) If $\Delta p = 0$, then $p(0) = p(1) = p(2) = \dots$. So $p - p(0)$ has infinitely many roots, and $p$ is constant. So $\Delta$ forgets exactly the constants too. *The two maps forget the same*, so each can be computed from the other. There is only one such map in each case, since both $D$ and $\Delta$ reach all of $P$. For $D$ this is known, since every polynomial has an antiderivative. For $\Delta$: it lowers the degree by exactly $1$ for every polynomial that is not constant, since $(x + 1)^n - x^n$ begins with $nx^{n - 1}$. So on the polynomials of degree at most $n$, for $n \ge 1$, it has a kernel of dimension $1$, and an image of dimension $n$ inside the polynomials of degree at most $n - 1$. That is all of them.

(c) Write $c_1, c_2, c_3$ for the three polynomials of the hint. Their derivatives at $0$ are $1$, $-\frac12$ and $\frac13$. For $c_1$ the three differences at $0$ are $1, 0, 0$, for $c_2$ they are $0, 1, 0$, and for $c_3$ they are $0, 0, 1$. For the constants both sides are $0$. So $r_1 = 1$, $r_2 = -\frac12$, $r_3 = \frac13$. You may guess how it goes on.
:::
