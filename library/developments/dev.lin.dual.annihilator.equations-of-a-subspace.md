---
id: dev.lin.dual.annihilator.equations-of-a-subspace
title: What does a subspace become among the measurements?
status: draft
commission: the reading "what-subspace-become-among-measurements" of the inquiry "dual" in docs/proposals/levels (issue 1297)
checks: dev.lin.dual.annihilator.equations-of-a-subspace/checks/
mathematics: dev.lin.dual.annihilator.equations-of-a-subspace/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

Which equations $ax + by + cz = 0$ hold for the vector $(1, 1, 0)$, and also for $(0, 1, 1)$?

The first vector demands $a + b = 0$, the second $b + c = 0$. So $a = c = -b$. The equation $x - y + z = 0$ holds for both, and apart from its multiples there is no other.

If only the first vector is given, there is more freedom: $a + b = 0$ has two independent solutions. If three independent vectors are given, there is none left, except $0 = 0$. A further vector never brings new equations, and each vector that is no combination of the earlier ones takes some away.

So one can go from vectors to equations. Does one lose anything on the way?

:::write guess line
Take two vectors in $\mathbb{R}^5$, and write down *all* equations $a_1x_1 + \dots + a_5x_5 = 0$ that hold for both of them. Can a third vector, which is not a combination of the two, satisfy all these equations too? Guess, and say why in one line.
:::

## The equations of a subspace

The left side of an equation $ax + by + cz = 0$ is a linear functional, a [measurement](/read/dev.lin.dual.basis.three-heights). That the equation holds for $v$ means that the measurement gives $0$ at $v$.

:::atom lin.maps.annihilator | Annihilator of a set of vectors
Let $V$ be a vector space over a field $K$, let $V^*$ be its space of linear functionals, and let $X$ be a subset of $V$. The *annihilator* of $X$ is the set of functionals that vanish at every vector of $X$:

$$X^0 = \{ k \in V^* : k(x) = 0 \text{ for all } x \in X \} .$$
:::

:::aloud
$X^0$ | X nought, or: the annihilator of X
$k \in V^*$ | k in V star
:::

The equations of a set of vectors can be added and scaled. So $X^0$ is always a *subspace* of $V^*$, even if $X$ is only a set. And it does not notice whether $X$ or [its span](/read/dev.lin.spaces.span.what-is-reached) is given: what vanishes at $u$ and at $w$ vanishes at every $au + bw$.

In the opening, two vectors span a plane $U$ in the space $\mathbb{R}^3$, and $U^0$ is a line in the dual space.

::live lin-dual/own-equations

::drills equations

## One measurement finds out a stranger

Let $W$ be a subspace, and let $v$ be a vector outside. Is there an equation that holds in all of $W$ and does not hold for $v$?

We know how to [choose the values of a functional on a basis](/read/dev.lin.bases.maps.any-values). So we need a basis in which $W$ and $v$ can both be seen. Take a basis of $W$. Since $v$ is not in $W$, one may add $v$, and the family stays independent. [Complete it to a basis of $V$](/read/dev.lin.bases.existence.always-a-basis). Now choose: the value $1$ at $v$, and $0$ at all other members. [This functional is $0$ on $W$, and $1$ at $v$][^outside].

:::atom lin.dual.separate | Functionals can tell a vector from a subspace
Let $V$ be a vector space over a field, of any dimension.

- If $W$ is a subspace of $V$ and $v \in V$ with $v \notin W$, then there is a linear functional $f$ on $V$ with $f(w) = 0$ for all $w \in W$ and $f(v) = 1$.
- Every subspace $W$ is the set of the common zeros of $W^0$, that is, $W = \{ v \in V : f(v) = 0 \text{ for all } f \in W^0 \}$.
- If $v \ne v'$, there is a functional with $f(v) \ne f(v')$.
:::

The second part follows at once, since every vector outside of $W$ is found out. For the third take $W = \{0\}$ and the vector $v - v'$.

[^outside]: ![outside]
  A line $W$ in a plane, a vector $v$ outside, and the lines on which $f$ is $0$, $1$ and $2$. The first of them is $W$. The dot is the vector $0$.

So nothing is lost. From its equations a subspace comes back complete, and no stranger slips in. This holds in every dimension.

To prove that $v$ is *not* in a span one might fear that one has to try all combinations. One measurement is enough. For example $(1, 0, 0)$ is not a combination of $(1, 1, 0)$ and $(0, 1, 1)$, because $x - y + z$ is $0$ at both and $1$ at $(1, 0, 0)$. Anybody can check this in a moment.

::live lin-dual/own-equations show=stranger

## A single equation

How large is the space of solutions of *one* equation $f(v) = 0$, with $f \ne 0$? In finite dimension its dimension is one less than that of $V$. In general "one less" has to be said without counting.

:::atom lin.dual.hyperplane | The subspaces that one equation cuts out
Let $V$ be a vector space over a field $K$, of any dimension, and let $H$ be a subspace. The following are equivalent.

- $H$ is the kernel of a functional $f \ne 0$ on $V$.
- $V/H$ has dimension $1$.
- $H \ne V$, and there is no subspace $U$ with $H \subsetneq U \subsetneq V$.

Such a subspace is called a *hyperplane* of $V$. Two functionals $f \ne 0$ and $g \ne 0$ have the same kernel if and only if $g = cf$ for some $c \in K$ with $c \ne 0$.
:::

One direction is one line. Since $f \ne 0$, there is a $v_0$ with $f(v_0) = 1$. Then every $v$ is

$$v = \bigl(v - f(v)\,v_0\bigr) + f(v)\,v_0 ,$$

and the first part is in the kernel. So the kernel and one more vector give everything. So $V/H$ has dimension $1$. And whenever $V/H$ has dimension $1$, then $H \ne V$, and $H$ together with any one vector outside of $H$ gives everything. So there is no room for a subspace strictly between $H$ and $V$.

Conversely let $H \ne V$, with no subspace strictly between. Take $v$ outside of $H$, and a functional $f$ that is $0$ on $H$ and $1$ at $v$. Its kernel contains $H$ and is not $V$. So it is $H$.

:::pause
Why do $f$ and $g$ with the same kernel differ only by a factor? Use the line $v = (v - f(v)\,v_0) + f(v)\,v_0$.
+++
Apply $g$ to it. The first part is in $\ker f = \ker g$, so $g(v) = f(v)\,g(v_0)$ for all $v$. The factor is $c = g(v_0)$. It is not $0$, since $v_0$ is not in $\ker f = \ker g$.
:::

## When does an equation follow from others?

From $x + y = 0$ and $y + z = 0$ follows $2x + 3y + z = 0$, because it is twice the first and the second together. Could an equation follow from others *without* being a combination of them?

:::atom lin.dual.combination | When one equation follows from others
Let $V$ be a vector space over a field $K$, of any dimension, and let $f_1, \dots, f_k$ and $f$ be linear functionals on $V$. The following are equivalent.

- Every $v \in V$ with $f_1(v) = \dots = f_k(v) = 0$ satisfies $f(v) = 0$.
- There are $c_1, \dots, c_k \in K$ with $f = c_1f_1 + \dots + c_kf_k$.
:::

We have met this in another dress. Collect the measurements into one map $T(v) = (f_1(v), \dots, f_k(v))$, from $V$ to $K^k$. The first condition says that $f$ is $0$ wherever $T$ is $0$. [So $f$ can be computed from $T$](/read/dev.lin.rank.factor.from-what-you-know): there is a linear $g : K^k \to K$ with $f(v) = g(f_1(v), \dots, f_k(v))$. And a linear map on $K^k$ has the form $g(t_1, \dots, t_k) = c_1t_1 + \dots + c_kt_k$.

So "follows from" and "is a combination of" are the same for such equations. The first speaks of all solutions, perhaps infinitely many. The second is a short calculation.

::live lin-dual/own-equations show=follows

::drills follows

## Two ladders

Now let $V$ have finite dimension $n$. Let $U$ have the basis $e_1, \dots, e_r$, completed to a basis $e_1, \dots, e_n$ of $V$. A functional $\sum a_i e_i^*$ is $0$ on $U$ exactly if $a_1 = \dots = a_r = 0$. So the last $n - r$ dual vectors are a basis of $U^0$. This tells how many *independent* equations a subspace has: *as many as dimensions are missing*. All its other equations are combinations of these.

One can also begin on the other side, with a subspace $F$ of $V^*$. Its common zeros form a subspace $F_0$ of $V$.

:::atom lin.further.annihilators | Subspaces and their annihilators
Let $V$ be a vector space of finite dimension over a field, and let $U$ and $W$ be subspaces of $V$. For a subspace $F$ of $V^*$ let $F_0 = \{ v \in V : f(v) = 0 \text{ for all } f \in F \}$.

- $U \subseteq W$ if and only if $W^0 \subseteq U^0$.
- $\dim U^0 = \dim V - \dim U$ and $\dim F_0 = \dim V - \dim F$.
- $(U^0)_0 = U$ and $(F_0)^0 = F$. So $U \mapsto U^0$ is a bijection from the subspaces of $V$ to the subspaces of $V^*$, and [it reverses inclusions][^ladders].
- $(U + W)^0 = U^0 \cap W^0$ and $(U \cap W)^0 = U^0 + W^0$.
:::

:::aloud
$F_0$ | F, lower nought
$(U^0)_0 = U$ | U nought, lower nought, is U
:::

[^ladders]: ![ladders]
  Left: a chain of subspaces of a space of dimension $3$, with $P$ of dimension $1$ and $L$ of dimension $2$. Right: their annihilators. A thin line joins each subspace to its annihilator. What is above on the left is below on the right.

:::pause
We know $(U^0)_0 = U$ already. Why is $(F_0)^0 = F$?
+++
If $F = \{0\}$, then $F_0 = V$, and only $0$ vanishes on $V$. Otherwise let $f_1, \dots, f_k$ be a basis of $F$. A functional $f$ is in $(F_0)^0$ exactly if it is $0$ at every common zero of $f_1, \dots, f_k$. We have just seen that then $f$ is a combination of them, so it is in $F$. The other direction is clear.

This also gives the dimension of $F_0$. For $U = F_0$ we have $U^0 = F$, so $\dim F = \dim V - \dim F_0$.
:::

The last part of the statement says how to translate. A functional is $0$ on $U + W$ exactly if it is $0$ on $U$ and on $W$. So sums become intersections. And $U \cap W$ is the largest subspace that lies in both $U$ and $W$. So its annihilator is the smallest one that contains both $U^0$ and $W^0$, and this is their sum.

Now take a theorem that speaks only of subspaces, with their sums, intersections, inclusions and dimensions, and that holds in all spaces of dimension $n$ over the field. It holds in $V^*$ too, since $\dim V^* = n$. Read back in $V$, it is a theorem again, its *partner*. Sums and intersections are exchanged, inclusions are turned round, $\{0\}$ and $V$ change places, and the dimension $d$ becomes $n - d$. One gets it without a new proof.

::drills ladders

## Where finiteness is needed

A subspace $W$ always comes back from its equations. Does a space $F$ of *measurements* always come back from its common zeros?

:::atom lin.dual.false-closed | Do functionals without a common zero span everything?
Let $V$ be a vector space over a field, and let $F$ be a subspace of $V^*$ such that $0$ is the only vector $v \in V$ with $f(v) = 0$ for all $f \in F$. Then $F = V^*$.
:::

:::pause
This is false, but only in infinite dimension. Which functional did we meet that is [no combination of coordinates](/read/dev.lin.dual.basis.three-heights)?
+++
Let $V$ be the space of all polynomials over the field, and let $F$ be the span of the functionals "coefficient of $x^n$", for $n = 0, 1, 2, \dots$. If all coefficients of $p$ are $0$, then $p = 0$. So $0$ is the only common zero. But the functional $p \mapsto p(1)$, the sum of *all* coefficients, is not in $F$. For an element of $F$ looks at finitely many coefficients only, so it is $0$ at $x^n$ for all large $n$. But $p(1)$ is $1$ at every $x^n$.
:::

The equation $p(1) = 0$ follows from *all* the equations "coefficient of $x^n$ is $0$" together. But it is no combination of them, since a combination may use only finitely many. The statement on equations that follow from others speaks of finitely many equations $f_1, \dots, f_k$, and there it holds in every space.

::drills infinite

:::write whole-proof proof | Equations and strangers
Let $V$ be a vector space over a field $K$, of any dimension.

(a) Let $W$ be a subspace and $v \notin W$. Prove without looking back that some functional is $0$ on $W$ and $1$ at $v$.

(b) Let $f_1, \dots, f_k$ and $f$ be functionals such that $f$ is $0$ at every common zero of the $f_i$. Prove that $f$ is a combination of the $f_i$.
+++ hint
For (b): when do two vectors $v$ and $v'$ have the same values under all $f_i$? What follows for $f$?
+++
(a) Let $B$ be a basis of $W$. Since $v \notin W$, the family $B$ together with $v$ is independent. Complete it to a basis of $V$. Let $f$ be the linear functional with the value $1$ at $v$ and $0$ at all other members of this basis. It is $0$ on $B$, and so on $W$.

(b) Let $T(v) = (f_1(v), \dots, f_k(v)) \in K^k$. If $T(v) = T(v')$, then $v - v'$ is a common zero of the $f_i$, so $f(v) = f(v')$. So $g_0(T(v)) = f(v)$ is well defined on the image of $T$, and it is linear. Extend $g_0$ to a linear map $g : K^k \to K$, for example by $0$ on a complement of the image. With $c_i = g(e_i)$ for the standard basis we get $f(v) = g(T(v)) = \sum c_i f_i(v)$ for all $v$.
:::

:::recall guess
This was your guess about the two vectors and the stranger:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- The equations of a subspace form a subspace of the dual space. In finite dimension its dimension is $\dim V - \dim U$.
- A vector outside a subspace is found out by one measurement. So a subspace is known from its equations.
- One equation follows from finitely many others exactly if it is a combination of them.
- In finite dimension the subspaces of $V$ and of $V^*$ correspond to each other, with inclusions turned round. Sums become intersections, and intersections become sums.
:::

## Problems

:::write tables proof | What the sums of a table know
Take all tables of numbers with $m$ rows and $n$ columns, over a field, with $m, n \ge 1$. You are told the sum of each row and the sum of each column.

(a) These are $m + n$ measurements $r_1, \dots, r_m$ and $c_1, \dots, c_n$. Find a linear relation between them, that is, a combination that is $0$ for every table, with coefficients that are not all $0$. Show that every other linear relation is a multiple of it.

(b) Choose a weight $w_{ij}$ for each place, and let $f$ be the sum of all entries, each multiplied by its weight. Show that $f$ can be found from the row sums and column sums exactly if

$$w_{ij} + w_{kl} = w_{il} + w_{kj}$$

for all rows $i, k$ and all columns $j, l$.

(c) What is the dimension of the space of the tables in which all row sums and all column sums are $0$?
+++ hint
For (b): "can be found from" means "is a combination of". What is the weight at the place $(i, j)$ for a combination of row sums and column sums?
+++
(a) The sum of all row sums is the sum of all entries, and so is the sum of all column sums. So $r_1 + \dots + r_m - c_1 - \dots - c_n = 0$. Let $\sum a_i r_i + \sum b_j c_j = 0$ be any linear relation. Put in the table with $1$ at the place $(i, j)$ and $0$ elsewhere: $a_i + b_j = 0$. This holds for all $i$ and $j$. So all $a_i$ are the same number $a$, and all $b_j$ are $-a$. This is $a$ times the relation above.

(b) That $f$ can be found from the sums means that $f$ is $0$ at every table with all sums $0$. So it is a combination $\sum a_i r_i + \sum b_j c_j$, and this has the weights $w_{ij} = a_i + b_j$. These satisfy the condition. Conversely let the condition hold. Put $a_i = w_{i1}$ and $b_j = w_{1j} - w_{11}$. The condition for the rows $i, 1$ and the columns $j, 1$ says $w_{ij} + w_{11} = w_{i1} + w_{1j}$, so $w_{ij} = a_i + b_j$. So $f = \sum a_i r_i + \sum b_j c_j$.

(c) By (a) the $m + n$ measurements span a space of dimension $m + n - 1$. Their common zeros have the dimension $mn - (m + n - 1) = (m - 1)(n - 1)$. One can see this number: choose all entries outside of the last row and the last column freely, and the rest is forced. The corner is asked for twice, by its row and by its column, and by (a) both ask for the same number.

Such questions come up if one wants to see the inside of a body from outside. One measures sums along lines, and asks what else they decide.
:::

:::write points-lines proof | Points and lines change places
Let $V$ have dimension $3$ over a field. Call the subspaces of dimension $1$ *points* and those of dimension $2$ *lines*. A point $P$ lies on a line $L$ if $P \subseteq L$.

(a) Show that through two different points there is exactly one line.

(b) Pass to the annihilators. What becomes of a point, of a line, and of "lies on"? Which theorem do you get from (a)?

(c) Three points are given that do not lie on one line. What is the partner of this situation?

(d) Let the field have $2$ elements. How many points are there, and how many lie on each line? What does the exchange tell you about the number of lines, and about the number of lines through a point?
+++ hint
For (b): $\dim U^0 = 3 - \dim U$. And (a) holds in every space of dimension $3$.
+++
(a) Let $P \ne Q$ be points. Then $P \cap Q = \{0\}$, so $\dim (P + Q) = 2$. So $P + Q$ is a line. Every line that contains both contains $P + Q$, and has the same dimension, so it is equal to it.

(b) A point $P$ has an annihilator of dimension $2$, a line of $V^*$. A line of $V$ becomes a point of $V^*$. And $P \subseteq L$ becomes $L^0 \subseteq P^0$: the point $L^0$ lies on the line $P^0$. Now (a) holds for *every* space of dimension $3$, so also for $V^*$. In $V$ it says: *two different lines have exactly one point in common*. Here no two lines are parallel.

(c) Three lines that do not go through one point. If the points $P$, $Q$, $R$ do not lie on one line, then no line of $V$ contains all three, so no point of $V^*$ lies on all of $P^0$, $Q^0$, $R^0$.

(d) There are $2^3 - 1 = 7$ vectors other than $0$, and each spans a point with only this vector in it besides $0$. So there are $7$ points. A line has $2^2 - 1 = 3$ points. The space $V^*$ has dimension $3$ too, so it has $7$ points, and each of its lines has $3$ points. So $V$ has $7$ lines, and through each point go $3$ of them. Nothing had to be counted again. [Here is a picture of all of them][^seven].
:::

[^seven]: ![seven]
  The seven points and the seven lines. One of the lines is drawn as a circle.
