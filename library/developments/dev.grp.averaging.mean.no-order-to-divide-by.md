---
id: dev.grp.averaging.mean.no-order-to-divide-by
title: What does averaging prove, and over what may one average?
status: draft
commission: the reading "what-averaging-prove-over-what" of the inquiry "complete-reducibility" in docs/proposals/levels (issue 3234)
mathematics: dev.grp.averaging.mean.no-order-to-divide-by/mathematics.yaml
raised: 2026-12-30
mathematics-changed: yes
assumes: [dev.grp.averaging.split.centre-of-six, dev.grp.actions.burnside.counting-orbits]
---

The whole numbers act on the plane. The number $n$ moves $(x, y)$ to $(x + ny, \, y)$. The line $y = 0$ is kept, and [no other line through $0$ is](/atom/grp.extensions.false-maschke-for-infinite-groups). So this action does not split.

One cannot divide by the order of an infinite group. But one can form averages over long stretches,

$$\frac{f(0) + f(1) + \dots + f(N - 1)}N ,$$

and let the stretch grow. If one moves the stretch by one place, only two terms change, and the average changes by $\frac{f(N) - f(0)}N$. If $f$ is bounded, this tends to zero.

*So one can average over the whole numbers after all. Why does the plane not split?*

::live grp-averaging/own-mean

:::write guess line | Write your guess
For which sequences do the averages over long stretches settle down? Where does the proof for finite groups break, if one replaces the average by such a limit?
:::

## Three machines

Before the infinite, look back. What has been averaged so far?

| One begins with | and gets | that | because |
|---|---|---|---|
| any projection onto a kept subspace $W$ | a projection onto $W$ | commutes with the group | averages of projections onto $W$ are projections onto $W$ |
| any scalar product | a scalar product | the group keeps | sums of positive numbers are positive |
| the number of points that $g$ leaves alone | the number of orbits | is a whole number | [one counts pairs in two ways](/read/dev.grp.actions.burnside.counting-orbits) |

[Something that depends on a choice goes in][^machine], and something that the group keeps comes out. The last row is the same machine as the others. Take complex spaces of finite dimension for it. The average of the matrices of all moves, $P = \frac1{|G|}\sum_g \rho(g)$, is a projection onto the vectors that no move changes. Its trace is the dimension of the space of these vectors. If the group moves finitely many points and one takes the lists of complex numbers at the points, [the trace of $\rho(g)$](/atom/grp.extensions.permutation-character) is the number of points that $g$ leaves alone, and a list that nobody changes is constant on each orbit. So the average number of fixed points is the number of orbits.

The same machine works for functions. If a finite group acts on the real plane by linear maps, the average of a polynomial over the group is a polynomial that the group does not change. From this Hilbert and Noether found that [finitely many such polynomials generate all others](/atom/ring.invariants.noether).

[^machine]: ![machine]
  A crooked shape goes in, a symmetric one comes out. In each direction the new curve has the average of the three distances from the centre that the old one has in this direction and in the two directions a third of a turn away.

:::pause
Go through the proof for projections once more. Which properties of the average are used? Write the average of a function $f$ on the group as $M(f)$.
+++
Three. $M$ is linear. $M(1) = 1$, for $w$ has to go to $w$. And $M$ does not change, if $f$ is moved: $M(f_h) = M(f)$ for $f_h(g) = f(hg)$. The order of the group does not occur. For scalar products one also needs that the average of a positive function is positive.
:::

*So one does not need a finite group. One needs an $M$.* And one needs that $M$ is defined for the functions that occur.

## The circle

Let $G$ be the group of all turns of the plane about the point $0$. It is infinite, but there is an average over a circle:

$$M(f) = \frac1{2\pi}\int_0^{2\pi} f(t)\,dt .$$

It is defined for all continuous functions, and it does not change if one turns. This is no privilege of the circle.

:::atom top.haar.mean | The mean on a compact group
On each compact group $G$ (here: with a metric) there is exactly one linear map $M$ from the continuous functions to the complex numbers with $M(1) = 1$, $M(f) \ge 0$ for $f \ge 0$, and $M(f_h) = M(f)$ for all $h \in G$. If $f \ge 0$ is not zero everywhere, then $M(f) > 0$.
:::

Alfred Haar found it in 1933, in a more general form.

:::pause
Let a compact group act on a real or complex space of finite dimension by matrices $\rho(g)$ that depend continuously on $g$. Show that each kept subspace $W$ has a kept complement.
+++
Take any projection $\pi_0$ onto $W$. The entries of $\rho(g)\,\pi_0\,\rho(g)^{-1}$ are continuous functions of $g$. Let $\pi$ be the matrix of their means. Everything goes on as before: $\pi$ is a projection onto $W$, since $M$ is linear and $M(1) = 1$, and it commutes with the group, since $M$ does not notice that one moves $g$ to $hg$.
:::

So for compact groups [all falls into pieces](/atom/top.haar.unitary) as well. The mean is unique, and this has a consequence. $M(f(g h))$, with the multiplication from the other side, has the same three properties. So it is the same mean.

## The whole numbers

Now the group $\mathbb Z$. Let $f$ be a *bounded* function on it, $|f(n)| \le C$.

:::pause
How much do the average over $0, \dots, N - 1$ and the average over $1, \dots, N$ differ at most?
+++
The two sums differ in $f(N) - f(0)$. So the averages differ by at most $\frac{2C}N$.
:::

In the limit the mean does not change if one moves $f$. But is there a limit? For $f(n) = (-1)^n$ it is zero. Now let $f$ be $1$ on the positive numbers with an odd number of binary digits, $1$, $4$ to $7$, $16$ to $31$ and so on, and zero otherwise.

:::pause
What are the averages of this $f$ at the ends of the blocks? Look at $N = 2, 8, 32$ and at $N = 4, 16, 64$.
+++
$\frac12, \frac58, \frac{21}{32}$ and $\frac14, \frac5{16}, \frac{21}{64}$. In general the blocks of ones have the lengths $1, 4, 16, \dots$. So below $2 \cdot 4^k$ there are $1 + 4 + \dots + 4^k = \frac{4^{k+1} - 1}3$ ones, and below $4^k$ there are $\frac{4^k - 1}3$. Divide by $2 \cdot 4^k$ and by $4^k$: the first averages tend to $\frac23$ and the second ones to $\frac13$. So the averages [swing for ever][^swing] and have no limit.
:::

[^swing]: ![swing]
  The averages over $0, \dots, N - 1$ for the positive numbers with an odd number of binary digits. Each doubling of $N$ takes one step to the right.

*One can choose.* It is possible to select a value $M(f)$ for every bounded $f$ at once, so that the three rules hold and $M(f) \ge 0$ for $f \ge 0$. (Even if $f$ is positive everywhere, $M(f)$ can be zero, as we shall see. If $f \ge c$ for a number $c > 0$, then $M(f) \ge c$.) One takes [a limit of the averages][^ultra], where the averages that count are chosen by the axiom of choice. Only after this choice $M$ is given by a formula. In the language of sets:

[^ultra]: Let $S$ be an infinite set of lengths $N$. [There is an ultrafilter](/atom/top.compact.ultrafilter) on the positive whole numbers that contains $S$ and every set with a finite complement, since finitely many of these sets always have a common element. It is a family of non-empty sets that contains with two sets their intersection, with a set all larger ones, and of each set either the set or its complement. A number $L$ is the limit of the numbers $a_N$ along it, if for each $\varepsilon > 0$ the set of all $N$ with $|a_N - L| < \varepsilon$ belongs to the family. A bounded sequence stays in a closed disc, and this is compact, so it has such a limit by part (b) of the linked theorem. It has only one, because two disjoint discs would give two disjoint sets of the family. If one intersects the sets in this definition, one sees that limits can be added and multiplied by numbers. They keep $\ge 0$, and they are equal to the usual limit along $S$ if there is one. Now let $M(f)$ be the limit of the averages over $0, \dots, N - 1$. Those over $1, \dots, N$ differ from them by at most $\frac{2C}N$, so they have the same limit.

:::atom grp.amenable.solvable | Groups with a mean
On every abelian group and on every solvable group $G$ there is a mean: a function $\mu$ from all subsets of $G$ to $[0, 1]$ with $\mu(G) = 1$, $\mu(A \cup B) = \mu(A) + \mu(B)$ for disjoint $A$ and $B$, and $\mu(gA) = \mu(A)$.
:::

Such groups are called [amenable](/atom/grp.amenable.means). From a mean for sets one gets [a mean $M$ for all *bounded* functions][^extend]. It is linear, it does not notice the group, and $M(f) \ge 0$ for $f \ge 0$.

[^extend]: If $f$ has only the values $c_1, \dots, c_k$, on the disjoint sets $A_1, \dots, A_k$, let $M(f) = \sum c_i\,\mu(A_i)$. If one cuts the sets into smaller ones, this does not change, because $\mu$ is additive. So for two such functions one can use the same sets, and $M$ is linear on them. Also $|M(f) - M(h)|$ is at most the largest value of $|f - h|$. Every bounded function is as near as one likes to such functions, everywhere at once, and so $M$ has exactly one continuation to them.

:::pause
Let $\mu$ be a mean on $\mathbb Z$. What is $\mu$ of a single number? Of the even numbers?
+++
All single numbers have the same value $c$, for one is moved to the other. $k$ of them have together $kc \le 1$ for every $k$. So $c = 0$, and every finite set has the mean zero. The even and the odd numbers are moved to each other, and together they have the mean $1$. So each has $\frac12$.
:::

Now one sees that a function which is positive everywhere can have the mean zero. Take $f(n) = 2^{-|n|}$ and a whole number $k \ge 0$. The part of $f$ on the numbers from $-k$ to $k$ has the mean zero, and the rest lies between $0$ and $2^{-k}$. So $0 \le M(f) \le 2^{-k}$ for every $k$.

*Here is the price.* All of $\mathbb Z$ is made of single numbers, each has the mean zero, and still the whole has the mean one. The mean of a union is the sum of the means for finitely many disjoint sets, and for infinitely many it need not be.

::drills means

## Why the plane does not split

Now go back to the opening. There is a mean on $\mathbb Z$. Let us try the proof. Take the projection $\pi_0(x, y) = (x, 0)$ onto the kept line.

:::pause
Calculate $\rho(n)\,\pi_0\,\rho(n)^{-1}$ for $\rho(n)(x, y) = (x + ny, y)$. Where does the proof break?
+++
$(x, y) \mapsto (x - ny, \, y) \mapsto (x - ny, \, 0) \mapsto (x - ny, \, 0)$. One entry of the matrix is $-n$. This function is *not bounded*. The mean says nothing about it.
:::

In [the picture of the first page][^slopes] each complement of the kept line is a point on a line, here the point $(t, 1)$ at the height one. The number $n$ moves $t$ to $t + n$. If one applies $1$ again and again, the point goes one step in the same direction each time. So no complement is kept. *It is not the size of the group that forbids the splitting. It is that every complement is moved away and never comes back.* The entry $-n$ shows only why the averaging fails.

[^slopes]: ![slopes]
  Above, two complements that a finite group exchanges, with their centre. Below, the complements that one gets by applying the number $1$ again and again, without end.

If everything stays bounded, the proof goes through. *Let a group that has a mean, for example $\mathbb Z$ or any solvable group, act on a real or complex space of finite dimension, and let all entries of all matrices $\rho(g)$ be bounded by one number. Then each kept subspace has a kept complement.*

:::pause
Which functions does one average, and why are they bounded? Why does the mean of the vectors $\rho(g)\,\pi_0\,\rho(g)^{-1}v$, which all lie in $W$, lie in $W$ again, although it is no sum?
+++
One averages the entries of $\rho(g)\,\pi_0\,\rho(g)^{-1}$. The matrix $\rho(g)^{-1} = \rho(g^{-1})$ is one of the bounded ones, too. So these entries are bounded.

$W$ is given by finitely many linear equations. The mean is linear, so it keeps each of them. The rest is as before, and you will write it down below.
:::

For a finite group and for a compact group acting continuously all entries are bounded by themselves. So nobody had to ask.

## A group without a mean

Are there groups on which no average exists? Take the free group on two letters. Its elements are the words in $a, a^{-1}, b, b^{-1}$ in which no letter stands beside its inverse. Let $W(a)$ be the set of the words that begin with $a$, and so on.

:::pause
Show that each element is in $W(a)$ or in $a\,W(a^{-1})$, and not in both. What would a mean do with this, and with the same for $b$?
+++
$W(a^{-1})$ consists of the words $a^{-1}u$, where $u$ does not begin with $a$. So $a\,W(a^{-1})$ consists of all words that do not begin with $a$. So $1 = \mu(W(a)) + \mu(a\,W(a^{-1})) = \mu(W(a)) + \mu(W(a^{-1}))$, and in the same way $1 = \mu(W(b)) + \mu(W(b^{-1}))$. But these four sets are disjoint, and together they have the mean at most $1$, not $2$. So there is no mean.
:::

From four pieces one can make the group twice. This is the root of the paradox of Banach and Tarski, in which a ball becomes two.

## The table

:::pause
Fill the table for yourself, before you look: for a finite group, a compact group, a solvable infinite group and a single continuous map $T$ of a compact space to itself (with a metric and at least one point), say what can be averaged, where the mean comes from, and whether there is only one.
+++
| | What can be averaged | Where the mean comes from | Only one? |
|---|---|---|---|
| a finite group | all functions, if $\lvert G\rvert$ is not zero in the field | a sum | yes |
| a [compact group](/atom/top.haar.mean) | continuous functions | a theorem | yes |
| a [solvable infinite group](/atom/grp.amenable.solvable) | bounded functions | a choice | for $\mathbb Z$ no |
| a [continuous map of such a compact space](/atom/ana.ergodic.invariant-mean) | continuous functions, along the path of a point | a limit along chosen times | sometimes |

For $\mathbb Z$ one sees that there is more than one mean. One can choose $S = \lbrace 2, 8, 32, \dots \rbrace$ in the note on the limits, or $S = \lbrace 4, 16, 64, \dots \rbrace$. The function with the binary digits then has the mean $\frac23$ or $\frac13$.
:::

In the last row there is a wonderful case. If there is only one mean, the averages along *every* path have the same limit. A point that goes around a circle in steps of an irrational part of the round visits each arc as often as its length demands. (An arc is not a continuous function. But one can put it between two continuous functions that differ only near its ends and whose means are as near to each other as one likes.)

The first row has relatives, too. In the group algebra the sum of all elements plays the part of the average. For Hopf algebras of finite dimension there is an element of this kind, it is unique up to a factor, and [everything splits exactly if a certain number of it is not zero](/atom/ring.hopf.maschke). For the group algebra of a finite group and the sum of all elements this number is the order of the group.

::drills which-mean

:::write whole-proof proof | Averaging without a sum, from memory
A group $G$ acts on a complex space $V$ of finite dimension by matrices $\rho(g)$ whose entries are all bounded by one number. Let $M$ be a linear map from the bounded functions on $G$ to $\mathbb C$ with $M(1) = 1$ that does not change if $f(g)$ is replaced by $f(hg)$. Show without looking back that each kept subspace $W$ has a kept complement.
+++ hint
Which functions on $G$ are bounded? Choose a projection onto $W$.
+++
Let $\pi_0$ be a projection onto $W$ and $\pi_g = \rho(g)\,\pi_0\,\rho(g)^{-1}$. The entries of $\rho(g)$ and of $\rho(g)^{-1} = \rho(g^{-1})$ are bounded, so those of $\pi_g$ are, too. Let $\pi = M(\pi_g)$, entry by entry. As $M$ is linear, $A\,M(\pi_g)\,B = M(A\pi_gB)$ for fixed matrices $A$ and $B$, and $M(\pi_g)v = M(\pi_gv)$.

*$\pi$ is a projection onto $W$.* If a linear form $\ell$ is zero on $W$, then $\ell(\pi v) = M(\ell(\pi_gv)) = M(0) = 0$. As this holds for all such $\ell$, $\pi v \in W$. For $w \in W$ one has $\pi_gw = w$, so $\pi w = M(1)\,w = w$.

*$\pi$ commutes with $G$.* $\rho(h)\,\pi\,\rho(h)^{-1} = M(\rho(h)\pi_g\rho(h)^{-1}) = M(\pi_{hg}) = M(\pi_g) = \pi$.

So $\ker \pi$ is kept, and $V = W \oplus \ker \pi$.
:::

:::recall guess
For periodic sequences the averages settle down. For sequences that wait longer and longer they need not, and then a mean has to be chosen. The proof breaks where something is not bounded, as in the shears. This was your guess:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A proof by averaging uses three things: the average is linear, the average of $1$ is $1$, and it does not notice the group. If scalar products are averaged, it must also be positive for the functions that occur.
- For compact groups there is exactly one such mean for continuous functions. For infinite solvable groups there are means for bounded functions. On $\mathbb Z$ there is more than one, so one has to choose.
- Before you average, ask whether what you average stays bounded. The whole numbers have a mean, and the shears still do not split.
- A free group on two letters has no mean at all.
:::

## Problems

:::write small-or-almost-all proof | A mean for some sets
Let $\mathcal A$ be the family of all subsets of $\mathbb Z$ that are finite or whose complement is finite. Put $\mu(A) = 0$ if $A$ is finite, and $\mu(A) = 1$ if the complement of $A$ is finite.

(a) Show that the union of two sets of $\mathcal A$ is in $\mathcal A$, that $\mu(A \cup B) = \mu(A) + \mu(B)$ for disjoint $A, B \in \mathcal A$, and that $\mu(n + A) = \mu(A)$.

(b) Why is this no mean on $\mathbb Z$? Could one extend it to a mean on $\mathbb Z$ that has only the values $0$ and $1$?
+++ hint
(a) Can two disjoint sets both have a finite complement?
+++ hint
(b) Look at the even numbers.
+++
(a) If $A$ and $B$ are finite, so is $A \cup B$, and $0 = 0 + 0$. If one of them has a finite complement, so has $A \cup B$. If $A$ and $B$ are disjoint, $B$ lies in the complement of $A$. So not both have a finite complement, since then $\mathbb Z$ would be finite. So the equation is $1 = 1 + 0$. Moving a set by $n$ moves its complement, and finite sets stay finite.

(b) It says nothing about most sets, for example the even numbers, and a mean must be defined for all subsets. If a mean extends it, the even numbers and the odd ones get the same value, as they are moved to each other, and the sum of both is $1$. So the value is $\frac12$, and $0$ and $1$ are not enough.
:::

:::write bounded-powers proof | Matrices whose powers stay bounded
Let $A$ be an invertible complex matrix, and let all entries of all powers $A^n$, $n \in \mathbb Z$, be bounded by one number. Show that there is a basis of eigenvectors of $A$, and that all eigenvalues have the absolute value one. Why is it not enough that the powers $A^n$ with $n \ge 0$ are bounded, if one wants the second claim? Is the first claim still true then?
+++ hint
Which group acts, and what are its pieces?
+++ hint
For the last question look at a matrix with $\begin{pmatrix} \lambda & 1 \\ 0 & \lambda \end{pmatrix}$.
+++
The group $\mathbb Z$ acts by $\rho(n) = A^n$. It has a mean, and the action is bounded. So each kept subspace has a kept complement. As for finite groups, one splits until all pieces are irreducible. A piece contains an eigenvector of $A$, and the line of this vector is kept by all $A^n$. So the piece is this line. This gives a basis of eigenvectors.

Let $Av = \lambda v$ with $v \ne 0$. Then $A^nv = \lambda^nv$ is bounded for all $n \in \mathbb Z$. For $n \to \infty$ this gives $|\lambda| \le 1$, and for $n \to -\infty$ it gives $|\lambda| \ge 1$.

If only the powers with $n \ge 0$ are bounded, eigenvalues with $|\lambda| < 1$ are possible, for example $A = \frac12$. The first claim becomes false, too. For $A = \begin{pmatrix} \frac12 & 1 \\ 0 & \frac12 \end{pmatrix}$ the powers are $\begin{pmatrix} 2^{-n} & n\,2^{1-n} \\ 0 & 2^{-n} \end{pmatrix}$. They are bounded for $n \ge 0$, but $A$ has only one eigenvalue and only one line of eigenvectors.
:::
