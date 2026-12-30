---
id: ana.duality.alaoglu
status: draft
reading:
  - id: dev.ana.duality.alaoglu.one-question-at-a-time
    says: How to choose rows of an endless table so that every column converges, and what to do with too many columns.
  - id: dev.ana.duality.reflexive.never-quite-one
    says: For which spaces the ball of the space itself is compact in the weak sense, and what one gains.
  - id: dev.ana.duality.krein-milman.ball-without-corners
    says: Why such a ball has corners, and how this unmasks spaces that are no dual spaces.
says: |-
  Let $X$ be a real normed space, $X^*$ the space of its continuous linear functions $f : X \to \mathbb R$ with the norm $\|f\| = \sup_{\|x\| \le 1}|f(x)|$, and $B^*$ the set of all $f \in X^*$ with $\|f\| \le 1$. In the *weak-star topology* of $X^*$ one looks at finitely many vectors at a time: near to $f$ are the $g$ with $|g(x_i) - f(x_i)| < \varepsilon$ for given $x_1, \dots, x_m$.

  (a) $B^*$ is compact in the weak-star topology.

  (b) If $X$ has a countable dense subset, each sequence in $B^*$ has a subsequence $(f_k)$ for which there is an $f \in B^*$ with $f_k(x) \to f(x)$ for all $x \in X$.

  **From measurements with one common bound one can always choose some that settle down.**
needs: 'Part (a) uses that a [product of compact spaces is compact](/atom/top.compact.tychonoff), part (b) only the diagonal choice.'
techniques:
  - name: Find the space below
    says: 'To get a convergent part of a bounded sequence of functions or measures, write them as measurements of some space $X$. Bounded functions measure the integrable ones, measures measure the continuous ones.'
  - name: Take the limit first, and ask what it is later
    says: 'Compactness gives a limit $f$ in $X^*$. Which properties pass to it? Those that can be tested on one vector at a time: equations, and inequalities with $\le$.'
  - name: Look for what gets lost
    says: 'Norms can become smaller, products do not converge, and mass can run away. If the limit must not be $0$, find one $x$ with $f_k(x) \ge \delta > 0$ for all $k$.'
  - name: Best plans
    says: 'To minimise $\|f\|$ under conditions $f(x_i) = c_i$, take a sequence whose norms tend to the infimum. The limit still satisfies the conditions, and its norm is not larger.'
neighbours:
  weaker:
    items:
      - atom: prob.limits.helly
        name: Helly’s selection theorem
        says: 'Every sequence of distribution functions has a part that converges at all points where the limit is continuous. It is proved by the same diagonal choice.'
      - atom: ana.hilbert.weak
        name: Weak limits in a Hilbert space
        says: 'A Hilbert space measures itself. So every bounded sequence has a part that converges weakly.'
  same:
    items:
      - atom: top.compact.tychonoff
        name: Tychonoff’s theorem
        says: 'The source of part (a). The ball $B^*$ is a closed part of a product of intervals, one for each vector.'
  elsewhere:
    items:
      - atom: ana.duality.reflexive
        name: Reflexive spaces
        how: used there
        says: 'The unit ball of $X$ itself is weakly compact exactly if $X$ is the dual of its dual, in the natural way.'
      - atom: ana.duality.krein-milman
        name: Krein and Milman
        how: together
        says: 'A compact convex set has corners. So the unit ball of every dual space other than $\{0\}$ has corners.'
      - atom: ana.duality.banach-limit
        name: Banach limits
        how: another way to them
        says: 'A limit of the averages over $n$ terms, in the weak-star sense, is a Banach limit.'
  confused:
    items:
      - name: Every sequence has a convergent part
        says: 'This is part (b), and it needs a countable dense set in $X$. On the space of all bounded sequences the measurements $x \mapsto x_n$ have no such part.'
      - name: The unit ball of $X^*$ is compact
        says: 'Not for the norm, if $X$ has infinite dimension. The compactness is bought with a weaker notion of nearness.'
      - name: The unit ball of $X$ is compact
        says: 'Only if $X$ is reflexive, and then for the weak topology. In $c_0$ the vectors $(1, \dots, 1, 0, 0, \dots)$ have no weakly convergent part.'
---

## The same theorem in four spaces

:::note
![flat]
*Growing ever flatter.* Functions with area $1$ on longer and longer intervals. Against each fixed function that tends to $0$ far away their reports go to $0$. The mass is lost.
:::

What does the theorem say in a space that one knows? One has to know what the measurements of $X$ look like.

| space $X$ | its measurements | what part (b) says |
| --- | --- | --- |
| a separable Hilbert space | its own vectors | every bounded sequence has a weakly convergent part |
| $c_0$ | sequences with $\sum\lvert y_n\rvert < \infty$ | from vectors with $\sum\lvert y_n\rvert \le 1$ one can choose a part that converges at each place |
| integrable functions on $[0, 1]$ | bounded measurable functions | if $\lvert w_n\rvert \le 1$, then for a subsequence $\int w_{n_k}g \to \int wg$ for every integrable $g$ |
| continuous functions on $[0, 1]$ | signed measures | every sequence of probability measures on $[0, 1]$ has a part that converges against every continuous function |

In the first line *separable* means that there is a countable dense set. In fact the claim holds in every Hilbert space, since a sequence lives in a separable part.

In the third line take the walls with ever finer stripes, black $-1$ and white $1$. The limit is $w = 0$. In the last line take the mass $1$ at the point $\frac1n$. The limit is the mass $1$ at $0$.

::drills spaces

## The move it allows

**Take a limit where there seems to be none.** A bounded sequence of functions, plans or measures need not come near to anything. But a part of it converges, if one asks only for the results of measurements. Then the work begins: to show that the limit is what one was looking for.

## The proof, line by line

Lines 1 to 5 are part (a), lines 6 and 7 are part (b). Take a condition away, and say which line falls first.

::bench ana.duality.alaoglu

## What it does not say

- *That $\|f_k - f\| \to 0$.* It is about each vector separately.
- *That $\|f_k\| \to \|f\|$.* Only $\|f\| \le \liminf\|f_k\|$ is true. The limit can be $0$.
- *That the ball of every space is weakly compact.* It must be the ball of a dual space, and the measurements are the vectors of the space below.

:::write metric proof | When sequences are enough
Let $x_1, x_2, \dots$ be dense in the unit ball of $X$. For $f, g \in B^*$ let $d(f, g) = \sum_i2^{-i}|f(x_i) - g(x_i)|$. Show that $d$ is a distance and that $d(f_k, f) \to 0$ exactly if $f_k(x) \to f(x)$ for all $x$ in $X$.
+++ hint
For one direction cut the sum after finitely many terms. For the other go first from the $x_i$ to the whole unit ball.
+++
Every term is at most $2 \cdot 2^{-i}$, so the sum converges. If $d(f, g) = 0$, then $f$ and $g$ agree at all $x_i$, by continuity on the unit ball, and so everywhere. Symmetry and the triangle inequality hold for each term.

Let $f_k(x) \to f(x)$ for all $x$, and let $\varepsilon > 0$. Choose $m$ with $\sum_{i > m}2 \cdot 2^{-i} < \varepsilon$. The first $m$ terms tend to $0$, so $d(f_k, f) < 2\varepsilon$ for large $k$.

Let $d(f_k, f) \to 0$. Then $f_k(x_i) \to f(x_i)$ for each $i$. For $\|x\| \le 1$ and $\varepsilon > 0$ choose $i$ with $\|x - x_i\| \le \varepsilon$. Then $|f_k(x) - f(x)| \le 2\varepsilon + |f_k(x_i) - f(x_i)| < 3\varepsilon$ for large $k$. For other $x$ take a multiple.
:::

::drills limits

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write universal proof | Every normed space consists of functions
Let $X$ be a real normed space. Show that there are a compact Hausdorff space $K$ and a linear map $X \to C(K)$, $x \mapsto \hat x$, with $\max_K|\hat x| = \|x\|$ for every $x$. Here $C(K)$ is the space of the continuous real functions on $K$.
+++ hint
What is the most natural compact space that belongs to $X$? What does a vector do with a measurement?
+++
Let $K = B^*$ with the weak-star topology, and $\hat x(f) = f(x)$. $K$ is compact by the theorem. It is a Hausdorff space: if $f \ne g$, they differ at some $x$, and there they can be separated by an inequality for the value at $x$. The function $\hat x$ is continuous, for that is how the topology is made. The map $x \mapsto \hat x$ is linear. And $\max_{f \in B^*}|f(x)| = \|x\|$, [since some measurement of norm at most $1$ shows the full length](/atom/ana.operators.dual-norm).

So all normed spaces are spaces of continuous functions with the maximum as length. The difficulty has not gone away. It now lies in the question which functions belong to the space.
:::

:::write averages proof | Banach limits from averages
On the space $\ell^\infty$ of the bounded real sequences let $A_n(x) = \frac1n(x_1 + \dots + x_n)$. By part (a) there is an $L$ in $B^*$ such that every weak-star neighbourhood of $L$ contains $A_n$ for infinitely many $n$. Show that $L$ is linear, that $L(x) \ge 0$ if all $x_n \ge 0$, that $L(1, 1, 1, \dots) = 1$, and that $L$ does not change if the first term of a sequence is dropped.
+++ hint
Each claim concerns the values at one or two vectors. How much does $A_n$ change if one drops the first term?
+++
Linearity is part of $L \in B^*$. For a given $x$ and $\varepsilon > 0$ there are infinitely many $n$ with $|A_n(x) - L(x)| < \varepsilon$. If all $x_n \ge 0$, then $L(x) > -\varepsilon$ for every $\varepsilon$, so $L(x) \ge 0$. For the constant sequence all $A_n$ are $1$, so $L$ is $1$.

Let $Sx = (x_2, x_3, \dots)$. Then $A_n(Sx) - A_n(x) = \frac1n(x_{n + 1} - x_1)$, and this is at most $\frac2n\sup|x_i|$ in size. There are infinitely many $n$ for which $A_n$ is within $\varepsilon$ of $L$ both at $x$ and at $Sx$. For large ones among them $|L(Sx) - L(x)| \le 3\varepsilon$. As $\varepsilon$ was arbitrary, $L(Sx) = L(x)$.

The reason why there is such an $L$: otherwise every point of $B^*$ would have a neighbourhood that contains $A_n$ for only finitely many $n$. Finitely many of these cover $B^*$, and then there would be only finitely many $n$.
:::

:::write moving proof | Both sides move
Let $f_k \to f$ in the weak-star sense in $B^*$. Show that $f_k(x_k) \to f(x)$ if $\|x_k - x\| \to 0$. Find an example in which $x_k \to x$ only weakly and this fails.
+++ hint
Put $f_k(x)$ in between. For the example take a Hilbert space.
+++
$|f_k(x_k) - f(x)| \le |f_k(x_k - x)| + |f_k(x) - f(x)| \le \|x_k - x\| + |f_k(x) - f(x)| \to 0$.

In $\ell^2$ let $x_k = e_k$ and let $f_k$ be the scalar product with $e_k$. Both tend to $0$ weakly, and $f_k(x_k) = 1$. In a product one of the two factors has to converge in norm.
:::
