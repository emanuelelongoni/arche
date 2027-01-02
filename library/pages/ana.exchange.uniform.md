---
id: ana.exchange.uniform
status: draft
reading:
  - id: dev.ana.exchange.limits.syrup-and-water
    says: Two limits one after the other, and when their order does not matter.
  - id: dev.ana.exchange.derivative.stairs-and-diagonal
    says: Stairs that come near to a diagonal, and what this says about lengths, areas and slopes.
says: |-
  Let $f_1, f_2, \dots$ and $f$ be maps from a set $S$ to the real numbers, or to another space with a distance.

  They converge **pointwise** to $f$ if at each place $s$ of $S$ the values $f_n(s)$ tend to $f(s)$. For each $\varepsilon > 0$ each place has its own number $N$: from $n = N$ on, the error at $s$ is less than $\varepsilon$.

  They converge **uniformly** to $f$ if for each $\varepsilon > 0$ *one* number $N$ serves for all places.
needs: 'What it means that a sequence of numbers tends to a limit. The *error* of $f_n$ at the place $s$ is the distance between $f_n(s)$ and $f(s)$, for real numbers $|f_n(s) - f(s)|$. Parts of the page speak of *continuous* functions: $f$ is continuous at $a$ if for each $\varepsilon > 0$ all $x$ near enough to $a$ have $|f(x) - f(a)| < \varepsilon$.'
techniques:
  - name: Look for the worst place
    says: 'For a fixed $n$ find a number $d_n$ that no error of $f_n$ exceeds, at whatever place. If $d_n \to 0$, the convergence is uniform. The bound must not contain the place.'
  - atom: ana.exchange.along-sequences
    name: Walk along with the trouble
    says: 'To show that the convergence is not uniform, name for each $n$ a place $s_n$ where the error does not become small. For $x^n$ on $0 \le x \le 1$ take the place where $x^n = \frac12$.'
  - atom: ana.exchange.continuous.proof
    name: Go by way of one of the maps
    says: 'From $f(x)$ to $f_n(x)$, from there to $f_n(a)$, and back to $f(a)$. The first and the last step are small at all places if $n$ is large. In the middle one uses what is known about the single map $f_n$.'
  - atom: ana.exchange.majorant
    name: Put a series of numbers above it
    says: 'Let the $u_k$ be real functions. If $|u_k(s)| \le M_k$ at all places, and $M_1 + M_2 + \cdots$ has a finite sum, then the sums $u_1 + \dots + u_n$ converge uniformly. What is still missing after $n$ terms is at most $M_{n + 1} + M_{n + 2} + \cdots$, at every place.'
neighbours:
  same:
    items:
      - atom: ana.exchange.bounded-functions
        name: Convergence for one distance
        says: 'Let $S$ be not empty, and let the distance of two maps be the least upper bound of their distances at all places. Uniform convergence means that the distance from $f_n$ to $f$ tends to $0$. For arbitrary maps this distance can be $\infty$ (for the first few $n$ this does no harm). For bounded maps it is always a number, and then each map is a single point in a space of maps.'
      - atom: ana.exchange.along-sequences
        name: Pointwise, also for those who walk
        says: 'For every sequence of places $s_1, s_2, \dots$ the error of $f_n$ at $s_n$ tends to $0$.'
  stronger:
    items:
      - name: Uniform convergence near each point
        says: 'Around each point there is a small ball on which the convergence is uniform. For functions on the line this is so exactly if it is uniform on each bounded interval. It is enough for the limit of continuous functions to be continuous. The wave above converges in this way. What is lost: one number for all places at once.'
      - name: Pointwise convergence
        says: 'Each place for itself. What is lost: the limit of continuous functions can jump. If $S$ is finite, it is the same as uniform convergence: of finitely many numbers $N$ take the largest. (If $S$ is empty, every $N$ serves.)'
  weaker:
    items:
      - atom: ana.exchange.majorant
        name: A series under a series of numbers
        says: 'If the terms are real functions $u_k$ with $|u_k(s)| \le M_k$ at all places, and $M_1 + M_2 + \cdots$ has a finite sum, the partial sums converge uniformly. Not conversely: let $S$ be not empty and $u_k$ the constant $\frac{(-1)^k}k$. The partial sums converge uniformly, since nothing depends on the place, and $1 + \frac12 + \frac13 + \cdots$ is infinite.'
  elsewhere:
    items:
      - atom: ana.cont.uniform
        name: Uniform continuity
        how: the same exchange of “for each” and “there is one”
        says: 'A function is continuous if for each $\varepsilon$ each point has its own $\delta$. It is uniformly continuous if for each $\varepsilon$ one $\delta$ serves for all points. On a closed bounded interval the first implies the second.'
  confused:
    items:
      - atom: ana.exchange.false-continuous-limit
        name: Pointwise convergence to a continuous function
        says: 'A uniform limit of continuous functions is continuous. The converse is false: the humps above are continuous and tend to $0$ at each place, but not uniformly.'
      - atom: ana.exchange.eg-corner
        name: Convergence of the slopes
        says: 'Uniform convergence says nothing about slopes. The functions $\sqrt{x^2 + \frac1{n^2}}$ tend uniformly to $|x|$ and have slopes everywhere. The limit has none at $0$.'
  next:
    items:
      - atom: ana.exchange.limits
        name: Exchanging two limits
        says: 'Let real functions $f_n \to f$ converge uniformly on a set $D$ of numbers, let $a$ have points of $D$ as near to it as one likes, and let each $f_n$ have a limit for $x \to a$. Then one may take the two limits in either order. For other targets one asks that the space be complete.'
      - atom: ana.exchange.derivative
        name: Differentiating a limit
        says: 'Let the $f_n$ be real functions with a derivative everywhere on a bounded interval that has more than one point. If the *derivatives* converge uniformly, and the functions converge at one point, then the functions converge, the limit has a derivative, and it is the limit of the derivatives.'
      - atom: ana.contract.arzela-ascoli
        name: The theorem of Arzelà and Ascoli
        says: 'When does a sequence of functions have a subsequence that converges uniformly?'
---

## When is the sea calm?

:::note
![wave]
*Three moments.* The dot marks one place. The wave has not come yet, it is there, it has passed.
:::

A single wave runs along an endless coast. Wherever you stand, it comes once and passes, and then the water in front of you is calm and stays calm. Whoever you ask on this coast says at last: the sea is calm here, for good.

So the sea becomes calm at each place. Is there a moment from which on the *sea* is calm? No. At every moment there is a wave somewhere, as high as at the beginning.

Both answers are right, and they differ only in the order of the words. *For each place there is a moment* from which on it is calm. But *there is no moment* that serves *for all places*. If you walk on, you may even walk with the wave, and for you the sea never becomes calm.

Let $f_n(s)$ be the height of the water at the place $s$ at the moment $n$, for instance $1 - (s - n)^2$ where this is positive, and $0$ elsewhere. These functions are continuous. Then $f_n \to 0$ pointwise, and not uniformly. In the table “$0$ to $1$” means $0 \le x \le 1$, and $d_n$ is the least number that no error of $f_n$ exceeds, or $\infty$ if there is none. The convergence is uniform exactly if $d_n \to 0$.

| $f_n(x)$ | for | the limit | $d_n$ | uniform? |
| --- | --- | --- | --- | --- |
| $x$, cut off after $n$ decimals | $x \ge 0$ | $x$ | $10^{-n}$ | yes |
| $x^n$ | $0$ to $\tfrac12$ | $0$ | $2^{-n}$ | yes |
| $x^n$ | $0$ to $1$ | $0$, and $1$ at $x = 1$ | $1$ | no |
| $\tfrac xn$ | $0$ to $1$ | $0$ | $\tfrac1n$ | yes |
| $\tfrac xn$ | all $x$ | $0$ | $\infty$ | no |
| $\tfrac{2nx}{1 + n^2x^2}$ | $0$ to $1$ | $0$ | $1$ | no |

:::note
![humps]
*The humps of the last line.* They keep their height and move towards $0$. At $0$ itself the value is always $0$.
:::

The same formula can stand in a line with “yes” and in one with “no”. It is a question about the maps *and* the set of places. And the last line shows that the coast need not be endless. The hump has its top at $x = \frac1n$, and there the value is $\frac{2}{1 + 1} = 1$. A fixed $x > 0$ is left behind by it: there the value is less than $\frac2{nx}$.

::drills worst

## The move it allows

:::note
![powers-strip]
*The powers $x^2, x^4, \dots, x^{64}$.* However late the curve, it leaves the green strip before it reaches $1$.
:::

The functions $x^n$ are continuous on the interval from $0$ to $1$. Their limit is not: it is $0$, and at the end it jumps to $1$. When does such a thing not happen?

Let all $f_n$ be continuous at $a$, and let $f_n \to f$ *uniformly*. We want to show that $f(x)$ is near $f(a)$ if $x$ is near $a$. About $f$ we know nothing. But we know something about each $f_n$. So we make a detour:

$$\begin{aligned}
|f(x) - f(a)| &\le |f(x) - f_n(x)| \\
&\quad + |f_n(x) - f_n(a)| \\
&\quad + |f_n(a) - f(a)| .
\end{aligned}$$

First choose $n$ so large that all errors of $f_n$ are less than $\frac\varepsilon3$. Then the first and the last term are small, *whatever $x$ is*. This $n$ is now fixed. Since $f_n$ is continuous at $a$, the middle term is less than $\frac\varepsilon3$ for all $x$ near $a$. Together this is less than $\varepsilon$.

This is the move: **put one late $f_n$ in the place of $f$, at all places at once, and only then let the place move**. The number $n$ is chosen first, and $x$ still moves. A number $N$ that depends on $x$ would be of no use here.

Read backwards, the result saves a calculation. The limit of $x^n$ on the interval from $0$ to $1$ jumps. So the convergence is not uniform.

The same move works for areas. If the functions are continuous on the interval from $a$ to $b$, ends included, with the length $\ell = b - a$, and no error of $f_n$ exceeds $d$, then the areas under $f_n$ and $f$ differ by at most $d \cdot \ell$. For slopes it fails.

:::note
![corner-strip]
*Near everywhere, and still another direction.* The curve stays in a narrow strip above the corner. At the corner its slope is $0$, a little farther to the right it is nearly $1$.
:::

:::pause
On the coast each $f_n$ is continuous, and so is the limit, which is $0$ everywhere. The convergence is not uniform. Does this contradict what we have shown?
+++
No. We have shown that a uniform limit of continuous functions is continuous. We have not shown that the convergence must be uniform if the limit is continuous, and the wave shows that it need not be.
:::

::drills detour

## Why this is the right definition

:::write right-one line
On the coast everybody who stands still sees the sea become calm. Somebody who walks may see something else. What would you ask of maps $f_n \to f$, so that also those who walk are content? Guess in one line.
:::

Let somebody be at the place $s_n$ at the moment $n$. They may walk or jump as they like. What they see is the error of $f_n$ at $s_n$. If $f_n \to f$ uniformly, it tends to $0$: it is less than $\varepsilon$ from $N$ on, wherever they are.

Conversely, suppose that the convergence is not uniform. Then there is an $\varepsilon > 0$ for which no $N$ serves. So for infinitely many $n$ there is a place where the error of $f_n$ is at least $\varepsilon$. Whoever is there at each of these moments sees errors that do not tend to $0$. So **uniform means: pointwise, also for those who walk**.

This walker jumps to and fro. What about people who really arrive somewhere? On an endless coast they are too few: whoever arrives at a place finds the sea calm in the end. On a closed bounded interval they are enough, and they need only compare what they see with the value at the place where they arrive.

:::claim arrive | It is enough to ask those who arrive
Let $X$ be a closed bounded interval, or any other compact metric space. Let $f_1, f_2, \dots$ and $f$ be functions $X \to \mathbb R$; none of them need be continuous. The following are equivalent.

(a) $f$ is continuous, and $f_n \to f$ uniformly.

(b) Whenever points $x_n$ of $X$ tend to a point $x$ of $X$, then $f_n(x_n) \to f(x)$.
+++
Compact means here: each sequence of points of $X$ has a subsequence that tends to a point of $X$.

*From (a) to (b).* We have $|f_n(x_n) - f(x)| \le |f_n(x_n) - f(x_n)| + |f(x_n) - f(x)|$. The first term tends to $0$ since the convergence is uniform, the second since $f$ is continuous.

*A remark on (b).* It also holds for walkers who are seen only now and then: if $n_1 < n_2 < \cdots$ and points $y_k$ tend to $x$, then $f_{n_k}(y_k) \to f(x)$. For put $x_n = y_k$ if $n = n_k$, and $x_n = x$ for all other $n$. Then $x_n \to x$, and (b) applies.

*From (b): $f$ is continuous.* Let $y_k \to x$. Someone who stands still at $y_k$ sees $f_n(y_k) \to f(y_k)$. So we can choose $n_1 < n_2 < \cdots$ one after the other with $|f_{n_k}(y_k) - f(y_k)| < \frac1k$. By the remark $f_{n_k}(y_k) \to f(x)$. Hence $f(y_k) \to f(x)$.

*From (b): the convergence is uniform.* If not, there are $\varepsilon > 0$, numbers $n_1 < n_2 < \cdots$ and points $y_k$ with $|f_{n_k}(y_k) - f(y_k)| \ge \varepsilon$ for all $k$. As $X$ is compact, we may pass to a subsequence and assume that $y_k$ tends to a point $x$. By the remark $f_{n_k}(y_k) \to f(x)$, and since $f$ is continuous, $f(y_k) \to f(x)$. So the difference tends to $0$, a contradiction.
:::

:::recall right-one
This was your guess.
:::

Now change the words.

| What if one had said … | What one gets |
| --- | --- |
| “for each $\varepsilon$ and each place there is an $N$” | too little: pointwise convergence, and the wave is allowed |
| “there is one $N$ that serves for all places and all $\varepsilon$” | too much: from $N$ on, $f_n$ is equal to $f$ |
| “for each $\varepsilon$ there are infinitely many $n$ such that all errors of $f_n$ are less than $\varepsilon$” | too little: some subsequence converges uniformly, but the whole sequence need not. Let $f_n$ be $0$ everywhere for even $n$ and $1$ everywhere for odd $n$, and $f = 0$ (with at least one place). |
| “for each $\varepsilon$ there is an $N$ such that $f_n$ and $f_m$ differ by less than $\varepsilon$ at all places, for all $n, m \ge N$” | for real functions the same, and one need not know the limit: there is exactly one $f$ with $f_n \to f$ uniformly |
| “uniformly on each bounded interval”, for functions on the line | less: $\tfrac xn$ is allowed, and so is the wave. If the $f_n$ are continuous, it is still enough for the limit to be continuous. |

::drills words

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write sinking proof | A sea that only sinks
Let $f_1, f_2, \dots$ be continuous functions on the interval from $0$ to $1$ with $f_1(x) \ge f_2(x) \ge \cdots$ and $f_n(x) \to 0$ for each $x$. Show that they converge uniformly to $0$. Which of the conditions does the hump lack? And why is this false for the interval without its end $1$?
+++ hint
Suppose that for each $n$ there is a place $x_n$ with $f_n(x_n) \ge \varepsilon$. A subsequence of these places tends to some $x$. What do you know about $f_m(x_n)$ for $n \ge m$?
+++
Since the values sink to $0$, all $f_n$ are $\ge 0$. Suppose the convergence is not uniform. Then there is $\varepsilon > 0$ such that for infinitely many $n$ some value of $f_n$ is at least $\varepsilon$. Since the functions sink, this is so for all $n$. Choose $x_n$ with $f_n(x_n) \ge \varepsilon$. A subsequence of the $x_n$ tends to a point $x$ of the interval.

Fix $m$. For $n \ge m$ we have $f_m(x_n) \ge f_n(x_n) \ge \varepsilon$. Along the subsequence $x_n \to x$, and $f_m$ is continuous. So $f_m(x) \ge \varepsilon$. This holds for every $m$, against $f_m(x) \to 0$.

The humps do not sink: at a small $x$ the value first rises, until the hump arrives. For $0 \le x < 1$ take $x^n$. These functions are continuous and sink to $0$ at each place, but near $1$ there are always values above $\frac12$. The places $x_n$ tend to $1$, which is missing.
:::

:::write polynomials proof | Polynomials that settle on the whole line
Let $p_1, p_2, \dots$ be polynomials with real coefficients that converge uniformly to $f$ *on the whole line*. Show that $f$ is a polynomial. What can you say about the $p_n$?
+++ hint
How far apart can two polynomials be if their difference is bounded on the whole line?
+++
There is $N$ such that for $n \ge N$ all errors of $p_n$ are less than $1$. So $|p_n(x) - p_N(x)| < 2$ for all $x$. The difference is a polynomial, and it is bounded on the whole line. A polynomial that is not constant is unbounded there. So $p_n = p_N + c_n$ with a number $c_n$, for all $n \ge N$.

At $x = 0$ we see that $c_n = p_n(0) - p_N(0)$ tends to $c = f(0) - p_N(0)$. So $f = p_N + c$. From some $n$ on, the polynomials differ only in their constant term.

On a bounded interval nothing like this is true: there the polynomials $1 + x + \frac{x^2}2 + \dots + \frac{x^n}{n!}$ converge uniformly to $e^x$.
:::
