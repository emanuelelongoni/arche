---
id: dev.ana.contract.sup-norm.right-for-every-weight
title: Why is uniform convergence the right notion?
status: draft
commission: the reading "why-uniform-convergence-right-notion" of the inquiry "function-limits" in docs/proposals/levels
checks: dev.ana.contract.sup-norm.right-for-every-weight/checks/
mathematics: dev.ana.contract.sup-norm.right-for-every-weight/mathematics.yaml
assumes: []
raised: 2026-12-28
mathematics-changed: yes
---

A kitchen scale gets an update every year. Its makers promise that every weight up to one kilogram will be shown exactly from some year on, and then for ever. They keep the promise.

A cook tests the scale every year with the same old weight of brass. The brass wears off a little. In the year $n$ it weighs $500 + \frac{100}n$ grams: $600$ in the first year, $550$ in the second, and as time goes on hardly more than $500$. And every single year the scale shows exactly $100$ grams too much.

Nobody has lied. In the year $n$ the scale makes [a mistake in one small place][^tent] only, between $500$ and $500 + \frac{200}n$ grams, and the worst of it is $100$ grams, at $500 + \frac{100}n$. Take any weight you like, and keep it. If it is heavier than $500$ grams, then after some years the mistake has moved past it, closer to $500$. If it is not, the mistake never touches it. So each weight is shown exactly from some year on. But the brass changes as well, and it is always just where the mistake is.

[^tent]: ![tent]
  How much too much the scale shows, in the years $1$, $2$ and $5$. The mistake becomes narrow, and it does not become low.

:::write guess line
What should the makers have promised, so that the cook can rely on the scale? Guess, in one sentence and without technical words.
:::

## A promise for things that move

Let $f_n(x)$ be what the scale shows in the year $n$ if the weight is $x$, and let $f(x)$ be what it ought to show. Here $f(x) = x$, but we shall want other functions soon. The makers have promised that for each $x$ there is a year from which on $f_n(x) = f(x)$. We keep only a part of this: that $f_n(x) \to f(x)$ for each $x$. This is called convergence *at each point*, and from now on it is what we mean by the makers' promise. The cook needs something else:

$$\text{whenever } x_n \to x, \text{ then } f_n(x_n) \to f(x) .$$

One hardly ever has a number exactly. A weight wears off, a length is measured better and better, a solution is calculated with more and more digits. If one puts better and better values $x_n$ into better and better functions $f_n$, one would like to come close to $f(x)$. Whoever uses a function works like the cook.

There is a promise that is enough. Let $M_n$ be the greatest mistake of the year $n$, taken over all weights, or more exactly the least number that no mistake $|f_n(x) - f(x)|$ exceeds. (If the mistakes of a year have no bound, there is no such number for this year. When we write $M_n \to 0$, we also mean that there is one from some year on.) If $M_n \to 0$, the functions converge *uniformly*: [one bound for all the weights][^syrup]. Suppose this, and suppose that $f$ is continuous. Then

$$\begin{aligned}|f_n(x_n) - f(x)| &\le |f_n(x_n) - f(x_n)| + |f(x_n) - f(x)| \\ &\le M_n + |f(x_n) - f(x)| .\end{aligned}$$

The first part goes to $0$, wherever $x_n$ may be in the year $n$, and the second does because $f$ is continuous. So the cook is served.

[^syrup]: For the difference between the two promises there is also the example of [a glass of syrup](/read/dev.ana.exchange.limits.syrup-and-water) that is filled up with water.

How fast must a weight wear off, and from how much, so that the mistake does not go to $0$? Choose a weight of your own, and let the years pass.

::live ana-functions/updates

::drills moving

## Has the cook asked for too much?

The new promise is stronger than the old one. Perhaps it is stronger than necessary, and the cook could be served with less. This is not so.

*Let $f_1, f_2, \dots$ and $f$ be functions on a closed bounded interval $[a, b]$, continuous or not. Then the following two are the same: that $f_n(x_n) \to f(x)$ whenever $x_n \to x$, and that $f$ is continuous and the $f_n$ converge to $f$ uniformly.*

We have just seen that the second gives the first. Now suppose the first, for all sequences in $[a, b]$ that converge.

A weight may also stay as it is. With $x_n = x$ for all $n$ the assumption says that $f_n(x) \to f(x)$, so convergence at each point is contained in it. (That the scale is *exact* from some year on is not. With $f_n(x) = x + \frac1n$ every cook is served, and no weight is ever shown exactly.)

*The function $f$ is continuous.* Let $y_k \to x$. We want $f(y_k) \to f(x)$, and we only know something about the $f_n$. But at the single point $y_k$ the numbers $f_n(y_k)$ come close to $f(y_k)$. So one can choose years $n_1 < n_2 < n_3 < \cdots$ with $|f_{n_k}(y_k) - f(y_k)| < \frac1k$. Now make a weight out of all this: in the year $n_k$ it is $y_k$, and in all other years it is $x$. This sequence converges to $x$. So $f_{n_k}(y_k) \to f(x)$, and $f(y_k)$ is always closer to that than $\frac1k$. Hence $f(y_k) \to f(x)$.

This is a little surprise. The $f_n$ may jump as they like, and still their limit cannot.

*The convergence is uniform.* Suppose it is not. Then there is some $\varepsilon > 0$ such that in infinitely many years a weight is shown wrongly by at least $\varepsilon$. Take such a bad weight $z_n$ in each of these years. The bad weights need not converge. But they lie in $[a, b]$, and so [some of them, in infinitely many years, converge to a weight $z$ in $[a, b]$][^gather]. In the remaining years put $z$ itself. The assumption gives $f_n(z_n) \to f(z)$ along the chosen years, and $f(z_n) \to f(z)$ because $f$ is continuous. So $f_n(z_n) - f(z_n) \to 0$ along these years. But it was always at least $\varepsilon$ in size.

[^gather]: Every sequence in a closed bounded interval has a subsequence that converges to a point of the interval. It is one of [the six ways to say that the line has no gaps](/read/dev.ana.line.equivalent-forms.six-promises).

:::pause
Where was it used that the interval is closed? Look for functions on $(0, 1]$, the interval without its left end, that serve every cook and do not converge uniformly.
+++
It was used in one place: the bad weights must gather at a point *of the interval*. Let the mistake of the year $n$ be [a tent of height $1$ over the interval from $0$ to $\frac2n$][^runaway]. If $x_n \to x$ with $x$ in $(0, 1]$, then $x > 0$, so from some year on the tent lies to the left of all the $x_n$, and the mistakes are $0$. Every cook is served. But the greatest mistake is $1$ in every year. The bad weights gather at $0$, and there is no weight $0$.
:::

[^runaway]: ![runaway]
  Tents that run to the missing end. No sequence that converges in $(0, 1]$ can follow them.

So on a closed bounded interval uniform convergence, with a continuous limit, is not one of several good notions. It *is* the cook's wish, written with one number for each year.

## Functions as points

What one gets in return is a distance. For two continuous functions $f$ and $g$ on $[a, b]$ let

$$\|f - g\| = \max_{a \le x \le b} |f(x) - g(x)| .$$

The greatest value exists, since $|f - g|$ is [continuous on a closed bounded interval](/read/dev.ana.cont.extreme.fastest-kilometre). It is $0$ only if the functions are equal, and $\|f - h\| \le \|f - g\| + \|g - h\|$, since this holds at each point. So a function has become a point in a space, and to be closer to $f$ than $\frac1{10}$ means to [stay inside a band][^band] around its graph. That the $f_n$ converge uniformly to $f$ now simply means that the distance $\|f_n - f\|$ goes to $0$.

[^band]: ![band]
  All continuous functions whose graph stays in the band are close to the green one. The red one is not, because of one narrow peak.

:::atom ana.contract.sup-norm | Nothing is missing among the continuous functions
Suppose that $f_1, f_2, \dots$ are continuous on a closed bounded interval, and that they come close to one another: for every $\varepsilon > 0$ there is $N$ with $\|f_k - f_m\| \le \varepsilon$ for all $k, m \ge N$. Then there is a continuous function to which they converge uniformly. The same holds on every compact metric space that is not empty.
:::

[The proof](/atom/ana.contract.sup-norm) looks at one point first. There the numbers $f_k(x)$ come close to one another and have a limit $f(x)$. Let $m$ go to infinity in $|f_k(x) - f_m(x)| \le \varepsilon$, and one gets $|f_k(x) - f(x)| \le \varepsilon$ for all $k \ge N$, with the same $N$ for all $x$. So $f$ is at most $\varepsilon$ away from the *single* function $f_N$, and this one is continuous. If $y$ is close enough to $x$, then $f_N(y)$ is closer to $f_N(x)$ than $\varepsilon$, and $f(y)$ is closer to $f(x)$ than $3\varepsilon$.

This is why one can look for unknown functions as one looks for unknown numbers, by coming closer and closer. [Solutions of laws of change](/read/dev.ana.contract.picard.one-future) are found in this space. Other things survive too: if the $f_n$ converge uniformly, [so do their integrals](/read/dev.ana.exchange.derivative.stairs-and-diagonal), though not their slopes.

::drills gap

## When the weaker promise is enough

The makers have heard the cook's complaint, and they do not want to promise a common bound. They keep to convergence at each point and add two things. The mistake will always be a continuous function of the weight. And *no update makes any weight worse*: the mistake at each weight stays the same or becomes smaller, from year to year. Is this enough?

:::pause
Which of the two did the scale of the story break?
+++
The second. In the year $1$ a weight of $510$ grams is shown $10$ grams too heavy, in the year $5$ it is $50$ grams, in the year $10$ the full $100$ grams. Only then does the mistake become smaller, and from the year $20$ on it is $0$. The tent has to pass over the weight.
:::

This time it is enough. So write $e_n(x) = |f_n(x) - f(x)|$ for the mistakes and forget the scale.

:::atom top.compact.dini | Dini's theorem
Let $e_1 \ge e_2 \ge e_3 \ge \cdots$ be continuous functions on a closed bounded interval with $e_n(x) \to 0$ for each $x$. Then the greatest value of $e_n$ goes to $0$. The same holds on every compact space that is not empty.
:::

*Follow the worst weight.* This is a proof for the interval. Let $x_n$ be a weight with the greatest mistake $M_n$ in the year $n$. The numbers $M_n$ never grow, so they tend to a number $M \ge 0$, and $M_n \ge M$. Some of the $x_n$, in infinitely many years, converge to a weight $x$. Now stop at a fixed year $m$. For each later year $n$ among these,

$$e_m(x_n) \;\ge\; e_n(x_n) \;=\; M_n \;\ge\; M ,$$

because the mistakes never grow. Let $n$ go to infinity. As $e_m$ is continuous, $e_m(x) \ge M$. This holds for every year $m$. But at the single weight $x$ the mistakes go to $0$. So $M = 0$. (The proof works in every space that is not empty and in which each sequence has a subsequence that converges. There are compact spaces in which this is false. For them there is the second proof.)

*Collect the good weights.* Let $\varepsilon > 0$, and call a weight good in the year $n$ if $e_n(x) < \varepsilon$. A weight that is good stays good. Since $e_n$ is continuous, with each good weight those close by are good as well, so the good weights form an open set $U_n$, and $U_1 \subseteq U_2 \subseteq \cdots$. Each weight is good some time, so these sets cover the interval. On a closed bounded interval [finitely many of them are enough](/read/dev.ana.line.equivalent-forms.six-promises). But the sets grow, so the largest of the finitely many contains the others. In that year all weights are good. Nothing else was used of the interval than that finitely many of the open sets are enough, and this is what *compact* means.

::proofs worst-or-good

Each point has a waiting time of its own: the step from which on the mistake there stays below, say, one tenth. That the mistakes go to $0$ uniformly means that the waiting times have a common bound, for one tenth and for every other tolerance. Pull the point along the interval, and look for the longest waiting time.

::live ana-functions/waiting

::drills promises

## Climbing to a corner

Dini's theorem gives uniform convergence without any calculation of mistakes. Here is a case where one is glad of it. Let $r_0(x) = 0$ and

$$r_{n+1}(x) = r_n(x) + \tfrac12\bigl(x^2 - r_n(x)^2\bigr) \qquad\text{for } -1 \le x \le 1 .$$

Only plus and times occur, and so all the $r_n$ are polynomials: $r_1 = \frac12x^2$, $r_2 = x^2 - \frac18x^4$, and so on. The rule raises $r_n$ as long as its square is too small. What does it look for? A number whose square is $x^2$, and which is not negative. That is $|x|$.

:::pause
Check that $\;|x| - r_{n+1} = (|x| - r_n)\left(1 - \frac{|x| + r_n}2\right)$. What does it say if $0 \le r_n \le |x|$?
+++
Write $x^2 - r_n^2 = (|x| - r_n)(|x| + r_n)$ in the rule and subtract it from $|x|$.

If $0 \le r_n \le |x|$, then $|x| + r_n$ lies between $0$ and $2$, because $|x| \le 1$. So the second factor lies between $0$ and $1$. Hence $0 \le |x| - r_{n+1} \le |x| - r_n$: the next polynomial is at least as large, and still not larger than $|x|$. As $r_0 = 0$ has the property, all of them have it.
:::

At each $x$ the numbers $r_n(x)$ climb and stay below $|x|$, so they have a limit $r \ge 0$. In the limit the rule becomes $r = r + \frac12(x^2 - r^2)$. So $r^2 = x^2$, and $r = |x|$. The mistakes $|x| - r_n(x)$ are continuous and never grow, and $[-1, 1]$ is closed and bounded. By Dini's theorem the convergence is uniform.

So [polynomials, which have no corners][^climb], come as close as one likes to a function that has one. And from this one corner on they come close to [every continuous curve](/read/dev.ana.integral.weierstrass.only-plus-and-times).

[^climb]: ![climb]
  The polynomials $r_1$, $r_2$, $r_4$ and $r_{10}$, and above them $|x|$. Near the corner the climb is slowest. At $0$ itself there is nothing to climb.

## No distance for the first promise

Uniform convergence comes from a distance between functions. Could one find another distance, a cleverer one, for convergence at each point? Then the makers' first promise would mean at least that their scales come closer to the right one, in some sense that a single number measures.

*There is no such distance.* Suppose that $d$ is a distance between the continuous functions on $[0, 1]$ such that $d(g_n, g) \to 0$ exactly when $g_n(x) \to g(x)$ for each $x$.

Cut $[0, 1]$ into $2^k$ equal pieces. Let $g_{k,n}$ be [the comb][^comb] that has in each piece one tent of height $1$, over the first $n$-th part of the piece, and is $0$ elsewhere. For a fixed $k$, as $n$ grows, the tents run to the left ends of their pieces. At each point the values become $0$. So $d(g_{k,n}, 0) \to 0$ as $n \to \infty$, and there is a number $n_k$ for which $h_k = g_{k,n_k}$ is closer to the function $0$ than $\frac1k$.

[^comb]: ![comb]
  Two combs $h_k$. However thin the teeth are, in a tooth of the first there is room for a whole piece of a later one.

So $d(h_k, 0) \to 0$, and hence $h_k(x) \to 0$ for each $x$. But this is false. Take a tooth of $h_1$. The part of it where $h_1 \ge \frac12$ is a closed interval $I_1$ with a positive length. The pieces of level $k$ become as short as one likes, so for some later $k$ a whole piece lies in $I_1$. It has a tooth of $h_k$, and there is a closed interval $I_2$ inside $I_1$ on which $h_k \ge \frac12$. Go on in this way for ever. The closed intervals $I_1 \supseteq I_2 \supseteq \cdots$ have [a point in common](/read/dev.ana.line.supremum.the-missing-border). At this point infinitely many of the $h_k$ are at least $\frac12$.

What makes this work is the order of choice. For each $k$ separately the comb was harmless, and $n_k$ was chosen for this $k$ only. The point that suffers from infinitely many of them is found at the end. So one point that does not move is hit again and again, and the $h_k$ do not converge there. With the scale it was the other way round: each weight that stays the same is safe in the end, and only one that changes with the years, like the brass, keeps meeting the mistake.

:::recall guess
This was your guess about the promise that the makers should have given.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Convergence at each point is a promise to those who stand still.
- On a closed bounded interval, to be able to read off a limit along every sequence that converges is the same as uniform convergence to a continuous function.
- The greatest gap between two continuous functions is a distance, and nothing is missing in the space that it makes.
- If continuous mistakes go to $0$ at each point of a closed bounded interval and never grow, they go to $0$ uniformly.
- To test whether a convergence is uniform, look for points that move with the mistake.
:::

## Problems

:::write rising proof | Functions that only climb
Let $f_1, f_2, \dots$ be functions on $[a, b]$ that never fall: $f_n(x) \le f_n(y)$ for $x \le y$. They need not be continuous. Suppose that $f_n(x) \to f(x)$ for each $x$, and that $f$ is continuous. Prove that the convergence is uniform. Find an example which shows that the continuity of $f$ cannot be left out.
+++ hint
Choose finitely many posts $a = t_0 < t_1 < \cdots < t_m = b$ such that $f$ climbs by at most $\varepsilon$ from one to the next.
+++
In $f_n(x) \le f_n(y)$ let $n \to \infty$: the function $f$ never falls either. Let $\varepsilon > 0$. As $f$ is continuous on a closed bounded interval, one tolerance serves for all points, and so there are posts with $f(t_{i+1}) - f(t_i) \le \varepsilon$. There are finitely many posts. So from some $n$ on, $|f_n(t_i) - f(t_i)| \le \varepsilon$ at all of them. For such $n$ and $t_i \le x \le t_{i+1}$

$$\begin{aligned}f_n(x) \le f_n(t_{i+1}) &\le f(t_{i+1}) + \varepsilon \\ &\le f(t_i) + 2\varepsilon \le f(x) + 2\varepsilon ,\end{aligned}$$

and in the same way $f_n(x) \ge f(x) - 2\varepsilon$, now with the post $t_i$. So the greatest mistake is at most $2\varepsilon$.

For the example take $f_n(x) = x^n$ on $[0, 1]$. These functions climb, and at each point they converge, to $0$ for $x < 1$ and to $1$ at $x = 1$. The mistake at $x = 2^{-1/n}$ is $\frac12$ for every $n$.

The same posts hold up [the staircase of many observations](/read/dev.prob.statistics.glivenko.staircase).
:::

:::write slopes proof | One bound for all slopes
Let $f_1, f_2, \dots$ be functions on $[a, b]$ and $L$ a number with $|f_n(x) - f_n(y)| \le L\,|x - y|$ for all $x$, $y$ and $n$. Suppose that $f_n(x) \to f(x)$ for each $x$. Prove that the convergence is uniform. Why could this not happen to the makers of the scale?
+++ hint
You have a theorem for this: serve the cook.
+++
Let $x_n \to x$ in $[a, b]$. Then

$$\begin{aligned}|f_n(x_n) - f(x)| &\le |f_n(x_n) - f_n(x)| + |f_n(x) - f(x)| \\ &\le L\,|x_n - x| + |f_n(x) - f(x)| ,\end{aligned}$$

and both parts go to $0$. So $f_n(x_n) \to f(x)$ whenever $x_n \to x$. So every cook is served, and therefore the limit $f$ is continuous and the convergence is uniform.

The tents of the scale rise by $100$ grams over a way of $\frac{100}n$ grams. So their slope is $n$. The scale shows the weight and the mistake together, so $f_n$ rises there with the slope $1 + n$, and no $L$ is good for all $n$.
:::

:::write survives short | What does a limit at each point keep?
Let $f_n(x) \to f(x)$ for each $x$ in an interval. Which of these properties does $f$ have if all the $f_n$ have it? It never falls. It climbs strictly: $f(x) < f(y)$ for $x < y$. It is convex. It is continuous. It is bounded. It never exceeds $1$. Is there a common reason?
+++ hint
Write each property down as a statement about points. How many points does it speak of at the same time? Does it say $\le$ or $<$?
+++
*Kept:* never falling, convex, never exceeding $1$. Each of them says that some inequality with $\le$ holds between the values at one, two or three points, for every choice of the points. For fixed points one can let $n$ go to infinity, and $\le$ remains.

*Not kept:* climbing strictly, since $\frac xn \to 0$; the inequality is $<$, and in the limit it can become an equation. Continuity, since $x^n$ on $[0, 1]$ jumps in the limit; it speaks of infinitely many points at once. Boundedness, since on $(0, 1]$ the functions $\min(n, \frac1x)$ are bounded and tend to $\frac1x$; each has its own bound.

Uniform convergence keeps the last two as well: continuity, and boundedness, for a bounded function at a finite greatest distance from $f$ gives a bound for $f$.
:::
