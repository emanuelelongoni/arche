---
id: dev.ana.cont.extreme.fastest-kilometre
title: What does a closed interval give?
status: draft
commission: the reading "what-closed-interval-give" of the inquiry "continuity" in docs/proposals/levels, lane c1 of docs/proposals/coverage/README.md
checks: dev.ana.cont.extreme.fastest-kilometre/checks/
mathematics: dev.ana.cont.extreme.fastest-kilometre/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: [dev.ana.cont.universal-chord.kilometre-nobody-ran]
---

She has run ten kilometres without a stop, and the watch shows her *fastest kilometre*. It may begin anywhere, not only at a marker. So the watch claims that among all the stretches of one kilometre there is one that nobody beats, not even she herself.

How does the watch know that there is one? Perhaps for every kilometre there is another that is a little faster, and so on without end.

Now press the other button, for her fastest *stretch* of any length. Suppose that she starts slowly and becomes faster and faster until the finish. Then no stretch is the fastest. Whatever the watch shows, a shorter stretch nearer to the finish is faster.

:::write guess line
Why should there be a fastest kilometre, and no fastest stretch? What is different? Guess in one line.
:::

## The best one, if there is one

It is easy to forget the question whether there is a best one at all. Here is what can happen then.

> Let $N$ be the largest of all whole numbers. It is at least $1$. Now $N^2$ is a whole number too, so $N^2 \le N$. But $N^2 > N$ for every whole number $N > 1$. Hence $N = 1$. The largest whole number is $1$.

Each step after the first is right. What the argument has proved is this: *if* there is a largest whole number, it is $1$. This is true, and worthless. In the same way one may calculate the best shape of a can, or the shortest way, and the result means nothing as long as nobody knows that there is a best one.

Let us calculate with the runner who becomes faster and faster. [For simplicity][^units] let her be at the place $t^2$ at the time $t$, for $0 \le t \le 1$. Between the times $u$ and $v$, where $u < v$, her average speed is

$$\frac{v^2 - u^2}{v - u} = u + v .$$

[^units]: The unit of length is the whole way, and the unit of time is the time that she needs for it.

:::pause
How fast can such a stretch be? Is one of them the fastest?
+++
Since $u < v \le 1$, the speed $u + v$ is less than $2$. With $v = 1$ and $u$ close to $1$ it comes as close to $2$ as one likes. So $2$ is the least upper bound of all the speeds, and no stretch has it.
:::

Take stretches whose speeds converge to $2$. [They run together][^triangle]: $u$ and $v$ both go to $1$. What they come to is the pair $u = 1$, $v = 1$. This is no stretch any more. The best place is just the one that is missing.

[^triangle]: ![triangle]
  Each point is a stretch, with its beginning $u$ to the right and its end $v$ upwards. The dashed side, where $u = v$, does not belong to the triangle. Stretches whose speeds converge to $2$ run into the missing corner.

## Better and better kilometres

For the kilometres, let $T(x)$ be the time when she passes the point $x$. The kilometre that begins at $x$ takes $w(x) = T(x + 1) - T(x)$, for $0 \le x \le 9$. She never stops, so $T$ is continuous, and [so is $w$][^before]. We look for a point where $w$ is least.

[^before]: This is the window of [the page before](/read/dev.ana.cont.universal-chord.kilometre-nobody-ran). *Continuous at $x$:* for every $\varepsilon > 0$ there is a $\delta > 0$ such that the value changes by less than $\varepsilon$ if one goes less than $\delta$ away from $x$. So if points $x_n$ converge to $x$, their values converge to the value at $x$.

No time is negative. So the numbers $w(x)$ have a greatest lower bound $m$. Is $m$ one of them? We can come close: for every $n \ge 1$ there is a kilometre, beginning at some $x_n$, that takes less than $m + \frac1n$, for otherwise $m + \frac1n$ would be a lower bound too.

So the times $w(x_n)$ converge to $m$. Where are these kilometres? [The points $x_n$ may jump about][^gather], for there may be several fast parts of the way. They need not converge. But they all lie between $0$ and $9$. So [some of them converge][^select]: there are $n_1 < n_2 < \cdots$ such that the points $x_{n_1}, x_{n_2}, \dots$ converge to a point $x$, and $x$ is again between $0$ and $9$, ends included.

:::aloud
$x_{n_1}, x_{n_2}, \dots$ | x n one, x n two, and so on
:::

[^gather]: ![gather]
  The times $w$, with the points $x_1, x_2, \dots$ below. Two parts of the way are equally fast, and the points jump between them. Those on the right, the light ones, converge to $x$.

[^select]: Every bounded sequence of real numbers [has a convergent subsequence](/read/dev.ana.line.equivalent-forms.six-promises). To find one, halve the interval again and again, and keep a half with infinitely many of the points.

There $w$ has a value, and since $w$ is continuous, the values $w(x_{n_k})$ converge to $w(x)$. But they lie between $m$ and $m + \frac{1}{n_k}$, so they converge to $m$. Hence $w(x) = m$. The kilometre that begins at $x$ is the fastest.

The argument needed little about the runner. Only one thing has to be added: for some other function it is not clear beforehand that the values have a lower bound.

:::atom ana.cont.extreme | There is a largest value, and a least one
Let $a \le b$, and let $f$ be continuous on $[a, b]$. Then there is an $x$ in $[a, b]$ with $f(y) \le f(x)$ for all $y$ in $[a, b]$. In the same way $f$ has a least value. In particular $f$ is bounded.
:::

:::pause
Why must the values have an upper bound? Try the same idea.
+++
If they had none, there would be points $x_n$ with $f(x_n) > n$. Some of them converge to a point $x$ of the interval. Their values converge to $f(x)$, so they are bounded. But they are larger than $n_k$, and these numbers grow beyond every bound.
:::

Now compare with the stretches. There, too, one can choose stretches whose speeds converge to the least upper bound, and some of them converge. But what they converge to need not be a stretch. The kilometres begin at the points of $[0, 9]$, and this interval *has its ends*. Nothing that lies in it can converge to something outside.

:::pause
The theorem speaks of a continuous function on an interval that is bounded and has its ends. Leave out one of these conditions at a time, and find a function without a largest value.
+++
- *Without an end:* $f(x) = x$ for $0 \le x < 1$. The values come close to $1$.
- *Not bounded:* $f(x) = x$ on the whole line.
- *Not continuous:* $f(x) = x$ for $0 \le x < 1$, and $f(1) = 0$.

In each case choose points whose values come as close as one likes to the least upper bound, or grow beyond every bound if there is none. In the first example they converge to a point that is missing. In the second they run away, and no selection of them converges. In the third they converge to $1$, but the values do not converge to $f(1)$.
:::

::live ana-cont/largest

::drills best

## How often must the watch look?

A watch does not follow her at every moment. It looks at certain moments and notes the place, and this costs battery. Suppose that we want to know at *every* moment where she is, up to ten metres. How often must the watch look? Is it certain that it is enough to look at regular times, say every $\tau$ seconds?

Her place is a continuous function of the time. So for each moment there is some $\delta$ such that within less than $\delta$ seconds she moves by less than ten metres. This seems to be the answer. But this $\delta$ belongs to the moment. When she runs downhill, it is small. We need one $\delta$ that is good enough *for all moments at once*.

This is a stronger demand, and it has a name.

> A function $f$ on a set $D$ of real numbers is *uniformly continuous* if for every $\varepsilon > 0$ there is one $\delta > 0$ such that $|f(y) - f(x)| < \varepsilon$ for all $x$ and $y$ in $D$ with $|y - x| < \delta$.

In the definition of continuity one is given $\varepsilon$ *and the point*, and then looks for $\delta$. Here one is given only $\varepsilon$.

:::atom ana.cont.false-uniform-open | Is there always one $\delta$ for all points?
Every continuous function on $(0, 1]$, the interval without its left end, is uniformly continuous.
:::

This is false. Take $f(x) = \frac1x$. The numbers $\frac1n$ and $\frac1{n+1}$ are as close to each other as you like if $n$ is large. But their values are $n$ and $n + 1$, and these always differ by $1$. So for $\varepsilon = 1$ no $\delta$ is good enough for all points.

Let us see how [the tolerance shrinks][^shrink]. For $\varepsilon = 1$ the largest $\delta$ that is good at the point $x$ is $\frac{x^2}{1 + x}$. It is positive at every point. But it goes to $0$ with $x$.

[^shrink]: ![shrink]
  The graph of $\frac1x$. The light strips on the axis show how far one may go from $x$ until the value has changed by $1$. For $x = 1$, $\frac12$ and $\frac14$ this is $\frac12$, $\frac16$ and $\frac1{20}$, to the left.

And on $[a, b]$, with its ends? Here is a first attempt at a proof.

*For the given $\varepsilon$ each point $x$ has its own $\delta_x$. Take the smallest of all these numbers. It is good for all points.*

:::pause
What is wrong with it?
+++
If $a < b$, there are infinitely many points, and infinitely many positive numbers need not have a smallest one. As with $\frac1x$, they may come as close to $0$ as they like. Then no positive number is below all of them.
:::

But *finitely many* positive numbers do have a smallest one. So can we do with finitely many points? Around each $x$ there is the open interval from $x - \delta_x$ to $x + \delta_x$. Together they cover $[a, b]$. And we know that [finitely many of them already cover it][^cover]. This is where the closed interval enters.

[^cover]: Whenever open sets cover an interval $[a, b]$ with its ends, [finitely many of them are enough](/read/dev.ana.line.equivalent-forms.six-promises). On $(0, 1]$ this fails: the intervals from $\frac1n$ to $2$ cover it, and no finite number of them does.

Now we have finitely many points $x_1, \dots, x_k$, with their tolerances. Take two points $y$ and $z$ close to each other. Then $y$ lies in one of the intervals, around some $x_i$. And $z$? It is close to $y$, but it may lie [just outside of this interval][^half]. The remedy is to be careful from the beginning, and to cover with intervals of *half* the size.

[^half]: ![half]
  The dark interval around $x_i$ is half as wide as the light one, on which every value differs from $f(x_i)$ by less than $\tfrac\varepsilon2$. If $y$ is in the dark one and $z$ is not farther from $y$ than half the light radius, then $z$ is in the light one.

*Proof.* Let $\varepsilon > 0$. Since $f$ is continuous at $x$, there is $\delta_x > 0$ such that $|f(y) - f(x)| < \frac\varepsilon2$ for all $y$ in $[a, b]$ with $|y - x| < 2\delta_x$. Finitely many of the intervals from $x - \delta_x$ to $x + \delta_x$ cover $[a, b]$, say those around $x_1, \dots, x_k$. Let $\delta$ be the smallest of their numbers $\delta_{x_i}$.

Now let $y$ and $z$ be in $[a, b]$ with $|y - z| < \delta$. Some $x_i$ has $|y - x_i| < \delta_{x_i}$. Then $|z - x_i| < 2\delta_{x_i}$. So $f(y)$ and $f(z)$ both differ from $f(x_i)$ by less than $\frac\varepsilon2$, and from each other by less than $\varepsilon$. $\square$

:::atom ana.cont.uniform | One tolerance for all points
Let $a \le b$. Every continuous function on $[a, b]$ is uniformly continuous.
:::

So the watch may look at regular times. There is a $\delta$ for ten metres, and if it looks more often than every $\delta$ seconds, each moment is less than $\delta$ away from a look. How large $\delta$ is depends on the run, and [the theorem does not tell][^steep].

[^steep]: If she never runs faster than $v$ metres in a second, $\delta = \frac{10}v$ will do. But a function may be uniformly continuous without such a bound: $\sqrt x$ on $[0, 1]$ becomes as steep as you like near $0$.

::drills tolerance

::live ana-cont/name-delta

## Two tools

Each of the two theorems can be proved with either tool. We chose a selection for the first and a covering for the second. The other two proofs are short as well.

:::pause
Prove with a covering that $f$ has a largest value. Suppose that there is none. Then for every point there is another one with a larger value.
+++
For each $y$ in $[a, b]$ let $U_y$ be the set of all $x$ in $[a, b]$ with $f(x) < f(y)$. If a point belongs to $U_y$, all points of $[a, b]$ near it do, because $f$ is continuous. As no value is the largest, every $x$ is in some $U_y$. So around every $x$ there is an open interval whose points in $[a, b]$ all lie in one $U_y$. Finitely many of these intervals cover $[a, b]$, and so finitely many of the sets $U_y$ do, say those of $y_1, \dots, y_k$. Let $f(y_j)$ be the largest of the *finitely many* numbers $f(y_1), \dots, f(y_k)$. But $y_j$ itself lies in one of the sets, so one of these numbers is still larger than $f(y_j)$. This is impossible.
:::

::proofs four-proofs

The selection follows points whose values converge to the bound, and it is the way in which one looks for a best curve or a state of least energy. The covering does not look for a point. From a bound or a tolerance [near each point][^local] it makes one for all points. And it speaks only of open sets, so for the first theorem [not even a distance is needed][^compact].

[^local]: For the tolerance we had to halve the intervals first. A bound is easier: if a function is bounded near each point of $[a, b]$, it is bounded on $[a, b]$. Finitely many bounds have a largest one.

[^compact]: A space in which finitely many out of every open covering are enough is called [compact](/atom/top.compact.sequential). Every continuous function from a compact space that is not empty to the line has a largest value. The unit sphere in $\mathbb{R}^n$ with $n \ge 1$ is an example. If $T$ is a self-adjoint map, the largest value of $\langle Tv, v\rangle$ there [is an eigenvalue](/atom/lin.spectral.real-spectral.proof-by-maximising).

## From memory

:::recall guess
The kilometres can be named by the points of an interval with its ends. For the stretches the best place is missing.
:::

:::note
*Two points that come together.* Do not look back. What does it mean that no $\delta$ is good enough? Choose a pair of points for each $n$.
:::

:::write whole-proof proof | The other proof
Prove by selecting a convergent subsequence that every continuous function on $[a, b]$ is uniformly continuous.
+++ hint
Suppose that it is not. Then there is an $\varepsilon > 0$ for which no $\delta$ is good enough, and in particular $\delta = \frac1n$ is not.
+++
Suppose that $f$ is not uniformly continuous. Then for some $\varepsilon > 0$ and every $n \ge 1$ there are $x_n$ and $y_n$ in $[a, b]$ with $|x_n - y_n| < \frac1n$ and $|f(x_n) - f(y_n)| \ge \varepsilon$.

Some of the $x_n$ converge: $x_{n_k} \to x$, and $x$ lies in $[a, b]$. Since $|x_{n_k} - y_{n_k}| < \frac1{n_k}$, the points $y_{n_k}$ converge to $x$ as well. As $f$ is continuous at $x$, both $f(x_{n_k})$ and $f(y_{n_k})$ converge to $f(x)$. So their difference converges to $0$. But it is never smaller than $\varepsilon$ in size. This is a contradiction.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- First ask whether there is a best one. Then look for it.
- Choose points whose values converge to the least upper bound, or to the greatest lower bound, and select some that converge. The limit is a best one, if it is still allowed and the function is continuous there.
- When there is no best one, look where the points go whose values come close to the bound: to a missing point, away without end, or to a point where the function is not continuous.
- If finitely many neighbourhoods are enough, bounds near each point give one bound for all: take the largest. For a tolerance, halve the neighbourhoods first, and take the smallest.
- *For every point there is a $\delta$* is less than *there is a $\delta$ for every point*.
:::

What if she does stop? Then the time at which she passes a place jumps, although nobody jumps. The first problem shows what this can do, and [the next page](/read/dev.ana.cont.injective-monotone.first-arrivals) turns the story over.

## Problems

:::write rest proof | A rest at the start
The race has two kilometres. She rests for one minute at the start, and then she runs. She passes the point $x > 0$ at the time $T(x) = 1 + 4x + x^2$, and $T(0) = 0$. How long does the kilometre take that begins at $x$, for $0 \le x \le 1$? Show that there is no fastest one. Where does the proof for the runner without a rest break?
+++ hint
Treat $x = 0$ alone.
+++
For $x = 0$ it takes $T(1) - T(0) = 6$. For $0 < x \le 1$ it takes
$$4 + (x + 1)^2 - x^2 = 5 + 2x$$
minutes.
These numbers are larger than $5$ and come as close to $5$ as one likes when $x$ goes to $0$. So the greatest lower bound is $5$, and no kilometre takes $5$ minutes.

Now take kilometres whose times converge to $5$. Then their beginnings $x_n$ converge to $0$, for a time $5 + 2x_n$ is close to $5$ only if $x_n$ is close to $0$. The place $0$ is a point of the interval. But the time there is $6$, and not $5$. The function is not continuous there.
:::

:::write valley proof | A lowest point of the whole line
Let $f$ be continuous on the whole line, and suppose that for every number $c$ there is an $R$ with $f(x) > c$ whenever $|x| > R$. Show that $f$ has a least value. Conclude that $x^4 - 3x^3 + 2x + 7$ has one.
+++ hint
Compare with $f(0)$. Outside of which interval can you forget the function?
+++
Take $c = f(0)$ and a number $R \ge 0$ with $f(x) > f(0)$ whenever $|x| > R$. On $[-R, R]$ the function has a least value $f(x_0)$. The point $0$ lies in this interval, so $f(x_0) \le f(0)$. Outside of it all values are larger than $f(0)$. So $f(x_0)$ is the least value on the whole line.

For the polynomial let $|x| \ge 1$. The other terms together are at most $(3 + 2 + 7)\,|x|^3 = 12\,|x|^3$ in size, so the value is at least $|x|^3\,(|x| - 12)$. If also $|x| > 12 + c$ for a given $c \ge 0$, this is larger than $c$. For $c < 0$ use the $R$ that belongs to $0$.
:::

:::write extend proof | Is the end needed?
Let $f$ be uniformly continuous on $(0, 1]$. Show that $f$ is bounded. Is every bounded continuous function on $(0, 1]$ uniformly continuous?
+++ hint
Take the $\delta$ that belongs to $\varepsilon = 1$. How many steps shorter than $\delta$ lead from any point to $1$?
+++ hint
For the second question, think of a wave that becomes faster and faster.
+++
Let $\delta > 0$ belong to $\varepsilon = 1$, and let $N$ be a whole number with $\frac1N < \delta$. Divide the way from a point $x$ of $(0, 1]$ to $1$ into $N$ equal steps. Each is at most $\frac1N$ long, so on each step the value changes by less than $1$. So $|f(x)| < |f(1)| + N$. This bound is the same for all $x$.

The answer to the second question is no. Let $f(x) = \sin\frac1x$. All values lie between $-1$ and $1$. For $x = \frac1{2\pi n + \pi/2}$ and $y = \frac1{2\pi n + 3\pi/2}$ the values are $1$ and $-1$, and for large $n$ the two points are as close to each other as one likes. So for $\varepsilon = 2$ no $\delta$ is good enough.
:::
