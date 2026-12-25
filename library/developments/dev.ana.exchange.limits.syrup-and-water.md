---
id: dev.ana.exchange.limits.syrup-and-water
title: Does it matter which limit is taken first?
status: draft
commission: the reading "which-limit-first" of the inquiry "exchange" in docs/proposals/levels, written in the lane "analysis" of docs/commissions/first-readings/README.md
checks: dev.ana.exchange.limits.syrup-and-water/checks/
mathematics: dev.ana.exchange.limits.syrup-and-water/mathematics.yaml
assumes: []
---

Pour one part of syrup and three parts of water into a jug. A quarter of what you drink is syrup. With $m$ parts of syrup and $n$ parts of water it is the share $\frac m{m + n}$.

Now pour in more and more water. The share of syrup goes to $0$, however much syrup there was at the beginning. Or pour in more and more syrup. Then the share goes to $1$, however much water there was. And if there is infinitely much of both?

:::write guess line
What is the share of syrup in a jug with infinitely much syrup and infinitely much water? Answer in one line, with a reason.
:::

You could say: first take infinitely much water. Then the share is $0$, for every $m$, and it stays $0$ when $m$ grows. Somebody else begins with the syrup, and gets $1$.

$$\lim_{m \to \infty}\ \lim_{n \to \infty} \frac m{m + n} = 0, \qquad \lim_{n \to \infty}\ \lim_{m \to \infty} \frac m{m + n} = 1 .$$

Nobody has made a mistake. The two only asked their questions in a different order.

This would be a small joke about jugs, if limits did not stand one behind the other all over analysis. An infinite sum is a limit. A slope is a limit, and so is an area under a curve. That a function is continuous is a statement about a limit. Whoever takes the slope of an infinite sum takes two limits, and mostly the wrong one first. When is this allowed?

## The value at the corner

Write all the shares into a table, with a row for each amount $m$ of syrup and a column for each amount $n$ of water. The table goes on for ever to the right and downwards. We draw it as somebody would draw [lamps along a road][^lamps]: the later rows and columns crowd together, and there is a line where they end. So [the table gets two edges, and a corner][^square].

[^lamps]: [In the page on what can be added](/read/dev.ana.near.completion.the-horizon) the lamps $1, 2, 3, \dots$ got a horizon. Here are two roads at once, and the edges are their horizons.

[^square]: ![square]
  The darker, the more syrup. Downwards there is more syrup, to the right more water. On the right edge everything is white, on the lower edge everything is dark.

On the right edge stand the limits of the rows, all $0$. On the lower edge stand the limits of the columns, all $1$. Whoever goes along the right edge comes to the corner with a $0$, and whoever goes along the lower edge comes with a $1$. And one can come to the corner through the middle of the table, too.

:::pause
Always take three times as much water as syrup. What do you bring to the corner? What *can* one bring to it?
+++
With $n = 3m$ the share is always $\frac14$. In the same way every fraction between $0$ and $1$ is the share of some mixture, and one can keep the mixture and take more and more of it. So with fractions one can bring all of them, and then also every number between $0$ and $1$ as a limit.
:::

So "infinitely much of both" does not name a mixture. The corner has no value, and the two orders are two ways to it.

::drills table

## The same table in disguise

It is easy to be on one's guard with jugs. Here is the same trap once more. Take the functions $x, x^2, x^3, \dots$ for $0 \le x \le 1$. Each of them is continuous. For each $x$ the values $x^n$ converge: to $0$ if $x < 1$, and to $1$ if $x = 1$. So there is a limit function, and [it has a jump][^powers].

[^powers]: ![powers]
  The functions $x^n$ for $n = 1, 2, 4, 8, 16, 32, 64$. The limit is $0$, and $1$ at the last point.

:::atom ana.exchange.false-pointwise | Is a limit of continuous functions continuous?
Let $f_1, f_2, \dots$ be continuous functions on $0 \le x \le 1$ such that $f_n(x)$ converges for every $x$, and let $f(x)$ be the limit. Then $f$ is continuous.
:::

This is false, as we have just seen. And two limits stand behind it. That $f$ is continuous at $1$ means that $f(x) \to f(1)$ if $x \to 1$. But $f(x)$ is itself a limit. So the question is whether

$$\lim_{x \to 1}\ \lim_{n \to \infty} x^n \qquad\text{and}\qquad \lim_{n \to \infty}\ \lim_{x \to 1} x^n$$

are the same. The left one is $0$ (for $x < 1$), the right one is $1$. For $x = 1 - \tfrac1m$ this is a table again.

## Go round by a late row

Let us try to prove what is false, and see where it breaks. This is often the quickest way to a true theorem.

There are points $x$ that move to a point $a$, and maps $f_1, f_2, f_3, \dots$ with the limit $f$. For each $n$ let $f_n(x)$ go to $L_n$ if $x$ goes to $a$, and let $L_n$ go to $L$ if $n$ grows. We hope that $f(x)$ goes to $L$. The straight way from $f(x)$ to $L$ is what we know nothing about. But [there is a way round][^round]:

$$f(x) \;\to\; f_n(x) \;\to\; L_n \;\to\; L .$$

[^round]: ![round]
  We want to know that the upper side is short. We go down, along, and up again. The lower side lies at a late $n$.

The first step is short if $n$ is large. The second is short if $x$ is close to $a$. The third is short if $n$ is large. So everything seems to be in order. And yet we know that it cannot be.

:::pause
Where is the mistake? Ask of each of the three choices what it may depend on. (Try it with $x^n$, $a = 1$, and an error of at most $\tfrac1{10}$ for each step.)
+++
How large $n$ must be for the first step depends on $x$. How close $x$ must be to $a$ for the second step depends on $n$. So we first need $x$, then $n$, and then $x$ again. We run in a circle.

For $x = 0.9$ one needs $n = 22$ to have $x^n < \tfrac1{10}$. But $x^{22} > \tfrac9{10}$ only holds for $x > 0.995$. And for $x = 0.996$ one needs $n = 575$, and so on.
:::

The circle breaks if somebody gives us an $n$ that is good for *all* $x$ at once. Then we choose this $n$ first. It stays fixed, and only after that $x$ moves towards $a$.

:::atom ana.exchange.uniform | Two ways to converge
Let $S$ be a set, $Y$ a metric space, and let $f_1, f_2, \dots$ and $f$ be maps from $S$ to $Y$.

- They converge *pointwise* to $f$ if for every $\varepsilon > 0$ and every $s$ in $S$ there is an $N$ with $d(f_n(s), f(s)) < \varepsilon$ for all $n \ge N$.
- They converge *uniformly* to $f$ if for every $\varepsilon > 0$ there is one $N$ with $d(f_n(s), f(s)) < \varepsilon$ for all $n \ge N$ and all $s$ in $S$.
:::

:::note
*Who chooses first?* "For every $s$ there is an $N$" and "there is an $N$ for every $s$" sound alike. In the first an $N$ may be chosen for each $s$. In the second one $N$ must do for all.
:::

We met such a promise before. [A uniformly continuous map][^before] has one $\delta$ for all points. Here is one $N$ for all points.

[^before]: [In the first page on distances.](/read/dev.ana.near.limits.distances-alone) There it was what a map needs to keep sequences that settle.

For functions with real values one can see it. Draw [a strip][^strip] of the width $\varepsilon$ on both sides of the graph of $f$. Uniform convergence means that all late graphs lie in the strip, from one end to the other. In other words, the *largest gap* between $f_n$ and $f$ goes to $0$. (There need not be a largest one. We mean the least upper bound of the gaps.)

[^strip]: ![strip]
  Above, a late graph in the strip around the limit. Below, a tent that becomes narrower and never lower. The limit is $0$ at every point, but no tent fits into a strip that is lower than the tent.

:::atom ana.exchange.false-continuous-limit | And if there is no jump?
Let $f_1, f_2, \dots$ and $f$ be continuous functions on $0 \le x \le 1$, and let $f_n$ converge pointwise to $f$. Then the convergence is uniform.
:::

:::pause
Refute it. You need continuous functions with the limit $0$ at each point which never fit into a low strip.
+++
[Tents.][^strip] Let $f_n$ rise from $0$ at $x = 0$ to $1$ at $x = \tfrac1n$, fall to $0$ at $x = \tfrac2n$, and stay there. At $x = 0$ all values are $0$. And if $x > 0$, the tent has passed by as soon as $\tfrac2n \le x$. So the limit is $0$ everywhere. But every $f_n$ has the value $1$ somewhere.

Whoever stands at a point sees the tent pass by, and then nothing more. But whoever runs along with the top never sees it become smaller.
:::

This is a test that works always.

:::atom ana.exchange.along-sequences | Run along
The maps $f_n$ converge uniformly to $f$ on $S$ if and only if $d(f_n(s_n), f(s_n)) \to 0$ for every sequence $s_1, s_2, s_3, \dots$ of points of $S$.
:::

[Dini's theorem][^dini] says when somebody who only stands still can be sure.

[^dini]: We only quote it. If continuous functions on a closed bounded interval *sink* at each point, $f_1(x) \ge f_2(x) \ge \cdots$, and their limit is continuous, then the convergence is uniform. ([Statement and proof](/atom/top.compact.dini))

::drills strip

## One late map stands for all

Now the way round can be gone. Let $D$ be a set of points of a metric space, and $a$ a point of the space to which one can come [from $D$][^near]. We write $\lim_{x \to a} g(x) = L$ if $g(x)$ is as close to $L$ as we like for all $x$ in $D$ that are close enough to $a$.

[^near]: This means that every ball around $a$ contains a point of $D$. The point $a$ itself may belong to $D$ or not. If it does, the condition is meant for $x = a$ too.

:::atom ana.exchange.limits | When two limits can be exchanged
Let $f_1, f_2, \dots$ be maps from $D$ to a *complete* metric space, which converge *uniformly* on $D$ to $f$. For every $n$ let $L_n = \lim_{x \to a} f_n(x)$ exist. Then the $L_n$ converge, and
$$\lim_{x \to a}\ \lim_{n \to \infty} f_n(x) = \lim_{n \to \infty}\ \lim_{x \to a} f_n(x) .$$
In particular the limit on the left exists.
:::

*Proof.* First, the $L_n$ settle. Let $\varepsilon > 0$, and let $N$ be such that for $n \ge N$ all $f_n(x)$ are closer than $\varepsilon$ to $f(x)$. Take two numbers $m$ and $n$ from $N$ on. Then $f_m(x)$ and $f_n(x)$ are closer than $2\varepsilon$ to each other, for every $x$. Now let $x$ go to $a$. We get $d(L_m, L_n) \le 2\varepsilon$. The space is complete, so there is a limit $L$.

Second, the way round. Let $\varepsilon > 0$. *Choose $n$* so large that $d(f(x), f_n(x)) < \varepsilon$ for all $x$, and $d(L_n, L) < \varepsilon$. This $n$ we keep. *Then choose $\delta$* so small that $d(f_n(x), L_n) < \varepsilon$ if $x$ is closer than $\delta$ to $a$. For these $x$

$$d(f(x), L) \le d(f(x), f_n(x)) + d(f_n(x), L_n) + d(L_n, L) < 3\varepsilon . \qquad \blacksquare$$

:::pause
And if only *one* of the $f_n$ has a limit at $a$? Which step still works, and which breaks?
+++
Both break. We need the $L_n$ for all late $n$, to have $L$ at all, and we need the one that belongs to the $n$ that we have chosen. For example, let $f_n(x) = \sin\tfrac1x$ for $x > 0$ and $n \ge 2$, and $f_1 = 0$. The convergence is uniform, for from the second map on nothing changes. But the limit function has no limit at $0$.
:::

And now the jump. Suppose that all $f_n$ are continuous at a point $a$ of $D$. Then $L_n = f_n(a)$, and these numbers go to $f(a)$. So the end of the way round is known before we start, and nobody needs a complete space.

:::atom ana.exchange.continuous | No jumps in a uniform limit
Let the maps $f_1, f_2, \dots$ from a metric space $X$ to a metric space $Y$ converge uniformly to $f$. If all $f_n$ are continuous at $a$, so is $f$. If all $f_n$ are uniformly continuous, so is $f$.
:::

This is useful in both directions. If the limit has a jump and the functions have none, the convergence was not uniform. One needs no $\varepsilon$ to see this for $x^n$.

::drills bridge

## A space made of maps

We have spoken of maps that converge to a map. Then maps ought to be points. Let $Y$ be a metric space, and take all [bounded][^bounded] maps from a set $S$ to $Y$. The distance of two of them shall be the largest gap (the least upper bound). Uniform convergence is convergence in this space, no more and no less. And the rest of what we have proved becomes two statements about the space.

[^bounded]: A map $f$ is *bounded* if all distances $d(f(s), f(t))$ lie below one bound. Then the gaps between two bounded maps have a bound too. (Let $S$ have at least one element.)

:::atom ana.exchange.bounded-functions | The space of bounded maps
Let $Y$ be a complete metric space, and $S$ a set that is not empty. The bounded maps from $S$ to $Y$, with the largest gap as distance, are a complete metric space. If $S$ is a metric space, the continuous ones among them are a closed subset. So they are a complete metric space as well.
:::

That it is complete uses the old trick once more. If the $f_n$ settle, then at each point $s$ the values settle, and give a limit $f(s)$. This is only the pointwise limit. But $d(f_m(s), f_n(s)) \le \varepsilon$ holds for all late $m$ and $n$ and *all* $s$. Keep $n$, and let $m$ go to infinity. Then $d(f(s), f_n(s)) \le \varepsilon$ for all $s$. So the convergence is uniform.

::proofs one-late-map

What was the price? For the exchange we now have a short proof that hardly looks like one. *To take a limit is itself a map.* Look at the bounded maps on $D$ that have a limit at $a$, and send each of them to this limit. If two maps are nowhere further apart than $r$, their limits are not further apart than $r$ either. So this map does not increase distances. It is continuous. So it takes the limit of the $f_n$ to the limit of the $L_n$. And that is the exchange.

Only one thing is not said by this: that $f$ belongs to the maps that have a limit at $a$. For this one must still go the way round.

It also tells us what to ask of any other operation that we want to exchange with a limit of functions. [Does it increase the largest gap much?][^others]

- The area under a curve over $0 \le x \le 1$ is an average of its heights. If two curves are nowhere further apart than $r$, their areas are not either. So areas pass to a uniform limit.
- Slopes do not. The waves $\tfrac1n \sin(n^2x)$ converge uniformly to $0$. But their slope at $0$ is $n$.

[^others]: ![waves]
  The waves $\tfrac1n \sin(n^2x)$ for $n = 1, 2, 4$. They become lower and lower, and steeper and steeper.

So something more must be promised before one may exchange a slope with a limit. That will need a page of its own.

::drills corner

:::recall guess
There is no answer until somebody says how the two amounts grow. First water gives $0$, first syrup gives $1$, and a mixture that is kept gives itself.
:::

:::write other-edge proof | The other edge
Let $a_{mn}$ be a table of real numbers, $m, n = 1, 2, 3, \dots$ Suppose that each row has a limit, $a_{mn} \to b_m$ for $n \to \infty$, and each column has one, $a_{mn} \to c_n$ for $m \to \infty$.

1. Suppose that the limits of the rows are uniform: one $N$ serves for all rows. Show that the $b_m$ and the $c_n$ converge to the same number $L$.
2. Show that then the table has a value at the corner: for every $\varepsilon > 0$ there is a $K$ with $|a_{mn} - L| < \varepsilon$ whenever *both* $m \ge K$ and $n \ge K$.
3. Show that the limits of the *columns* are uniform too. So a promise about one edge is one about both.
+++ hint
For the third part split the columns. All late ones are near $L$ anyway. How many are left?
+++
1. This is the theorem on the exchange. Let $D$ be the set of the numbers $\tfrac1m$, and $a = 0$, and let $f_n$ take $\tfrac1m$ to $a_{mn}$. Then $f_n$ has the limit $c_n$ at $0$, and the $f_n$ converge uniformly to the map that takes $\tfrac1m$ to $b_m$.
2. Let $N$ be such that $|a_{mn} - b_m| < \tfrac\varepsilon2$ for all $n \ge N$ and all $m$, and let $M$ be such that $|b_m - L| < \tfrac\varepsilon2$ for $m \ge M$. Take for $K$ the larger of the two.
3. Let $\varepsilon > 0$. Take $K$ from the second part, so large that also $|c_n - L| < \varepsilon$ for $n \ge K$. For $n \ge K$ and $m \ge K$ we get $|a_{mn} - c_n| < 2\varepsilon$. There remain the columns $1, 2, \dots, K - 1$. These are finitely many. Each of them has its own place from which on $|a_{mn} - c_n| < 2\varepsilon$, and we take the latest of these places. So one place serves for all columns.

In the drawing: if the table comes to its right edge at one pace, and each column to its place on the lower edge, then the whole square with both edges and the corner carries one continuous function.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Two limits in two orders are two ways to a corner. The corner need not have a value.
- To compare $f(x)$ with $L$, go round by a late map $f_n$.
- For this $n$ must be chosen before $x$. So one $n$ must serve for all $x$.
- To refute uniform convergence, run along with the error.
- To take a limit is a map. Ask how it treats distances.
:::

## Problems

:::write table proof | The same on both edges
Let $a_{mn} = \dfrac{mn}{m^2 + n^2}$.

1. Compute the limits in both orders.
2. Has the table a value at the corner?
3. Is the limit $n \to \infty$ uniform in $m$?
4. Put $x = \tfrac1m$ and $y = \tfrac1n$. Which function of two variables do you see, and what have you found out about it?
+++ hint
What stands on the diagonal?
+++
1. Both are $0$. For a fixed $n$ we have $0 \le a_{mn} \le \frac{mn}{m^2} = \frac nm$, which goes to $0$ if $m$ grows. The table does not change if $m$ and $n$ are exchanged.
2. No. On the diagonal $a_{nn} = \tfrac12$, but on the edges and near them stands $0$.
3. No, for then there would be a value at the corner, by *The other edge*. Or run along: in the column $n$ take the row $m = n$. The error is always $\tfrac12$. So the two orders can agree by accident. The theorem gives a reason why they must agree, but it is not the only way to agree.
4. It is $\dfrac{xy}{x^2 + y^2}$. With the value $0$ at $(0, 0)$ it is continuous in $x$ for each $y$ and in $y$ for each $x$, and it is not continuous. We met it [when we asked what a map into a product must do and what a map out of it](/read/dev.top.built.product-map.all-coordinates).

([The same table, with more details](/atom/x.ana.exchange.table).)
:::

:::write moving proof | When the point moves too
Let $f_1, f_2, \dots$ and $f$ be functions on $0 \le x \le 1$ with real values, and let $f$ be continuous.

1. Let $f_n \to f$ uniformly, and let $s_n \to s$. Show that $f_n(s_n) \to f(s)$.
2. Show by an example that this can fail if $f_n \to f$ only pointwise.
3. Now suppose that $f_n(s_n) \to f(s)$ holds for *every* sequence $s_1, s_2, \dots$ between $0$ and $1$ and every $s$ with $s_n \to s$. Show that $f_n \to f$ uniformly.
4. Where did you use in the third part that the interval is closed and bounded? Find functions on $0 < x \le 1$ for which it fails.
+++ hint
For the third part suppose that the convergence is not uniform. Then there are bad points for infinitely many $n$. They have to crowd somewhere.
+++
1. $|f_n(s_n) - f(s)| \le |f_n(s_n) - f(s_n)| + |f(s_n) - f(s)|$. The first goes to $0$ because the convergence is uniform, the second because $f$ is continuous.
2. The tents, with $s_n = \tfrac1n$. Then $s_n \to 0$ and $f_n(s_n) = 1$, but $f(0) = 0$.
3. If the convergence is not uniform, there are an $\varepsilon > 0$ and infinitely many $n$ with a point $s_n$ such that $|f_n(s_n) - f(s_n)| \ge \varepsilon$. Among these points [there is a sequence that converges][^crowd], say to $s$. Keep only the $n$ that belong to this sequence, and for all other $n$ put $s_n = s$. Now $s_n \to s$. So $f_n(s_n) \to f(s)$, and also $f(s_n) \to f(s)$. So $|f_n(s_n) - f(s_n)| \to 0$. But it is at least $\varepsilon$ for infinitely many $n$.
4. When we said that the bad points crowd at a point $s$ of the interval. Take the tents on $0 < x \le 1$. If $s_n \to s$ there, then $s > 0$, and from some place on the tent has passed by all $s_n$. So $f_n(s_n) \to 0$. But the convergence is not uniform.
:::

[^crowd]: Every sequence in a closed bounded interval has a subsequence that converges in it. This is one of the [six promises](/read/dev.ana.line.equivalent-forms.six-promises) of the line.

:::write all-powers proof | How far from the jump?
We know that $x^n$ does not converge uniformly on $0 \le x < 1$.

1. Let $0 < q < 1$. Show that $x^n \to 0$ uniformly on $0 \le x \le q$.
2. So the convergence is uniform up to $\tfrac9{10}$, up to $\tfrac{99}{100}$, and up to every number below $1$. Why is it not uniform on all of $0 \le x < 1$?
3. Show nevertheless that $f(x) = 1 + x + x^2 + x^3 + \cdots$ is continuous for $0 \le x < 1$, without using that the sum is $\frac1{1 - x}$.
4. Which of the statements *bounded*, *continuous*, *uniformly continuous* can one prove for a function by proving it on $0 \le x \le q$ for every $q < 1$?
+++ hint
For the third part: whether $f$ is continuous at a point is decided close to the point.
+++
1. For these $x$ we have $0 \le x^n \le q^n$, and $q^n \to 0$. The bound does not depend on $x$.
2. For each $q$ there is an $N$, but it depends on $q$ and grows beyond every bound. Or run along with $x = 1 - \tfrac1n$: for $n \ge 2$ the values $\left(1 - \tfrac1n\right)^n$ are at least $\tfrac14$.
3. Let $0 \le a < 1$, and choose $q$ between $a$ and $1$. On $0 \le x \le q$ what is missing after the term $x^n$ is $x^{n + 1} + x^{n + 2} + \cdots \le q^{n + 1} + q^{n + 2} + \cdots = \frac{q^{n + 1}}{1 - q}$. This goes to $0$, and does not depend on $x$. The finite sums are continuous. So $f$ is continuous on $0 \le x \le q$, and hence at $a$, for all points close to $a$ lie there.
4. Only *continuous*. It is a statement about each point and its near neighbours. The function $\frac1{1 - x}$ is bounded and uniformly continuous on each $0 \le x \le q$, but neither on all of $0 \le x < 1$.
:::
