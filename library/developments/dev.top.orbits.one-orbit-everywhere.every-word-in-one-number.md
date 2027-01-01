---
id: dev.top.orbits.one-orbit-everywhere.every-word-in-one-number
title: Can one orbit come near every place?
status: draft
commission: the reading "one-orbit-everywhere" of the inquiry "first-orbits" in docs/proposals/levels
checks: dev.top.orbits.one-orbit-everywhere.every-word-in-one-number/checks/
mathematics: dev.top.orbits.one-orbit-everywhere.every-word-in-one-number/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

Write all finite words of zeros and ones behind a point, first the short ones, then the longer ones: $0, 1, 00, 01, 10, 11, 000, 001, \dots$ This gives
$$0.0\,1\,00\,01\,10\,11\,000\,001\,\dots$$
Read it as a number in base two. Then double it again and again, and always drop the whole part.

:::write guess line
Is there a moment at which the number lies between $0.625$ and $0.75$? Is there an interval between $0$ and $1$ that it never visits? (An interval has a positive length here, and so has an arc of the circle.)
:::

## What doubling does to the digits

In base ten multiplying by ten moves the point one place to the right. In base two doubling does this. If one then drops the whole part, the first digit is gone and all others have moved up. *The step is: forget the first digit.*

Now $0.625$ is $\frac58$, in base two $0.101$, and $0.75$ is $\frac68$, or $0.110$. So the numbers from $0.625$ up to, but without, $0.75$ are those whose digits begin with $101$. ([Some numbers][^two] can be written in two ways. We always take the one that ends in zeros.)

[^two]: For instance $\frac34 = 0.11000\dots = 0.10111\dots$ The points of the circle are the numbers from $0$ on that are smaller than $1$, and with the way that ends in zeros the rule "forget the first digit" is right for all of them.

:::pause find-101
Find the word $101$ in the digits $0100011011000001\dots$ At which moment does the number lie between $0.625$ and $0.75$?
+++
The digits number $7$, $8$, $9$ are $1$, $0$, $1$. So after six steps these are the first three digits.

And if one had not found it here? The word $101$ is itself on the list of all words, among those with three digits. So it must occur.
:::

This answers the second question, too. Every interval, however short, contains an interval of this kind, [all numbers that begin with a certain word][^words]. The word occurs somewhere among the digits. When all digits before it have been dropped, the number lies in the interval.

[^words]: ![words]
  The numbers that begin with a given word fill an interval. Each further digit halves it. If an interval of the length $l$ is given, take so many digits that $\frac1{2^m} < \frac l2$, and the word of $m$ digits with which the midpoint begins. Its interval lies in the given one.

::live top-orbits/words

:::pause again
Does the orbit come into each interval only once?
+++
Infinitely often. A word $w$ is a part of the longer words $w0$, $w00$, $w000, \dots$, and all of these are on the list as well.
:::

So there is a single number whose orbit under doubling comes near every place of the circle, again and again. One says that the orbit is *dense*. [Its limit set](/read/dev.top.orbits.limit-set.short-steps-for-ever) is the whole circle.

One must not conclude that doubling carries every number everywhere. $0$ stays where it is. [Each fraction](/read/dev.top.orbits.tail-and-cycle.one-by-fifty-six) ends in a cycle, and there are fractions in every interval. Next to the orbits that go everywhere there are others that see only a few places.

::drills digits

## What was used?

It was convenient to have digits. But was it essential? Let us describe what happened without them.

[Take a short interval on the circle][^cover] and double it: it becomes twice as long. Double it again and again, and after some steps it covers the whole circle. So from every interval one can get to every other interval: some point of the first is carried into the second.

[^cover]: ![cover]
  A sixteenth of the circle and what becomes of it after one, two, three and four steps.

Let us keep only this. Let $T : X \to X$ be a continuous map of a metric space. We say that *one can get from everywhere to everywhere* if for any two open sets $U$ and $V$ that are not empty there is an $n \ge 0$ such that $T^n$ carries some point of $U$ into $V$. (The usual name is *topologically transitive*.)

Notice how modest this is. It speaks about one pair of regions at a time, and for each pair another point may do the job. We want a single point that gets everywhere.

:::pause wishes
Suppose that one can get from everywhere to everywhere. Let the regions which one wants to visit be $V_1, V_2, V_3, \dots$, all of them open and not empty. Let $G_k$ be the set of all points whose orbit visits $V_k$ at some time. Show that $G_k$ is open, and that each open set which is not empty contains a point of $G_k$.
+++
*Open.* If $T^n(x)$ lies in $V_k$, then so does $T^n(y)$ for all $y$ close enough to $x$, because $T^n$ is continuous and $V_k$ is open.

*Everywhere.* Let $U$ be open and not empty. One can get from $U$ to $V_k$. This says that $U$ contains a point of $G_k$.
:::

So each visit is a wish that is granted on an open dense set, and one asks for a point that has all these wishes at once. If there are countably many wishes and the space is complete and not empty, [Baire's theorem](/read/dev.top.most.baire.keep-some-room) gives such a point, and even one in every ball.

:::pause countable
Must one not visit *all* open sets that are not empty? There can be more of them than fit on a list, as on the circle.
+++
It is enough to visit a list of small balls, if the space has a list of points $z_1, z_2, \dots$ that come near every place, as the fractions do on the line. Take all balls with these centres and the radii $1, \frac12, \frac13, \dots$ Every open set that is not empty contains one of these balls. For it contains a ball round some $y$ with a radius $r$. Choose $k$ with $\frac2k < r$ and a point $z_i$ closer to $y$ than $\frac1k$. Then the ball round $z_i$ with the radius $\frac1k$ lies in the ball round $y$. So who visits all balls of the list visits every open set that is not empty.
:::

:::atom top.orbits.one-orbit-everywhere | One orbit everywhere
Let $X$ be a metric space that is not empty, and $T : X \to X$ continuous. If $X$ is complete and has a countable dense subset, and if one can get from everywhere to everywhere, then some orbit is dense, and the points with a dense orbit are themselves dense. Conversely, if $X$ has no isolated point and some orbit is dense, one can get from everywhere to everywhere.
:::

For doubling we knew such a point already. The theorem needs no digits and names no point. And its proof says more than the theorem. The points with a dense orbit are those that lie in all the sets $G_k$ for the list of balls. The complement of each $G_k$ is closed and contains no ball, so all the others form a meagre set. In this sense *most* points of the circle have a dense orbit under doubling. The points with a cycle or a tail are among the exceptions, and one meets them in every interval. They are not the only ones: one of the problems below has an orbit that never repeats and is still not dense.

:::pause same
Is there also a dense orbit under $c(t) = 2t^2 - 1$ on the interval from $-1$ to $1$?
+++
Yes. The interval is [the shadow of the circle](/read/dev.top.orbits.map-of-systems.shadow-of-a-circle): $h(x) = \cos2\pi x$ turns doubling into $c$, and it is continuous and reaches every point. If the orbit of $x$ comes near every place of the circle, the orbit of $h(x)$ comes near every place of the interval.
:::

## The other direction

Suppose that some orbit is dense. Can one then get from everywhere to everywhere? One waits until the dense orbit is in $U$, and then one waits until it comes to $V$.

:::pause two-points
What is wrong with this for the two points $a$ and $b$ with $T(a) = b$ and $T(b) = b$?
+++
The orbit of $a$ visits both points, so it is dense. But from $b$ one never gets to $a$. The orbit was in $V = \{a\}$ *before* it came to $U = \{b\}$, and it never returns.
:::

In a space without isolated points this cannot happen. There every region contains infinitely many points, so after any finite number of visits something in it is still to be approached, and the orbit must come again.

::drills regions

:::recall guess
This was your guess about the number. Compare:
:::

It visits every interval, and even infinitely often. One such number can be written down, and most numbers do the same. But none of the numbers that one meets every day, the fractions, is among them.

:::write whole-proof proof | A dense orbit, with nothing in front of you
Let $D(x) = 2x$ on the circle. Prove with Baire's theorem, without digits, that some orbit is dense. You may use that the circle is a complete space.
+++ hint
Which list of intervals would you like to visit?
+++
Let $V_1, V_2, \dots$ be a list of all open arcs whose two ends are different fractions, that is, arcs without their ends. For each $k$ let $G_k$ be the set of all $x$ with $D^n(x) \in V_k$ for some $n \ge 0$. As $D^n$ is continuous and $V_k$ is open, the set of all $x$ with $D^n(x) \in V_k$ is open for each $n$. So $G_k$ is a union of open sets, and it is open.

$G_k$ is dense: let $U$ be an arc of the length $l > 0$. Lay it on the line as an interval of the length $l$. Multiplying by $2^n$ makes an interval of the length $2^nl$ of it. For large $n$ this is greater than $1$. Then every point of the circle has one of its numbers in this interval. So $D^n$ carries $U$ onto the whole circle, and some point of $U$ into $V_k$.

By Baire's theorem there is a point $x$ in all $G_k$. Its orbit meets each $V_k$. Every open set that is not empty contains one of the arcs $V_k$. So the orbit is dense.
:::

Suppose that one knows the start of such an orbit only nearly. How far ahead can one then say where it is? This is the subject of [Can one predict a motion whose rule one knows exactly?](/read/dev.top.orbits.predict.fifty-five-steps)

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To visit all regions, write all addresses one after another.
- If one can get from everywhere to everywhere, then one point gets everywhere, provided that the step is continuous, that the space is complete and not empty, and that a list of regions is enough.
- If one can get from everywhere to everywhere, each visit is a wish that holds on an open dense set. In a complete space that is not empty countably many of them can be granted at once.
- One dense orbit does not make the others dense. Look for resting points and cycles.
:::

## Problems

:::write squares proof | An orbit with few places
Let $x$ be the number whose binary digits are $1$ at the places $1, 4, 9, 16, \dots$ and $0$ at all others. Find the limit set of $x$ under doubling. Does the orbit repeat?
+++ hint
How long are the rows of zeros between the ones? What do the first $m$ digits look like after many steps?
+++
Between two ones there are more and more zeros. So for each $m$, once $n$ is large enough, the first $m$ digits after $n$ steps contain at most one $1$.

Let the points at the times $n_1 < n_2 < \dots$ converge. Infinitely many of these points have the same first digit. Keep only these times. Among them infinitely many have the same second digit, and so on. Now take a time from the first selection, a later one from the second, a still later one from the third, and so on. Along these times each single digit is the same from some time on. Let $y$ be the number with these digits. If the first $m$ digits agree, the distance from $y$ is at most $\frac1{2^m}$, so the points tend to $y$. And $y$ has at most one digit $1$, for each of its beginnings has. So the limit is $0$ or $\frac1{2^k}$ with $k \ge 1$.

All these numbers do occur: $k$ places before a late $1$ the point begins with $k - 1$ zeros, a $1$ and then many zeros, so it is close to $\frac1{2^k}$. And in the middle of a long row of zeros the point is close to $0$. So the limit set is $\bigl\{0, \frac12, \frac14, \frac18, \dots\bigr\}$.

The orbit does not repeat, for then the digits would be periodic from some place on, and the rows of zeros would not get longer.
:::

:::write no-dense proof | When no orbit goes everywhere
Let $T$ be a continuous map of a metric space $X$ to itself, and let $f : X \to \mathbb R$ be continuous with $f(T(x)) = f(x)$ for all $x$. Show that $f$ is constant if some orbit is dense. Use this to show that for no $\alpha$ the step $(x, y) \mapsto (x + \alpha, y + 2\alpha)$ on the product of two circles has a dense orbit.
+++ hint
For the second part look for a function on the product of the circles that depends only on $y - 2x$.
+++
Let the orbit of $x$ be dense. On this orbit $f$ has the value $f(x)$ everywhere. Let $y$ be any point. Some points of the orbit converge to $y$, so by continuity $f(y) = f(x)$.

For the second part let $f(x, y) = \cos2\pi(y - 2x)$. This makes sense on the product of the circles, since a whole number added to $x$ or $y$ does not change it, and it is continuous. The step changes $y - 2x$ by $2\alpha - 2\alpha = 0$. So $f$ is kept. It is not constant, so no orbit is dense.
:::
