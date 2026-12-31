---
id: dev.top.compact.peano-curve.yes-and-no
title: How does one name every point with yes and no?
status: draft
commission: the reading "what-yes-no-questions-reach" of the inquiry "compact" in docs/proposals/levels
mathematics: dev.top.compact.peano-curve.yes-and-no/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes: []
---

Write a time between $0$ and $1$ in base three, for example $\frac34 = 0.202020\dots$ Suppose that only the digits $0$ and $2$ occur. Read $0$ as *no* and $2$ as *yes*, and write $1$ for yes and $0$ for no. Deal the answers out in turn, the first to $x$, the second to $y$, the third to $x$ again, and so on. Then read both lists in base two.

At the time $\frac34$ the answers are $1, 0, 1, 0, \dots$ So $x = 0.111\dots = 1$ and $y = 0.000\dots = 0$. At the time $\frac14 = 0.020202\dots$ one is at the opposite corner, $(0, 1)$. At $\frac13 = 0.0222\dots$ one is at $(\frac12, 1)$, and at $\frac23 = 0.2000\dots$ at $(\frac12, 0)$. *Between* $\frac13$ and $\frac23$ [there is no such time][^digit-one]. So one walks straight down from one place to the other, at constant speed. One does the same in every such gap: one walks at constant speed along the segment from the place at its beginning to the place at its end.

[^digit-one]: The first digit of these times is $1$. The time $\frac13$ itself can be written as $0.1000\dots$ and as $0.0222\dots$, and we take the second.

::live top-compact/square-walk

:::write guess line | Does it miss anything?
A walk along finitely many segments covers no area at all, and the square has an area. Are there points of the square to which this walk never comes? And does it jump? Write down what you believe, and why.
:::

## Every place has a time

Let us ask the other way round. We want to be at a given place, say $x = \frac13$ and $y = \frac23$. In base two these are $x = 0.010101\dots$ and $y = 0.101010\dots$ Shuffle the two lists like two halves of a pack of cards:
$$0, 1, \; 1, 0, \; 0, 1, \; 1, 0, \; \dots$$
So the time is $0.02200220\dots$ in base three, which is $\frac3{10}$. At this time one is at $(\frac13, \frac23)$.

This works for every place, because [every number between $0$ and $1$ has a list of digits in base two][^two-lists], and we may prescribe both lists as we like. *So the walk misses no point of the square.* This was the surprising half, and it was the easy one.

[^two-lists]: Some numbers have two lists: $\frac12$ is $0.1000\dots$ and also $0.0111\dots$ In base three only the lists with digits $0$ and $2$ count here, and no number has two of these.

:::pause
The place $(\frac12, 0)$ has more than one time of this kind. Find two.
+++
For $y = 0$ all answers are no. For $x = \frac12$ there are the lists $1, 0, 0, \dots$ and $0, 1, 1, 1, \dots$ The first gives the time $0.2000\dots = \frac23$. The second gives the answers $0, 0, 1, 0, 1, 0, \dots$, so the time $0.00202020\dots = \frac19 \cdot \frac34 = \frac1{12}$.
:::

::drills times-and-places

## When are two lists near?

It remains to see that the walk does not jump. For this we look at the lists themselves. Let $S$ be the set of all endless lists of zeros and ones, the *Cantor space*. Two lists are *near* if they agree in many places at the beginning. As a distance we may take
$$d(a, b) = \sum_{n \ge 1} \frac{|a_n - b_n|}{2^n}.$$

If two lists agree in the first $n$ places, their distance is at most $2^{-n}$. If the distance is less than $2^{-n}$, they agree in the first $n$ places. So [a sequence of lists converges exactly if each single place finally stands still][^coordinate].

[^coordinate]: So this is the topology of the product: to control a list means to control finitely many of its places.

Is $S$ compact? Take any sequence of lists. Infinitely many of them have the same first answer. Keep these, and forget the rest. Infinitely many of *these* have the same second answer. Keep these. And so on. Now take the first list of the first selection, the second list of the second one, [the third list of the third one][^diagonal]. From its $n$-th term on, this *diagonal sequence* belongs to the $n$-th selection. So its $n$-th place stands still. The diagonal sequence converges.

[^diagonal]: ![diagonal]
  Each row is a selection from the row above. The marked terms form a subsequence that belongs, up to finitely many terms, to every row.

The same selection works if in each place one can only choose a convergent subsequence. Then each place of the diagonal sequence converges, and need not stand still. This is enough for the distance too. The places after the $N$-th contribute at most $2^{-N}$ together, and the first $N$ places are as near as one likes from some term on. Conversely, if the distance of two lists is small, they are near in each single place.

:::atom top.compact.countable-product | A list of compact spaces
Let $X_1, X_2, \dots$ be spaces with distances $d_n \le 1$. On the space of all lists $x = (x_1, x_2, \dots)$ with $x_n \in X_n$ let $d(x, y) = \sum 2^{-n} d_n(x_n, y_n)$. A sequence of lists converges if and only if it converges in every place. If all $X_n$ are compact, this space is compact.
:::

For [products of any number of spaces](/read/dev.top.compact.tychonoff.shoes-and-socks) one needs more. For a list of spaces with distances the diagonal is enough.

## Short gaps, short walks

A list $a$ belongs to the time $c(a) = \sum 2 a_n 3^{-n}$. Let $C$ be the set of all these times.

If two lists agree in the first $n$ places, their times differ by at most $3^{-n}$. So $c$ is continuous. If they differ for the first time in the place $n$, then their times differ by [at least $3^{-n}$][^differ]. So *near times in $C$ have lists that agree for long*. Such lists give near places: if they agree in the first $2n$ places, then $x$ and $y$ each change by at most $2^{-n}$. As long as the time stays in $C$, nothing jumps.

[^differ]: The place $n$ contributes $2 \cdot 3^{-n}$, and all later places together at most $3^{-n}$.

Since $S$ is compact, its image $C$ is compact, and so it is a closed subset of the line. A time $t$ outside of $C$ therefore lies in a gap, between a last time $u$ of $C$ before it and a first time $v$ of $C$ after it. In this gap one walks straight from the place $g(u)$ to the place $g(v)$.

*Inside a gap nothing jumps.* It remains to look at a time $t$ in $C$. Let first $t < 1$, and look at the times after $t$. If a gap begins at $t$, one starts to walk straight from $g(t)$, and there is no jump. Otherwise there are times of $C$ after $t$, [as near to $t$ as one likes][^squeeze]. Let $\varepsilon > 0$. Choose a time $t'$ of $C$ after $t$, so near to $t$ that all times of $C$ from $t$ to $t'$, both included, have their places in the disc of radius $\varepsilon$ around $g(t)$. Now let $s$ be a time in a gap, between $t$ and $t'$. This gap begins after $t$, and it ends at $t'$ or before. So both ends of the straight walk lie in the disc, and with them *the whole segment*. So $g(s)$ lies in the disc too. For $t > 0$ and the times before $t$ it is the same.

[^squeeze]: ![squeeze]
  Below: the times, sketched at an early stage, with a gap between the times $t$ and $t'$ of $C$. Above: this gap is walked down a vertical segment to the right of $g(t)$, and a disc contains each segment between two of its points.

:::atom top.compact.peano-curve | A curve that fills a square
There is a continuous map from the interval $[0, 1]$ to the square $[0, 1] \times [0, 1]$ that reaches every point of the square.
:::

:::note
![walks]
The straight walks between the times $0, \frac13, \frac23, 1$, and between $0, \frac19, \frac29, \frac13, \frac23, \frac79, \frac89, 1$. The long middle walk stays as it is for ever.
:::

:::pause no
Can a path fill the square and come to each point only *once*?
+++
No. A continuous bijection from a compact space to a Hausdorff space is [a homeomorphism](/read/dev.top.finite.new-point.over-the-top). If one takes an inner point out of the interval, two pieces remain. If one takes any point $p$ out of the square, it stays in one piece: two other points can be joined by a segment or, if $p$ lies on it, by a way with one corner that avoids $p$. So there is no homeomorphism.
:::

:::recall guess
The walk comes to every point, and it does not jump. Every early stage of it consists of finitely many segments and covers no area. Only the whole walk fills the square.
:::

## Any shape will do

What have the first two answers told us? The first answer says whether we are in the left or the right half, and the second, whether in the lower or the upper half. So two answers name [one of four quarters][^quarters]. The next two answers name a quarter of the quarter. *Dealing out the digits is cutting the square into smaller and smaller pieces.* An endless list of answers names one point.

[^quarters]: ![quarters]
  Two answers name a quarter, four answers one of $16$ small squares. The pieces have common edges, and there a point has more than one name.

Can this be done with a circle, a ball together with its surface, or a crooked compact thing? One needs only pieces, and compactness gives them.

:::atom top.compact.cantor | Nonempty compact spaces with a distance come from coin tosses
Let $X$ be a nonempty compact space with a distance. There is a continuous map from the space $S$ of all endless lists of zeros and ones to $X$ that reaches every point of $X$.
:::

*The pieces.* [For every radius finitely many balls make up $X$](/read/dev.top.compact.three-forms.one-more-axis). The closure of a ball of radius $r$ has a diameter of at most $2r$. So for every size there are finitely many closed sets of at most this diameter that together make up $X$. Take such sets with diameters of at most $\frac12$. If there are, say, $5$ of them, three answers are enough to name them, for there are $8$ lists of three answers. Give each piece one list of its own. The three lists that are left become second names for three of the pieces. *Every list must name some piece, and every piece must have a name. Nobody asks for only one name.*

Now cut each piece $P$ again. Take finitely many closed sets with diameters of at most $\frac14$ that make up $X$, and use their intersections with $P$, as far as these are not empty. Name them by the next few answers. And so on.

*The points.* An endless list names a sequence of nonempty closed pieces, each inside the one before, with diameters that tend to $0$. In a compact space such pieces [have a common point](/read/dev.top.tube.projection.light-from-above), and here it is only one. This is the point of the list. If two lists agree for long, their points lie in the same small piece. So the map is continuous. And if a point is given, one can choose a piece that contains it, then a piece of this piece, and so on. This gives a list for the point.

:::pause
Where did we use that $X$ is compact? There are two places.
+++
There are only *finitely* many pieces at each step, so finitely many answers are enough to name them. And the pieces that a list names have a common point. For the fractions between $0$ and $1$ the first would still work, but some lists would name no point.
:::

::drills lists-and-pieces

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- An endless list of yes and no is a point of a compact space. Two lists are near if they agree for long.
- Deal the answers out to two coordinates, and every point of the square has a list. Put the lists into the interval of time and walk straight across the gaps, and a path fills the square.
- It does not jump, because the ends of a short gap have near places, and the segment between them stays near.
- Every nonempty compact space with a distance is a continuous image of the space of lists: cut it into finitely many small pieces, again and again.
- If one names the points of the square or of the interval in this way, some points have more than one name. This cannot be avoided, because the space of lists falls into two open pieces, and these two spaces do not.
:::

## Problems

:::write middle proof | In the middle of the square
Find all times whose digits in base three are only $0$ and $2$ at which the walk is in the middle of the square, at $(\frac12, \frac12)$. Is it there at other times too?
+++ hint
In how many ways can $\frac12$ be written in base two?
+++ hint
For the last question look at the longest gap.
+++
The number $\frac12$ has exactly two lists, $1, 0, 0, 0, \dots$ and $0, 1, 1, 1, \dots$ For after the first digit $1$ nothing may be added, and after the first digit $0$ all others are needed. So there are four ways to choose the lists for $x$ and $y$. Shuffle them.

- Both $1, 0, 0, \dots$: the answers are $1, 1, 0, 0, \dots$, and the time is $\frac23 + \frac29 = \frac89$.
- Both $0, 1, 1, \dots$: the answers are $0, 0, 1, 1, 1, \dots$, and the time is $0.00222\dots = \frac19$.
- $x$ with $1, 0, 0, \dots$ and $y$ with $0, 1, 1, \dots$: the answers are $1, 0, 0, 1, 0, 1, \dots$ The time is $\frac23 + 2 \left( \frac1{3^4} + \frac1{3^6} + \cdots \right) = \frac23 + \frac1{36} = \frac{25}{36}$.
- $x$ with $0, 1, 1, \dots$ and $y$ with $1, 0, 0, \dots$: the answers are $0, 1, 1, 0, 1, 0, \dots$ The time is $\frac29 + 2 \left( \frac1{3^3} + \frac1{3^5} + \cdots \right) = \frac29 + \frac1{12} = \frac{11}{36}$.

Two different lists of answers never have the same time, so these are all, and they are different.

There is exactly one other time. Between $\frac13$ and $\frac23$ one walks straight from $(\frac12, 1)$ to $(\frac12, 0)$, and at the time $\frac12$ one is in the middle.

In every other gap the first digit is $0$ or $2$. Its two ends have lists that agree up to some place. There the earlier end has $0$ and the later end has $1$. After it the earlier end has only the digit $1$, for if a $0$ came later, one could change it to $1$ and would get a time of $C$ inside the gap. In the same way the later end has only the digit $0$ after it. So the lists go on with $0, 1, 1, \dots$ and $1, 0, 0, \dots$ Therefore one coordinate is the same at both ends, and the other one is not, for there the late digits are all $1$ at one end and all $0$ at the other. If the lists agree in the first two places or more, both ends lie in the same closed quarter of the square. The middle of the square is a corner of this quarter, so it can only be an end of the segment. If it is one, the time of this end belongs to $C$ and is among the four that we have counted. If they agree in the first place only, the gap is the one between $\frac19$ and $\frac29$ or the one between $\frac79$ and $\frac89$. One walks from $(\frac12, \frac12)$ to $(0, \frac12)$ or from $(1, \frac12)$ to $(\frac12, \frac12)$, and again the middle is only an end.
:::

:::write memory proof | From memory
Prove that there is a continuous map from $[0, 1]$ onto the square. Say what the map is at the times whose digits are $0$ and $2$, and at the other times. Prove that it reaches every point and that it is continuous.
+++ hint
How much do two times differ at least if their lists differ for the first time in the place $n$?
+++
For a list $a$ of zeros and ones let $c(a) = \sum 2 a_n 3^{-n}$ and $h(a) = \left( \sum a_{2n - 1} 2^{-n}, \sum a_{2n} 2^{-n} \right)$. Every number in $[0, 1]$ has digits in base two, so $h$ reaches every point of the square.

If $a$ and $b$ differ for the first time in the place $n$, then $|c(a) - c(b)| \ge 2 \cdot 3^{-n} - 3^{-n} = 3^{-n}$. So $c$ is one to one. Let $C$ be its image, and let $g(c(a)) = h(a)$. If two times in $C$ differ by less than $9^{-n}$, their lists agree in the first $2n$ places, and the places differ by at most $2^{-n}$ in each coordinate. So $g$ is continuous on $C$.

The space of lists is compact and $c$ is continuous, so $C$ is closed. It contains $0$ and $1$. A time outside $C$ lies in an interval $(u, v)$ with $u, v \in C$ and no point of $C$ in between. There let $g$ be linear, from $g(u)$ to $g(v)$.

On each gap $g$ is continuous. Let $t \in C$, and let $t_k \to t$ with $t_k > t$. If a gap begins at $t$, then finally all $t_k$ lie in it, and $g(t_k) \to g(t)$. Otherwise, for $\varepsilon > 0$ there is a $t' > t$ in $C$ such that the places of all times of $C$ in $[t, t']$ lie in the disc of radius $\varepsilon$ around $g(t)$. If $t_k < t'$ lies in a gap, both ends of the gap lie in $[t, t']$. So the segment between their places lies in the disc, and $g(t_k)$ too. From the left it is the same.
:::

:::write cube proof | Infinitely many dimensions
Let $Q$ be the space of all endless lists $(x_1, x_2, \dots)$ of numbers $x_n$ with $0 \le x_n \le 1$, with the distance $d(x, y) = \sum_{n \ge 1} 2^{-n}|x_n - y_n|$. Is there a continuous map from the interval $[0, 1]$ to $Q$ that reaches every point of $Q$?
+++ hint
First find a continuous map from the space of lists of zeros and ones onto $Q$. You need not deal out any digits.
+++ hint
How does one check that a map into $Q$ is continuous?
+++
Yes. By the theorem on lists of compact spaces $Q$ is a compact space with a distance. By the last theorem there is a continuous map from $S$ onto $Q$. As $c$ is a continuous bijection from the compact space $S$ to $C$, its inverse is continuous. So there is a continuous map $g$ from $C$ onto $Q$.

In each gap $(u, v)$ walk straight in every coordinate: the $n$-th coordinate of $g$ goes linearly from its value at $u$ to its value at $v$. The values stay in $[0, 1]$. For one coordinate this is a function from $[0, 1]$ to $[0, 1]$ that is continuous on $C$ and linear in the gaps. The argument with the disc, now with a small interval in its place, shows that it is continuous. A sequence in $Q$ converges if it converges in every coordinate. So the whole map is continuous. It reaches every point of $Q$ already at the times of $C$.

One can also deal out the digits directly: let the answers with the numbers $2^{n - 1} (2k - 1)$, for $k = 1, 2, 3, \dots$, be the digits of $x_n$. Every number $1, 2, 3, \dots$ is of this form for exactly one $n$ and one $k$.
:::
