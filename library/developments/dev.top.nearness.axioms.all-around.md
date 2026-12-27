---
id: dev.top.nearness.axioms.all-around
title: Which sets lie all around a point?
status: draft
commission: the reading "what-surrounds-a-point" of the inquiry "without-distance" in docs/proposals/levels, lane topology of docs/commissions/first-readings/README.md
checks: dev.top.nearness.axioms.all-around/checks/
mathematics: dev.top.nearness.axioms.all-around/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Here is a strip of pixels, one for each integer. It goes on for ever in both directions. Two pixels are near each other if they [stand side by side][^strip]. So let us say that a set lies all around a pixel if it contains the pixel and the two next to it.

[^strip]: ![strip]
  The shaded set $\lbrace 2, 3, 4, 5, 6 \rbrace$ lies all around $3$, $4$ and $5$, which have a dot. It contains $2$ and $6$ too, but does not lie around them.

That sounds sensible. From it we make a [space][^space] in the most natural way: a set shall be *open* if it lies all around each of its pixels.

[^space]: A *space* is a set in which certain subsets are called open, so that the empty set and the whole are open, the *union* of any family of open sets (all points that lie in at least one of them) and the *intersection* of any two (the points that lie in both). [Where this comes from](/read/dev.top.limits.continuity.open-sets-only).

:::pause
Which sets of pixels are open?
+++
The empty set, since it has no pixels at which something could go wrong. Now let an open set contain some pixel. Then it contains the next one, and the next one after that, and so on in both directions. So it is the whole strip. And the whole strip is open.
:::

Only the empty set and the whole strip are open. We began with a clear idea of what is near, and the open sets have forgotten all of it. By small steps one gets everywhere.

:::write guess line
On the real line all goes well. There a set lies all around $x$ if it contains an open interval in which $x$ lies. What do the pixels do wrong? Guess in one line.
:::

## All around

Let us first say what we want, in a space that is already there.

:::atom top.nearness.neighbourhood | Neighbourhoods
Let $X$ be a space and $x$ a point. A set $N \subseteq X$ is a *neighbourhood* of $x$ if there is an open set $U$ with $x \in U \subseteq N$. We also say that $N$ lies *all around* $x$.
:::

A neighbourhood [need not be open][^blob]. On the line, all $t$ with $-1 \le t \le 1$ form a neighbourhood of $0$, and of each number between $-1$ and $1$. They do not form a neighbourhood of $1$, because every open set around $1$ contains numbers greater than $1$.

[^blob]: ![blob]
  $N$ is a neighbourhood of $x$, because an open set $U$ around $x$ has room in it. It is not a neighbourhood of $y$, on its rim.

An open set is a neighbourhood of each of its points: take the set itself for $U$. And the converse holds. If $N$ is a neighbourhood of each of its points, then each point has an open set around it inside $N$, and $N$ is the union of all these. So the open sets are exactly those that [lie all around each of their points][^flower]. We used the same recipe for the pixels, but there we had only declared which sets are to lie all around.

:::aloud
$x \in U \subseteq N$ | x is in U, and U is contained in N
$\lbrace 2, 3, 4 \rbrace$ | the set with the elements two, three, four
:::

[^flower]: A picture for this: a point of an open set is never on its edge. Whichever point one takes, the set goes on a little on all sides.

::drills around

## Three rules, and a fourth

Now the other way round. Suppose that somebody tells us for each point $x$ which sets are to be its neighbourhoods. When is there a space in which they really are? In every space three things are plain.

- Each point has a neighbourhood, and every neighbourhood of $x$ contains $x$.
- A set that contains a neighbourhood of $x$ is itself a neighbourhood of $x$.
- If $N$ and $N'$ are neighbourhoods of $x$, so is $N \cap N'$. For if $U \subseteq N$ and $U' \subseteq N'$ are open sets around $x$, then $U \cap U'$ is one too, and it lies in $N \cap N'$.

This looks like a complete list. Let us try it on the pixels, where the neighbourhoods of $n$ are to be all sets that contain $n - 1$, $n$ and $n + 1$.

:::pause yes
Do the pixels obey the three rules?
+++
Yes, all three. The whole strip belongs to $n$, and each set that belongs to $n$ contains $n$. A larger set still contains the three pixels. And if two sets contain the three pixels, so does their intersection.
:::

And yet no space has these neighbourhoods. For in a space with these neighbourhoods the open sets would be the two that we found, and then the only neighbourhood of a pixel would be the whole strip. So the list is not complete. Something is true in every space that the three rules do not say.

Look at $N = \lbrace -1, 0, 1 \rbrace$. It is supposed to lie all around $0$. But around which pixels does it lie? Only around $0$ itself, [not even around the pixels next to it][^thin]. On the line this cannot happen. If $N$ contains an interval without its ends, and $x$ in it, then $N$ lies all around each point of this interval. A neighbourhood of $x$ is also a neighbourhood of all points close enough to $x$.

[^thin]: ![thin]
  Below each set stand the points that it lies all around. On the strip, for $\lbrace -1, 0, 1 \rbrace$, only one is left. For an interval on the line without its ends, nothing is lost.

:::atom top.nearness.axioms | Four rules for neighbourhoods
Let $X$ be a set, and for each $x$ in $X$ let certain subsets of $X$ be called *around* $x$. Suppose that

1. at least one set is around $x$, and each set around $x$ contains $x$;
2. a set that contains a set around $x$ is around $x$;
3. the intersection of two sets around $x$ is around $x$;
4. if $N$ is around $x$, then there is a set $M$ around $x$ such that $N$ is around every point of $M$.

Then there is exactly one *topology* on $X$, that is, one choice of open sets that makes $X$ a space, in which the neighbourhoods of each $x$ are the sets around $x$. Its open sets are the sets that are around each of their points. Conversely, in every space the neighbourhoods obey the four rules.
:::

In a space the fourth rule holds with $M = U$, an open set with $x \in U \subseteq N$. So let the four rules be given, and call a set open if it is around each of its points. The first three rules [give a topology][^threerules], and the fourth is not needed for that. The pixels have shown the same: they do have a topology, but the wrong one.

[^threerules]: The empty set has no points. By 1 and 2 the whole is around each point. If $x$ lies in a union of open sets, it lies in one of them, which is around $x$, and by 2 so is the union. For the intersection of two open sets use 3.

What is left to show is that the neighbourhoods in this space are the sets we began with. If $x \in U \subseteq N$ with $U$ open, then $U$ is around $x$, and $N$ too, by the second rule. Now let $N$ be around $x$. We need an open set with $x$ in it and inside $N$. Which one? Here is a candidate for which we need not choose anything:

$$U = \text{the set of all points } y \text{ such that } N \text{ is around } y .$$

It contains $x$, and it lies in $N$ by the first rule. [Is it open?][^core] Let $y$ be a point of $U$. By the fourth rule there is a set $M$ around $y$ such that $N$ is around every point of $M$. But that says $M \subseteq U$. So $U$ is around $y$, by the second rule.

[^core]: ![core]
  $N$ is around each point of the shaded set $U$. The fourth rule gives each point $y$ of $U$ a set $M$ around $y$, and this set stays inside $U$.

And why is there only one such topology? Because the neighbourhoods tell which sets are open.

::live top-nearness/own-strip

::drills rules

:::note
*You may have met the first three rules.* They say that the sets around $x$ form [a filter](/read/dev.top.net.recover.stages), all of whose members contain $x$. Three rules speak of one point at a time. The fourth is the only one that ties the points to each other.
:::

## Where the room comes from

On the line the fourth rule was plain to see. Let us look at any set with [a distance][^distance] $d$. As before, a set is around $x$ if it contains the ball $B(x, r)$, that is, all points $y$ with $d(y, x) < r$, for some $r > 0$. The first two rules are clear, and for the third one takes the smaller of the two radii. Why does the fourth rule hold?

:::aloud
$B(x, r)$ | the ball around x with radius r
$d(x, y)$ | the distance from x to y
:::

[^distance]: Numbers $d(x, y) \ge 0$, with $d(x, y) = 0$ exactly if $x = y$, with $d(x, y) = d(y, x)$, and with the *triangle inequality* $d(x, z) \le d(x, y) + d(y, z)$.

Let $y$ be a point of $B(x, r)$. Then $d(y, x) < r$, so $s = r - d(y, x)$ is greater than $0$. This is [the room that is left at $y$][^room]. If $d(z, y) < s$, then

$$d(z, x) \le d(z, y) + d(y, x) < s + d(y, x) = r .$$

So $B(y, s) \subseteq B(x, r)$. The ball around $x$ is around each of its points. So it is open, and this is the fourth rule: if $N$ contains $B(x, r)$, take $M = B(x, r)$.

[^room]: ![room]
  The nearer $y$ is to the rim, the smaller is the ball around $y$. But there always is one.

:::pause
The pixels have a distance too: $d(m, n) = |m - n|$. The pixel $n$ and the two next to it are those $m$ with $d(m, n) \le 1$. Why does the argument not save them?
+++
Because they insist on one fixed radius. A set around $n$ had to contain everything up to the distance $1$. At the pixel next to $n$ the room that is left is $1 - 1 = 0$, and with no room there is no set around it. With "for some $r > 0$" any smaller radius will do as well. One may take $r = \tfrac12$, and then the pixel alone is enough. So this distance gives the space in which every set is open. "Near" is not a distance that one fixes in advance. Each set around $x$ may bring its own radius.
:::

Since only small balls matter, different distances can have the same open sets.

:::atom top.nearness.metric-topology | When two distances agree
Two distances $d$ and $e$ on a set $X$ give the same open sets if and only if, for each $x$ and each $r > 0$, the ball of radius $r$ around $x$ for each of the two contains a ball around $x$ for the other.
:::

For then a set that contains a ball of one kind around $x$ [contains one of the other kind][^nested], so the same sets are around $x$. Conversely, suppose that the open sets are the same. The ball of radius $r$ for $d$ is open, and so it contains a ball around $x$ for $e$. In the same way for $e$ and $d$.

[^nested]: ![nested]
  A square in a disc in a square in a disc. Measure the distance in the plane as usual, or take the larger one of the differences of the two coordinates: the open sets are the same.

::drills fit

## One point at a time

A map is [continuous][^continuous] if the points that it sends into an open set always form an open set. This speaks of the whole space at once. Now that we know what lies around a point, we can ask about a single point.

[^continuous]: For distances this says the same as the definition with $\varepsilon$ and $\delta$ at every point. [Why this is so](/read/dev.top.limits.continuity.open-sets-only).

Take the function $f$ on the real line with [$f(x) = x$ if $x$ is a fraction (a rational number), and $f(x) = 0$ if not][^dust]. Near $0$ it behaves well: all values near $0$ are near $f(0) = 0$, since $|f(x)| \le |x|$. At every other point it jumps wildly. We want to say that $f$ is continuous at $0$ and nowhere else.

[^dust]: ![dust]
  Every interval contains fractions and numbers that are not fractions, so both lines are everywhere full of gaps. The pen cannot show this.

First we try: "if $V$ is open and $f(0) \in V$, then the points sent into $V$ form an open set." Let $V$ be all numbers between $-1$ and $1$. Into $V$ go the fractions between $-1$ and $1$, and all numbers that are not fractions. This set is not open: it contains $\sqrt 5$, but no interval around $\sqrt 5$. And still it lies all around $0$. So continuity at a point has to be said with neighbourhoods.

:::atom top.nearness.at-a-point | Continuous at a point
A map $f : X \to Y$ between spaces is *continuous at $x$* if for every neighbourhood $N$ of $f(x)$ the points that $f$ sends into $N$ form a neighbourhood of $x$.

A map is continuous if and only if it is continuous at every point.
:::

If $f$ is continuous and $N$ is a neighbourhood of $f(x)$, take an open $V$ with $f(x) \in V \subseteq N$. The points sent into $V$ form an open set, which contains $x$, and all of them are sent into $N$. Conversely, let $f$ be continuous at every point, and let $V$ be open. If $x$ is sent into $V$, then $V$ is a neighbourhood of $f(x)$, and $f$ is continuous at $x$. So the set of points sent into $V$ is a neighbourhood of each of *its* points, and that means that it is open.

::drills where

:::recall guess
This was your guess about the pixels. Which of the four rules does it speak of?
:::

:::write whole-proof proof | From the four rules to an open set, without looking back
Let $X$ be a set, and for each $x$ in $X$ let certain subsets of $X$ be called around $x$, such that the four rules hold: at least one set is around $x$, and each contains $x$; a larger set is around $x$ too; so is the intersection of two; and if $N$ is around $x$, there is a set $M$ around $x$ such that $N$ is around every point of $M$. Call a set open if it is around each of its points. Prove: if $N$ is around $x$, there is an open set $U$ with $x \in U \subseteq N$. Which of the rules do you use, and where?
+++ hint
Do not choose. Which points of $N$ are safe?
+++ hint
Let $U$ be the set of all $y$ such that $N$ is around $y$.
+++
Let $U$ be the set of all $y$ such that $N$ is around $y$. Then $x \in U$. If $y \in U$, then $y \in N$ by the first rule, so $U \subseteq N$.

To see that $U$ is open let $y \in U$. By the fourth rule there is a set $M$ around $y$ such that $N$ is around every point of $M$. So every point of $M$ is in $U$, that is, $M \subseteq U$. By the second rule $U$ is around $y$. This holds for each $y$ in $U$, so $U$ is open. The third rule was not used. It is needed for the intersection of two open sets.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To test an idea of nearness, ask what happens when one takes small steps one after the other.
- When a list of rules looks complete, try it on an example that you know to be bad.
- If you need a set and nothing tells you which, take all points that do what you want.
- Do not fix in advance how near is near. Let each set bring its own radius.
- A statement about a whole space is often the same statement at each point. Then ask what the point needs.
:::

## Problems

:::write steps proof | Steps in a group
Let $G$ be a group and $S$ a subset that contains the identity $e$. For $x \in G$ let $xS$ be the set of all products $xs$ with $s \in S$, and call a set around $x$ if it contains $xS$. (The pixels are the case of the integers with addition and $S = \lbrace -1, 0, 1 \rbrace$.) Show that the first three rules hold. Then show that the fourth holds if and only if $st \in S$ for all $s$ and $t$ in $S$. What are the sets $xS$, and which sets are open, if $G$ is finite and the fourth rule holds?
+++ hint
It is enough to try the fourth rule with $N = xS$, the smallest set around $x$. The smallest possible $M$ is $xS$ as well.
+++ hint
In a finite group a non-empty subset $S$ with $st \in S$ for all $s, t \in S$ is a subgroup.
+++
The whole group is around $x$, and $x = xe$ lies in each set around $x$. A larger set still contains $xS$, and so does the intersection of two sets that contain it.

Suppose that $st \in S$ for all $s, t \in S$, and let $N$ contain $xS$. Take $M = xS$. A point of $M$ is $y = xs$, and $yS = xsS \subseteq xS \subseteq N$. So $N$ is around $y$. Conversely, let the fourth rule hold, and take $x = e$ and $N = S$. There is a set $M$ that contains $S$ such that $S$ is around each point $s$ of $M$. So $sS \subseteq S$ for all $s \in S$.

If $G$ is finite, then $S$ is now a subgroup, because it is not empty. The sets $xS$ are its left cosets. A set is open if with each point $x$ it contains the whole coset $xS$, so the open sets are the unions of cosets. So the set $S$ of steps may be large, if two steps one after the other are again a step.
:::

:::write sees proof | Who sees whom
On a set $X$ let a relation be given, "$x$ sees $y$", in which every point sees itself. Call a set around $x$ if it contains all points that $x$ sees. The first three rules hold, as before. What must be true of the relation for the fourth rule to hold? If it holds, describe the smallest open set that contains a given point.
+++ hint
What does the smallest set around $x$ look like? Around which points must it be?
+++
Let $S_x$ be the set of all points that $x$ sees. The fourth rule holds if and only if $x$ sees $z$ whenever $x$ sees $y$ and $y$ sees $z$.

Suppose that the relation has this property and that $N$ contains $S_x$. Take $M = S_x$. If $y \in S_x$, then $S_y \subseteq S_x \subseteq N$, so $N$ is around $y$. Conversely, let the fourth rule hold, and take $N = S_x$. There is $M \supseteq S_x$ such that $N$ is around every point of $M$. If $x$ sees $y$, then $y \in M$, so $S_x$ is around $y$, and it contains every $z$ that $y$ sees.

If the fourth rule holds, then $S_x$ is around each of its points, so it is open. And every open set that contains $x$ is around $x$, so it contains $S_x$. Hence $S_x$ is the smallest open set that contains $x$.
:::

:::write bounded proof | No distance greater than one
Let $d$ be a distance on $X$. Let $e(x, y)$ be the smaller one of the numbers $d(x, y)$ and $1$. Show that $e$ is a distance and that it gives the same open sets as $d$. Do the open sets always tell whether the distances are bounded?
+++ hint
For the triangle inequality look first at the case that $d(x, y)$ or $d(y, z)$ is at least $1$.
+++
We have $e(x, y) \ge 0$, and $e(x, y) = 0$ exactly if $d(x, y) = 0$, so exactly if $x = y$. And $e(x, y) = e(y, x)$. For the triangle inequality let $x, y, z$ be given. If $d(x, y) \ge 1$ or $d(y, z) \ge 1$, then $e(x, y) + e(y, z) \ge 1 \ge e(x, z)$. If both are less than $1$, then $e(x, y) + e(y, z) = d(x, y) + d(y, z) \ge d(x, z) \ge e(x, z)$.

For a radius $r \le 1$ the balls of $d$ and of $e$ around $x$ are the same. So each ball, of whatever radius, contains one of the other kind, and the open sets are the same. For $e$ no two points have a distance greater than $1$. On the real line $|x - y|$ can be as large as one likes, and $e$ cannot, but the open sets are the same. So in general the open sets do not tell whether the distances are bounded.
:::
