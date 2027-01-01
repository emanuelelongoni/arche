---
id: dev.top.connected.intervals.nobody-at-a-border
title: Can a space be painted in two colours so that nobody lives at a border?
status: draft
commission: the reading "what-map-two-colours-detect" of the inquiry "connected" in docs/proposals/levels
mathematics: dev.top.connected.intervals.nobody-at-a-border/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes: []
---

Paint every positive fraction. If its square is less than $2$ it becomes blue, and if its square is greater than $2$ it becomes red. [No fraction is left over][^root]. So $1.41421356$ is blue and $1.41421357$ is red. And still nobody lives at a border: around each fraction there is a stretch, to both sides, in which [all fractions have its own colour][^stretch].

[^root]: There is no fraction whose square is $2$. [What is missing between the fractions?](/read/dev.ana.line.supremum.the-missing-border)

[^stretch]: ![fractions]
  If $r^2 < 2$, then $x^2 < 2$ for all $x$ near enough to $r$, since $x^2$ depends continuously on $x$. The same holds with $>$. Between the colours there is a place, but no fraction lives there.

Now paint all *real* numbers from $1$ to $2$. The number $1$ is to be blue and $2$ red. Again each number shall have a stretch around it, however short, in which all numbers have its own colour. (At $1$ and at $2$ the stretch goes to one side only.) You may choose the stretches as short as you like, and a different length for each number.

:::write guess line | Can it be done?
Guess, and say in one line what your guess rests on.
:::

## Walk, and see where it ends

Let us try to show that it cannot be done. Start at $1$. It is blue, and so is its stretch. Go forward to a number inside this stretch. It is blue too, and it has a stretch of its own, so one can go on. Every step leads from a blue number to a blue number. So one never meets a red one, and $2$ is blue.

:::pause
This argument proves too much. It would forbid the painting of the fractions too. Where is the gap?
+++
The stretches may become shorter and shorter, and then infinitely many steps need not get past some number. For the fractions one can even watch it happen. Begin with $r = 1$, and go from $r$ to $\frac{2r + 2}{r + 2}$, again and again:
$$1, \quad \frac43, \quad \frac75, \quad \frac{24}{17}, \quad \dots$$
Each fraction is [greater than the one before, and all are blue][^climb]. One climbs without end and never gets past $\sqrt 2$.
:::

[^climb]: Let $r' = \frac{2r + 2}{r + 2}$. Then $r' - r = \frac{2 - r^2}{r + 2}$ and $r'^2 - 2 = \frac{2(r^2 - 2)}{(r + 2)^2}$. So from $r^2 < 2$ follow $r' > r$ and $r'^2 < 2$. The steps come as near to $\sqrt 2$ as one likes. On our walk $r \ge 1$ and $r^2 < 2$. So $(r + 2)^2 \ge 9$, and the positive number $2 - r'^2$ is at most $\frac29$ of the positive number $2 - r^2$. Hence it tends to $0$, and $\sqrt 2 - r = \frac{2 - r^2}{\sqrt 2 + r}$ does so too.

So the next step is the wrong thing to ask for. We should ask for the place where the steps pile up. Among the fractions nobody is there. Among the real numbers there is always [somebody][^sup].

[^sup]: A nonempty set of real numbers that does not go beyond some number has a *least upper bound*: a number $s$ such that no element of the set is greater than $s$, while every smaller number is exceeded by some element.

Let $T$ consist of all numbers $t$ from $1$ to $2$ such that *everything* from $1$ to $t$ is blue. The number $1$ is in $T$, and no element of $T$ is greater than $2$. Let $s$ be the least upper bound of $T$.

*The place $s$ is inhabited.* It lies between $1$ and $2$, so it has been painted, and it has [a stretch of its own colour][^reach].

[^reach]: ![reach]
  The stretch around $s$ reaches back over some $t$ of $T$. So $t$ and $s$ are both blue, and so is the whole stretch. If $s < 2$, as drawn here, it also reaches beyond $s$.

*The stretch reaches back.* No number smaller than $s$ is an upper bound of $T$. So some $t$ in $T$ lies in the stretch of $s$. This $t$ is blue, so the whole stretch is blue. From $1$ to $t$ everything is blue anyway. Hence everything from $1$ to $s$ is blue.

*The stretch reaches forward.* If $s$ were less than $2$, there would be numbers beyond $s$ in its stretch, and everything up to them would be blue. They would belong to $T$, although they are greater than $s$. So $s = 2$, and $2$ is blue.

But $2$ was to be red. It cannot be done.

:::recall guess
If your guess was that somewhere a last blue number must be followed by a first red one, look again. No number is followed by another one. What decides is the place $s$ at which the blue numbers pile up, and that a real number lives there.
:::

:::pause
Say the same three sentences for the painted fractions between $1$ and $2$. Which is the first that fails?
+++
The first. The set $T$ consists of the blue fractions, and it has no least upper bound *among the fractions*. Every upper bound is red, and from a red fraction $r$ the rule $r \mapsto \frac{2r + 2}{r + 2}$ leads to a smaller one that is red too. The place where the walk piles up is empty.
:::

::drills walk

## In one piece

The question makes sense in every space. Give each point one of the two colours $0$ and $1$ so that each point has a neighbourhood in its own colour. Let us call this a *colouring*. If $\lbrace 0, 1 \rbrace$ gets the topology in which [every subset is open][^discrete], then a colouring of $X$ is nothing but a continuous map $k : X \to \lbrace 0, 1 \rbrace$. For both say that the points with the colour $0$ form an open set, and that those with the colour $1$ do.

[^discrete]: This is called the *discrete* topology. Each point stands alone, since it is a neighbourhood of itself.

:::atom top.connected.in-one-piece | Spaces in one piece
A space is *connected*, or *in one piece*, if it has at least one point and is not the union of two disjoint nonempty open subsets. A part of a space is connected if it is connected [as a space of its own][^part].
:::

[^part]: A subset of a part $A$ is open *in* $A$ if it consists of the points of $A$ in some open set of the whole space. [What does a part inherit?](/read/dev.top.built.patching.cut-and-join)

:::atom top.trace.test | The test with two colours
A space with at least one point is connected if and only if every continuous map from it to $\lbrace 0, 1 \rbrace$ is constant.
:::

If a colouring uses both colours, then the points of each colour form two open sets as in the definition. Conversely, if a space is the union of two disjoint nonempty open subsets, send the points of one to $0$ and those of the other to $1$. Behind each subset of $\lbrace 0, 1 \rbrace$ there is then nothing, or one of the two sets, or the whole space, and all of these are open. So the map is continuous, and it is not constant.

:::note
*Nobody at home.* The empty space can be painted in one way only, so some authors call it connected. We do not, for the reason for which $1$ is not called a prime number. Later we shall divide each space into pieces, and "in one piece" should mean *exactly* one.
:::

The definition also tells us that there is always a border, if we look at it from the other side.

:::pause
Let $X$ be connected, and let $A$ be a part of $X$ that is neither empty nor everything. Why is there a point of $X$ such that each of its neighbourhoods contains points of $A$ and points outside $A$?
+++
Paint $A$ blue and the rest red. If there were no such point, then each point would have a neighbourhood in one colour, which is then its own. So this would be a colouring that uses both colours, and $X$ is connected.
:::

It is [no part of the bargain][^whose] that this point belongs to $A$, or that it does not.

[^whose]: Let $X$ be the line. If $A$ consists of all $x < 0$, the only border point is $0$, and it lies outside. If $A$ consists of all $x \le 0$, the border point is $0$ again, and it lies in $A$.

## The parts of the line

We know one interval now, from $1$ to $2$. What did the proof use about these numbers? The numbers $1$ and $2$ themselves played no part. One thing was needed: the place $s$ had to be inhabited. It lies between two painted numbers. So everything goes well if with two numbers all numbers between them are painted.

:::atom top.connected.intervals | The connected parts of the line
Let $E$ be a set of real numbers with at least one element. It is connected if and only if with any two numbers $a < b$ it contains all numbers between them.
:::

Suppose that $E$ has this property, and that it carries a colouring. Take two numbers $a < b$ in $E$. All numbers from $a$ to $b$ belong to $E$. Now put $a$ for $1$ and $b$ for $2$ in our proof: it shows that $b$ has the colour of $a$. So there is only one colour.

If $E$ does not have the property, then for some $a$ and $b$ in $E$ [a number $c$ between them is missing][^missing]. Paint the numbers of $E$ below $c$ blue, and those above $c$ red. This is a colouring, and it uses both colours.

[^missing]: ![missing]
  One missing number is enough. No point of the set has to look across the gap.

So the connected parts of the line are the intervals, with or without their ends, bounded or not. The whole line is one of them, and so is a single number.

Here is a set of your own. Take numbers out of it and put them back.

::live top-connected/own-set

::drills line

## Colours travel backwards

Let $f : X \to Y$ be a continuous map, and let $X$ be in one piece. The points $f(x)$ form the *image* $f(X)$, a part of $Y$. Can it be in two pieces? Suppose that somebody has painted it. Then give to each point $x$ of $X$ [the colour of $f(x)$][^pull].

[^pull]: ![pull]
  A painting below gives a painting above. The point $x$ asks $f(x)$ for its colour.

This is a colouring of $X$. If $f(x)$ has a neighbourhood in its own colour, then all points near $x$ are sent into it, since $f$ is continuous. But $X$ has only one colour. So all points $f(x)$ have the same colour, and this is the whole image.

:::atom top.trace.image | Continuous images
If a space is connected and a map is continuous on it, then the image is connected.
:::

If the map goes to the real numbers, the image is a connected part of the line, and we know these. So we get a theorem on all connected spaces at once:

> Let $f$ be a continuous real function on a connected space. If $f$ takes the values $a < b$, then it takes every value between them.

If the space is an interval, this is the *intermediate value theorem*, the old theorem that [a continuous real function on an interval takes every value between any two of its values][^ivt]. The interval was needed only because it is in one piece.

[^ivt]: [Why is no value skipped?](/read/dev.ana.cont.universal-chord.kilometre-nobody-ran)

Turned round, the theorem is the easiest way to show that a space falls apart. Find a continuous function that has values below $c$ and above $c$, and never the value $c$.

:::pause
Take all pairs $(x, y)$ of real numbers with $xy \ne 1$, as a part of the plane. Is this space connected?
+++
No. The function $xy$ is continuous on it. It has the value $0$ at $(0, 0)$ and the value $4$ at $(2, 2)$, and never the value $1$.
:::

And now the other direction.

:::pause no
Let $f : X \to Y$ be continuous, and let $X$ and $Y$ be connected. If $B$ is a connected part of $Y$, do the points that $f$ sends into $B$ always form a connected part of $X$?
+++
Take the map $x \mapsto |x|$ from the line to itself. The single number $1$ is connected. Behind it lie $1$ and $-1$, and nothing between them.

A colouring can always be carried back along a continuous map, but not always forward. If two points with different colours have the same image, what colour should the image get?
:::

:::note
![fold]
*Two places, one image.* On the horizontal axis lie the places $-1$ and $1$, and on the vertical axis their common image $1$.
:::

Look at your own set once more, now together with its image under $x \mapsto |x - 4|$. This map folds the line at $4$.

::live top-connected/own-set show=image

On $[0, 1]$ one knows more. A continuous real function there also [has a greatest and a least value](/read/dev.ana.cont.extreme.fastest-kilometre). So its image is in one piece, and it has a greatest and a least number.

::drills maps

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To show that a space is in one piece, name one of its points. Then show that in every colouring all points have the colour of this one.
- To show that a space with a point is not, name two disjoint nonempty open parts that together are everything, or find a continuous real function that skips a value between two of its values.
- If a walk goes forward and never gets past some number, do not ask for the next step. Ask for the least upper bound of the places it reaches, and whether that number belongs to the space.
- A colouring can be carried back along every continuous map. That is why images of connected spaces are connected.
- What holds near every point need not hold for the whole. In a space in one piece, one thing does carry over: what is constant near every point is constant.
:::

## Problems

:::write memory proof | From memory
Let $a < b$ be real numbers, and let $k$ be a continuous map from $[a, b]$ to $\lbrace 0, 1 \rbrace$, where every subset of $\lbrace 0, 1 \rbrace$ is open. Prove that $k(a) = k(b)$, without looking back.
+++ hint
Let $s$ be the least upper bound of all $t$ such that $k$ is constant from $a$ to $t$.
+++ hint
Why has $s$ the colour of $a$? Then: why is $s = b$?
+++
Let $T$ be the set of all $t \in [a, b]$ such that $k$ is constant on $[a, t]$. It contains $a$ and is bounded by $b$. Let $s$ be its least upper bound. Then $a \le s \le b$. Since $k$ is continuous at $s$, there is $\delta > 0$ such that $k(x) = k(s)$ for all $x \in [a, b]$ with $|x - s| < \delta$.

As $s$ is the least upper bound, there is $t \in T$ with $s - \delta < t \le s$. So $k(s) = k(t) = k(a)$, and $k$ has the value $k(a)$ on $[a, t]$ and at all $x \in [a, b]$ with $|x - s| < \delta$. These are all points of $[a, b]$ below $s + \delta$.

If $s < b$, some of these points are greater than $s$, and they belong to $T$. This is impossible. So $s = b$, and $k(b) = k(s) = k(a)$.
:::

:::write anything proof | More than two colours
Let $X$ be a connected space and $S$ any set. Let $f : X \to S$ be a map such that every point of $X$ has a neighbourhood on which $f$ is constant. Show that $f$ is constant.
+++ hint
Choose a point $p$ and use only two colours.
+++
Choose $p \in X$. Paint $x$ blue if $f(x) = f(p)$ and red if not. Each point has a neighbourhood on which $f$ is constant, so all points of this neighbourhood have one colour. This is a colouring. Since $X$ is connected and $p$ is blue, all points are blue.

:::

:::write distances proof | Countably many points with a distance
Let $X$ be a space with a distance $d$, and let $x \ne y$ be two of its points.

(a) Let $X$ be connected. Show that for every number $c$ with $0 \le c \le d(x, y)$ there is a point $z$ with $d(x, z) = c$.

(b) Conclude that a connected space with a distance and at least two points is not countable.

(c) Now let $X$ be countable. Paint it with two colours, both of them used, so that each point has a neighbourhood in its own colour.
+++ hint
Look at the function that sends each point to its distance from $x$.
+++ hint
For (c): [no interval with more than one point is countable](/read/dev.ana.line.equivalent-forms.six-promises). So some distance does not occur.
+++
(a) Let $g(z) = d(x, z)$. By the triangle inequality $|g(z) - g(w)| \le d(z, w)$, so $g$ is continuous. It takes the values $0$ and $d(x, y)$, so on a connected space it takes every value between them.

(b) If $X$ were countable, $g$ would take only countably many values. By (a) it takes all values from $0$ to $d(x, y)$, and $d(x, y) > 0$. An interval with more than one point is not countable.

(c) The function $g$ has only countably many values. So there is a number $c$ with $0 < c < d(x, y)$ that it does not take. Paint $z$ blue if $d(x, z) < c$, and red if $d(x, z) > c$. No point is left over. Since $g$ is continuous, each point has a neighbourhood in its own colour. The point $x$ is blue and $y$ is red.

The painted positive fractions are a case of this. Take $x = \frac12$, $y = 2$ and $c = \sqrt 2 - \frac12$. All distances between fractions are fractions, so $c$ does not occur, and for $z > 0$ the condition $|z - \frac12| < c$ says just that $z < \sqrt 2$.
:::

:::write roots short | The square roots of one
Let $X$ be a space with at least one point. The continuous real functions on $X$ can be added and multiplied, value by value. How many of them satisfy $f^2 = 1$, if $X$ is connected? And if $X$ is a union of three disjoint nonempty connected open parts? Which spaces with at least one point have exactly two solutions?
+++ hint
What are the possible values of such an $f$?
+++
If $f^2 = 1$, then each value of $f$ is $1$ or $-1$, and $f$ is a colouring with these two colours. The points with $f(x) = 1$ are those with $f(x) > 0$, so they form an open set, and the others do too. If $X$ is connected, $f$ is constant, and there are two solutions, $1$ and $-1$.

In the second case $f$ is constant on each of the three parts, and the values can be chosen freely, because the parts are open. So there are $2 \cdot 2 \cdot 2 = 8$ solutions.

If $X$ has a point and is not connected, it carries a colouring with both colours. This gives a solution $f$ that is not constant, and $1$, $-1$, $f$, $-f$ are four solutions. So there are exactly two if and only if $X$ is connected. The ring of these functions knows whether the space is in one piece. [Where does the square of $1$ have more roots?](/read/dev.ring.splitting.idempotent.one-element)
:::
