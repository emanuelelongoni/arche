---
id: dev.top.most.baire.keep-some-room
title: Can countably many thin sets fill the plane?
status: draft
commission: the reading "why-can-small-sets-not" of the inquiry "baire" in docs/proposals/levels
checks: dev.top.most.baire.keep-some-room/checks/
mathematics: dev.top.most.baire.keep-some-room/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

Draw all lines $y = ax + b$ in which $a$ and $b$ are fractions. There are infinitely many, but [they can be put on a list][^list]: a first line, a second, a third, and so on, and each of them has its turn. They come as near to every point of the plane as you like. Is there a point that lies on none of them?

[^list]: ![lines]
  The fractions can be put on a list, and so can the pairs of fractions. Drawn here are only the lines with $a$ among $0, \pm\frac12, \pm1$ and $b$ a multiple of $\frac12$.

There is one that can be named: $(\sqrt2, \sqrt3)$. Suppose that $\sqrt3 = a\sqrt2 + b$. Square it, and $3 = 2a^2 + b^2 + 2ab\sqrt2$. As $\sqrt2$ is not a fraction, $ab = 0$. So $\sqrt3 = b$ or $\sqrt{\frac32} = a$ would be a fraction, and neither is.

That was arithmetic, and it was made to measure for these lines. Now somebody takes the lines away, one after the other, and puts something else in the place of each: a circle, a curve with infinitely many arms, a dust of single points, whatever they like. You are not told what. You are told only that none of these sets contains a disc.

:::write guess line
Is there still a point on none of the sets? What would you like to know about them before you answer?
:::

## Counting is not enough

For the lines there is a second argument, without any arithmetic. Take a vertical line over some number $x$. It meets each of our lines in one point. So on it only the points of a list are lost. And [the points of a line do not fit on a list](/atom/top.trace.interval-uncountable). Something is left over.

This argument knows more than $(\sqrt2, \sqrt3)$ does. It works whenever there is one vertical line that all the sets meet only in the points of a list. But now take the set $S$ of all points $(x, y)$ for which $y$ can be written as $0.d_1d_2d_3\dots$ with [the digits $0$ and $9$ only][^dust], such as $0.9909\dots$ or $0.999\dots = 1$. This set contains no disc, not even a vertical piece of a line, however short. Yet it meets *every* vertical line in [more points than fit on a list][^flip]. After $S$ alone we cannot say any more that hardly anything is lost, and countably many such sets are still to come.

[^dust]: ![dust]
  Which heights are allowed? Those in all the rows. Each row leaves the lowest and the highest tenth of every piece of the row above. Here $0.1 = 0.0999\dots$ is allowed, so the pieces have their ends. The pieces of each row are ten times shorter than those of the row above, so no interval fits into all the rows.

[^flip]: Suppose that these heights are on a list. Form a new one: its $n$th digit is $0$ if the $n$th height on the list has there a $9$, and $9$ if it has a $0$. Then it differs from each height on the list in some digit. And two different rows of the digits $0$ and $9$ never give the same number. If they differ for the first time at the $m$th digit, this makes a difference of $\frac9{10^m}$, and all later digits together can take back at most $\frac1{10^m}$.

So it does not help to count the points of the sets. What we know about them is something else, that there is no room in them. Let us use that.

## A point, and then a better one

Call the sets $F_1, F_2, F_3, \dots$ The set $F_1$ contains no disc, so there is a point $p_1$ off $F_1$. Perhaps there is close to $p_1$ a point $p_2$ that is off $F_2$ as well, close to that one a point $p_3$ off $F_3$ as well, and so on. (For lines there always is. For other sets we shall have to look again.) If each step is much shorter than the one before, the points settle down to some point $p$ of the plane. Is it on none of the sets?

:::pause no
Can one be sure?
+++
Let $F_1$ be the $x$-axis, and let $p_n = \bigl(0, \frac1{2^n}\bigr)$. Every single $p_n$ is off $F_1$. Their limit $(0, 0)$ is on it.
:::

:::note
![limit]
*Every point is off the line, and the limit is on it.* Nobody made a mistake at any single step.
:::

What was wrong? A point off $F_1$ was found and then left again. The steps after it were small, but nothing kept them from creeping back to $F_1$. What we need is not a point. We need *room*: a whole disc off $F_1$, which we promise never to leave.

Is there such a disc? Around $p_1$ there might be none. If $F_1$ consists of all points whose two coordinates are fractions, it contains no disc, and yet every disc contains points of it. This set has to be excluded, and with good reason. For together with the set of all other points, which contains no disc either, it fills the plane: off the first set there is a point, but no point is off the second one as well.

So here is what we should have asked about the sets before we began. A set $F$ is *closed* if every point off $F$ has a disc around it that is off $F$ entirely. Lines and circles are closed, and so is $S$: its complement consists of the points above the height $1$, the points below the height $0$, and the open gaps between the pieces, in all the rows. From now on, let all the sets be closed.

Then one move is always possible, and it is the only move we shall need.

- In every disc there is a point off $F_n$, because $F_n$ does not contain the disc.
- Around this point there is a smaller disc that is off $F_n$ and [still inside the first disc][^shrink].

[^shrink]: If the first disc is taken without its rim. The point then has a positive distance from the rim. Take a small radius, and in the end half of it. Then the new disc is off $F_n$ even with its rim.

Try it. Whatever disc you choose, the next set goes straight through the middle of it.

::live top-most/rooms

## Rooms inside rooms

Now the whole construction. We are given closed sets $F_1, F_2, \dots$, none of which contains a disc, and somewhere a disc $B_0$ without its rim, in which we want to find a point.

[Choose a disc $B_1$][^rooms] inside $B_0$ that is off $F_1$ even with its rim. Inside $B_1$ choose $B_2$, off $F_2$ even with its rim. Go on like this for ever. If some point lies in all these discs, it is off all the sets. In your own game this has begun already. Every point of your last disc is off all the sets that you have dealt with, and nothing that you do inside it can change this.

[^rooms]: ![rooms]
  A disc, a set that crosses it, a disc off this set, the next set, and so on.

:::pause
The discs get smaller and smaller. How small would you make the radii, so that the centres surely come together at a point, and why does this point lie in every disc, or at worst on its rim?
+++
Let the $n$th disc have a radius of at most $\frac1{2^n}$. Let $x_n$ be its centre. All later centres lie in the $n$th disc, so they are closer than $\frac1{2^n}$ to $x_n$. So the centres crowd together, they are a Cauchy sequence, and in the plane they have a limit $x$. From the $n$th on all centres lie in the $n$th disc with its rim, and this is a closed set. So their limit $x$ lies in it too, for every $n$.
:::

That is all. If the radii are small enough, the centres crowd together, and in the plane they have a limit $x$. All centres from the $n$th on lie in $B_n$. So the limit lies in $B_n$ too, or at worst on its rim, for every $n$. The point $x$ lies in $B_1$ with its rim, so it is off $F_1$. It lies in $B_2$ with its rim, so it is off $F_2$. And it lies in $B_0$, where we wanted it.

Look at what the plane had to give. Discs, that is, distances. And a limit for every Cauchy sequence. We never used that the plane is flat, or that it has two dimensions. A space with a distance in which every Cauchy sequence converges is called *complete*. In such a space let us say *ball* for a disc: all points closer to the centre than some radius $r > 0$.

:::atom top.most.baire | Baire’s theorem
Let $X$ be a complete metric space and $U$ an open subset that is not empty.

- If closed sets $F_1, F_2, F_3, \dots$ together contain $U$, then one of them contains a ball that lies in $U$.
- If $G_1, G_2, G_3, \dots$ are open and dense, then some point of $U$ lies in all of them.
:::

A set is *dense* if it has a point in every ball. The two sentences [say the same thing][^same], once about what is lost and once about what remains. In the first form the theorem is turned round. We began with closed sets that contain no ball, and found that they do not fill $U$. For this it is enough that none of them contains a ball *that lies in* $U$, since all our balls were chosen inside $U$. So if countably many closed sets do fill $U$, one of them contains such a ball. This is the *Baire category theorem*.

[^same]: Let $F$ be the complement of $G$. Then $F$ is closed exactly if $G$ is open. And $F$ contains no ball exactly if every ball has a point in $G$, that is, if $G$ is dense. So the first sentence gives the second. For the way back, suppose that no $F_n$ contains a ball that lies in $U$. Outside $U$ the set $F_n$ may well contain balls. So let $G_n$ consist of all points off $F_n$ and all points that have a ball around them without points of $U$. This set is open. It is dense: a ball without points of the second kind meets $U$, so it contains a ball that lies in $U$, and there it has a point off $F_n$. By the second sentence some point of $U$ lies in all $G_n$, and this point is off all $F_n$.

For the lines of the beginning we now have three arguments. They need very different things.

::proofs three-ways

::drills room

## Among the fractions

Now let the space consist of the fractions only, on the line, with the usual distance. Put them on a list $q_1, q_2, q_3, \dots$, and let $F_n$ contain the one point $q_n$. Each of these sets is closed. None contains a ball, for in every ball there are infinitely many fractions. And together they are the whole space. So here the conclusion of the theorem is false. One of its hypotheses must fail.

:::pause
Play the game with rooms in this world, against these sets. Where does the proof break?
+++
Choose an interval off $q_1$, inside it one off $q_2$, and so on. Every step can be done, with fractions as centres and radii as small as we wish. The centres crowd together. But now the word *limit* fails. No fraction is in all the intervals, since each fraction $q_n$ was left out at the $n$th step. The centres close in on a number that is not a fraction.
:::

So the game is not lost among the fractions. It finds something, but what it finds lives outside this world. On the whole line the same game shows once more that there are numbers other than fractions, and it finds one in every interval.

It shows more than that. Nothing was used about the fractions except that they stand on a list. Take *any* list of real numbers, and let $F_n$ contain only the $n$th of them. The theorem gives a number that is not on the list. For this argument the space must be complete, and a single point must never be a ball. A point that has a ball for itself alone is called *isolated*.

:::atom top.most.baire | Complete and without isolated points: no list is enough
Let $X$ be a complete metric space without isolated points, let $G_1, G_2, \dots$ be open and dense, and let $U$ be open and not empty. Then the points of $U$ that lie in all $G_n$ do not fit on a list.
:::

For suppose that they are on a list $x_1, x_2, \dots$ Take from each $G_n$ the one point $x_n$ away. What remains is still open. It is still dense, because a ball that meets $G_n$ contains a smaller ball inside $G_n$, and this is more than a single point. So by the theorem some point of $U$ is in all $G_n$ and different from all $x_n$. That contradicts the list.

::drills fractions

## A word for small

We have met a kind of smallness that has nothing to do with counting, nor with area. It deserves names.

:::atom top.most.meagre | Nowhere dense, meagre, most
Let $X$ be a space.

- A set $A$ is *nowhere dense* if its closure contains no open set except the empty one.
- A set is *meagre* if it is a union of countably many nowhere dense sets.
- *Most points* of $X$ have a property if the points without it form a meagre set.
:::

The closure of $A$ consists of [all points that $A$ touches](/read/dev.top.nearness.touching.from-outside). So the closed sets without a disc are the closed nowhere dense sets of the plane, and a set that is not closed has to pass the test together with everything it touches.

| On the line | nowhere dense? | meagre? |
| --- | --- | --- |
| the whole numbers | yes | yes |
| the heights in $S$: $0.d_1d_2d_3\dots$ with digits $0$ and $9$ only | yes | yes |
| the fractions | no, they touch every number | yes, they are countably many points |
| the numbers that are not fractions | no | no |
| an interval with more than one point | no | no |

In the last two lines the theorem speaks. An interval is not meagre: closed sets without a ball do not fill it. And if the numbers that are not fractions were a union of countably many nowhere dense sets, we could add the single fractions to them, and the whole line would be meagre.

The gain of the word is this. *If each of countably many properties holds for most points, then most points have all of them.* For countably many meagre sets together are again meagre, a list of lists being again a list. No fixed percentage between $0$ and $100$ behaves like this. Two properties that hold for $99$ points in a hundred may hold together for only $98$, and after a hundred properties nothing need be left. (The two ways to speak can even [contradict each other](/read/dev.top.most.two-mosts.halving-the-umbrellas).) So it is enough to deal with one property at a time. For a walker with equal strides, for instance, it is enough to show for each $N$ that most strides hit one of infinitely many small targets after the step number $N$. Then most strides [hit infinitely many of them](/read/dev.top.most.one-bound.hair-wide-targets).

But a warning belongs to it. Among the fractions every set is meagre. So there most points have any property you like, also one that no point has at all. The word *most* is honest only in a space where no open set is meagre, except the empty one. Baire's theorem says that the complete spaces are of this kind. So are some spaces that look full of holes, [the numbers that are not fractions among them](/read/dev.top.metrisation.polish.walls-at-the-holes).

::drills words

:::recall guess
This was your guess. Compare:
:::

What one has to know is not how many points the sets have, nor how thin they look. It is that each of them is closed and contains no disc, and that they fit on a list. Did you ask for one of these? The plane has to bring something too: it is complete.

:::write whole-proof proof | The theorem, with nothing in front of you
Let $X$ be a complete metric space, not empty, and let $F_1, F_2, \dots$ be closed sets none of which contains a ball. Prove that some point of $X$ lies in none of them. Mark the place where it is used that the sets are closed, and the place where completeness is used.
+++ hint
Do not choose points. Choose balls, each inside the one before.
+++ hint
How small must the $n$th ball be, so that the centres form a Cauchy sequence? And why does the limit not slip out of the $n$th ball?
+++
Let $B_0$ be any ball. Suppose that an open ball $B_{n-1}$ has been chosen. It is not contained in $F_n$, so it has a point off $F_n$. **As $F_n$ is closed**, some ball around this point is off $F_n$, and we may take it so small that it lies in $B_{n-1}$. Halve its radius, and halve it again until it is at most $2^{-n}$. This gives a ball $B_n$ with centre $x_n$ and radius $r_n \le 2^{-n}$ such that all points at a distance of at most $r_n$ from $x_n$ lie in $B_{n-1}$ and off $F_n$.

For $m \ge n$ the centre $x_m$ lies in $B_n$, so $d(x_m, x_n) < 2^{-n}$. So the centres form a Cauchy sequence, and **as $X$ is complete** they have a limit $x$. From $d(x_m, x_n) < r_n$ for all $m \ge n$ follows $d(x, x_n) \le r_n$. So $x$ is off $F_n$, for every $n$.
:::

The same theorem also finds curves, if the points of the space are functions: [a continuous function without a slope anywhere](/read/dev.ana.second-proofs.nowhere.one-more-wish), found by one wish after another.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To keep a condition for ever, do not keep a point. Keep a little room around it.
- In a complete space that is not empty, countably many demands can be met one at a time, if *every* ball contains a smaller one in which the next demand is met everywhere. Choose each ball with its rim inside the one before, and let the radii go to $0$.
- A set can be small because it has few points, or because there is no room even in its closure: it is nowhere dense. Countably many nowhere dense sets together are called meagre, and countably many meagre sets together are meagre again, in every space. What a complete space adds is that a meagre set never contains a ball.
- If countably many closed sets fill a complete space that is not empty, look for the ball in one of them.
- *Most* is a promise. Ask first whether the space can keep it.
:::

## Problems

:::write curves proof | Graphs, lying and standing
Let $f_1, f_2, \dots$ and $g_1, g_2, \dots$ be continuous functions from the line to the line. Show that some point $(x, y)$ of the plane satisfies none of the equations $y = f_n(x)$ and none of the equations $x = g_n(y)$. Is there such a point in every disc?
+++ hint
What does the set of all $(x, y)$ with $y = f_n(x)$ look like above a single $x$? Why is it closed?
+++
The set $F_n$ of all $(x, y)$ with $y = f_n(x)$ is closed: if points $(x_k, y_k)$ of it converge to $(x, y)$, then $y_k = f_n(x_k)$ tends to $f_n(x)$, since $f_n$ is continuous, so $y = f_n(x)$. It contains no disc, for a disc contains two points with the same $x$ and different $y$. In the same way the set of all $(x, y)$ with $x = g_n(y)$ is closed and contains no disc. These are countably many sets. By Baire's theorem they do not contain any disc, so in every disc there is a point on none of them.
:::

:::write distances proof | Never a fraction away
Show that there is a point of the plane whose distance from every point with two rational coordinates is irrational. Then find a second proof, which counts points on a line instead.
+++ hint
For one point $q$ with rational coordinates and one fraction $r \ge 0$, which points have the distance $r$ from $q$?
+++
For each point $q$ with rational coordinates and each fraction $r \ge 0$ let $C_{q,r}$ be the set of all points at the distance $r$ from $q$. This is a circle, or for $r = 0$ a single point. It is closed and contains no disc. There are countably many pairs $(q, r)$. So by Baire's theorem some point lies on none of these circles, and there is one in every disc.

By counting: a line meets each circle in at most two points. So the circles together meet it only in the points of a list, and the points of a line do not fit on a list.
:::

::problem x.top.most.shift
