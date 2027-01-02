---
id: dev.geo.helly.middle.endless-vote
title: Has a cloud a middle?
status: draft
commission: the reading "is-there-middle" of the inquiry "helly" in docs/proposals/levels (issue 3234)
mathematics: dev.geo.helly.middle.endless-vote/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes: []
---

Three friends live at the corners of a triangle and want to agree on a place to meet. They vote. If two places are proposed, everybody votes for the one that is nearer to home. Whoever has equal distances to both does not vote.

Whatever place is proposed, somebody finds another one that gets at least two of the three votes against it. And against this one there is another, and so on. *The voting never ends.*

:::write guess line | Write your guess
Now a thousand friends live somewhere in the plane. Is there always a place against which no other one gets more than, say, $700$ votes?
:::

## Why the voting goes on

:::pause
A place $p$ is proposed. Find a place that is nearer to two of the three friends.
+++
The three lines through two corners each have no common point. So $p$ is not on one of them, say not on the line $AB$. Let $q$ be [the foot of the perpendicular][^foot] from $p$ to this line. By the theorem of Pythagoras $|A - p|^2 = |A - q|^2 + |q - p|^2$. So $q$ is nearer to $A$ than $p$, and in the same way nearer to $B$.
:::

[^foot]: ![foot]
  From $p$ to the foot $q$: both $A$ and $B$ come nearer.

On a street it is different. If everybody lives on a line, there is a place that no other place on the street beats: the *median*. At least half of the people live there or to its left, and at least half there or to its right. Whoever proposes a place further to the right loses all those who live at the median or to its left.

So let us look for a median in the plane. What should it be?

:::pause
Who prefers a place $y$ to a different place $c$? Describe the region in which these people live.
+++
Those who are nearer to $y$. They live on one side of the line that halves the segment from $c$ to $y$ and is perpendicular to it. The others, who prefer $c$ or do not mind, live in a *closed half-plane that contains $c$*.
:::

*So $c$ is a good place if every closed half-plane that contains $c$ contains many people.* On a line the half-planes are half-lines, and each half-line that contains the median has at least half of the people.

## A false median

A first idea: take the median of the first coordinates and the median of the second ones.

:::pause
$50$ people live at $(-1, 2)$, $50$ at $(2, -1)$, and one at $(0, 0)$. Where does this idea lead? Find a half-plane that contains this place and very few people.
+++
Both medians are $0$, so it leads to $(0, 0)$. The two large groups satisfy $x + y = 1$. So the half-plane $x + y \le 0$ contains only [one of the $101$ people][^false]. Against the place $\left(\frac12, \frac12\right)$ this median loses by $1$ to $100$.
:::

[^false]: ![false]
  Two large groups and one person at $0$. The medians in the two directions lead to $0$.

What went wrong? We have asked in two directions only, to the right and up. The danger came from a third one. *All directions must be asked at once.*

And one must not ask for too much. With three friends at the corners of a triangle every place lies in a closed half-plane that contains at most one of them. A half is more than one can get.

:::atom geo.helly.false-half | Half of the points on every side
For every finite set $X$ of points of the plane there is a point $c$ such that every closed half-plane that contains $c$ contains at least half of the points of $X$.
:::

::live geo-helly/own-middle

## Look at the large groups

We want a place $c$ such that every half-plane through it or around it contains at least a third of the $n$ points. There are infinitely many half-planes. How can one point suit all of them?

Turn it round. When is $c$ a bad place? If some half-plane contains $c$ and less than a third of the points. Then *more than two thirds* of the points lie on the other side, and $c$ is not in their hull. So:

*If $c$ lies in the hull of every group with more than two thirds of the points, it is a good place.* (Such a place is called a *centre point* of the cloud.)

There are only finitely many groups, and their hulls are convex sets. We ask for a common point of many convex sets. [Three at a time are enough](/read/dev.geo.helly.few.crumbs-and-coin).

:::pause
Take three groups, each with more than $\frac23n$ of the $n$ points. Why do their hulls have a common point?
+++
Count what they miss. Each group misses less than $\frac n3$ of the points. Together they miss less than $n$. So some point is missed by none of the three. It belongs to all three groups, and so it lies in all three hulls.
:::

That is the whole proof. Any three of the hulls have a common point, so all of them have one, by Helly's theorem. If there are fewer than three such groups, the same count gives a common point at once.

:::atom geo.helly.middle | Every cloud has a middle
Let $d \ge 1$, and let $x_1, \dots, x_n \in \mathbb{R}^d$ with $n \ge 1$, where points may be repeated. There is a point $c \in \mathbb{R}^d$ such that for every closed half-space $H$ with $c \in H$ at least $\frac n{d+1}$ of the indices $i$ satisfy $x_i \in H$.

The number $\frac1{d+1}$ cannot be replaced by a larger one that depends only on $d$.
:::

On a line this is one half: the median. In the plane it is a third, and in space a quarter. For the last sentence one puts the points at the corners of a simplex, equally many at each. In the plane these are the three friends.

The middle need not be a single place. For nine crumbs all good places together form [a convex region][^region], what is left when one takes away every half-plane with fewer than three crumbs.

[^region]: ![region]
  Nine crumbs and the region of the good places, as exactly as a drawing can show it. Every closed half-plane that contains a good place contains at least three crumbs.

::drills middle

## What it means for the vote

If a place $c$ as in the theorem is proposed, nobody can beat it badly.

:::pause
There are $1000$ friends in the plane. How many of them can prefer another place $y$ to $c$, at most?
+++
Those who do not prefer $y$ live in a closed half-plane that contains $c$. There are at least $\frac{1000}3$ of them, so at least $334$. So at most $666$ prefer $y$. This number can occur: let $334$ friends live at $c$ and $666$ at $y$. Then each closed half-plane that contains $c$ contains at least $334$ friends, and exactly $666$ prefer $y$.

And at least $334$ prefer $c$. For the line through $c$ perpendicular to the segment from $c$ to $y$ also bounds a closed half-plane that contains $c$, on the side away from $y$. At least $334$ friends live there, and all of them are nearer to $c$ than to $y$.
:::

So $700$ votes are never reached. But a majority against $c$ may well exist. *The voting can go on for ever, and still there is a place that never loses worse than two to one.*

This middle has another good property, and the mean has not got it. Let one of the $1000$ friends move very far away, as far as one likes. The mean goes the same way, without any bound. A middle in the sense of the theorem stays among the others.

:::pause
Why can one friend, or even $300$ of the $1000$, not pull the middle far away?
+++
Let the other $700$ live in a disc. Suppose the middle $c$ were outside of this disc. Then there is a closed half-plane that contains $c$ and does not meet the disc. It contains at most the $300$ who have moved. But it must contain at least $334$ friends.
:::

:::write whole-proof proof | The middle, from memory
Let $n$ points of the plane be given, where points may be repeated. Prove that there is a point $c$ such that every closed half-plane that contains $c$ contains at least $\frac n3$ of the points.
+++ hint
Which convex sets should have a common point?
+++
If $n = 0$, every point $c$ will do. Let $n \ge 1$. Consider all groups of more than $\frac{2n}3$ of the $n$ points, and their hulls. Three such groups miss less than $\frac n3$ points each, so less than $n$ together. So one of the $n$ points belongs to all three, and it lies in the three hulls. If there are at least three groups, Helly's theorem in the plane gives a point $c$ that lies in the hulls of all of them. If there are one or two, the count shows directly that they have a common point. (There is at least one, the group of all points.)

Let $H$ be a closed half-plane with $c \in H$, and suppose that it contains less than $\frac n3$ of the points. Then more than $\frac{2n}3$ of them lie in the complement of $H$. The complement is convex, so the hull of this group lies in it, and $c$ is not in this hull. This contradicts the choice of $c$.
:::

:::recall guess
There is a place against which no other one gets more than $666$ of the $1000$ votes, because every half-plane that contains it has at least a third of the friends. This was your guess for the thousand friends:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If a few chosen directions are fine, others may still be bad. Ask for all of them at once.
- Turn a condition round: a place is good if it lies in the hull of every large group.
- To show that a few large groups have a common member, count what they miss.
- In dimension $d$ one gets the share $\frac1{d+1}$, and no more. The corners of a simplex show it.
- The middle does not follow a few points that run away. The mean can be pulled away by a single one.
:::

## Problems

::problem x.geo.helly.vote

:::write two-colours proof | One cut for every group
A cake is so thin that we take it for a part of the plane, and this part is convex. It is cut by a straight line through a point $c$ on it. On the cake lie $n \ge 1$ cherries.

(a) Show that $c$ can be chosen such that, whatever the line through $c$, *each* of the two pieces gets at least a third of the cherries. A cherry on the line is counted for both pieces.

(b) Now there are $n$ cherries and also $m \ge 1$ nuts. Show by an example that there need not be a point $c$ that is good for both at once.

(c) Show that nevertheless there is *one line* such that each closed side of it has at least a third of the cherries and at least a third of the nuts.
+++ hint
(c) Two points lie on a line.
+++
(a) Take the $c$ from the proof of the theorem. It lies in the hull of every group of more than two thirds of the cherries. The two closed sides of a line through $c$ are closed half-planes that contain $c$. So each contains at least $\frac n3$ of the cherries. All cherries together are such a group, so $c$ lies in their hull. So it lies on the cake, because the cake is convex.

(b) Let all cherries lie at one place and all nuts at another one. For the cherries only their own place is good: another place $c$ lies in a closed half-plane that contains no cherry. For the nuts it is the same, and the two places are different.

(c) Let $c$ be good for the cherries and $c'$ for the nuts. Take the line through $c$ and $c'$, or any line through $c$ if $c = c'$. Each of its closed sides contains both $c$ and $c'$. 

*In fact there is even a line such that each closed side has at least half of the cherries and at least half of the nuts.* This needs another idea: one turns a direction $u$ of length $1$ slowly. Let $a(u)$ be the median of the numbers $u \cdot x$ for the cherries $x$, where one takes the mean of the two middle numbers if $n$ is even. Let $b(u)$ be the same for the nuts. Both change continuously with $u$. For if each of the numbers $u \cdot x$ changes by at most $\varepsilon$, the one at place $k$ in their order also changes by at most $\varepsilon$: at least $k$ of the new numbers are at most the old one plus $\varepsilon$, and the same holds with old and new exchanged. Also $a(-u) = -a(u)$ and $b(-u) = -b(u)$. If $a(u) = b(u)$ in the direction in which we begin, we are done. Otherwise $a - b$ has opposite signs at the beginning and at the end of half a turn, so somewhere in between $a(u) = b(u)$. The line of all $x$ with $u \cdot x = a(u)$ is the one we want.
:::
