---
id: dev.top.nearness.preorders.arrows-between-points
title: What is a topology on a finite set?
status: draft
commission: the tangent "what-is-a-finite-space" of the inquiry "without-distance" in docs/proposals/levels, lane topology of docs/commissions/first-readings/README.md
checks: dev.top.nearness.preorders.arrows-between-points/checks/
mathematics: dev.top.nearness.preorders.arrows-between-points/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

How many topologies are there on a set with three points? A topology is a choice of subsets that are called open. The empty set and the whole have to be open. For each of the other $6$ subsets we may say yes or no. That makes $2^6 = 64$ candidates, and for each one we would have to check [unions and intersections][^axioms].

[^axioms]: A *topology* on a set tells which subsets are open: the empty set, the whole, all unions of open sets and the intersection of any two. [Which sets lie all around a point?](/read/dev.top.nearness.axioms.all-around)

One can do this in an hour, and one learns nothing from it. Or one can draw arrows between three points. Then the answer, $29$, takes a few minutes, and one sees [all of them at once][^nine]. But what have arrows to do with open sets?

[^nine]: ![nine]
  All shapes of a space with three points. How to read them is told below. The number below a shape says how many different topologies one gets by writing $1, 2, 3$ at its points. Together these are $29$.

## Each point has a smallest open set

On the real line there is no smallest open set around $0$. Whatever interval we take, there is a smaller one. In a finite space this cannot happen. There are only finitely many open sets around a point $x$, so their intersection is open. It is the smallest open set that contains $x$. Let us call it $U_x$.

These few sets tell everything. If a set $U$ is open and $x$ is in it, then $U_x \subseteq U$. So $U$ is the union of the sets $U_x$, for all $x$ in $U$. On three points one needs to know only three sets, $U_1$, $U_2$ and $U_3$.

:::pause
Can we choose the sets $U_x$ as we like, if only $x$ is in $U_x$? Try it with $U_1 = \lbrace 1, 2 \rbrace$, $U_2 = \lbrace 2, 3 \rbrace$ and $U_3 = \lbrace 3 \rbrace$.
+++
No. The set $U_2$ would be the smallest open set around $2$. But $U_1$ is open and contains $2$ as well, so $U_2$ would have to be contained in $U_1$. It is not, because of $3$.
:::

So there is a condition. If $y$ is in $U_x$, then $U_y \subseteq U_x$. Let us write "$y$ is in $U_x$" as a relation between points. We write $x \le y$, and draw an arrow from $x$ to $y$, if every open set that contains $x$ also contains $y$. This makes sense in every space, finite or not. Two laws hold.

- $x \le x$ for every $x$.
- If $x \le y$ and $y \le z$, then $x \le z$.

For the second, let an open set contain $x$. Then it contains $y$, and therefore $z$.

:::aloud
$x \le y$ | x is less than or equal to y
$U_x$ | U x
:::

:::atom cat.examples.monotone-maps | Preorders
A relation with these two laws is called a *preorder*.
:::

It need not be an order as we know it from numbers. Two points may be [incomparable][^words], with neither $x \le y$ nor $y \le x$. And two different points may satisfy both $x \le y$ and $y \le x$. Then every open set contains both of them or neither, and the open sets cannot tell them apart.

[^words]: A preorder in which $x \le y$ and $y \le x$ hold together only for $x = y$ is a *partial order*. If moreover any two elements are comparable, the order is *total*, as for numbers.

## And back again

Now start from any preorder on any set. Which sets shall be open? If $x$ is in an open set and $x \le y$, then $y$ has to be in it. Let us ask for nothing else. We call a set *open* if with each point $x$ it contains all $y$ with $x \le y$. Such a set *goes up*: in a drawing where the larger points stand higher, [no line leads up out of it][^up].

[^up]: ![up]
  A preorder on five points. A line that goes up from $x$ to $y$ is the arrow from $x$ to $y$, and so is a path of lines that goes up. The coloured set contains with each point all points above it, so it is open.

Is this a topology? The empty set and the whole go up. If each of some sets goes up, then so does their union. And so does their intersection, even if there are infinitely many sets. That is more than a topology needs.

:::atom top.nearness.preorders | Finite spaces are preorders
Let $X$ be a finite set. Give to each topology on $X$ the relation "every open set that contains $x$ contains $y$". Give to each preorder on $X$ the sets that go up. These two steps undo each other. So the topologies on $X$ and the preorders on $X$ correspond one to one.

A map between finite spaces is continuous if and only if it is *monotone*: from $x \le y$ follows $f(x) \le f(y)$.
:::

For the first part we have to check two round trips.

*From a topology and back.* An open set $U$ goes up, by the definition of $\le$. Conversely, let $U$ be a set that goes up. For each $x$ in $U$ it contains all $y$ with $x \le y$, and these form $U_x$. So $U$ is the union of the open sets $U_x$ with $x$ in $U$, and it is open. We have found the old open sets again.

*From a preorder and back.* Suppose that $x \le y$. Then each set that goes up and contains $x$ contains $y$. Conversely, suppose that every set that goes up and contains $x$ contains $y$. One such set is the set of all $z$ with $x \le z$. It goes up, by the second law, and it contains $x$, by the first. So $y$ is in it, and $x \le y$. We have found the old relation again. Each law was used once, in exactly one place.

::live top-nearness/own-space

::drills arrows

## Continuous means monotone

A map $f$ is continuous if for each open set $V$ of the target the points that $f$ sends into $V$ form an open set. Between any two spaces, finite or not, a continuous map is monotone. Let $x \le y$, and let $V$ be an open set that contains $f(x)$. The points that $f$ sends into $V$ form an open set that contains $x$. So it contains $y$, and $f(y)$ is in $V$.

:::pause
Now let $f : X \to Y$ be monotone, and let $X$ and $Y$ be finite. Why is $f$ continuous?
+++
Let $V$ be open in $Y$, and let $f(x)$ be in $V$. If $x \le y$, then $f(x) \le f(y)$, so $f(y)$ is in $V$, because $V$ goes up. So the set of the points that $f$ sends into $V$ goes up, and it is open.
:::

So with finite spaces a question on open sets can always be turned into a question on arrows. Limits, too. A sequence converges to $x$ if each open set around $x$ contains all its terms from some place on. So a sequence that always stays at the point $y$ converges to $x$ [if and only if $x \le y$][^touch]. A sequence in a finite space can have several limits.

::live top-nearness/own-space show=limits

[^touch]: One also says that $x$ *touches* the set $\lbrace y \rbrace$: each open set around $x$ contains $y$. The points that touch $\lbrace y \rbrace$ are those below $y$. Closed sets, the complements of open sets, go down. [Which points does a set touch?](/read/dev.top.nearness.touching.from-outside)

::drills monotone

## Twenty-nine

Now we can count. Put two points $x$ and $y$ into the same *class* if $x \le y$ and $y \le x$. Let one class be below another if $x \le y$ for a point $x$ of the first and a point $y$ of the second. By the second law it does not matter which points we take. So the classes are partially ordered, and the classes with their order give back the preorder. In the picture of the nine shapes the points of a class lie in one oval.

*Three classes.* We need the partial orders on $1, 2, 3$. Count the pairs $x \ne y$ with $x \le y$.

- With no such pair there is $1$ order.
- With one pair there are $6$, since we choose the lower point and then the upper one.
- With two pairs, one point is below both others, in $3$ ways, or above both others, in $3$ ways.
- With three pairs all points are comparable. There are $6$ ways to put them in a row.

:::pause no
Can the two pairs be $1 \le 2$ and $2 \le 3$?
+++
No. Then $1 \le 3$ by the second law, and this is a third pair. And $1 \le 2$ with $2 \le 1$ would put $1$ and $2$ into one class.
:::

Together these are $1 + 6 + 3 + 3 + 6 = 19$.

*Two classes.* One point is alone, in $3$ ways, and the other two are together. The single point is below the pair, or above, or incomparable. That makes $3 \cdot 3 = 9$.

*One class.* Here every point is $\le$ every other. There is $1$ way, and only the empty set and the whole are open.

So there are $19 + 9 + 1 = 29$ topologies on three points, in nine shapes if we forget the names of the points. The sets with $4$, $5$ and $6$ points have $355$, $6942$ and $209527$ topologies, and nobody knows a simple formula.

::live top-nearness/own-space show=count

::drills count

## Where the arrows fall silent

What does the relation say on the real line? If $x \ne y$, there is an open interval around $x$ that does not contain $y$. So $x \le y$ holds only for $x = y$. The relation is mere equality. But equality also belongs to the topology in which *every* set is open. The arrows cannot tell these two apart.

The proof tells us where the line differs. We used that $U_x$, the intersection of all open sets around $x$, is open. On the line it is $\lbrace x \rbrace$, and this is not open. On the line the open sets around a point know more together than their intersection does.

Finite spaces are not the only ones where the argument works. It works whenever the intersection of *any* family of open sets is open. Here is one that comes from a relation you have known for a long time. On the numbers $1, 2, 3, \dots$ let $m \le n$ mean that $m$ divides $n$. A set is open if with each number it contains all its multiples. The smallest open set around $6$ consists of the multiples of $6$. The continuous maps are those that respect divisibility. And a sequence that always stays at $12$ converges to the divisors of $12$, that is, to $1, 2, 3, 4, 6$ and $12$.

::drills silent

:::note
*Two languages.* A dictionary is worth having if some things are easy to say in one language and hard in the other. Counting topologies on three points is easy with arrows. "Continuous", "limit" and "closed" are at home among open sets. [What do maps to two points say?](/read/dev.top.sierpinski.restore.two-point-maps) looks at the smallest interesting entry, two points with one arrow.
:::

:::write whole-proof proof | Both ways, without looking back
Let $X$ be a finite set with a topology. Write $x \le y$ if every open set that contains $x$ contains $y$. Prove that a subset $U$ of $X$ is open if and only if from $x \in U$ and $x \le y$ follows $y \in U$. Mark the place where you use that $X$ is finite.
+++ hint
What is the intersection of all open sets that contain $x$?
+++
Let $U$ be open, $x \in U$ and $x \le y$. Then $U$ is an open set that contains $x$, so it contains $y$.

Conversely, suppose that from $x \in U$ and $x \le y$ always follows $y \in U$. For $x \in U$ let $U_x$ be the intersection of all open sets that contain $x$. Since $X$ is finite, there are only finitely many of them. So $U_x$ is open. This is the place. A point $y$ is in $U_x$ if and only if every open set that contains $x$ contains $y$, that is, if and only if $x \le y$. By the property of $U$ all these $y$ are in $U$. So $x \in U_x \subseteq U$ for every $x \in U$, and $U$ is the union of the open sets $U_x$. Hence $U$ is open.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- In a finite space each point has a smallest open set, and these few sets tell everything.
- A topology on a finite set is a preorder. Open sets go up, and continuous maps are the monotone maps.
- If a list is long, look for another language in which it is short.
- In an infinite space the relation is still there, but it need not determine the open sets.
:::

## Problems

:::write four-point-circle proof | A circle with four points
Let $C$ be the space of the preorder on four points $a, b, c, d$ with $a \le c$, $a \le d$, $b \le c$, $b \le d$, and no other relations except $x \le x$. Send [the circle to $C$][^four] as follows: the leftmost point goes to $a$, the rightmost point to $b$, all points of the open upper half to $c$ and all points of the open lower half to $d$. Show that this map is continuous. Show also that every continuous function from $C$ to the real numbers is constant.
+++ hint
It is enough to look at the smallest open sets around $a$, $b$, $c$ and $d$.
+++ hint
For the second part, which relation do the open sets of the real line give?
+++
The open sets of $C$ are unions of the smallest ones, which are $\lbrace a, c, d \rbrace$, $\lbrace b, c, d \rbrace$, $\lbrace c \rbrace$ and $\lbrace d \rbrace$. The points that go into $\lbrace a, c, d \rbrace$ are all points of the circle except the rightmost one. This is an open set. For $\lbrace b, c, d \rbrace$ it is the circle without the leftmost point. For $\lbrace c \rbrace$ and $\lbrace d \rbrace$ it is the open upper and the open lower half. All of these are open, and so are their unions. So the map is continuous.

Let $f$ be a continuous function from $C$ to the real numbers. It is monotone for the relations that belong to the two topologies. On the real line this relation is equality. So from $a \le c$ follows $f(a) = f(c)$, and in the same way $f(a) = f(d)$, $f(b) = f(c)$ and $f(b) = f(d)$. So all four values are equal.
:::

[^four]: ![four]
  A circle, and the space $C$ with four points. The two open half circles become the two upper points.

:::write divisors proof | Continuous for divisibility
On $1, 2, 3, \dots$ let a set be open if with each number it contains all its multiples. Which of the maps $n \mapsto n^2$, $n \mapsto n + 1$, $n \mapsto 2^n - 1$ are continuous? To which numbers does the sequence $1!, 2!, 3!, \dots$ converge?
+++ hint
If $n = km$, then $2^n - 1$ is $a^k - 1$ with $a = 2^m$.
+++
A map is continuous if and only if it respects divisibility. The argument above needs only that all intersections of open sets are open, and this holds here.

If $m$ divides $n$, then $m^2$ divides $n^2$. So the first map is continuous. The second is not, because $1$ divides $2$, but $2$ does not divide $3$. The third is: if $n = km$, let $a = 2^m$. Then $2^n - 1 = a^k - 1 = (a - 1)(a^{k-1} + \dots + a + 1)$, and this is a multiple of $a - 1 = 2^m - 1$.

The factorials converge to every number. For the smallest open set around $m$ consists of the multiples of $m$, and $n!$ is one of them as soon as $n$ is at least $m$ in the usual sense.
:::

:::write distances proof | Finite spaces with a distance
Let $X$ be a finite set with a distance, and take the open sets that belong to it. Which relation $\le$ does one get? How many of the $29$ topologies on three points come from a distance?
+++ hint
How large is the ball around $x$ if its radius is smaller than all distances from $x$ to the other points?
+++
Let $x$ be a point. If $X$ has other points, let $r$ be the smallest of the distances from $x$ to them. It is greater than $0$, because there are only finitely many and each is greater than $0$. The open ball around $x$ with radius $r$ contains only $x$. (If $x$ is the only point, this is clear.) So $\lbrace x \rbrace$ is open, and $x \le y$ holds only for $y = x$. The relation is equality, and every set is open.

So exactly one of the $29$ topologies comes from a distance, for example from the distance that is $1$ between any two different points.
:::
