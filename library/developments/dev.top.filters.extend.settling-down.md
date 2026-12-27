---
id: dev.top.filters.extend.settling-down
title: What does "equally close everywhere" mean without a distance?
status: draft
commission: the reading "what-does-equally-close-mean" of the inquiry "convergence" in docs/proposals/levels, lane topology of docs/commissions/first-readings/README.md
checks: dev.top.filters.extend.settling-down/checks/
mathematics: dev.top.filters.extend.settling-down/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Add up the factorials: $1$, $1 + 2$, $1 + 2 + 6$, and so on. The sums are
$$1, \; 3, \; 9, \; 33, \; 153, \; 873, \; 5913, \; 46233, \; 409113, \dots$$
They grow faster and faster. Nobody would say that they settle down.

But look at the ends of the numbers. From $33$ on the last digit is always $3$. From $409113$ on, with $4037913$ and $43954713$, the last two digits are always $13$. If one goes on, a third digit from the right stops moving, then a fourth.

:::pause
Why does each digit stop moving in the end? And what do you see if you look at the remainders on division by $7$ in place of the last digits?
+++
From $10!$ on every factorial is divisible by $100$. So from $409113 = 1! + \dots + 9!$ on, only multiples of $100$ are added, and the last two digits stay. In the same way each number $k$ divides all factorials from $k!$ on. So for *every* $k$ the remainder on division by $k$ finally stays the same. For $k = 7$ this is so from $873 = 1! + \dots + 6!$ on, and the remainder is $5$.
:::

Let us call two integers *$k$-close* if their difference is divisible by $k$. Then our sums do settle down. For each $k$, from some place on, any two of them are $k$-close to each other. But [what do they approach][^limit]? A number that ends in $\dots 13$, with infinitely many digits to the left? Among the integers there is no such number, as the first problem at the end shows.

[^limit]: They would have the limit $a$ if for each $k$ they were finally $k$-close to $a$. This is convergence in the topology in which an open set contains with each of its points [a whole progression](/read/dev.top.nearness.base-criterion.a-few-sets) around it.

So here is something that settles down and has no limit. To say this we could not speak of the neighbourhoods of *one* point. We had to compare *two* moving points with each other, and with the same measure wherever they are.

::live top-filters/own-settle

## Can a topology say it?

On the line the numbers $1, 2, 3, \dots$ do not settle down. Now squeeze the line into the interval from $-1$ to $1$ by the map $x \mapsto \frac x{1 + \lvert x \rvert}$. This is [a homeomorphism][^squeeze], and for the open sets nothing has changed. But the numbers $1, 2, 3, \dots$ have become $\frac 12, \frac 23, \frac 34, \dots$, and these do settle down. They come closer and closer to each other.

[^squeeze]: A continuous map with a continuous inverse. [The line fits into an interval](/atom/top.nearness.squeeze)

So a topology does not know what settles down. It says which points are close to $x$, for each $x$ on its own. It does not say whether $y$ is as close to $x$ as $y'$ is to $x'$. A distance knows this. But nobody has given us one here. We have only said when two integers are $k$-close, and to see whether $k$ divides their difference one needs no distance.

What we want is a list of degrees of closeness. For each degree we want to know [which pairs of points are close to that degree][^strips]. So a degree of closeness is nothing but **a set of pairs**.

[^strips]: ![strips]
  Pairs of points as points of a square. Left: the pairs of real numbers with $\lvert x - y \rvert < r$ form a strip around the diagonal. Right: pairs of integers. For the large dots the difference is divisible by $4$.

Let $X$ be a set. If $E$ is a set of pairs of points of $X$, let us say that $x$ and $y$ are *$E$-close* if $(x, y)$ is in $E$. The order counts for the moment. Which rules should hold? Three rules of a distance matter here. It is $0$ from each point to itself. It is the same there and back. And a way over a third point is not shorter: if $x$ is nearer than $\frac r2$ to $y$, and $y$ nearer than $\frac r2$ to $z$, then $x$ is nearer than $r$ to $z$. Each of them can be said without numbers.

:::atom top.filters.uniformity | Uniform spaces
A *uniformity* on a set $X$ is a filter on the set of all pairs of points of $X$ such that for each member $E$

1. every point is $E$-close to itself;
2. the pairs $(x, y)$ for which $(y, x)$ is in $E$ form a member as well;
3. there is a member $D$ such that $x$ and $z$ are $E$-close whenever some $y$ exists with $x$ and $y$ $D$-close and $y$ and $z$ $D$-close.

A set with a uniformity is a *uniform space*, and the members of the uniformity are its *entourages*.
:::

"Filter" says that a coarser degree is again a degree, and that [two degrees can be asked for together][^filter]. The third rule is the triangle inequality. That different points have a positive distance is not asked for. Two points may be $E$-close for every $E$. We shall say that $D$ is *half* of $E$. If one takes only the pairs that are $D$-close there and back, one gets a half of $E$ that is the same in both directions.

[^filter]: A filter is a non-empty family that contains with each set every larger one, and with any two sets their intersection. [What does a limit remember of a family?](/read/dev.top.filters.filters-suffice.close-enough) Often one names only some small members. The others are the sets that contain one of them.

Three examples.

- *A set with a distance.* For each $r > 0$ the pairs with a distance less than $r$, and all larger sets of pairs.
- *The integers.* For each $k \ge 1$ the $k$-close pairs, and all larger sets. Two degrees $k$ and $l$ are asked for together by $kl$. Here $k$-closeness is its own half, for if $k$ divides $x - y$ and $y - z$, it divides $x - z$.
- *Pictures.* There is a lamp for each real number, and a *picture* says which lamps are on. For each finite set $T$ of lamps take the pairs of pictures that agree on $T$, and all larger sets.

A subset $S$ of a uniform space takes over the closeness of the whole: its entourages are the sets of pairs of points of $S$ that contain all $E$-close pairs in $S$, for some entourage $E$ of the space.

::drills degrees

Once we can say "close", we have neighbourhoods. For an entourage $E$ let $E[x]$ be the set of all points $y$ such that $x$ and $y$ are $E$-close.

:::aloud
$(x, y) \in E$ | the pair x y is in E
$E[x]$ | E of x, or E around x
$x^{-1} y$ | x inverse times y
:::

:::atom top.filters.uniform-topology | The topology of a uniform space
Call a set $U$ open if for each $x$ in $U$ some $E[x]$ lies in $U$. This is a topology, and the [neighbourhoods][^neighbourhoods] of $x$ are exactly the sets $E[x]$.
:::

[^neighbourhoods]: The sets that contain an open set around $x$. If $E$ consists of the pairs with a distance less than $r$, then $E[x]$ is the ball around $x$ with the radius $r$.

That it is a topology is quickly seen. The one thing to show is that $E[x]$ contains an open set around $x$. Take all points $y$ such that some $D[y]$ lies in $E[x]$. They lie in $E[x]$, and $x$ is among them. Do they form an open set? Let $D[y]$ lie in $E[x]$, and let $C$ be half of $D$. If $z$ is in $C[y]$, then $C[z]$ lies in $D[y]$, and so in $E[x]$. So all of $C[y]$ belongs to our set. That is what the third rule is for. Conversely every neighbourhood of $x$ contains some $E[x]$, and one can add pairs $(x, y)$ to $E$ until $E[x]$ is this neighbourhood.

## The same measure everywhere

There is a large class of spaces in which one can compare without a distance. On the line we say how $y$ lies to $x$ by the number $y - x$. In a [group][^torsor] we can do the same with the element that takes $x$ to $y$.

[^torsor]: To know how two points lie to each other one needs no origin, if a group moves the points and exactly one of its elements takes the first to the second. [What can one do with points when none of them is zero?](/read/dev.grp.actions.torsor.points-without-origin)

:::atom top.groups.definition | Topological groups
A *topological group* is a group with a topology for which $(x, y) \mapsto xy$ and $x \mapsto x^{-1}$ are continuous.
:::

If we multiply on the right, $x^{-1} y$ takes $x$ to $y$, because $x (x^{-1} y) = y$. Let $U$ be a neighbourhood of the identity, and let us say that $x$ and $y$ are $U$-close if $x^{-1} y$ lies in $U$. The set $U$ is a measure that we can carry to every point.

:::atom top.filters.group-uniformity | A group compares everywhere in the same way
Let $G$ be a topological group. The sets of pairs that contain, for some neighbourhood $U$ of the identity, all pairs with $x^{-1} y \in U$ form a uniformity on $G$. Its topology is the topology of $G$. For these uniformities every continuous homomorphism between topological groups is [uniformly continuous][^uniform].
:::

[^uniform]: A map $f$ between uniform spaces is *uniformly continuous* if for each entourage $E$ of the target there is an entourage $D$ of the source such that $f(x)$ and $f(y)$ are $E$-close for *all* $D$-close $x$ and $y$. For distances: one $\delta$ for each $\varepsilon$, the same at all points. A uniformly continuous map is continuous.

:::pause
Which rule of a group gives which rule of closeness? Take the three rules one after the other.
+++
*To itself:* $x^{-1} x = 1$, and $1$ lies in $U$. *There and back:* $y^{-1} x$ is the inverse of $x^{-1} y$. So one asks whether $x^{-1} y$ lies in the set of the inverses of $U$, and this is a neighbourhood of $1$, since inversion is continuous. *Half:* multiplication is continuous at $(1, 1)$ and $1 \cdot 1 = 1$. So there is a neighbourhood $V$ of $1$ such that $vw$ is in $U$ for all $v, w$ in $V$. If $x^{-1} y$ and $y^{-1} z$ are in $V$, then their product $x^{-1} y \, y^{-1} z = x^{-1} z$ is in $U$.

So the identity, the inverse and the product of a group stand for the three rules of a distance.
:::

The neighbourhood of $x$ that belongs to $U$ is $xU$. Multiplication by $x$ is a homeomorphism that takes $1$ to $x$, so these are exactly the old neighbourhoods. And if $f$ is a homomorphism, then $f(x)^{-1} f(y) = f(x^{-1} y)$. If $f$ is continuous, then for each neighbourhood $V$ of the identity in the target one $U$ will do for all pairs.

::drills measure

## To settle down

Now we can say what the sums of the factorials do.

:::atom top.filters.complete | Families that settle down
Let $X$ be a uniform space. A sequence $x_1, x_2, \dots$ is a *Cauchy sequence* if for each entourage $E$ there is some $N$ such that $x_m$ and $x_n$ are $E$-close for all $m, n \ge N$. A proper filter on $X$ is a *Cauchy filter* if for each entourage $E$ it contains a set in which any two points are $E$-close. The space is *complete* if every Cauchy filter on it converges.
:::

If a proper filter [converges][^converges] to $x$, it is a Cauchy filter: let $D$ be half of $E$, the same in both directions. Any two points of $D[x]$ are $E$-close, by way of $x$. The converse can fail. For the sums $s_n$ of the factorials the sets $\lbrace s_n, s_{n + 1}, \dots \rbrace$ generate a Cauchy filter on the integers, and it has no limit. Complete spaces are those in which nothing is missing to which a family could settle down.

[^converges]: A filter is *proper* if the empty set does not belong to it, and it *converges* to $x$ if every open set around $x$ does. A *filter base* is a non-empty family of non-empty sets such that the intersection of any two contains a third. The sets that contain one of them form a proper filter.

:::pause
Why filters again? Would it not be enough that every Cauchy *sequence* converges? Try the pictures with countably many lamps on.
+++
It would not be enough. Let $A$ be the set of all pictures with countably many lamps on. In a Cauchy sequence of such pictures each lamp finally stays on or finally stays off. So the sequence converges to a picture. A lamp that is on there is on in some picture of the sequence. So [only countably many are on][^lamps], and the limit is in $A$.

Now take for each finite set $T$ of lamps the set of all pictures in $A$ in which the lamps of $T$ are on. It is not empty, and any two pictures in it agree on $T$. So these sets generate a Cauchy filter on $A$. If it converged to a picture in $A$, every lamp would have to be on there. But the real numbers cannot be listed, so this picture is not in $A$. So $A$ is not complete.

If there is a list $E_1, E_2, \dots$ of entourages such that each entourage contains one of the list, as for a distance, then sequences [are enough][^enough].
:::

[^enough]: From a Cauchy filter choose sets $S_1 \supseteq S_2 \supseteq \dots$ such that any two points of $S_n$ are $E_n$-close, and a point in each. These points form a Cauchy sequence, and the filter converges to its limit.

[^lamps]: A union of countably many countable sets is countable. [What can sequences see?](/read/dev.top.filters.first-countable.a-lamp-for-every-number)

## Two theorems that need it

*On a compact uniform space continuous means uniformly continuous.* The function $x \mapsto x^2$ is continuous on the line, but not uniformly. However small $r$ is, far out there are points nearer than $r$ whose squares differ by more than $1$. On a compact space this cannot happen.

:::atom top.filters.compact-uniform | Compact spaces
Let $X$ and $Y$ be uniform spaces, and let $X$ be compact. Every continuous map $f : X \to Y$ is uniformly continuous.
:::

Let $E$ be an entourage of $Y$, and $D$ half of it, the same in both directions. For each point $p$ of $X$ there is an entourage $A_p$ of $X$ such that $f$ sends $A_p[p]$ into $D[f(p)]$. We need one entourage for all $p$. [Take halves][^third]: let $B_p$ be half of $A_p$. Each $B_p[p]$ contains an open set around $p$, and the space is compact. So finitely many of the sets $B_p[p]$ cover it. Let $B$ be the intersection of these finitely many $B_p$. If $x$ and $y$ are $B$-close, then $x$ lies in one of the chosen $B_p[p]$. So $p$ and $x$ are $B_p$-close, and $x$ and $y$ are too. So $y$ lies in $A_p[p]$, and $x$ does too, since it is close to itself. Then $f(x)$ and $f(y)$ both lie in $D[f(p)]$, and they are $E$-close.

[^third]: ![third]
  The inner disc is $B_p[p]$, the outer one $A_p[p]$. If $x$ is in the inner disc and $y$ is close to $x$, both are in the outer one.

*A map can be extended from a dense part.* We know what $2^t$ is for a rational number $t$. What is $2^t$ for $t = \sqrt 2$? One takes rational numbers $t$ that come close to $\sqrt 2$, and looks where $2^t$ settles down. [The same can be done][^pattern] for every uniformly continuous map on a [dense][^dense] part, if nothing is missing in the target.

[^dense]: A subset is dense if it meets every non-empty open set.

[^pattern]: For rational $t$ between $-M$ and $M$ the map $t \mapsto 2^t$ is uniformly continuous, and the theorem gives its extension to all real $t$ between $-M$ and $M$. In the whole it is not uniformly continuous.

:::atom top.filters.extend | Extending from a dense part
Let $X$ be a uniform space and $S$ a dense subset. Let $Z$ be a complete uniform space that is a Hausdorff space, and let $f : S \to Z$ be uniformly continuous. Then there is exactly one continuous map $F : X \to Z$ that agrees with $f$ on $S$. It is uniformly continuous.
:::

*Where should $x$ go?* For each neighbourhood $N$ of $x$ take the set of all $f(s)$ with $s$ in $N \cap S$. It is not empty, since $S$ is dense. These sets form a filter base in $Z$. Is its filter a Cauchy filter? Let $E$ be an entourage of $Z$. Since $f$ is uniformly continuous, there is an entourage $A$ of $X$ such that $f(s)$ and $f(s')$ are $E$-close for all $A$-close $s$ and $s'$ in $S$. If $N$ is small enough, any two points of $N$ are $A$-close. So any two values are $E$-close. The filter settles down, and because $Z$ is complete, it has a limit. Because $Z$ is a Hausdorff space, it has only one. Let this be $F(x)$.

*Does $F$ agree with $f$ on $S$?* Yes, because $f$ is continuous on $S$. *Is $F$ uniformly continuous?* Let $x$ and $x'$ be close. Choose $s$ in $S$ close to $x$ with $f(s)$ close to $F(x)$, and $s'$ in the same way for $x'$. Then $s$ and $s'$ are close, so $f(s)$ and $f(s')$ are, and so $F(x)$ and $F(x')$ are. (For each entourage one goes three steps here, so one takes half of a half.) *Is $F$ the only one?* Two continuous maps into a Hausdorff space that agree on a dense set [are equal][^equal].

[^equal]: The points where they differ form an open set, since different values have disjoint open sets around them. It does not meet the dense set, so it is empty.

:::note
*Fill the gaps once, and for all maps.* If $Z$ is complete and a Hausdorff space, then the uniformly continuous maps $X \to Z$ are the same as the uniformly continuous maps $S \to Z$. A complete Hausdorff space in which $S$ lies densely, with the closeness of $S$, is called a *completion* of $S$. Any two completions are the same, up to exactly one isomorphism that leaves the points of $S$ where they are. (An isomorphism is a bijection that is uniformly continuous in both directions.) The real numbers are a completion of the rational ones. The integers with $k$-closeness have a completion too, as the last problem suggests. In it the sum of all factorials has a value.
:::

::drills settle

:::write whole-proof proof | One measure for a whole compact space
Let $X$ and $Y$ be uniform spaces, $X$ compact, and $f : X \to Y$ continuous. Without looking back, show that $f$ is uniformly continuous. Where do you use that $X$ is compact?
+++ hint
For each point $p$ find an entourage $A_p$ such that points that are $A_p$-close to $p$ have values close to $f(p)$. What do you cover $X$ with?
+++ hint
Two points $x$ and $y$ that are close to each other should both be close to the same $p$. So $x$ should be only half as far from $p$ as is allowed.
+++
Let $E$ be an entourage of $Y$. There is an entourage $D$ of $Y$ that is the same in both directions, such that $u$ and $w$ are $E$-close if both are $D$-close to a third point $v$. For each $p$ in $X$ the set $D[f(p)]$ is a neighbourhood of $f(p)$. As $f$ is continuous, there is an entourage $A_p$ of $X$ such that $f$ sends $A_p[p]$ into $D[f(p)]$. Let $B_p$ be half of $A_p$.

Each $B_p[p]$ contains an open set around $p$, and these open sets cover $X$. **Since $X$ is compact, finitely many points $p_1, \dots, p_n$ are enough.** Let $B$ be the intersection of the entourages $B_{p_1}, \dots, B_{p_n}$. **As there are finitely many, it is an entourage.** (If $X$ is empty, there is nothing to show.)

Let $x$ and $y$ be $B$-close. The point $x$ lies in $B_p[p]$ for some $p$ among the $p_i$. So $p$ and $x$ are $B_p$-close, and $x$ and $y$ are $B_p$-close. Hence $y$ lies in $A_p[p]$. The point $x$ does too, because $p$ and $x$, and $x$ and $x$, are $B_p$-close. So $f(x)$ and $f(y)$ lie in $D[f(p)]$. Both are $D$-close to $f(p)$, so they are $E$-close.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A topology says what is close to one point. To compare the closeness of different pairs one needs more: a uniformity, which is a filter of sets of pairs.
- Its three rules come from those of a distance. The most useful one says that each degree of closeness has a half.
- In a topological group $x$ and $y$ are compared by $x^{-1} y$, everywhere with the same neighbourhoods of the identity.
- A Cauchy filter settles down. In a complete space it has a limit.
- On a compact uniform space every continuous map into a uniform space is uniformly continuous.
- A uniformly continuous map from a dense part into a complete Hausdorff space can be extended to the whole, and in one way only.
:::

## Problems

:::write factorials proof | The sum of all factorials
Let $s_n = 1! + 2! + \dots + n!$. A sequence of integers *converges to $a$* here if for each $k \ge 1$ all its members from some place on differ from $a$ by a multiple of $k$.

1. Show that no positive integer is the limit of the $s_n$.
2. Show that no integer at all is the limit.
+++ hint
Show first that $0 < s_{k - 1} < k!$ for $k \ge 3$. Suppose that $s_n$ converges to $a$. What is the remainder of $a$ on division by $k!$?
+++ hint
For $a \le 0$, choose $k$ so large that $-a < (k - 1)!$, and look at $s_{k - 1} - a$.
+++
For $k \ge 3$ the sum $s_{k - 1}$ has $k - 1$ terms, each at most $(k - 1)!$. So
$$0 < s_{k - 1} \le (k - 1) (k - 1)! = k! - (k - 1)!.$$
Suppose that $s_n$ converges to $a$. For each $k \ge 3$ all $s_n$ with $n \ge k$ differ from $s_{k - 1}$ by a multiple of $k!$, because $k!, (k + 1)!, \dots$ are multiples of $k!$. And for large $n$ they differ from $a$ by a multiple of $k!$. So $k!$ divides $s_{k - 1} - a$, for every $k \ge 3$.

*First part.* Let $a > 0$, and take $k$ with $k! > a$ and $s_{k - 1} > a$. This is possible, since both numbers grow beyond every bound. Then $0 < s_{k - 1} - a < k!$, and this number is not divisible by $k!$.

*Second part.* Let $a \le 0$, and take $k \ge 3$ with $-a < (k - 1)!$. Then $0 < s_{k - 1} - a < k! - (k - 1)! + (k - 1)! = k!$, and again this number is not divisible by $k!$.
:::

:::write additive proof | Which continuous maps respect addition?
Let $f : \mathbb R \to \mathbb R$ be a function with $f(x + y) = f(x) + f(y)$ for all $x$ and $y$.

1. Let $c = f(1)$. Show that $f(t) = ct$ for all rational $t$.
2. Show that $f(t) = ct$ for all real $t$ if $f$ is continuous.
3. Show that it is enough that $f$ is continuous at one single point.
+++ hint
For the third part: how does $f(x + h)$ differ from $f(x)$, and how does $f(p + h)$ differ from $f(p)$?
+++
*First part.* From $f(0) = f(0) + f(0)$ we get $f(0) = 0$, and then $f(-x) = -f(x)$. For a positive whole number $n$ we have $f(nx) = n f(x)$, by adding $n$ times. So $f(nx) = n f(x)$ for all integers $n$. For $t = \frac mn$ with an integer $m$ and $n > 0$ we get $n f(t) = f(nt) = f(m) = mc$. So $f(t) = ct$.

*Second part.* The continuous functions $f$ and $t \mapsto ct$ agree on the rational numbers, which are dense. So they are equal. A continuous homomorphism of the line into itself is thus a [linear map](/read/dev.lin.bases.maps.any-values), and one number describes it.

*Third part.* Let $f$ be continuous at $p$, and $x$ any point. We have $f(x + h) - f(x) = f(h) = f(p + h) - f(p)$. If $\lvert f(p + h) - f(p) \rvert < \varepsilon$ for all $h$ with $\lvert h \rvert < \delta$, then the same $\delta$ will do at $x$. So $f$ is uniformly continuous, and the second part gives $f(t) = ct$ for all $t$. A group compares everywhere in the same way.
:::

:::write remainders proof | All remainders at once
Two integers are $k$-close if $k$ divides their difference. A sequence of integers is a Cauchy sequence if for each $k \ge 1$ its members are $k$-close to each other from some place on.

1. Let $a_1, a_2, \dots$ be a Cauchy sequence, and let $r_k$ be the remainder on division by $k$ that its members finally have. Show that $r_{kl}$ and $r_k$ are $k$-close for all $k, l \ge 1$.
2. Conversely let a remainder $r_k$ with $0 \le r_k < k$ be given for each $k \ge 1$, such that $r_{kl}$ and $r_k$ are always $k$-close. Find a Cauchy sequence that finally has these remainders.
3. When do two Cauchy sequences have the same remainders? What would you call a "number" in the completion of the integers?
+++ hint
For the second part try $a_n = r_{n!}$.
+++
*First part.* Take a member $a_n$ so late that it has the remainder $r_{kl}$ on division by $kl$ and the remainder $r_k$ on division by $k$. It is $kl$-close to $r_{kl}$, so it is $k$-close to it. And it is $k$-close to $r_k$. So $r_{kl}$ and $r_k$ are $k$-close.

*Second part.* Let $a_n = r_{n!}$. For $n \ge k$ the number $n!$ is a multiple of $k$, say $n! = kl$. So $a_n = r_{kl}$ is $k$-close to $r_k$. So all $a_n$ with $n \ge k$ have the remainder $r_k$ on division by $k$. In particular they are $k$-close to each other.

*Third part.* They have the same remainders if and only if for each $k$ the members of the first are finally $k$-close to those of the second, that is, if they settle down together. So a "number" in the completion is a choice of remainders $r_k$ that fit together, one for each $k$. The integer $a$ is among them with its own remainders. The sum of all factorials is among them too, with $r_{10} = 3$ and $r_{100} = 13$. Such numbers can be added and multiplied remainder by remainder.
:::
