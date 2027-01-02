---
id: dev.grp.nilpotent.commuting.more-than-half
title: How close to commuting can a finite group come without commuting?
status: draft
commission: the reading "what-more-than-half-forces" of the inquiry "nilpotent" in docs/proposals/levels/designs/nilpotent.yaml
mathematics: dev.grp.nilpotent.commuting.more-than-half/mathematics.yaml
assumes: []
raised: 2026-12-30
mathematics-changed: yes
---

Choose two elements of a finite group at random, one after the other and independently, each time with the same chance for every element. The same one may come twice. The chance that they commute is called the *commuting probability* of the group, or its commutativity degree. In the group of the symmetries of a square it is $\frac58$, in the group of the symmetries of an equilateral triangle $\frac12$. (All polygons in this reading are regular.)

Here is a third group. Its elements are the triples $(a, b, c)$, where $a$ and $b$ are pairs of bits and $c$ is one bit. One multiplies them by

$$(a, b, c)(a', b', c') = (a + a',\ b + b',\ c + c' + a_1b'_1 + a_2b'_2) ,$$

always modulo $2$. This group has $32$ elements, and the chance is $\frac{17}{32}$.

:::write guess line
Look for a finite group with a chance strictly between $\frac{17}{32}$ and $\frac58 = \frac{20}{32}$. Try direct products, larger polygons, triangular matrices, whatever you like. Write down which groups you tried and what you got, also if it is far away.
:::

## What one finds

The quickest way to a chance is [to count classes](/read/dev.grp.actions.orbit-counting.commuting): it is the number of conjugacy classes divided by the number of elements. The square has $5$ classes and $8$ symmetries.

::live grp-nilpotent/share

For a direct product [the chances are multiplied][^mult]. So $\frac58 \cdot \frac58 = \frac{25}{64}$ is already less than one half, and with a commutative factor nothing changes. For a polygon with $n$ corners the chance is [about $\frac14$ if $n$ is large][^poly]. If you go through *all* groups with at most $100$ elements, you find above one half only three numbers: $1$, $\frac58$ and $\frac{17}{32}$.

[^mult]: Two pairs $(g, h)$ and $(g', h')$ commute exactly if $g$ commutes with $g'$ and $h$ with $h'$. For random elements these are independent.

[^poly]: Each turn is conjugate only to itself and its inverse. The reflections form one class if $n$ is odd, and two if $n$ is even. For let $r$ be the turn through one corner and $s$ a reflection, and number the reflections $r^is$ by $i$ modulo $n$. Conjugating with $r$ carries $i$ to $i + 2$, and conjugating with $s$ carries $i$ to $-i$. The elements $r$ and $s$ generate the group. So for odd $n$ one gets from $0$ to each number, and for even $n$ exactly to the even ones, and from $1$ to the odd ones. So there are $\frac{n+3}2$ classes for odd $n \ge 3$ and $\frac{n+6}2$ for even $n \ge 4$. One divides this by $2n$.

:::recall guess
Compare with what you found:
:::

An empty list is no proof. But it says what one should try to prove: *there is nothing in between.*

## Rows of the table

Let $G$ be a finite group that is not commutative. For $x \in G$ let $C(x)$ be the subgroup of the elements that commute with $x$, and let $m(x) = |G|/|C(x)|$. This is the number of conjugates of $x$. In the row of $x$ in the table a share of $\frac1{m(x)}$ is filled. The chance $d$ is the average of all these shares.

The centre $Z$ consists of the $x$ with $m(x) = 1$. For every other $x$ one has $m(x) \ge 2$. [This is why $d \le \frac58$](/read/dev.grp.actions.orbit-counting.commuting): at most a quarter of the elements are central, and all other rows are at most half full.

Now let $d > \frac12$. We should like to know that there are *no* elements with $m(x) \ge 3$. Multiplying $x$ by an element of $Z$ does not change $C(x)$. So we count cosets of $Z$. Let $n$ be their number, and let $t$ be the number of those with $m \ge 3$.

:::pause
The coset $Z$ has the share $1$, $t$ cosets have at most $\frac13$ each, and the remaining $n - 1 - t$ have at most $\frac12$ each. What follows for $t$ from $nd > \frac n2$?
+++
$$\frac n2 < nd \le 1 + \frac{n - 1 - t}2 + \frac t3 = \frac{n + 1}2 - \frac t6 .$$
So $\frac t6 < \frac12$, and $t \le 2$.
:::

So such elements are very rare. It is tempting to stop here and say that the rows with $\frac13$ do not matter much. *But one cannot get rid of them by counting alone.* The count allows $t = 1$ and $t = 2$.

## A product of two good ones

Here one needs an idea. Suppose that $u$ has $m(u) \ge 3$. We write $u = x \cdot x^{-1}u$. For this fixed $u$ we call $x$, and its coset $xZ$, *good* if both factors have two conjugates, that is, if $m(x) = 2$ and $m(x^{-1}u) = 2$. What can go wrong? Either $m(x) \ne 2$, and $x$ lies in $Z$ or in one of the $t$ cosets. Or $m(x^{-1}u) \ne 2$. These are again [at most $t + 1$ cosets of elements $x$][^four]. Together at most $2t \le 4$ cosets are bad.

And there are more than four cosets. For $C(u)$ contains $Z$ and also $u$, which is not in $Z$. So $C(u)$ has at least two cosets of $Z$, and $n \ge 3 \cdot 2 = 6$. *So there is a good $x$.*

[^four]: If $x$ runs through all cosets, so does $x^{-1}u$. So the second kind of failure happens for $t + 1$ cosets too. But two of them are already counted in the first kind. For $x \in Z$ the element $x^{-1}u$ has $m \ge 3$, and for $x \in uZ$ it is central. So together there are at most $(t + 1) + (t + 1) - 2 = 2t$.

:::pause
Let $x$ be good. An element that commutes with $x$ and with $x^{-1}u$ commutes with $u$. What does this say about $m(u)$? You may use that the common part of two subgroups of index $2$ has the index $2$ or $4$.
+++
The common part of $C(x)$ and $C(x^{-1}u)$ lies in $C(u)$. Call it $D$. So $m(u)$, the index of $C(u)$, divides the index of $D$, and this is $2$ or $4$. As $m(u) \ge 3$, both are $4$, and $C(u) = D$.
:::

So $u$ commutes with exactly a quarter of $G$, namely with those elements that commute with both $x$ and $x^{-1}u$. Now comes the contradiction. The element $u$ commutes with itself, so it is one of them, and it commutes with $x$. *This holds for every good $x$, and all but at most four cosets are good.*

:::pause
Finish this. There are $n$ cosets of $Z$, at most $4$ of them are not good, and $C(u)$ consists of $\frac n4$ cosets. Why is $n \ge 8$?
+++
$C(u)$ contains $Z$, and also $u$, which is not in $Z$. So it consists of at least two cosets of $Z$, and $n = 4 \cdot \frac n4 \ge 8$. All good cosets lie in $C(u)$. So $n - 4 \le \frac n4$, that is, $\frac34 n \le 4$ and $n \le 5$. This contradicts $n \ge 8$.
:::

So $t = 0$. *If more than half of all pairs commute, then every element commutes with all or with exactly half of the group.*

::drills rows

## Only one commutator

Now every $x \notin Z$ has exactly two conjugates, $x$ and one more. Then $C(x)$ has two cosets. So it is normal, the quotient has two elements, and [all commutators lie in $C(x)$](/read/dev.grp.solvable.commutators.order-of-factors).

:::pause
Why does this hold for all $x$ at the same time, and what does it say about the commutators?
+++
For $x \in Z$ one has $C(x) = G$, and nothing has to be shown. So every commutator lies in every $C(x)$, that is, it commutes with every $x$. So all commutators lie in the centre: $G$ is nilpotent of class $2$.
:::

This is a surprise: *a count has shown that the group is nilpotent.* And now one may calculate [as in class two](/read/dev.grp.nilpotent.heisenberg.ten-thousand). The commutators $[g, x] = gxg^{-1} \cdot x^{-1}$ with a fixed $x \notin Z$ take only two values, $e$ and one other element $t_x$. As $[g^2, x] = [g, x]^2$ is one of the two values too, $t_x^2$ is $e$, for [$t_x^2 = t_x$ is not possible][^sq].

[^sq]: From $t_x^2 = t_x$ it would follow that $t_x = e$.

Do different $x$ have different $t_x$? Take $x$ and $y$ with $t_x \ne t_y$. Suppose that $C(x) \ne C(y)$. Then there is an $h$ that commutes with $x$ but not with $y$, and a $k$ that commutes with $y$ but not with $x$. So

$$[h, xy] = [h, x][h, y] = t_y , \qquad [k, xy] = t_x , \qquad [e, xy] = e .$$

These are three values for one element $xy$, and only two are allowed. If $C(x) = C(y)$, one takes [an element $w$ in between][^between]. So all $t_x$ are the same element $t$. *There is only one commutator other than $e$.*

[^between]: Let $w$ be outside $C(x)$. Then $x \notin C(w)$, while $x \in C(x) = C(y)$. So $C(w)$ is different from both, and by the first case $t_x = t_w = t_y$.

## Which numbers occur?

Now $d$ can be calculated. A share of $\frac1n$ of all rows is full, and all others are half full. So

$$d = \frac1n + \left(1 - \frac1n\right)\frac12 = \frac12\left(1 + \frac1n\right) .$$

It remains to find out which $n$, the number of cosets of the centre, is possible.

:::atom grp.quiet.two-commutators | One commutator besides $e$
Let $G$ be a finite group in which the commutators generate a subgroup $\{e, t\}$ with two elements. Then the centre has $4^s$ cosets for some $s \ge 1$, and $d = \frac12(1 + 4^{-s})$. Every $s \ge 1$ occurs.
:::

Here we do not suppose that $d > \frac12$, but what we need is true again. Conjugating takes commutators to commutators and $e$ to $e$, so it takes $t$ to $t$. So all commutators commute with everything, and we are in class two. For $x \notin Z$ the map $g \mapsto [x, g]$ is a homomorphism onto $\{e, t\}$, and $C(x)$ is its kernel. So the row of $x$ is half full, and the formula for $d$ holds.

Why a power of $4$? Take two elements $x, y$ that do not commute. Let $D$ consist of all elements that commute with both. Then $G$ has four cosets of $D$. For two elements $g$ lie in the same coset of $D$ exactly if they have [the same two values $[x, g]$ and $[y, g]$][^values], and all four combinations occur.

[^values]: $g \mapsto ([x, g], [y, g])$ is a homomorphism to $\{e, t\} \times \{e, t\}$, because we are in class two, and $D$ is its kernel. The image of $x$ is $(e, t)$ and that of $y$ is $(t, e)$. So everything is reached, and $G$ is generated by $D$, $x$ and $y$.

:::pause
Show that the centre of $D$ is the centre of $G$. How does one get from this to a power of $4$?
+++
An element of the centre of $G$ lies in $D$ and commutes with all of $D$. The other way round, an element of the centre of $D$ commutes with $D$, and also with $x$ and $y$, because it lies in $D$. As these generate $G$, it is in the centre of $G$.

So the number of cosets of $Z$ in $G$ is $4$ times the number of cosets of $Z$ in $D$, and $Z$ is the centre of $D$. In $D$ one does the same again, as long as two elements do not commute. Each time a factor $4$ is split off, and at the end the group is commutative, and the factor is $1$.
:::

The groups at the beginning show that each $s$ occurs: take lists $a$ and $b$ of $s$ bits, and add $a_1b'_1 + \cdots + a_sb'_s$ in the last entry. For $s = 1$ [this is the group of the square][^one], for $s = 2$ it is the group with $32$ elements.

[^one]: The elements $(1, 0, 0)$ and $(0, 1, 0)$ have order $2$. Their product is $(1, 1, 1)$, and its square is $(0, 0, 1)$. So the product has order $4$, and the two elements behave like two reflections of the square whose product is a quarter turn. They generate all eight triples.

:::atom grp.quiet.more-than-half | More than half
Let more than half of all pairs of a finite group commute. Then $d = 1$, or $d = \frac12(1 + 4^{-s})$ with a whole number $s \ge 1$. So the group is nilpotent of class at most $2$.
:::

The largest number below $1$ is $\frac58$. It belongs to $s = 1$, that is, to the groups whose centre has exactly four cosets.

The possible numbers are $1, \frac58, \frac{17}{32}, \frac{65}{128}, \frac{257}{512}, \dots$ [They crowd towards one half from above.][^line] David Rusin found this in $1979$, and Paul Lescot described the groups more closely in $1995$.

[^line]: ![points]
  The possible chances above one half. Between $\frac58$ and $1$, and between $\frac{17}{32}$ and $\frac58$, there is nothing.

At one half itself this ends. In the group of the triangle exactly half of all pairs commute, and it is not nilpotent. *So more than half is needed, and not a bit less.*

::drills values

:::write whole-proof proof | Put together, with nothing in front of you
Let $G$ be a finite group that is not commutative, with $n$ cosets of the centre $Z$. Suppose that at most $4$ cosets $xZ$ do not satisfy $m(x) = m(x^{-1}u) = 2$, for some fixed $u$ with $m(u) \ge 3$. Derive a contradiction.
+++ hint
First show that $u$ commutes with every good $x$. For this you need $m(u) = 4$.
+++
$C(u)$ contains $Z$ and $u \notin Z$, so it consists of at least $2$ cosets of $Z$. So $n = m(u) \cdot |C(u)/Z| \ge 3 \cdot 2 = 6$, and there is a good coset $xZ$.

Let $x$ be good and $D = C(x) \cap C(x^{-1}u)$. Both groups have index $2$, so $D$ has index $2$ or $4$. An element that commutes with $x$ and $x^{-1}u$ commutes with their product $u$. So $D \subseteq C(u)$, and $m(u)$ divides $4$. As $m(u) \ge 3$, it is $4$, and $C(u) = D$. As $u \in C(u) = D \subseteq C(x)$, $u$ commutes with $x$.

So $C(u)$ contains all good cosets, at least $n - 4$. But it consists of $\frac n4$ cosets, and $n = 4 \cdot |C(u)/Z| \ge 8$. So $n - 4 \le \frac n4$ gives $n \le \frac{16}3 < 8$. This is a contradiction.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If more than half of all pairs commute, the chance is $1$ or $\frac12(1 + 4^{-s})$. Between these numbers there is nothing.
- A count can prove an algebraic property: such a group is nilpotent of class at most two and has at most one commutator other than $e$.
- The trick: write a rare element as a product of two frequent ones.
- The group of the triangle has exactly one half and is not nilpotent.
- Splitting off two elements that do not commute gives a factor $4$ each time.
:::

*What comes next?* Can the same question be asked about other laws? If more than three quarters of all elements satisfy $x^2 = e$, [the group is commutative](/read/dev.grp.self.three-quarters.sixty-one-of-eighty).

## Problems

:::write product-chance proof | Two groups side by side
Let $G$ and $H$ be finite groups that are not commutative. Show that at most $\frac{25}{64}$ of all pairs in $G \times H$ commute, and find a case in which it is exactly so many.
+++
Two pairs $(g, h)$ and $(g', h')$ commute exactly if $gg' = g'g$ and $hh' = h'h$. So the number of commuting pairs in $G \times H$ is the product of the two numbers, and the chance is $d(G)d(H)$. Each factor is at most $\frac58$. So the chance is at most $\frac{25}{64}$. For $G = H$ the group of the symmetries of a square it is exactly $\frac{25}{64}$.
:::

::problem x.grp.quiet.over-s3
