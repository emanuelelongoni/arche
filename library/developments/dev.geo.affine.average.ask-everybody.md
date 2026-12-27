---
id: dev.geo.affine.average.ask-everybody
title: What does an average prove?
status: draft
commission: the bridge "what-average-proves" of the inquiry "affine" in docs/proposals/levels, a join between points without an origin, symmetries of figures, linear algebra and complements in groups
checks: dev.geo.affine.average.ask-everybody/checks/
mathematics: dev.geo.affine.average.ask-everybody/mathematics.yaml
assumes: []
---

Three people have found a loaf of bread, and nothing distinguishes them. How should they share it? Their shares $x, y, z$ must satisfy

$$x + y + z = 1 .$$

This question treats the three alike. If we exchange $x$ and $y$, it is the same question. Its answers need not treat them alike: $(1, 0, 0)$ is an answer. But *one* answer does, and you have found it already.

Now they find a coin. It cannot be cut. The equation is the same, but $x, y, z$ must be whole numbers. There are many answers, for example $(0, 1, 0)$ or $(5, -5, 1)$, if one may owe coins. None of them treats the three alike.

So let us ask in general. **If a question has a symmetry, must one of its answers have it too?**

:::pause no
The equation $x^2 = 1$ does not change if we replace $x$ by $-x$. Has it an answer that does not change either?
+++
No. The answers are $1$ and $-1$, and they are exchanged. The only number that does not change is $0$, and $0$ is no answer.
:::

:::write guess line
The loaf has a symmetric answer, the coin and $x^2 = 1$ have none. What does the loaf have that the other two lack? Guess in one line.
:::

## Ask everybody

Begin with any answer for the loaf, as unfair as you like, say $(1, 0, 0)$. Rename the three people in all possible ways. This gives six answers, some of them equal. Then [take the average][^loaf]:

$$\begin{aligned} &\tfrac16\bigl(2\,(1,0,0) + 2\,(0,1,0) + 2\,(0,0,1)\bigr) \\ &\quad = \bigl(\tfrac13, \tfrac13, \tfrac13\bigr) . \end{aligned}$$

[^loaf]: ![loaf]
  All answers form a plane. Those without a negative share form this triangle, and at each corner one person gets everything. Positive weights that add up to $1$ never lead out of it. Every exchange of two people is a reflection of the picture. Only the point in the middle is left alone by all of them.

For three people one would hardly go this way. But it works for questions where nobody can guess a symmetric answer. Let us say what we need.

The answers form a *flat* $X$: with any points it contains [all their averages](/read/dev.grp.actions.torsor.points-without-origin), that is, all combinations with weights that add up to $1$. The weights come from some field $F$. A finite group $G$ of $N$ elements acts on $X$. In our example it renames the people. Each $g$ in $G$ is an *affine* map, which means that it sends an average to the average of the images, with the same weights.

:::write fixed-point proof | An answer that nobody moves
Let $X$ be a flat over $F$ with at least one point, and let the finite group $G$ of $N$ elements act on it by affine maps. Suppose that one can divide by $N$ in $F$. Show that some point of $X$ is left alone by every element of $G$.
+++ hint
You have one point $x$ and all the elements of $G$. Which list of points does not prefer any element?
+++ hint
Let $h$ be in $G$. If $g$ runs through all elements of $G$, what does $hg$ run through?
+++
Take any point $x$, and let $c$ be the average of all the points $g(x)$, each with the weight $\frac1N$:
$$c = \sum_{g \in G} \tfrac1N\, g(x) .$$
The weights add up to $1$, so $c$ is a point of $X$. Let $h$ be in $G$. Since $h$ is affine, $h(c)$ is the average of the points $h(g(x)) = (hg)(x)$. If $g$ runs through all of $G$, so does $hg$, once each, in another order. So $h(c)$ is the average of the same list, and $h(c) = c$.
:::

The proof is short because every hypothesis has one task. There must be a point to begin with. The group must be finite, so that one can ask everybody. The maps must respect averages. And the average must exist.

:::aloud
$\sum_{g \in G} \tfrac1N\, g(x)$ | the sum over all g in G of one over N times g of x
$g \in G$ | g in G
:::

:::pause
Which of these hypotheses does the coin violate? And $x^2 = 1$?
+++
For the coin one cannot divide by $3$, or by $6$. If debts are allowed, its answers contain all combinations with *whole* weights that add up to $1$, but $\frac16$ is not whole.

For $x^2 = 1$ one can divide by $2$, but the answers $1$ and $-1$ form no flat. Their average is $0$, and this is no answer.
:::

For the points of a plane and the symmetries of a figure we know the theorem already. It gives [the centre of a brooch](/read/dev.geo.motions.centre.impossible-brooch), a point that all its symmetries leave alone. But nothing in the proof says that the points of $X$ must be places in a plane.

::drills average

## What can a point be?

A point of $X$ can be anything of which one can take averages. This is where the theorem becomes strong. One asks: *what am I looking for, and do all the candidates form a flat?*

Here is a question from linear algebra. Let a group $G$ act on a vector space $V$ by linear maps, and let $W$ be a subspace that every element of $G$ carries into itself. Is there a second subspace $U$ of this kind, so that every vector is in exactly one way a sum of a vector in $W$ and one in $U$?

Without the group this is easy. Complete a basis of $W$ to a basis of $V$. But the group may move [the subspace that one gets][^lines]. We would like to average, and one cannot add up subspaces. What *can* one average?

[^lines]: ![lines]
  The group consists of the identity and the reflection in the line $W$. It moves the first choice $U_0$. The line $U$ belongs to the average.

:::write projections proof | The right points
Instead of $U$ look for the linear map $p : V \to W$ that is $0$ on $U$ and leaves every vector of $W$ alone. Let $X$ be the set of *all* linear maps $p : V \to W$ with $p(w) = w$ for every $w$ in $W$.

1. Show that $X$ is a flat with at least one point.
2. For $g$ in $G$ let $g * p$ be the map $v \mapsto g\,p(g^{-1}v)$. Show that it belongs to $X$, and that $p \mapsto g * p$ is affine.
3. Suppose that $g * p = p$ for every $g$. Show that the vectors $v$ with $p(v) = 0$ form the subspace $U$ that we wanted.
+++ hint
In the first part apply an average of such maps to a vector $w$ of $W$.
+++ hint
In the third part write $v = p(v) + (v - p(v))$.
+++
1. Let $p = \sum c_ip_i$ with $\sum c_i = 1$ and all $p_i$ in $X$. It is linear with values in $W$, and $p(w) = \sum c_iw = w$. So $p$ is in $X$. A basis of $W$, completed to a basis of $V$, gives a point: send the added basis vectors to $0$.
2. The values lie in $W$, since $g$ carries $W$ into itself. For $w$ in $W$ also $g^{-1}w$ is in $W$, so $g\,p(g^{-1}w) = g\,g^{-1}w = w$. And $g$ is linear, so an average of the $p_i$ is sent to the average of the $g * p_i$. So $G$ acts on $X$ by affine maps, for the identity leaves $p$ alone, and $g * (h * p) = (gh) * p$, because $h^{-1}g^{-1} = (gh)^{-1}$.
3. Now $p(gv) = g\,p(v)$ for all $g$ and $v$. So $p(v) = 0$ implies $p(gv) = 0$, and $G$ carries $U$ into itself. Always $v = p(v) + (v - p(v))$, with $p(v)$ in $W$ and $p(v - p(v)) = p(v) - p(v) = 0$. If $v = w + u$ is any such sum, then $p(v) = w$. So there is only one.
:::

If $G$ is finite and one can divide by its number of elements, the theorem on averages gives a $p$ that nobody moves. This is a famous theorem, and we have proved it by saying what the points are.

:::atom grp.extensions.maschke | An invariant subspace has an invariant complement
Let $G$ be a finite group with $N$ elements that acts by linear maps on a vector space $V$ of finite dimension over a field, and suppose that one can divide by $N$ in this field. If $G$ carries the subspace $W$ into itself, then there is a subspace $U$ that $G$ carries into itself too, with $V = W \oplus U$.
:::

:::aloud
$p : V \to W$ | p from V to W
$g * p$ | g star p
$V = W \oplus U$ | V is the direct sum of W and U
:::

:::pause
Let $F$ be a field in which one can divide by $6$, let $G$ rename the coordinates of $F^3$ in all ways, and let $W$ be the plane of all $(x, y, z)$ with $x + y + z = 0$. Begin with the map $p(x, y, z) = (x,\ y,\ -x-y)$, which is $0$ on the third axis. What is the average, and what is $U$?
+++
We have $p(v) = v - (x + y + z)\,(0, 0, 1)$. Renaming the coordinates does not change the sum $x + y + z$, and it carries $(0, 0, 1)$ to each of the three unit vectors equally often. So the average is
$$v \mapsto v - (x + y + z)\,\bigl(\tfrac13, \tfrac13, \tfrac13\bigr) ,$$
and $U$ consists of all $(t, t, t)$. This is the loaf once more. If $3 = 0$ in $F$, then $(1, 1, 1)$ lies in $W$, and the plan fails.
:::

::drills points

## Less than a field

Look at the proof again. We used weights from a field, but only one of them, $\frac1N$. So we have assumed too much. What is the least that lets us divide?

Go back to [points and shifts][^torsor]. Let $A$ be a commutative group, written with $+$, and let its elements be the shifts of a set $X$ of points: for any two points $x$ and $y$ there is exactly one shift $a$ with $x + a = y$, and we write $a = y - x$. There are no weights now. But the average of the points $x_1, \dots, x_N$ is still the point $c$ with
$$(x_1 - c) + (x_2 - c) + \dots + (x_N - c) = 0 ,$$
if there is exactly one such point. Seen from any point $x_0$ this says $N\,(c - x_0) = \sum_i (x_i - x_0)$. So all we need is that in $A$ each element is $N$ times exactly one other: *multiplication by $N$ is a bijection of $A$*.

[^torsor]: Such a set $X$ is called a *torsor* under $A$. [Its points have no origin](/read/dev.grp.actions.torsor.points-without-origin), only differences.

> **The theorem on averages.** Let $X$ be a non-empty set of points with a commutative group $A$ of shifts. Let a finite group $G$ of $N$ elements act on $X$, so that each $g$ carries shifts to shifts: $g(x + a) = g(x) + g{\cdot}a$, where $a \mapsto g{\cdot}a$ is a homomorphism from $A$ to itself. If multiplication by $N$ is a bijection of $A$, then some point of $X$ is left alone by all of $G$.

:::aloud
$a \mapsto g{\cdot}a$ | a goes to g dot a
$g(x + a) = g(x) + g{\cdot}a$ | g of x plus a is g of x, plus g dot a
:::

:::write general proof | The same proof with less
Prove it. Take the average $c$ of the points $g(x)$, for some point $x$, and show that $h(c) = c$ for each $h$ in $G$.
+++ hint
The average is the only point $c$ for which the shifts $g(x) - c$ add up to $0$. Which sum do you have to look at, to show that $h(c)$ is this point?
+++
By the condition on $N$ there is exactly one point $c$ with $\sum_g (g(x) - c) = 0$. Apply $h$. From $g(x) = c + a$ we get $h(g(x)) = h(c) + h{\cdot}a$, so $h{\cdot}(g(x) - c) = (hg)(x) - h(c)$. As $a \mapsto h{\cdot}a$ respects sums,
$$\begin{aligned} 0 &= \sum_g h{\cdot}(g(x) - c) \\ &= \sum_g \bigl((hg)(x) - h(c)\bigr) \\ &= \sum_g \bigl(g(x) - h(c)\bigr) . \end{aligned}$$
In the last step $hg$ runs through all of $G$. So $h(c)$ has the property that only $c$ has, and $h(c) = c$.
:::

What have we gained? There are no vector spaces any more. $A$ may be a finite group with $M$ elements. If $M$ and $N$ have no common divisor except $1$, then multiplication by $N$ is a bijection of $A$. For there are whole numbers $k$ and $l$ with $kN + lM = 1$, and so $a = kNa + lMa = N(ka)$ for each $a$, since $Ma = 0$. So one can divide by $N$: multiply by $k$.

Now even cosets of a subgroup can be points. Let $A$ be a commutative normal subgroup of a group $G$. A *complement* of $A$ is a subgroup $K$ with exactly one element in each coset of $A$. There may be [several of them](/read/dev.grp.products.complements.count-and-conjugacy). Are they conjugate?

:::write conjugate proof | Two complements
Let $K$ and $K'$ be two complements of the commutative normal subgroup $A$ of $G$. Let $K$ have $N$ elements, and suppose that $a \mapsto a^N$ is a bijection of $A$. (This is multiplication by $N$, if the product of $A$ is written with $+$.) Show that $K' = aKa^{-1}$ for some $a$ in $A$.
+++ hint
Look for a set of points on which $K'$ acts. What would it mean that $K'$ leaves one of them alone?
+++ hint
Take the cosets $gK$. Which of them are the shifts of $K$ by elements of $A$?
+++
Every element of $G$ is $ak$ with exactly one $a$ in $A$ and one $k$ in $K$. So every coset of $K$ is $aK$ for exactly one $a$ in $A$. The cosets of $K$ are points with $A$ as their group of shifts, if $b$ carries $aK$ to $baK$. An element $g$ of $G$ sends the coset $aK$ to $gaK$. It carries shifts to shifts, because
$$g\,(b\,aK) = (gbg^{-1})\,(g\,aK) ,$$
and $b \mapsto gbg^{-1}$ is a homomorphism from $A$ to itself.

Now let only $K'$ act. It has $N$ elements too, one for each coset of $A$. By the theorem on averages some coset $aK$ is left alone by all of $K'$. So $kaK = aK$ for each $k$ in $K'$, that is, $k$ lies in $aKa^{-1}$. Both groups have $N$ elements, so $K' = aKa^{-1}$.
:::

Let $G$ be finite, and let the numbers of elements of $A$ and of $G/A$ have no common divisor except $1$. Is there always a complement? Yes, and this too can be proved [by an average][^sz]. One chooses an element from each coset, as badly as one likes, and averages the mistakes away.

[^sz]: The points are then classes of such choices. The details are with [the theorem of Schur and Zassenhaus](/atom/grp.extensions.schur-zassenhaus-abelian-kernel) for a commutative normal subgroup.

| the points | the shifts | what nobody moves |
|---|---|---|
| places in the plane | vectors | a centre |
| answers of a linear equation | answers with $0$ on the right | a symmetric answer |
| linear maps $V \to W$ that leave each vector of $W$ alone | linear maps $V \to W$ that are $0$ on $W$ | a projection, and the vectors that it sends to $0$ form an invariant complement |
| cosets of a complement $K$ | elements of $A$ | for $K'$, a coset $aK$, and then $K'$ lies in $aKa^{-1}$ |

::drills shifts

## The question behind all questions

How much of the condition was necessary? Sometimes there is a symmetric answer although one cannot divide by $N$. If a group leaves everything alone, every answer is symmetric. But suppose that we want the theorem for *all* flats on which $G$ acts. Then the first question of all decides.

Share a loaf among the *elements of $G$*. An answer is a function $c$ that gives each $g$ in $G$ a share $c(g)$ in $F$, so that all shares add up to $1$. These functions form a flat $E$. The group acts on it, since $h$ can give the share of $g$ to $hg$.

:::write universal proof | One question decides for all
Let $G$ be a finite group with $N$ elements, and $F$ a field.

1. Show that $E$ has a point that nobody moves only if $N \ne 0$ in $F$.
2. Let $G$ act by affine maps on any flat $X$ over $F$, and let $x$ be a point of $X$. Show that the map
$$E \to X, \qquad c \mapsto \sum_{g \in G} c(g)\, g(x)$$
sends points that nobody moves to points that nobody moves.
+++ hint
If $h$ moves the shares first, the element $hg$ has the share $c(g)$.
+++
1. If nobody moves $c$, then $c(hg) = c(g)$ for all $h$ and $g$, so all shares are equal to one $s$. They add up to $Ns = 1$. So $N \neq 0$ in $F$.
2. Let $h$ be in $G$. It sends the image of $c$ to $\sum_g c(g)\,(hg)(x)$. This is the image of the shares that $h$ has moved, for there $hg$ has the share $c(g)$. If $h$ does not change $c$, then it does not change the image either.
:::

So if the loaf can be shared fairly among the elements of $G$, then *every* flat of answers over $F$ on which $G$ acts by affine maps, and which has a point at all, has one that nobody moves. And if this one question has no fair answer, the theorem is already false for it. The loaf at the beginning was not just an example. It is the example on which everything depends.

This is worth looking for in other places. Instead of testing a claim on all objects, find one object that maps to all others in a suitable way, and test it there.

It also shows where to go if $G$ is infinite. Then only finitely many elements may get a share other than $0$, and no constant function has the sum $1$. The theorem can fail as well. The whole numbers act on the line by shifts, and the shift by $1$ leaves no point alone. But one can ask for shares that are *almost* fair. [For some infinite groups][^mean] there are such shares, and for others there are none.

[^mean]: *A look ahead.* Give each of the whole numbers $1, \dots, n$ the share $\frac1n$. If one moves all shares by one place, only the two ends change, by $\frac2n$ together. A shift by $k$ places changes at most $|k|$ times as much. So the whole numbers have almost fair shares. In general one asks this for more than one element at once: for any finite list of elements of the group and any $\varepsilon > 0$, there should be a finite, non-empty set in the group whose equal shares change by less than $\varepsilon$ in all under *each* element of the list. Groups that allow this are called [amenable](/atom/grp.amenable.means).

:::recall guess
Your guess at the beginning:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If a question has a symmetry, look at all its answers at once. The group acts on them.
- An average prefers nobody. If a finite group acts on the answers by affine maps, take the images of one answer, one for each element of the group. If their average exists and is an answer, it is a symmetric one.
- If one cannot average what one is looking for, describe it by something that one can average: a subspace by a projection.
- Watch the division. To be certain of a symmetric answer in every flat that has a point, one must be able to divide by the number of elements of the group.
- To see whether a theorem is true for all objects, look for one that decides for all others.
:::

## Problems

:::write even short | Without calculating
Somebody has found a polynomial $f$ with rational coefficients and with $f(x + 1) + f(x - 1) = x^2$. Show, without looking for $f$, that there is an *even* polynomial with this property, that is, one with $f(-x) = f(x)$. If the right side is $x^3$ instead, which symmetry can you ask for?
+++ hint
Which polynomial can you make from $f(x)$ by means of $-x$, so that it solves the same equation?
+++
Let $f^*(x) = f(-x)$. Then $f^*(x + 1) + f^*(x - 1) = f(-x - 1) + f(-x + 1) = (-x)^2 = x^2$. So $f^*$ is an answer as well, and doing this twice gives $f$ again. The equation is linear, so the average $\frac12(f(x) + f(-x))$ is an answer, and it is even.

For $x^3$ let $f^*(x) = -f(-x)$. This is an answer again, since $-(-x)^3 = x^3$. The average $\frac12(f(x) - f(-x))$ is an *odd* answer: replacing $x$ by $-x$ changes only the sign.
:::

:::write how-many proof | How many symmetric answers?
In the theorem on averages, let $c$ be a point that all of $G$ leaves alone. Show that $c + a$ is another such point exactly if $g{\cdot}a = a$ for each $g$ in $G$. When is there only one symmetric answer? Test it with the loaf.
+++
We have $g(c + a) = g(c) + g{\cdot}a = c + g{\cdot}a$. This is $c + a$ exactly if $g{\cdot}a = a$. So the symmetric answers are again points, and their shifts are the elements of $A$ that nobody moves. There is only one answer exactly if nobody moves only $a = 0$.

For the loaf the shifts are the triples with sum $0$, and those that are not changed by renaming are $(t, t, t)$ with $3t = 0$. In a field where $3 \ne 0$ this gives $t = 0$, and the fair answer is the only symmetric one.
:::

:::write perpendicular proof | Positive weights are enough
Let $n \ge 1$, and let $G$ be a finite group of invertible linear maps of $\mathbb R^n$. An *inner product* $B$ gives each pair of vectors a number $B(v, w)$. It is linear in $v$ and in $w$, one may exchange $v$ and $w$, and $B(v, v) > 0$ for $v \ne 0$. Do the inner products form a flat? Show in any case that there is an inner product with $B(gv, gw) = B(v, w)$ for all $g$ in $G$. So in a suitable sense every finite group of matrices consists of maps that keep lengths and angles.
+++ hint
Which averages of inner products are inner products for certain?
+++
They form no flat. For an inner product $B$ also $3B$ is one, and $2 \cdot B + (-1) \cdot 3B = -B$ is an average with weights that add up to $1$, but it is no inner product.

But averages with *positive* weights are inner products, since a sum of positive numbers is positive. Our average uses only the weights $\frac1N$. So take any inner product $B_0$, for example the usual one, and let
$$B(v, w) = \tfrac1N \sum_{g \in G} B_0(gv, gw) .$$
It is an inner product. For $h$ in $G$ we get $B(hv, hw) = \frac1N \sum_g B_0(ghv, ghw)$, and $gh$ runs through all of $G$ once. So $B(hv, hw) = B(v, w)$.
:::
