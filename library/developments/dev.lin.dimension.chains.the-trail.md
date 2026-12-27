---
id: dev.lin.dimension.chains.the-trail
title: When does one-to-one already mean onto?
status: draft
commission: the bridge "when-one-to-one-means-onto" of the inquiry "dimension" in docs/proposals/levels, a join between linear algebra, sets, groups, rings and compact spaces
checks: dev.lin.dimension.chains.the-trail/checks/
mathematics: dev.lin.dimension.chains.the-trail/mathematics.yaml
assumes: []
---

On this page the whole numbers are the integers, so the negative ones are among them, and fractions may be negative too. I think of two such numbers and tell you only their sum and their difference. Then you know my numbers. If the sum is $7$ and the difference is $3$, they were $5$ and $2$. So the rule

$$f(x, y) = (x + y,\ x - y)$$

never sends two different pairs to the same pair. It is *one-to-one*.

Is every pair the sum and the difference of some pair? If fractions are allowed, yes. For the sum $s$ and the difference $d$ take $\tfrac{s+d}2$ and $\tfrac{s-d}2$, for $(1, 0)$ this is $\tfrac12$ and $\tfrac12$. If only whole numbers are allowed, no: nothing whole has the sum $1$ and the difference $0$. The same rule is *onto* for the one kind of numbers and [not for the other][^lattice].

[^lattice]: ![lattice]
  Pairs of whole numbers. The rule reaches only the dark points, where both entries are even or both are odd.

Counting does not explain this. There are infinitely many pairs of either kind. And in both cases the rule is one-to-one, for the same reason. For a finite set, one-to-one maps to itself are always onto, and we know why: nothing is lost, so nothing can be missing. What do the pairs of fractions have in common with a finite set, that the pairs of whole numbers do not have?

:::write guess line
Guess in one line.
:::

## Follow the missed point

Let $X$ be any set, and let $f : X \to X$ be one-to-one. Suppose that $f$ is not onto. Then some point $y$ is missed. We know nothing about it, except that it is missed. What can we do with it? We have only $f$. So [let us apply $f$][^trail]:

$$y,\quad f(y),\quad f(f(y)),\quad \dots$$

We write $f^n$ for $f$ applied $n$ times. The first point is missed by $f$. The second is reached by $f$, but can it be reached in two steps?

:::aloud
$f : X \to X$ | f from X to X
$f(f(y))$ | f of f of y
$f^n(y)$ | f to the n of y
:::

[^trail]: ![trail]
  The whole set, then what is reached in one step, in two steps, and so on. The missed point leaves a trail, with one point in each ring.

:::pause
Suppose that $f(y) = f(f(z))$ for some $z$. What follows?
+++
$f$ is one-to-one, so one may strike out one $f$ on both sides: $y = f(z)$. But $y$ was missed. So $f(y)$ is reached in one step and not in two.

In the same way $f^n(y)$ is reached in $n$ steps, and not in $n + 1$.
:::

This says two things at once. The images

$$X \supseteq f(X) \supseteq f^2(X) \supseteq \cdots$$

become *strictly* smaller at each step, for ever. And the points of the trail are all different, since $f^n(y)$ lies in the image after $n$ steps, and all later points of the trail lie in the next one.

:::aloud
$X \supseteq f(X)$ | X contains f of X
$f^{n+1}(X)$ | f to the n plus one of X
:::

> **The trail.** Let $f : X \to X$ be one-to-one, and let $y$ be a point that $f$ misses. For every $n \ge 0$ the point $f^n(y)$ lies in $f^n(X)$ and not in $f^{n+1}(X)$.

One missed point gives infinitely many different points, and each of them is missed by the next power of $f$. So a one-to-one map from a set to itself is onto as soon as *something forbids an endless trail*. In a finite set there is no room for infinitely many different points. This is the old theorem, and we have not counted.

But the pairs of fractions have room for infinitely many points. Something else must forbid the trail there.

::drills images

## Different in what sense?

For the pairs of fractions we have not used that $f$ is linear. Let $V$ be a vector space, let $f : V \to V$ be linear and one-to-one, and let $y$ be missed. The points of the trail are different. In a vector space there is a stronger way to be different.

:::write independent proof | The trail of a linear map
Show that the vectors $y, f(y), f^2(y), \dots, f^n(y)$ are linearly independent, for every $n$.
+++ hint
Suppose that a combination is $0$ and that not all coefficients are $0$. Look at the *first* coefficient that is not $0$.
+++ hint
Every vector in the combination has at least so many steps behind it. Strike them out.
+++
Suppose $c_0y + c_1f(y) + \dots + c_nf^n(y) = 0$, not all $c_i$ being $0$. Let $c_k$ be the first one that is not $0$. Since $f$ is linear, the sum is $f^k$ applied to
$$c_ky + c_{k+1}f(y) + \dots + c_nf^{n-k}(y) .$$
As $f$ is linear and one-to-one, $f^k$ sends only $0$ to $0$. So this vector is $0$. Then $c_ky$ is a combination of $f(y), f^2(y), \dots$, and it lies in the image of $f$. Divide by $c_k$: the vector $y$ lies in the image too. But it was missed.
:::

So here the trail is an endless list of *independent* vectors. In a space of finite dimension there is no room for that, and [an old theorem][^old] comes back with a new reason. The pairs of fractions have dimension $2$: already $y$, $f(y)$, $f^2(y)$ would be too many.

[^old]: A linear map of a space of finite dimension to itself that is one-to-one is onto. We met it when we asked [what equal dimension buys](/read/dev.lin.dimension.equal.two-for-one). That proof carries a basis along. This one follows a single vector.

:::pause
The whole numbers have the same rule, and $y = (1, 0)$ is missed. Which step of the proof breaks for pairs of whole numbers?
+++
"Divide by $c_k$". The trail is $(1,0)$, $(1,1)$, $(2,0)$, and $2y - f^2(y) = 0$. So $2y$ is reached, and $y$ is not. The trail is not independent, and nothing forbids it.
:::

Now a third kind of room. Let $X$ be a [compact][^compact] metric space, for example a closed disc or the surface of a ball, and let $f : X \to X$ keep all distances. Then $f$ is one-to-one. Must it be onto? Again let $y$ be missed. The image $f(X)$ is compact, and so it is closed. So $y$ is not only outside of it: [there is a gap][^clear]. All points of $f(X)$ are at a distance of at least some $\delta > 0$ from $y$.

[^compact]: For a metric space this says: from every sequence of points one can choose a subsequence that converges to a point of the space. A closed and bounded piece of the plane is compact.

[^clear]: ![clear]
  Each point of the trail keeps all later ones at a distance of at least $\delta$. In a compact space there is no room for infinitely many such points.

:::pause
How far is $f^m(y)$ from $f^n(y)$ at least, if $m < n$?
+++
Strike out $m$ steps, for $f$ keeps distances: it is the distance of $y$ from $f^{n-m}(y)$. This is a point of $f(X)$. So the distance is at least $\delta$.
:::

No subsequence of the trail converges, because any two of its points are at least $\delta$ apart. In a compact space this cannot be.

> **Three trails.** Let $f : X \to X$ be one-to-one, and let $y$ be missed.
>
> - The points of the trail are different. So $X$ is not a finite set.
> - If $f$ is a linear map of a vector space, they are independent. So the dimension of $X$ is not finite.
> - If $X$ is a compact metric space, $f$ cannot keep all distances. For then there would be one $\delta > 0$ such that any two points of the trail are at least $\delta$ apart.

It is one proof. What changes is what *different* means, and how much room there is for things that are different in this sense. It must be a sense that $f$ respects, so that one may strike out steps on both sides.

:::pause
Halving, $x \mapsto \tfrac x2$, is a one-to-one and continuous map of the interval from $0$ to $1$ to itself. The interval is compact, and $1$ is missed. Why is this no contradiction?
+++
The trail is $1, \tfrac12, \tfrac14, \dots$. The first point has a gap around it, but halving does not respect the gap. The points come closer and closer, and there is room for all of them. *Continuous* is not enough, for one cannot strike out a step without changing the distance.
:::

::drills room

## A ladder instead of a trail

The trail gave us a second thing: images that shrink for ever. Sometimes it is easier to forbid this.

Take the fractions whose denominator is a power of $2$, and count two of them as equal if they differ by a whole number. With addition they form a group $D$. Think of [the hands of a clock][^clock] that may point to $\tfrac12$, to $\tfrac14$ and $\tfrac34$, to the eighths, and so on. This group is infinite. With this addition it is no vector space, for in a vector space doubling sends everything to $0$ or is a bijection. Here $\tfrac12$ goes to $0$, and $\tfrac14$ does not. Yet every homomorphism $f : D \to D$ that is one-to-one is onto. Why? Look at its subgroups. A subgroup that contains a fraction with the denominator $2^n$, in lowest terms, contains all multiples of $\tfrac1{2^n}$. For $n = 0$ these are $0$. For $n \ge 1$ the numerator is odd, so it has an inverse modulo $2^n$. So if arbitrarily large denominators occur in a subgroup, it is all of $D$. Otherwise let $2^n$ be the largest one. Then the subgroup consists of the multiples of $\tfrac1{2^n}$ and is finite, with $2^n$ elements. From $D$ one can go down to a smaller subgroup, but from there on one is in a finite group. *Every descent ends.*

[^clock]: ![clock]
  The group $D$, as far as the sixteenths. The larger the dot, the smaller the denominator. The subgroups that are not everything are finite: $1$, $2$, $4$, $8$, … positions of the hand.

The images $D \supseteq f(D) \supseteq f^2(D) \supseteq \cdots$ are subgroups. So they cannot shrink for ever, and $f$ is onto.

What is needed is only this. There is some family of subsets that contains all the images, and in this family one cannot go down for ever. One says that the family has the *descending chain condition*. For a finite set take all subsets. For a space of finite dimension take the subspaces. Each time the dimension falls by at least $1$. For $D$ take the subgroups.

We may choose the family as we like, and this makes the argument reach further than one would think.

:::pause
Let $R$ be a commutative ring with $1 \ne 0$ in which a product is $0$ only if a factor is $0$. Suppose that one cannot go down for ever in the ideals of $R$. Let $a \ne 0$. Which map would you follow, to show that $a$ has an inverse?
+++
Multiplication by $a$. It is one-to-one: if $ax = ax'$, then $a(x - x') = 0$, so $x = x'$. It is *not* a homomorphism of rings, unless $a = 1$. But its images are $aR \supseteq a^2R \supseteq a^3R \supseteq \cdots$, and these are ideals. So it is onto. Some $x$ has $ax = 1$.
:::

:::atom ring.artinian.field | Where one cannot go down for ever
Let $R$ be a commutative ring with $1 \ne 0$ and without zero divisors, in which every descending chain of ideals comes to a stop. Then $R$ is a field.
:::

In particular a finite ring of this kind is a field. The whole numbers are not a field, and there one can go down for ever: $(2) \supset (4) \supset (8) \supset \cdots$. Multiplication by $2$ goes down this ladder.

## Turn everything round

A map can also be onto and not one-to-one. When does onto already mean one-to-one?

Follow the wrong again. Let $f : X \to X$ be onto, and suppose $f(a) = f(b)$ with $a \ne b$. Forwards the two are merged at once. So go *backwards*. As $f$ is onto, $a = f(a')$ and $b = f(b')$ for some $a'$ and $b'$. These are different, they are different after one step, and equal after two. Go on in this way.

> **The trail backwards.** If $f : X \to X$ is onto and not one-to-one, then for each $n \ge 0$ there are two points that $f^n$ keeps apart and $f^{n+1}$ merges.

So now something *grows* for ever: the list of the pairs that are merged after $n$ steps. For a homomorphism of groups $f^n$ merges $u$ and $v$ exactly when $uv^{-1}$ lies in the kernel of $f^n$. So here it is the kernels that grow, $\ker f \subset \ker f^2 \subset \cdots$. It is enough to forbid that these kernels grow for ever. One way is to know that one cannot go *up* for ever in any normal subgroups.

:::aloud
$uv^{-1}$ | u v inverse
$\ker f$ | the kernel of f
$\ker f \subset \ker f^2$ | the kernel of f is contained in the kernel of f squared, and is not equal to it
:::

:::atom grp.series.endomorphisms-under-chain-conditions | Two conditions, two conclusions
Let $G$ be a group and $f : G \to G$ a homomorphism.

- If one cannot go up for ever in the normal subgroups of $G$, and $f$ is onto, then $f$ is one-to-one.
- If one cannot go down for ever in the subgroups of $G$, and $f$ is one-to-one, then $f$ is onto.
:::

The two halves are not the same theorem, and one cannot exchange the conditions. [Doubling shows it][^doubling]. On the whole numbers doubling is one-to-one and not onto. There one can go down for ever, but not up. For a subgroup with more than one element [consists of the multiples of some $m \ge 1$](/atom/grp.foundations.subgroups-of-z), and the larger ones belong to the smaller divisors of $m$. Above the multiples of $12$ there are only those of $1, 2, 3, 4, 6$. On the group $D$ doubling is onto and not one-to-one, since $\tfrac12$ goes to $0$. There one can go up for ever, but not down.

[^doubling]: ![doubling]
  One rule on two groups. On the left the images shrink. On the right the kernels grow.

For maps of a finite set to itself, and for *linear* maps of a space of finite dimension to itself, both ways are closed. That is why we are used to having both conclusions at once.

::drills mirror

## Prove it once

We have told the same story for points, vectors, distances, subgroups and ideals. For the distances it was a gap that forbade the trail. In the other cases one can also name a family of sets. A theory begins when one asks what the story needs. For the descent we found an answer: a one-to-one map, and a family of sets that contains the images and has no endless descent. This is a theorem about sets. It knows nothing of vectors or groups, and each time we only had to say which family we mean.

Notice what we did *not* have to assume. The map need not respect the whole structure, as multiplication by $a$ did not. And there need not be a number like the dimension that falls. It is enough that every descent ends, even if nobody can say beforehand after how many steps.

In other places the same conclusion holds, and one has to look for other means. [One of them][^ax] is famous.

[^ax]: *A look ahead.* If a map of $\mathbb C^n$ to itself is given by polynomials and is one-to-one, then it is onto. A well-known proof goes through [finite fields](/atom/logic.models.ax), where there is no room for a trail, and carries the result over to the complex numbers with logic.

:::recall guess
Your guess at the beginning:
:::

:::write whole-proof proof | From memory
Let $\mathcal A$ be a family of subsets of a set $X$ in which there is no endless descent $A_0 \supset A_1 \supset A_2 \supset \cdots$ with all steps strict. Let $f : X \to X$ be one-to-one, and let all the images $X, f(X), f^2(X), \dots$ belong to $\mathcal A$. Prove that $f$ is onto. Then say what $\mathcal A$ is for a linear map of a space of finite dimension.
+++ hint
Suppose that $y$ is missed, and look at $f^n(y)$.
+++
Suppose that $y$ is not in $f(X)$. The point $f^n(y)$ lies in $f^n(X)$. If it were in $f^{n+1}(X)$, then $f^n(y) = f^n(f(z))$ for some $z$. As $f$ is one-to-one, so is $f^n$, and $y = f(z)$, a contradiction. So $f^{n+1}(X)$ is strictly smaller than $f^n(X)$ for every $n$. This is an endless descent in $\mathcal A$, and there is none. So nothing is missed.

For a linear map of a space of finite dimension, $\mathcal A$ consists of the subspaces. The images are subspaces, and in each strict step the dimension falls by at least $1$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- When something is wrong in one place, do not only look at it. Apply the map to it, and see where the wrong goes.
- "Different" can mean different, independent, or at least $\delta$ apart. Choose the sense for which there is no room.
- For one-to-one maps watch the images, which go down. For maps that are onto watch what is merged, which goes up.
- Where one-to-one means onto, one can prove that every point is reached by proving that no point is reached twice.
- If one proof has worked in three places, write down what it used. That is often a theorem of its own.
:::

## Problems

:::write clock-pairs short | Sum and difference on a clock
Let $n \ge 1$, and calculate with remainders modulo $n$. For which $n$ is every pair of remainders the sum and the difference of some pair of remainders? You need not find the pairs.
+++ hint
There are only finitely many pairs. So you may answer an easier question.
+++
There are $n^2$ pairs, a finite set. So the rule $(x, y) \mapsto (x + y, x - y)$ is onto exactly if it is one-to-one. It respects sums, so it is one-to-one exactly if only $(0, 0)$ goes to $(0, 0)$. If $x + y = 0$ and $x - y = 0$, then $y = x$ and $2x = 0$. Conversely every pair $(x, x)$ with $2x = 0$ goes to $(0, 0)$. So the question is whether $2x = 0$ has only the solution $x = 0$. For odd $n$ this is so. For even $n$ there is the solution $x = \tfrac n2$. So the answer is: exactly for the odd $n$.
:::

:::write enough proof | Just enough vectors
Let $v_1, \dots, v_n$ be elements of $\mathbb Z^n$ such that every element of $\mathbb Z^n$ is a combination of them with integer coefficients. Show that the coefficients are determined. So no list of $n$ vectors that reaches everything can be wasteful, although for $n \ge 1$ the group $\mathbb Z^n$ with its addition cannot be made into a vector space. (Doubling is not zero there, and it misses the first vector of the standard basis. In a vector space it would be zero or a bijection.)
+++ hint
Which map from $\mathbb Z^n$ to itself is onto here?
+++ hint
You may use fractions to prove something about integers.
+++
Let $f(c_1, \dots, c_n) = c_1v_1 + \dots + c_nv_n$. This is a map from $\mathbb Z^n$ to itself, and it is onto. We have to show that it is one-to-one. The same formula gives a linear map $F$ from $\mathbb Q^n$ to itself. Its image is a subspace, and it contains $\mathbb Z^n$, so it contains the standard basis. So $F$ is onto. As $\mathbb Q^n$ has finite dimension, $F$ is one-to-one, and then so is $f$.

(One can also use the first half of the theorem on groups. In $\mathbb Z^n$ one cannot go up for ever in the subgroups. For the union of subgroups of which each contains the one before is a subgroup, and [every subgroup of $\mathbb Z^n$ is generated by finitely many elements](/atom/grp.abelian.subgroups-of-free-abelian). One of the subgroups contains all these generators, and there the list stops growing.)
:::

:::write all-at-once proof | Two trails in one
Here is a way to put the first two trails into one theorem. Suppose that every subset $A$ of $X$ has a *closure* $\overline A$ with $A \subseteq \overline A$, and with $\overline A \subseteq \overline B$ whenever $A \subseteq B$. Let $f : X \to X$ be one-to-one with $f(\overline A) = \overline{f(A)}$ for all $A$, and suppose that $\overline{f(X)} = f(X)$. Let $y$ be missed. Show that no point of the trail lies in the closure of the set of all later ones. What does this say if $\overline A$ is $A$ itself? What does it say if $\overline A$ is the span of $A$ in a vector space?

Does it also prove the statement on compact spaces, with the usual closure? Try the points $1, \tfrac12, \tfrac13, \dots$
+++ hint
All points after $f^n(y)$ lie in $f^n(f(X))$.
+++
Let $T = \{f(y), f^2(y), \dots\}$. The points after $f^n(y)$ form the set $f^n(T)$. Its closure is $f^n(\overline T)$. Now $T \subseteq f(X)$, so $\overline T \subseteq \overline{f(X)} = f(X)$. So the closure of the later points lies in $f^{n+1}(X)$, and $f^n(y)$ does not.

If $\overline A = A$, it says that each point is different from all later ones. If $\overline A$ is the span, no vector of the trail is a combination of later ones. This is independence: in a relation that is not trivial, the first vector with a coefficient other than $0$ would be such a combination.

For compact spaces it is not enough. On the interval from $0$ to $1$ take $f(x) = \tfrac{x}{1+x}$. It is continuous and one-to-one and the interval is compact, so $f(\overline A) = \overline{f(A)}$ for all $A$. It misses $1$ and sends $\tfrac1n$ to $\tfrac1{n+1}$, so the trail of $1$ is $1, \tfrac12, \tfrac13, \dots$ The points after $\tfrac1n$ lie between $0$ and $\tfrac1{n+1}$. So no point of the trail lies in the closure of the later ones, and there is room for all of them. The proof needed one $\delta$ for the whole trail. This came from the distances and not from the closure alone.
:::
