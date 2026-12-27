---
id: dev.mod.scalars.change.room-for-a-quarter-turn
title: What becomes of a module when another ring is to act?
status: draft
commission: the reading "what-another-ring-needs" of the inquiry "modules-first" in docs/proposals/levels/designs/modules-first.yaml
mathematics: dev.mod.scalars.change.room-for-a-quarter-turn/mathematics.yaml
assumes: []
raised: 2026-12-28
mathematics-changed: yes
---

On a clock with three hours no quarter turn can act. It would have to be a map $T$ that respects sums, with $T(T(x)) = -x$, for two quarter turns are a half turn. A map of the clock that respects sums is multiplication by some $c$. So $c^2$ would have to be $-1$, but on this clock the squares are $0$ and $1$.

So let us make room for it. We invent an $i$ with $i^2 = -1$ and take all $a + bi$, where $a$ and $b$ are hours of the clock. That makes [nine elements][^nine] in place of three, and multiplication by $i$ is a quarter turn:

$$i\,(a + bi) = -b + ai .$$

These nine elements can even be multiplied with each other, and every one except $0$ has an inverse.

[^nine]: ![nine]
  The clock with three hours, dark, and its copy turned by a right angle. They span nine places. Below $0$ comes $2$ again, and in the same way at the sides.

On a clock with five hours nothing is missing. There $2 \cdot 2 = 4 = -1$, so multiplication by $2$ is a quarter turn already.

:::write guess line
What does the same recipe do with the clock with five hours? How many elements will there be, and what will they look like?
:::

## The same elements, other coefficients

In the language of [modules][^module], the clock is a module over $\mathbb{Z}$, and we want one over the ring $\mathbb{Z}[i]$ of all $a + bi$ with integers $a$ and $b$. What did we do? The clock with three hours has one generator, $1$, and one relation, $3 \cdot 1 = 0$. We kept the generator and the relation, and took the coefficients from $\mathbb{Z}[i]$. The result is $\mathbb{Z}[i]$ modulo all multiples of $3$.

[^module]: An abelian group on which a ring acts. Every module has [generators and relations](/read/dev.mod.free.basis.exactly-one-way): it consists of combinations of the generators, and the relations say which combinations are $0$.

This can be done with every module. For a homomorphism of rings $f : R \to S$, such as $\mathbb{Z} \to \mathbb{Z}[i]$, write an $R$-module $M$ with generators and relations, and replace each coefficient $r$ by $f(r)$.

But is the result a matter of $M$ alone? The same clock has other descriptions. One can take the generators $1$ and $2$ with the relations $2 \cdot 1 = 2$ and $3 \cdot 1 = 0$, or simply all three elements. Before we trust the recipe we should say what it is for, without generators.

The new module should contain a product $s \otimes m$ for each $s$ in $S$ and each $m$ in $M$. The usual laws should hold, and the scalars from $R$ should act as they did before. So a scalar $r$ may cross the sign:

$$s f(r) \otimes m = s \otimes rm .$$

Nothing else shall be required. These are the rules of [a tensor product over $R$][^tensor], so the new module is $S \otimes_R M$, where $R$ acts on $S$ from the right by $s \cdot r = s f(r)$.

[^tensor]: $S \otimes_R M$ consists of sums of products $s \otimes m$. They respect sums in both places, and scalars from $R$ may cross the sign. To give a homomorphism on it, one gives its values $\beta(s, m)$ so that these rules hold. [More about it](/read/dev.lin.tensors.rings.cube-and-tetrahedron). For the examples here all rings are commutative, and one need not watch the sides.

:::atom mod.scalars.change | What the new module is good for
Let $f : R \to S$ be a homomorphism of rings with $1$, with $f(1) = 1$, and let $M$ be a left $R$-module.

$S \otimes_R M$ is a left $S$-module with $s(s' \otimes m) = ss' \otimes m$. Regard each left $S$-module $N$ as an $R$-module by $rn = f(r)n$. Then for every $R$-linear map $g : M \to N$ there is exactly one $S$-linear map $G : S \otimes_R M \to N$ with

$$G(1 \otimes m) = g(m) \quad\text{for all } m \text{ in } M .$$
:::

:::pause
Which value must $G$ have at $s \otimes m$? And why does this respect the crossing of scalars?
+++
$s \otimes m = s(1 \otimes m)$, so $G(s \otimes m) = s\,g(m)$. There is no choice. If $r$ crosses, the two values are $s f(r)\, g(m)$ and $s\,g(rm)$. They are equal, because $g(rm) = r\,g(m) = f(r)\,g(m)$. Sums cause no trouble, so $G$ exists, and it is $S$-linear.
:::

So whoever wants to map $M$ to a module over the larger ring can do it through $S \otimes_R M$, and in one way only. It is the most general place in which $S$ acts and $M$ has an image. We have [met such a thing before][^universal], with a basis in the place of $M$.

[^universal]: A basis may be sent anywhere, and by exactly one linear map. A thing that is described by the maps out of it, or into it, has a *universal property*.

## Generators and relations stay

Now we can justify the recipe.

:::atom mod.scalars.change | Old generators, old relations
Let the elements $x_i$ generate the $R$-module $M$, and let some families $(c_i)$ of coefficients, each with only finitely many entries other than $0$, generate all relations $\sum c_ix_i = 0$ between them. Then the elements $1 \otimes x_i$ generate $S \otimes_R M$ over $S$, and the families $(f(c_i))$ generate all relations between them.
:::

How does one prove that two modules are the same? Write down a map in each direction. Let $N$ be the $S$-module with generators $y_i$ and the relations $\sum f(c_i)y_i = 0$.

*From the tensor product to $N$.* The $y_i$ satisfy the old relations, with $R$ acting through $f$. So there is an $R$-linear map $M \to N$ with $x_i \mapsto y_i$, and by what we have just seen an $S$-linear map $S \otimes_R M \to N$ with $1 \otimes x_i \mapsto y_i$.

*From $N$ to the tensor product.* The elements $1 \otimes x_i$ satisfy the new relations, because

$$\sum f(c_i) \otimes x_i = \sum 1 \otimes c_ix_i = 1 \otimes 0 = 0 .$$

So there is an $S$-linear map $N \to S \otimes_R M$ with $y_i \mapsto 1 \otimes x_i$.

One after the other the two maps send each generator to itself, and the generators generate. So the maps are inverse to each other. *At no point did we have to know what the elements look like.*

::drills recipe

## Two quarter turns at once

For the clock with $n$ hours the recipe gives $\mathbb{Z}[i]$ modulo $n$, which has $n^2$ elements $a + bi$. So the clock with five hours becomes a module with $25$ elements, although $i$ could act on the five.

:::pause
"In $\mathbb{Z}/5$ multiplication by $i$ is multiplication by $2$. So $i \otimes m = 1 \otimes 2m$, and every element is of the form $1 \otimes m$. There are only five." Where is the mistake?
+++
Only integers may cross the sign, and $i$ is none. That $i$ acts on the clock as $2$ was our idea. The recipe has not been told. We could as well have said $3$, since $3 \cdot 3 = 9 = -1$.
:::

What are the $25$ elements? Look for those on which $i$ acts as $2$, that is, $i(a + bi) = 2(a + bi)$. This says $-b = 2a$ and $a = 2b$. The second gives the first, since $2a = 4b = -b$. So these elements are the five multiples of $2 + i$. In the same way $i$ acts as $3$ on the five multiples of $3 + i$. And [each of the $25$ elements][^twenty-five] is in exactly one way a sum of an element of the first kind and one of the second.

[^twenty-five]: ![twenty-five]
  The $25$ elements. On the dark ones $i$ acts as $2$, on the green ones as $3$. Only $0$ is on both lines.

:::pause
Prove the last sentence.
+++
Only $0$ is of both kinds, for if $2x = ix = 3x$, then $x = 0$. If $x + y = x' + y'$ with $x, x'$ of the first kind and $y, y'$ of the second, then $x - x' = y' - y$ is of both kinds, so it is $0$. So the $5 \cdot 5$ sums are all different, and there are no more elements than that.
:::

:::recall guess
The recipe makes two copies of the clock. On one of them $i$ acts as $2$, and on the other as $3$. It did not decide between the two actions, for nobody told it which one we had in mind. It holds both.
:::

It had to be so. Let $N$ be the clock with five hours on which $i$ acts as $2$, and $N'$ the same clock with $3$. The identity of the clock is a homomorphism to $N$, and also one to $N'$. Both have to come from the one module $\mathbb{Z}[i] \otimes \mathbb{Z}/5$.

Other clocks behave in other ways again.

::live mod-scalars/room

::drills quarter

## Added, kept, lost

New scalars do not always make a module larger. Let $R = \mathbb{Z}$ and $S = \mathbb{Q}$. So we take an abelian group and want to divide in it.

- From $\mathbb{Z}$ we get $\mathbb{Q} \otimes \mathbb{Z}$, with one generator and no relation. This is $\mathbb{Q}$. *Much is added.*
- From $\mathbb{Q}$ itself we get $\mathbb{Q} \otimes \mathbb{Q}$. For integers $a$ and $b \ne 0$ we have $q \otimes \frac ab = \frac{q}b\,b \otimes \frac ab = \frac qb \otimes a = \frac{qa}b \otimes 1$. So $q \otimes x$ is $qx \otimes 1$, and the result is $\mathbb{Q}$ once more. *Nothing is added*, because in $\mathbb{Q}$ one can already divide, and in one way only.
- From $\mathbb{Z}/2$ we get one generator $x$ with the relation $2x = 0$. Over $\mathbb{Q}$ we may divide by $2$, and so $x = 0$. *All is lost.*

The difference between $\mathbb{Q}$ and the clock with five hours is this. The integers leave no choice how $\frac12$ should act on a fraction. They leave two choices how $i$ should act on the five hours.

What is lost, if $\mathbb{Q}$ is to act, are exactly the elements of finite order: $1 \otimes m = 0$ if and only if $km = 0$ for some integer $k \ne 0$. You can prove this among the problems.

:::pause
Let $M$ be the abelian group with two generators $a, b$ and the relation $2a = 2b$. What are $\mathbb{Q} \otimes M$ and $\mathbb{Z}/2 \otimes M$?
+++
Over $\mathbb{Q}$ the relation says $a = b$. So $\mathbb{Q} \otimes M$ is a space of dimension $1$, and $a - b$, which is not $0$ in $M$, has become $0$. Over $\mathbb{Z}/2$ the relation says $0 = 0$. So $\mathbb{Z}/2 \otimes M$ is a space of dimension $2$.
:::

There remains the case in which the new ring is smaller. Let $I$ be a two-sided ideal of $R$ and $S = R/I$. A module over $R/I$ is an $R$-module that $I$ kills, so nothing can be done for $M$ except to give up some of its elements.

:::atom mod.scalars.change | A quotient ring
Let $I$ be a two-sided ideal of a ring $R$ with $1$ and $M$ a left $R$-module. Let $IM$ be the submodule of all finite sums of elements $am$ with $a$ in $I$ and $m$ in $M$. Then

$$\begin{gathered} R/I \otimes_R M \cong M/IM , \\ (r + I) \otimes m \mapsto rm + IM . \end{gathered}$$
:::

:::pause
Prove it with the rule for maps out of $S \otimes_R M$, and with a map in the other direction.
+++
The map $m \mapsto m + IM$ is $R$-linear, and $R/I$ acts on $M/IM$. So there is an $R/I$-linear map with $(r + I) \otimes m \mapsto rm + IM$. In the other direction send $m$ to $1 \otimes m$. An element $am$ with $a$ in $I$ goes to $1 \otimes am = (a + I) \otimes m = 0$. So all of $IM$ goes to $0$, and we get a map $M/IM \to R/I \otimes_R M$. The two maps undo each other, because $(r + I) \otimes m = 1 \otimes rm$.
:::

So setting elements of a ring equal to $0$ [has consequences in every module](/read/dev.ring.quotient.kill.what-else-is-zero), and the tensor product calculates them. On a clock, $\mathbb{Z}/n \otimes \mathbb{Z}/m$ is $\mathbb{Z}/m$ modulo the multiples of $n$.

::drills three-fates

:::write whole-proof proof | Two maps in opposite directions
Let $f : R \to S$ be a homomorphism of commutative rings, and let $M$ be the $R$-module with generators $x, y$ and one relation $px + qy = 0$, with $p, q$ in $R$. Let $N$ be the $S$-module with generators $x', y'$ and the relation $f(p)x' + f(q)y' = 0$. Prove that $S \otimes_R M$ and $N$ are isomorphic as $S$-modules. You may use that a homomorphism on $S \otimes_R M$ is given by a map $\beta(s, m)$ that respects sums in both places and satisfies $\beta(sf(r), m) = \beta(s, rm)$.
+++ hint
First find an $R$-linear map from $M$ to $N$.
+++
$R$ acts on $N$ through $f$, and there $px' + qy' = f(p)x' + f(q)y' = 0$. So there is an $R$-linear map $g : M \to N$ with $g(x) = x'$ and $g(y) = y'$. Put $\beta(s, m) = s\,g(m)$. It respects sums, and $\beta(sf(r), m) = sf(r)g(m) = s\,g(rm) = \beta(s, rm)$. So there is a homomorphism $G : S \otimes_R M \to N$ with $G(s \otimes m) = s\,g(m)$. It is $S$-linear.

In $S \otimes_R M$ we have $f(p)(1 \otimes x) + f(q)(1 \otimes y) = 1 \otimes px + 1 \otimes qy = 1 \otimes (px + qy) = 0$. So there is an $S$-linear map $H : N \to S \otimes_R M$ with $H(x') = 1 \otimes x$ and $H(y') = 1 \otimes y$.

$GH$ fixes $x'$ and $y'$, which generate $N$. $HG$ fixes $1 \otimes x$ and $1 \otimes y$. These generate $S \otimes_R M$, because $s \otimes (rx + r'y) = sf(r)(1 \otimes x) + sf(r')(1 \otimes y)$. So both are the identity, and $G$ is an isomorphism.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- For new scalars keep the generators and the relations, and take the coefficients from the new ring.
- The new module does not depend on the generators, because it can be described by the maps out of it: $R$-linear maps from $M$ to an $S$-module are the $S$-linear maps from $S \otimes_R M$.
- To show that two modules are isomorphic, look for a map in each direction. Universal properties and relations provide them.
- The recipe adds freely, also where an action exists already. If several actions are possible, it holds them all.
- Elements may be added, stay as they are, or become $0$.
:::

## Problems

:::write two-names proof | One relation over several rings
Let $M$ be the abelian group with the generators $a, b$ and the one relation $4a = 6b$.

(a) For which prime numbers $p$ does the vector space $\mathbb{Z}/p \otimes M$ over $\mathbb{Z}/p$ have dimension $1$, and what is its dimension for the others? What is the dimension of $\mathbb{Q} \otimes M$ over $\mathbb{Q}$?

(b) Is the map $M \to \mathbb{Q} \otimes M$, $m \mapsto 1 \otimes m$, injective?
+++ hint
The relation $4a - 6b = 0$ has the coefficients $4$ and $-6$. When are both $0$?
+++ hint
In (b) look at $2a - 3b$. To show that it is not $0$ in $M$, map $M$ to $\mathbb{Z}/2$.
+++
(a) These are the spaces with two generators and the relation $4a - 6b = 0$, over the field in question. Modulo $2$ the relation is empty, so the dimension is $2$. For every other $p$, and over $\mathbb{Q}$, one of the coefficients is not $0$. So the space is the plane modulo a line, and the dimension is $1$.

(b) No. Let $c = 2a - 3b$. Then $2c = 0$, so $1 \otimes c = \frac12 \otimes 2c = 0$. But $c$ is not $0$ in $M$. There is a homomorphism $M \to \mathbb{Z}/2$ with $a \mapsto 0$ and $b \mapsto 1$, since the relation holds there: $4 \cdot 0 = 0 = 6 \cdot 1$. It sends $c$ to $-3 = 1$.
:::

:::write finite-order proof | What becomes zero when one may divide
Let $M$ be an abelian group and $m$ in $M$. Show that $1 \otimes m = 0$ in $\mathbb{Q} \otimes M$ if and only if $km = 0$ for some integer $k \ne 0$.
+++ hint
One direction is short. For the other, make a group in which the elements of $M$ can be divided: fractions $\frac ms$ with $m$ in $M$ and an integer $s \ne 0$. When should $\frac ms$ and $\frac{m'}{s'}$ be equal?
+++
If $km = 0$ with $k \ne 0$, then $1 \otimes m = \frac1k \otimes km = 0$.

Conversely consider pairs $(m, s)$ with $m$ in $M$ and an integer $s \ne 0$. Call $(m, s)$ and $(m', s')$ equivalent if $k(s'm - sm') = 0$ for some integer $k \ne 0$. This is an equivalence relation: if $k(s'm - sm') = 0$ and $l(s''m' - s'm'') = 0$, then $kls'(s''m - sm'') = ls'' \cdot k(s'm - sm') + ks \cdot l(s''m' - s'm'') = 0$. Write $\frac ms$ for the classes. As with ordinary fractions, $\frac ms + \frac{m'}{s'} = \frac{s'm + sm'}{ss'}$ and $\frac pq \cdot \frac ms = \frac{pm}{qs}$ make sense and make a vector space $V$ over $\mathbb{Q}$ of these classes.

The map $m \mapsto \frac m1$ from $M$ to $V$ is a homomorphism. So there is a linear map $G : \mathbb{Q} \otimes M \to V$ with $G(1 \otimes m) = \frac m1$. If $1 \otimes m = 0$, then $\frac m1 = \frac01$, and this says $km = 0$ for some $k \ne 0$.
:::

:::write own-action proof | When nothing is added
Let $S = \mathbb{Z}[i]$. An $S$-module $N$ is in particular an abelian group, and one can apply the recipe to it. Show that the map $\mathbb{Z}[i] \otimes N \to N$, $s \otimes n \mapsto sn$, is always surjective, and find its kernel if $N$ is the clock with five hours with $i$ acting as $2$. For which $N$ is it injective?
+++ hint
Every element of $\mathbb{Z}[i] \otimes N$ is $1 \otimes u + i \otimes v$ with exactly one pair $u, v$ in $N$.
+++
It sends $1 \otimes n$ to $n$. So it is surjective.

$\mathbb{Z}[i]$ has the basis $1, i$ over $\mathbb{Z}$. So each element of $\mathbb{Z}[i] \otimes N$ is $1 \otimes u + i \otimes v$ for exactly one pair $u, v$, and it goes to $u + iv$. The kernel consists of the elements with $u = -iv$, that is, $i \otimes v - 1 \otimes iv$, one for each $v$ in $N$. For the clock with $i$ as $2$ these are the five elements $i \otimes v - 1 \otimes 2v$. In the form $a + bi$ they are the multiples of $-2 + i = 3 + i$, on which $i$ acts as $3$. So the copy with the other action is lost.

In general there are as many elements in the kernel as in $N$. So the map is injective only for $N = 0$.
:::
