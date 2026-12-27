---
id: dev.grp.zoo.psl2-f7-fano-model.two-models
title: Why do two kinds of matrices give the same group of $168$ elements?
status: draft
commission: two-models in docs/proposals/levels/designs/no-simple-order.yaml
purpose: >-
  For a reader who knows conjugacy classes and presentations: how a group of matrices over seven elements is sorted
  into classes and seen to be simple, and how three matrices over two elements that obey six relations show that it is
  the group of the plane with seven points.
raised: 2026-12-27
mathematics-changed: no
assumes:
  - {atom: grp.homs.simple-group, capability: apply}
  - {atom: grp.actions.class-equation, capability: apply}
  - {atom: grp.free.von-dyck, capability: apply}
  - {atom: grp.homs.first-isomorphism, capability: read}
---

Here are two groups. The first consists of the $2 \times 2$ matrices with determinant $1$ over the field $\mathbb{F}_7$ of the residues modulo $7$, where we do not distinguish $A$ from $-A$. It is called $PSL_2(\mathbb{F}_7)$. The second consists of all invertible $3 \times 3$ matrices over $\mathbb{F}_2 = \lbrace 0, 1 \rbrace$. It is called $GL_3(\mathbb{F}_2)$.

:::aloud
$PSL_2(\mathbb{F}_7)$ | P S L two, over F seven
$GL_3(\mathbb{F}_2)$ | G L three, over F two
$\pm A$ | plus or minus A
:::

:::pause
How many elements has each?
+++
For an invertible matrix choose the columns one after the other. Over $\mathbb{F}_7$ the first is one of $48$ vectors that are not $0$, and the second is one of the $42$ that are not multiples of the first. If one multiplies the first column by a number, the determinant is multiplied by it. So the determinant takes each of the six non-zero values equally often, and $48 \cdot 42 / 6 = 336$ matrices have determinant $1$. In pairs $\pm A$ these are $168$.

Over $\mathbb{F}_2$ there are $7$ first columns, then $6$, and then $4$ that are not a sum of multiples of the first two. And $7 \cdot 6 \cdot 4 = 168$.
:::

The same number. But the entries come from different fields, and the matrices have different sizes.

::drills count-matrices

:::write guess short | A guess
Can these still be the same group? How would you find out? What would show that they are not, and what would show that they are?
:::

## Eight points and seven points

A group is easier to know if it moves something.

The first group moves the *projective line* over $\mathbb{F}_7$. It has eight points, the residues $0, 1, \ldots, 6$ and one more, called $\infty$. The matrix $\pm\begin{pmatrix} a & b \\ c & d \end{pmatrix}$ sends $z$ to $\frac{az + b}{cz + d}$. If the denominator is $0$, the value is $\infty$. And $\infty$ goes to $\frac{a}{c}$, or to $\infty$ if $c = 0$. The signs cancel, so $A$ and $-A$ do the same.

[Three elements][^line] will do all the work:

$$t = \pm\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}, \quad m = \pm\begin{pmatrix} 3 & 0 \\ 0 & 5 \end{pmatrix}, \quad w = \pm\begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix} .$$

They act as $z \mapsto z + 1$, as $z \mapsto \frac{3z}{5} = 2z$, and as $z \mapsto -\frac{1}{z}$.

::drills fractions

[^line]: ![line]
  The eight points. The map $t$ turns the outer seven round by one step. The dotted lines join the points that $w$ exchanges.

The second group moves the seven vectors of $\mathbb{F}_2^3$ that are not $0$. They are the points of the *Fano plane*. A line of this plane consists of the three non-zero vectors of a subspace of dimension two: two vectors and their sum.

Only the identity fixes all seven vectors. In the first group, a matrix that fixes $0$, $\infty$ and $1$ has $b = 0$, $c = 0$ and $a = d$, so it is $\pm I$. So in both cases different elements move the points differently. And a product of two matrices moves the points as the two do one after the other, the right one first.

## Sorting the first group

Is $PSL_2(\mathbb{F}_7)$ simple, that is, has it only the two normal subgroups $\lbrace e \rbrace$ and itself? A normal subgroup consists of whole conjugacy classes. So we want the sizes of the classes.

Conjugate matrices have the same trace. So we first sort the matrices with determinant $1$ by their trace.

:::atom grp.zoo.sl2-trace-count | How many matrices have a given trace
Let $p$ be a prime and $s$ in $\mathbb{F}_p$. The number of $2 \times 2$ matrices over $\mathbb{F}_p$ with determinant $1$ and trace $s$ is $p^2 - p$, $p^2$ or $p^2 + p$, according as the polynomial $x^2 - sx + 1$ has no root, one root or two roots in $\mathbb{F}_p$.
:::

For let $a$ be the upper left entry. Then the lower right one is $s - a$, and the other two must have the product $a(s - a) - 1 = -(a^2 - sa + 1)$. If $a$ is not a root, this is not $0$, and there are $p - 1$ possible pairs. If $a$ is a root, the product is $0$, and there are $2p - 1$ pairs, which is $p$ more. So there are $p(p - 1)$ matrices, and $p$ more for each root.

Modulo $7$ the polynomial $x^2 - sx + 1$ has no root for $s = 0$ and $s = \pm 3$, one for $s = \pm 2$, and two for $s = \pm 1$. This gives $42$, $49$ and $56$ matrices.

Now fix one matrix $g$. Its class has as many elements as the index of its centraliser, the group of the matrices that commute with $g$.

:::atom grp.zoo.two-by-two-normal-form | What commutes with a $2 \times 2$ matrix
Let $g$ be a $2 \times 2$ matrix over a field, with trace $s$ and determinant $\delta$. Suppose that $g$ is not a multiple of $I$. The matrices that commute with $g$ are exactly the matrices $\alpha I + \beta g$, each for one pair $(\alpha, \beta)$. The determinant of $\alpha I + \beta g$ is $\alpha^2 + s\alpha\beta + \delta\beta^2$.
:::

The reason is that for some vector $v$ the two vectors $v$ and $gv$ form a basis. Otherwise $g$ would send every vector to a multiple of itself. The factors for $e_1 = (1, 0)$, $e_2 = (0, 1)$ and $e_1 + e_2$ must then agree, and $g$ is a multiple of $I$. A matrix $h$ that commutes with $g$ is known as soon as one knows $hv$, for $h(gv) = g(hv)$. If $hv = \alpha v + \beta gv$, then $h$ and $\alpha I + \beta g$ agree on $v$ and on $gv$.

So the centraliser of $g$ among the matrices with determinant $1$ has as many elements as the equation $\alpha^2 + s\alpha\beta + \beta^2 = 1$ has solutions.

:::pause
Count the solutions in $\mathbb{F}_7$ for $s = 2$ and for $s = 0$. The squares are $0, 1, 2, 4$.
+++
For $s = 2$ the equation is $(\alpha + \beta)^2 = 1$. So $\alpha + \beta = \pm 1$, and $\beta$ is free. There are $14$ solutions.

For $s = 0$ it is $\alpha^2 + \beta^2 = 1$. Two squares have the sum $1$ as $0 + 1$, as $1 + 0$ and as $4 + 4$. So there are $2 + 2 + 4 = 8$ solutions.
:::

For the other traces put $u = \alpha + \frac{s\beta}{2}$. The equation becomes $u^2 - \beta^2 = 1$ for $s = \pm 1$, with $6$ solutions, and $u^2 + (2\beta)^2 = 1$ for $s = \pm 3$, with $8$. So the classes among the $336$ matrices have these sizes. Where a row has the sign $\pm$, the numbers are for each of the two traces separately.

| trace | matrices | centraliser | one class |
|---|---|---|---|
| $0$ | $42$ | $8$ | $42$ |
| $\pm 1$ | $56$ | $6$ | $56$ |
| $\pm 3$ | $42$ | $8$ | $42$ |
| $\pm 2$, not $\pm I$ | $48$ | $14$ | $24$ |

For each of the traces $0$, $1$, $-1$, $3$, $-3$ one class takes up all matrices with this trace. For the trace $2$, and also for $-2$, there are two classes.

::drills traces

Now we identify $A$ with $-A$. The traces $s$ and $-s$ come together, and for $s \neq 0$ the class of $g$ and the class of $-g$ become one class. For the trace $0$ the matrices $g$ and $-g$ are in the same class. So this class is halved.

:::atom grp.zoo.psl2-f7-classes-and-simplicity | Six classes, and a simple group
The group $PSL_2(\mathbb{F}_7)$ has six conjugacy classes, with $1$, $21$, $56$, $42$, $24$ and $24$ elements. Their elements have the orders $1$, $2$, $3$, $4$, $7$ and $7$. The group is simple.
:::

:::atom grp.zoo.psl2-f7-classes-and-simplicity.proof-class-sizes-and-lagrange | Sums of class sizes
*Orders.* A matrix $g$ with determinant $1$ and trace $s$ satisfies $g^2 = sg - I$.

- For $s = 0$ this is $g^2 = -I$, so $\pm g$ has order $2$.
- For $s = -1$ we get $g^3 = -g^2 - g = I$. So $\pm g$ has order $3$. For $s = 1$ take $-g$.
- For $s = 3$ we get $g^2 = 3g - I$ and $g^4 = 9g^2 - 6g + I = 21g - 8I = -I$. And $g^2$ is not $\pm I$, since $g$ is not a multiple of $I$. So $\pm g$ has order $4$. For $s = -3$ take $-g$.
- For $s = 2$ let $N = g - I$. Then $N^2 = 0$ and $g^k = I + kN$. So if $g \neq I$, the order is $7$. For $s = -2$ take $-g$.

*Two classes with order $7$.* We have seen that there are two. They are the classes of $t$ and of $t^{-1}$. For suppose that $gtg^{-1} = \pm t^{-1}$ for a matrix $g$ with the rows $(a, b)$ and $(c, d)$. The traces show that the sign is $+$. If one writes out $gt = t^{-1}g$, one gets $c = 0$ and $d = -a$. So the determinant is $-a^2 = 1$. But $-1 = 6$ is not a square modulo $7$.

*Simple.* A normal subgroup consists of the class of $e$ and some of the others. If it is neither $\lbrace e \rbrace$ nor everything, its order $1 + S$ divides $168$, so it is at most $84$. Here $S$ is a sum of some of the numbers $21$, $24$, $24$, $42$, $56$. The [sums up to $83$][^sums] are

$$21,\ 24,\ 42,\ 45,\ 48,\ 56,\ 63,\ 66,\ 69,\ 77,\ 80 .$$

If one adds $1$, one gets $22$, $25$, $43$, $46$, $49$, $57$, $64$, $67$, $70$, $78$ and $81$. None of them divides $168$.
:::

[^sums]: ![sums]
  The sizes of the six classes, drawn to scale. A normal subgroup is made of whole blocks and contains the smallest one.

::drills blocks

::live grp-zoo/unions of=psl

## A first comparison

One can count the elements of each order in $GL_3(\mathbb{F}_2)$ as well. We do not carry out this count, and we shall not need it.

:::atom grp.linear.eg-element-orders-in-the-groups-of-order-168 | The same numbers
Both $PSL_2(\mathbb{F}_7)$ and $GL_3(\mathbb{F}_2)$ have $1$, $21$, $56$, $42$ and $48$ elements of the orders $1$, $2$, $3$, $4$ and $7$.
:::

::drills same-counts

This is a good reason to believe that the groups are isomorphic. It is not a proof. For instance, there are two groups of order $16$, one abelian and one not, that both have $1$, $3$, $4$ and $8$ elements of the orders $1$, $2$, $4$ and $8$.

If the numbers did not agree, we would be finished: the groups would be different. As they agree, we need a map.

## A map from relations

How does one define a homomorphism on a group of $168$ elements? One chooses where a few generators go. Then every product of generators must go to the same product of their images. But one element can be written as a product in many ways. All of them must give the same image.

So we need to know *all* equations between the generators $t$, $m$, $w$. One checks these six:

$$\begin{aligned} t^7 &= e, & m^3 &= e, & mtm^{-1} &= t^2, \\ w^2 &= e, & (wm)^2 &= e, & (tw)^3 &= e . \end{aligned}$$

:::pause
Check the third and the last on the eight points, where $t$, $m$, $w$ are $z + 1$, $2z$ and $-\frac{1}{z}$. Products are read from right to left.
+++
The product $mtm^{-1}$ sends $z$ to $\frac{z}{2}$, then to $\frac{z}{2} + 1$, then to $z + 2$. This is $t^2$.

The product $tw$ sends $z$ to $1 - \frac{1}{z} = \frac{z - 1}{z}$. If one does it again, one gets $1 - \frac{z}{z - 1} = -\frac{1}{z - 1}$, and the third time $1 + (z - 1) = z$. The points $0$, $1$, $\infty$ are carried round: $0 \mapsto \infty \mapsto 1 \mapsto 0$.
:::

Are there equations that do not follow from these six?

:::atom grp.zoo.psl2-f7-presentation | Six relations are enough
Let $P$ be the group with the generators $\tau$, $\mu$, $\omega$ and the relations

$$\tau^7 = \mu^3 = \omega^2 = (\omega\mu)^2 = (\tau\omega)^3 = e, \qquad \mu\tau\mu^{-1} = \tau^2 .$$

Then $\tau \mapsto t$, $\mu \mapsto m$, $\omega \mapsto w$ gives an isomorphism from $P$ to $PSL_2(\mathbb{F}_7)$. Every element of $P$ is in exactly one way of the form $\tau^i\mu^j$ or $\tau^i\mu^j\omega\tau^k$ with $0 \le i, k < 7$ and $0 \le j < 3$.
:::

As $t$, $m$, $w$ satisfy the relations, there is a homomorphism from $P$ to $PSL_2(\mathbb{F}_7)$. We must show that it reaches everything, and that $P$ is not too large.

For the first we use a fact on matrices.

:::atom grp.linear.transvections-generate | Row operations
Over a field, every square matrix with determinant $1$ is a product of matrices that have ones on the diagonal and at most one other entry that is not $0$.
:::

This is elimination. To multiply by such a matrix from the left is to add a multiple of one row to another. For two rows: if the first column is not already $\begin{pmatrix} 1 \\ 0 \end{pmatrix}$, make the lower entry non-zero, then the upper one $1$, then the lower one $0$. The determinant is still $1$, so the lower right entry is now $1$, and one more step gives $I$.

:::atom grp.zoo.psl2-f7-presentation.proof-normal-form-and-count | At most $168$ words
*Everything is reached.* The matrix with the rows $(1, x)$ and $(0, 1)$ is $t^x$. And $wt^{-x}w^{-1}$ has the rows $(1, 0)$ and $(x, 1)$. So $t$ and $w$ generate the group.

*Products of $\tau$ and $\mu$.* From $\mu\tau = \tau^2\mu$ one sees that every power of $\mu$ can be moved to the right past the powers of $\tau$. So $\tau$ and $\mu$ generate a subgroup $B$, and its elements are the products $\tau^i\mu^j$. There are at most $7 \cdot 3 = 21$ of them.

*What $\omega$ does.* From $(\omega\mu)^2 = e$ we get $\omega\mu\omega = \mu^{-1}$. And from $(\tau\omega)^3 = e$ we get

$$\omega\tau\omega = \tau^{-1}\omega\tau^{-1}, \qquad \omega\tau^{-1}\omega = \tau\omega\tau .$$

Let $B\omega B$ be the set of all products $b\omega b'$ with $b$ and $b'$ in $B$. So $\omega\tau^k\omega$ lies in $B\omega B$ for $k = \pm 1$. The other residues except $0$ are $\pm 2$ and $\pm 4$. Here $\tau^{\pm 2} = \mu\tau^{\pm 1}\mu^{-1}$ and $\tau^{\pm 4} = \mu^2\tau^{\pm 1}\mu^{-2}$, and $\omega$ can be moved past the powers of $\mu$. So $\omega\tau^k\omega$ lies in $B\omega B$ for these as well. For $k = 0$ it is $e$, which lies in $B$.

*Two kinds of words.* Hence the set $B \cup B\omega B$ does not grow if one multiplies from the right by $\tau$, $\mu$ or $\omega$. It contains $e$, so it is all of $P$. In $\omega\tau^k\mu^j$ the power of $\mu$ can be moved to the left past $\tau$ and $\omega$. So the elements of $B\omega B$ have the form $\tau^i\mu^j\omega\tau^k$, and there are at most $21 \cdot 7 = 147$.

So $P$ has at most $21 + 147 = 168$ elements. As it is mapped onto a group with $168$ elements, the map is a bijection, and all these words are different.
:::

So the group consists of [eight blocks][^blocks] with $21$ elements each.

[^blocks]: ![blocks]
  The subgroup $B$ of the products $\tau^i\mu^j$, and seven other cosets $B\omega\tau^k$. There is one for each of the eight points of the projective line: the elements of one block are those that carry the same point to $\infty$.

::drills obey

From now on we can map out of $PSL_2(\mathbb{F}_7)$. We only need three elements of the other group that obey the six relations.

## Three matrices over two elements

Take these matrices over $\mathbb{F}_2$:

$$T = \begin{pmatrix} 0 & 0 & 1 \\ 1 & 0 & 1 \\ 0 & 1 & 0 \end{pmatrix}, \quad M = \begin{pmatrix} 1 & 0 & 0 \\ 0 & 0 & 1 \\ 0 & 1 & 1 \end{pmatrix}, \quad W = \begin{pmatrix} 1 & 0 & 0 \\ 0 & 0 & 1 \\ 0 & 1 & 0 \end{pmatrix} .$$

Let $e_1$, $e_2$, $e_3$ be the vectors with a single $1$, in the first, second and third place. To see what the matrices do, begin with $e_1$ and apply $T$ again and again. One gets

$$e_1,\ \ e_2,\ \ e_3,\ \ e_1 + e_2,\ \ e_2 + e_3,\ \ e_1 + e_2 + e_3,\ \ e_1 + e_3,$$

and then $e_1$ again. These are all seven points. Give them the numbers $0, 1, \ldots, 6$ [in this order][^fano]. Then $T$ sends the number $k$ to $k + 1$ modulo $7$.

[^fano]: ![fano]
  The seven points of the Fano plane in the order in which $T$ moves them. The dark triangle is the line $\lbrace 0, 1, 3 \rbrace$, for $e_1 + e_2$ has the number $3$. The other six lines arise by turning it.

:::pause
What does $M$ do with the numbers? And $W$?
+++
$M$ fixes $e_1$ and sends $e_2$ to $e_3$ and $e_3$ to $e_2 + e_3$. So $0 \mapsto 0$, $1 \mapsto 2$ and $2 \mapsto 4$. If one goes on, one finds that $M$ doubles every number: $k \mapsto 2k$ modulo $7$.

$W$ exchanges $e_2$ and $e_3$. So it exchanges $1$ with $2$. It also exchanges $e_1 + e_2$ with $e_1 + e_3$, that is, $3$ with $6$. The points $0$, $4$, $5$ stay.
:::

This is remarkable. On the seven residues $T$ and $M$ do just what $t$ and $m$ do, to add $1$ and to double. Only $W$ is different from $w$. It has to manage without the point $\infty$.

:::atom grp.zoo.psl2-f7-fano-model | The same group
There is exactly one isomorphism from $PSL_2(\mathbb{F}_7)$ to $GL_3(\mathbb{F}_2)$ that sends $t$ to $T$, $m$ to $M$ and $w$ to $W$. So $GL_3(\mathbb{F}_2)$ is simple.
:::

:::atom grp.zoo.psl2-f7-fano-model.proof-check-relations-on-generators | Check six relations, then count
*The relations.* On the numbers $T$ is $k \mapsto k + 1$ and $M$ is $k \mapsto 2k$. So $T^7 = I$, and $M^3 = I$ as $8 = 1$, and $MTM^{-1}$ is $k \mapsto k + 2$, that is, $T^2$. Clearly $W^2 = I$. For the last two we follow the numbers:

- $WM$ exchanges $2$ with $4$ and $5$ with $6$, and fixes $0$, $1$, $3$. So $(WM)^2 = I$.
- $TW$ carries $0 \mapsto 1 \mapsto 3 \mapsto 0$ and $4 \mapsto 5 \mapsto 6 \mapsto 4$, and fixes $2$. So $(TW)^3 = I$.

*The map.* By the presentation there is exactly one homomorphism from $PSL_2(\mathbb{F}_7)$ to $GL_3(\mathbb{F}_2)$ with $t \mapsto T$, $m \mapsto M$ and $w \mapsto W$. Its kernel is a normal subgroup. It is not everything, since $T$ moves $e_1$. As $PSL_2(\mathbb{F}_7)$ is simple, the kernel is $\lbrace e \rbrace$. So the map is injective. Both groups have $168$ elements, so it is also surjective.
:::

Look at how little was calculated. We never had to match all products in one group with those in the other. Six relations made the map. That the group is simple made it injective. And the number $168$, which had aroused the suspicion, made it surjective.

::live grp-zoo/two-models

:::recall guess
What did you want to compare first? Equal numbers could only make us hopeful. What was it that decided?
:::

:::pause
The group with $168$ elements acts on eight points and on seven points. What does this say about its subgroups?
+++
It acts transitively on both: $t$ and $w$ join all eight points, and $T$ runs through all seven. So the stabiliser of one of the eight points has $168/8 = 21$ elements, and that of one of the seven points has $168/7 = 24$. In the first model the subgroup with $24$ elements is hard to see. In the second it is hard to see something that comes in eight. Each model shows what the other hides.
:::

## What to take with you

- To compare two finite groups, first count something that an isomorphism would keep. If the numbers differ, you are done. If they agree, you still need a map.
- To map out of a group, look for a presentation. Then it is enough to find elements that obey the relations.
- To show that a list of relations is complete, bring all words into a normal form and count the forms.
- $PSL_2(\mathbb{F}_7)$ and $GL_3(\mathbb{F}_2)$ are isomorphic, and they are simple.
- A homomorphism from a simple group is injective unless it sends everything to $e$.
- If a permutation or a matrix is to be understood, try to name the points so that it becomes addition or multiplication.

:::write whole-proof proof | The isomorphism, from memory
You know that $PSL_2(\mathbb{F}_7)$ is simple and has $168$ elements, and that it is given by three generators and six relations. In $GL_3(\mathbb{F}_2)$, which also has $168$ elements, you have found three matrices, not all equal to $I$, that satisfy the same six relations. Prove that the two groups are isomorphic.
+++ hint
Which map do the relations give you? What can its kernel be?
+++
Because the three matrices satisfy the relations, there is a homomorphism $f$ from $PSL_2(\mathbb{F}_7)$ to $GL_3(\mathbb{F}_2)$ that sends the generators to the three matrices.

The kernel of $f$ is a normal subgroup. As the group is simple, it is $\lbrace e \rbrace$ or everything. It is not everything, because one of the three matrices is not $I$. So $f$ is injective.

So the image has $168$ elements. This is the number of elements of $GL_3(\mathbb{F}_2)$, and so $f$ is surjective. It is an isomorphism.
:::

## Problems

In the first problem the *Sylow $p$-subgroups* are the subgroups whose order is the largest power of $p$ that divides $168$, and $n_p$ is their number. It is known that they are all conjugate ([[grp.sylow.conjugacy]]), that $n_p$ divides $\frac{168}{p^a}$, where $p^a$ is their order ([[grp.sylow.counting]]), and that every subgroup whose order is a power of $p$ lies in one of them ([[grp.sylow.containment]]). In the second, $P^2(\mathbb{F}_2)$ is the Fano plane, $P^1(\mathbb{F}_7)$ is the projective line with eight points, and $A_n$ is the group of the even permutations of $n$ points. In the last, a vector is written without brackets and commas, so that $100$ stands for $e_1$.

::problem x.grp.linear.exceptional-isomorphisms.02

::problem x.grp.linear.exceptional-isomorphisms.10

::problem x.grp.linear.projective-space.07
