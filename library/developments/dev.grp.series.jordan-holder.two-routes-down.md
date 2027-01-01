---
id: dev.grp.series.jordan-holder.two-routes-down
title: Do two complete dismantlings give the same pieces?
status: draft
commission: the reading "two-complete-dismantlings-give-same" of the inquiry "jordan-holder" in docs/proposals/levels
mathematics: dev.grp.series.jordan-holder.two-routes-down/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

Take the group $S_4$ of all permutations of four things. Go down from subgroup to subgroup, until only $e$ is left, and never skip a subgroup that lies between.

You can pass through groups with $24, 6, 2, 1$ elements: first the permutations that leave the thing $4$ in its place, then those that leave both $3$ and $4$ in their places. That makes three steps. Or you can go through $24, 8, 4, 2, 1$, beginning with the motions of a square. That makes four. [Neither route skips a subgroup][^no-skip].

[^no-skip]: If one subgroup lies strictly between two others, the quotient of their numbers of elements is a product of two factors larger than $1$. So nothing lies in a step in which the number is divided by $2$ or by $3$. There remains the step from $24$ to $6$. A subgroup between would have $12$ elements, so it would be normal in $S_4$. It would contain the exchange $(1\,2)$, hence all exchanges, and these give all of $S_4$.

Now we add a rule. *Each subgroup has to be normal in the one before.* And from now on only subgroups that keep this rule count as lying between.

:::write guess line
Which steps of the two routes break the rule? And if the rule is kept, can two complete routes through the same group still have different numbers of steps?
:::

## The rule

Why this rule? If $N$ is normal in $G$, then the step from $G$ to $N$ leaves something behind that is itself a group, [the quotient $G/N$](/read/dev.grp.cosets.quotient-group.cosets-form-a-group). We have taken a *piece* off, and $N$ is what still has to be taken apart. If $N$ is not normal, there are still the cosets, and $G$ moves them about. But one cannot multiply them by multiplying their elements, and so they are not a group of this kind.

:::atom grp.series.subnormal-subgroup | Routes down
A *subnormal series* of a group $G$ is a chain of subgroups
$$G = G_0 \ge G_1 \ge \dots \ge G_n = \lbrace e \rbrace$$
in which each $G_{i+1}$ is normal in $G_i$. The groups $G_i/G_{i+1}$ are its *factors*.
:::

We shall simply say *route*, and call the factors its *pieces*. The word "normal" is asked only for neighbours. $G_2$ must be normal in $G_1$, but it need not be normal in $G$.

Neither route of the opening is allowed. The permutations that leave the thing $4$ alone are not normal in $S_4$, because a renaming can make $4$ into $3$. In the same way the step from six elements to two is wrong. The second route begins with a group of eight elements that belongs to one of three ways to draw a square, and [a renaming exchanges the three ways](/read/dev.grp.portrait.visible-automorphisms.new-names). Its other steps are allowed, because each is a step to one half of a group.

:::pause
Find an allowed route down from $S_4$ into which nothing can be inserted.
+++
$S_4 > A_4 > V > K > \lbrace e \rbrace$ with $24, 12, 4, 2, 1$ elements. Here $V$ consists of $e$ and the three products of two disjoint exchanges, and $K$ of $e$ and one of them. $K$ is normal in $V$, since $V$ is commutative. It is not normal in $S_4$, and that does no harm. The pieces have $2, 3, 2, 2$ elements.
:::

## Where a route ends

Let $G_i$ and $G_{i+1}$ be neighbours on a route, and different. When can no further group be inserted between them? A group $H$ in between, normal in $G_i$, corresponds to [a normal subgroup $H/G_{i+1}$ of the piece $G_i/G_{i+1}$](/read/dev.grp.homs.correspondence.subgroups-of-a-quotient). So nothing can be inserted exactly if the piece has no normal subgroups except itself and $\lbrace e \rbrace$. Such a group, if it has more than one element, is called *simple*.

:::atom grp.series.composition-series | Complete routes
A *composition series* of a group is a subnormal series in which every factor is a simple group.
:::

:::atom grp.series.composition-iff-unrefinable | Nothing can be inserted
A subnormal series without repeated terms is a composition series exactly if no further subgroup can be inserted so that it is still a subnormal series without repeated terms.
:::

:::atom grp.series.composition-series-exists | Finite groups have complete routes
Every finite group has a composition series.
:::

For the last statement one only has to go down in steps that are as small as possible: from $G$ to a normal subgroup $G_1 \ne G$ that lies in no larger one except $G$, then on from $G_1$ in the same way. The number of elements falls with each step, so one arrives.

::drills rule

## A table for two routes

Now to the question. Here are two complete routes through [the group of the hexagon](/atom/grp.zoo.dn), with the turn $r$ by $60°$ and a reflection $s$:
$$D_6 > \langle r \rangle > \langle r^3 \rangle > \lbrace e \rbrace, \qquad D_6 > \langle r^2, s \rangle > \langle r^2 \rangle > \lbrace e \rbrace .$$

The pieces have $2, 3, 2$ elements on the first route and $2, 2, 3$ on the second. The same pieces, in another order. Is that a coincidence? *Which* piece of the first route is which piece of the second?

Let the two routes meet. We write the first one as $G = G_0 > G_1 > \dots$ and the second one as $G = H_0 > H_1 > \dots$. Write down how many elements every group of the first has in common with every group of the second.

| | $D_6$ | $\langle r^2, s \rangle$ | $\langle r^2 \rangle$ | $\lbrace e \rbrace$ |
|---|---|---|---|---|
| $D_6$ | $12$ | $6$ | $3$ | $1$ |
| $\langle r \rangle$ | $6$ | $3$ | $3$ | $1$ |
| $\langle r^3 \rangle$ | $2$ | $1$ | $1$ | $1$ |
| $\lbrace e \rbrace$ | $1$ | $1$ | $1$ | $1$ |

Look at a small square of four neighbouring entries. At the top left stands $D = G_i \cap H_j$. Below it stands $G_{i+1} \cap H_j$, and to the right $G_i \cap H_{j+1}$. Call them $X$ and $Y$. Both are normal in $D$. So [they permute, $XY = YX$, and their product is a subgroup](/read/dev.grp.cosets.product-formula.permute). It is normal in $D$, because $d(XY)d^{-1} = (dXd^{-1})(dYd^{-1}) = XY$ for each $d$ in $D$. So we can ask: *what remains of $D$ if both smaller groups count as nothing?* Then their products count as nothing too. So what remains is the quotient
$$Q_{ij} = (G_i \cap H_j) \,/\, (G_{i+1} \cap H_j)(G_i \cap H_{j+1}) .$$

:::pause
Calculate the number of elements of $Q_{ij}$ for the place in the first row and the second column. [The product of two finite subgroups $A$ and $B$ has $\frac{|A| \cdot |B|}{|A \cap B|}$ elements](/read/dev.grp.cosets.product-formula.size).
+++
$D$ has $6$ elements. Below it stands a $3$, to the right a $3$, and at the bottom right, where the two meet, a $3$. So the product has $\frac{3 \cdot 3}{3} = 3$ elements, and $Q$ has $6 : 3 = 2$.
:::

Do this for all nine places. [Something remarkable comes out][^places].

[^places]: ![places]
  The nine quotients for the two routes through the group of the hexagon. In each row and each column stands exactly one number that is not $1$.

::live grp-pieces/two-routes

The first piece of the first route is the second piece of the second. The two pieces with two elements have changed places, and the lists $2, 3, 2$ and $2, 2, 3$ alone do not tell this.

::drills table

## One place in each row

Why does each row have exactly one such place? Take the step from $G_i$ to $G_{i+1}$ on the first route, and [let the whole second route pass by][^fall].

[^fall]: ![fall]
  The second route, looked at in one piece of the first. In the beginning one sees everything, at the end nothing. In between it can fall only once.

In the piece $S = G_i/G_{i+1}$ each group $H_j$ of the second route leaves an image: the image $B_j$ of $G_i \cap H_j$. In the beginning $H_0 = G$, and the image is all of $S$. In the end $H_m = \lbrace e \rbrace$, and the image is $\lbrace e \rbrace$. And $B_{j+1}$ is normal in $B_j$. For $H_{j+1}$ is normal in $H_j$, so renaming by an element of $G_i \cap H_j$ keeps $G_i \cap H_{j+1}$, and this remains true for the images.

Now $S$ is simple. As long as $B_j$ is all of $S$, the next image $B_{j+1}$ is a normal subgroup of $S$, so it is $S$ or $\lbrace e \rbrace$. Once it is $\lbrace e \rbrace$, it stays so. *So the images fall exactly once, from everything to nothing.*

And $Q_{ij}$ says how much falls at the place $j$:
$$B_j / B_{j+1} \cong Q_{ij} .$$

To see this, map $G_i \cap H_j$ onto $B_j/B_{j+1}$. An element $x$ goes to the neutral element exactly if its image in $S$ lies in $B_{j+1}$, that is, if it is also the image of some $d$ in $G_i \cap H_{j+1}$. This means that $g = d^{-1}x$ lies in $G_{i+1}$. As $d$ and $x$ lie in $H_j$, so does $g$. So $x = dg$ lies in the product $(G_i \cap H_{j+1})(G_{i+1} \cap H_j)$. Conversely, for every such product $dg$ the image is that of $d$. So what is lost is exactly this product.

So in row $i$ all quotients are trivial except one, and this one is isomorphic to the piece $G_i/G_{i+1}$.

:::pause
Why is this true for the columns as well?
+++
The definition of $Q_{ij}$ does not prefer one of the two routes. If they are exchanged, rows become columns, and the argument is the same.
:::

So each row has one place, and each column has one place. A table of this kind has as many rows as columns. And the place in row $i$ and column $j$ says $G_i/G_{i+1} \cong Q_{ij} \cong H_j/H_{j+1}$.

:::atom grp.series.jordan-holder | The pieces do not depend on the route
Let $G$ be a group that has a composition series. Then any two composition series of $G$ have the same number of steps, and their factors are the same up to isomorphism and order.
:::

This is the theorem of Jordan and Hölder. It does not ask that $G$ be finite.

:::recall guess
If the rule is kept, all complete routes have the same number of steps. Without the rule the opening shows that three and four are both possible.
:::

::drills falls-once

## What numbers cannot do

Is there not a much easier proof? The numbers of elements of the pieces multiply to the number of elements of the group. And [a number can be written as a product of primes in only one way](/read/dev.nt.division.exponents.one-factorisation).

:::pause
When is this enough, and when not?
+++
It is enough if on both routes all pieces have a prime number of elements. Then the primes are the same on both, each as often, and [a group with $p$ elements is cyclic](/atom/grp.cosets.prime-order-cyclic), so equal primes belong to isomorphic pieces. But [the simple group $A_5$](/atom/grp.permutations.a5-simple) has $60$ elements and is a single piece, while the cyclic group with $60$ elements has the route $60, 30, 15, 5, 1$ with four pieces. So the number $60$ alone does not say what the pieces are. And for infinite groups there is no factorisation into primes. $\mathbb Z$ and $\mathbb Z \times \mathbb Z/2$ have equally many elements, although a group with two elements has been added.
:::

The theorem needs its hypotheses. If the pieces are not simple, even the same number of steps does not help.

:::atom grp.series.false-same-length-series-are-equivalent | Same number of steps, so the same pieces?
"Two subnormal series without repeated terms and with the same number of steps have the same factors."

No. The hours of a clock, $\mathbb Z/12$, have a subgroup with six elements and one with four. The first gives the pieces $2$ and $6$, the second $3$ and $4$.
:::

And if the subgroups are not normal in the ones before, the number of steps can depend on the route.

:::atom grp.series.false-maximal-chains-of-subgroups-have-equal-length | Without the rule?
"All chains of subgroups of a finite group into which nothing can be inserted have the same number of steps."

No. In $A_4$ one can go down through $12, 3, 1$ elements and through $12, 4, 2, 1$. There is [no subgroup with six elements](/atom/grp.permutations.a4-no-subgroup-of-order-6) that could be inserted into the first chain. It would be normal, with a quotient of two elements. In this quotient every cycle of length three becomes the identity, since its third power is $e$. So all eight cycles of length three would lie among the six elements.
:::

:::write whole-proof proof | The theorem from memory
Let $G = G_0 > \dots > G_n = \lbrace e \rbrace$ and $G = H_0 > \dots > H_m = \lbrace e \rbrace$ be two composition series. Show that $n = m$ and that the factors agree up to order and isomorphism.
+++ hint
Fix one factor $G_i/G_{i+1}$ and look at the images of the groups $G_i \cap H_j$ in it.
+++ hint
Describe what falls at $j$ by a quotient that does not prefer one of the two series.
+++
Let $D_{ij} = G_i \cap H_j$. The groups $D_{i+1,j}$ and $D_{i,j+1}$ are normal in $D_{ij}$. Let $Q_{ij} = D_{ij}/D_{i+1,j}D_{i,j+1}$.

Fix $i < n$. Let $B_j$ be the image of $D_{ij}$ in $G_i/G_{i+1}$. Then $B_0 = G_i/G_{i+1}$ and $B_m$ is trivial, and $B_{j+1}$ is normal in $B_j$, because $D_{i,j+1}$ is normal in $D_{ij}$. Map $D_{ij}$ onto $B_j/B_{j+1}$. An $x$ in $D_{ij}$ lies in the kernel exactly if it has the same image in $G_i/G_{i+1}$ as some $d \in D_{i,j+1}$, that is, if $x = dg$ with $g \in G_{i+1}$. Then $g = d^{-1}x \in H_j$, so $g \in D_{i+1,j}$. So the kernel is $D_{i,j+1}D_{i+1,j}$, and $B_j/B_{j+1} \cong Q_{ij}$.

Let $j$ be the last index for which $B_j$ is the whole factor. Then $j < m$, and $B_{j+1}$ is a normal subgroup of the simple group $G_i/G_{i+1}$ and is not all of it. So it is trivial. So $Q_{ij} \cong G_i/G_{i+1}$, and all other quotients in the row are trivial.

The definition of $Q_{ij}$ is symmetric. So for each $j$ exactly one $Q_{ij}$ is not trivial, and it is isomorphic to $H_j/H_{j+1}$. The places with nontrivial $Q_{ij}$ therefore give a bijection between the factors of the two series, and factors that belong together are isomorphic.
:::

## What to take with you

- A step to a normal subgroup takes a piece off. A route is complete if every piece is simple.
- To compare two chains, look at one step of the first and let the whole second chain pass by.
- If the hypotheses and an expression treat both sides alike, one proof gives two statements. Here both routes are complete, and $Q_{ij}$ does not prefer one of them.
- A *normal* subgroup of a simple group is everything or nothing. That is how simplicity is used. Other subgroups there may be many.

Two questions remain. [What can one compare if the pieces are not the last ones?](/read/dev.grp.series.schreier-refinement.four-and-six) And [how many complete routes does a group have?](/read/dev.grp.series.counting-composition-series.ways-down)

## Problems

:::write two-flags proof | One basis for two chains
Let $V$ be a vector space of dimension $n$, with two chains of subspaces
$$\begin{aligned} V &= U_0 > U_1 > \dots > U_n = 0, \\ V &= W_0 > W_1 > \dots > W_n = 0, \end{aligned}$$
in which the dimension falls by one at each step. Show that there is a basis $v_0, \dots, v_{n-1}$ of $V$ such that every $U_i$ and every $W_j$ is spanned by some of the vectors $v_k$.
+++ hint
The table works for subspaces as well. Each row has exactly one place $j = \sigma(i)$ at which $U_i \cap W_j$ is larger than $(U_{i+1} \cap W_j) + (U_i \cap W_{j+1})$.
+++ hint
Take one vector from each of these places.
+++
The proof of the theorem can be repeated with subspaces: the image of $U_i \cap W_j$ in the line $U_i/U_{i+1}$ is everything or $0$. So for each $i$ there is exactly one $j = \sigma(i)$ such that $U_i \cap W_j \ne (U_{i+1} \cap W_j) + (U_i \cap W_{j+1})$, and $\sigma$ is a bijection.

Choose $v_i$ in $U_i \cap W_{\sigma(i)}$, but not in $(U_{i+1} \cap W_{\sigma(i)}) + (U_i \cap W_{\sigma(i)+1})$. Then $v_i$ lies in $U_i$ and not in $U_{i+1}$, because otherwise it would lie in the first summand. In the same way $v_i$ lies in $W_{\sigma(i)}$ and not in $W_{\sigma(i)+1}$.

The vectors $v_i, v_{i+1}, \dots, v_{n-1}$ lie in $U_i$. They are linearly independent: in a combination that is $0$ take the vector with the smallest index that occurs. It lies outside the next space, and all others lie in it. So its coefficient is $0$. These are $n - i$ vectors, and $U_i$ has the dimension $n - i$, so they span $U_i$. For $i = 0$ we get a basis of $V$. In the same way the $v_i$ with $\sigma(i) \ge j$ are $n - j$ independent vectors in $W_j$ and span it.
:::

::problem x.grp.series.jordan-holder.09
