---
id: dev.grp.series.schreier-refinement.four-and-six
title: What can be compared if the pieces are not the last ones?
status: draft
commission: the reading "how-two-series-refined-until" of the inquiry "jordan-holder" in docs/proposals/levels
mathematics: dev.grp.series.schreier-refinement.four-and-six/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

A *subnormal series*, or a *route*, goes down from a group to $\lbrace e \rbrace$ through subgroups, each of them normal in the one before. The quotients of neighbours are its *factors*, or its *pieces*.

One person goes down from $\mathbb Z$ to the multiples of $4$ and then to $0$. Another one goes to the multiples of $6$ and then to $0$.

The first finds the pieces $C_4$ and $\mathbb Z$, because the multiples of $4$ look like $\mathbb Z$. The second finds $C_6$ and $\mathbb Z$. Neither has made a mistake. And [there are no last pieces that one could compare](/read/dev.grp.series.composition-series-iff-chain-conditions.no-last-piece), since one can go on for ever.

Now each of them may insert more groups. But they must not invent any. They may only use $4\mathbb Z$ and $6\mathbb Z$, and what one gets from these by adding and by intersecting.

:::write guess line
Can the two reach the same pieces? Which numbers will come in?
:::

## Use the steps of the other

Let the first route be $G = H_0 > H_1 > \dots$ and the second $G = K_0 > K_1 > \dots$. In the step from $H_i$ to $H_{i+1}$ the first person wants to go in the same small steps as the second. The groups $H_i \cap K_j$ fall with $j$, from $H_i$ to $\lbrace e \rbrace$. Why not insert these?

:::pause
Try it with $H_0 = \mathbb Z$, $H_1 = 4\mathbb Z$ and $K_1 = 6\mathbb Z$. What goes wrong?
+++
$\mathbb Z \cap 6\mathbb Z = 6\mathbb Z$ would have to stand between $\mathbb Z$ and $4\mathbb Z$. But it does not contain $4\mathbb Z$.
:::

The repair is to add what must be contained in it anyway. Between $H_i$ and $H_{i+1}$ insert the groups
$$H_{i+1}(H_i \cap K_j) .$$
They fall from $H_i$ to $H_{i+1}$. In $\mathbb Z$ the product is a sum, and [$4\mathbb Z + 6\mathbb Z = 2\mathbb Z$](/read/dev.grp.foundations.subgroups-of-z.least-element). In the second step, from $4\mathbb Z$ to $0$, one gets $4\mathbb Z \cap 6\mathbb Z = 12\mathbb Z$. So the first route becomes
$$\mathbb Z > 2\mathbb Z > 4\mathbb Z > 12\mathbb Z > 0, \qquad \text{with the pieces } C_2, C_2, C_3, \mathbb Z .$$

And the second person does the same with the steps of the first:
$$\mathbb Z > 2\mathbb Z > 6\mathbb Z > 12\mathbb Z > 0, \qquad \text{with the pieces } C_2, C_3, C_2, \mathbb Z .$$

They have reached the same pieces, in another order. And the numbers that came in are the greatest common divisor and the least common multiple. Nobody has called them.

:::atom grp.series.refinement | Inserting groups
A subnormal series is a *refinement* of another one if it arises from it by inserting further groups. Two series are *equivalent* if they have the same number of factors and the factors agree up to order and isomorphism.
:::

:::note
*A trick with the numbers.* In $\mathbb Z$ both could simply insert one multiple of both numbers and more: $\mathbb Z > 4\mathbb Z > 24\mathbb Z > 0$ has the pieces $4, 6, \mathbb Z$, and $\mathbb Z > 6\mathbb Z > 24\mathbb Z > 0$ has $6, 4, \mathbb Z$. This uses that $24$ is a multiple of both numbers. Intersections and products work in every group.
:::

::live grp-pieces/refine

::drills insert

## One place, seen from two sides

Why do the two lists agree? Look at [the table of the two routes][^grid]. In row $i$ and column $j$ stands the quotient that we know from [complete routes](/read/dev.grp.series.jordan-holder.two-routes-down):
$$Q_{ij} = (H_i \cap K_j) \,/\, (H_{i+1} \cap K_j)(H_i \cap K_{j+1}) .$$

[^grid]: ![grid]
  The table for $4$ and $6$. Read along the rows it gives the first list, $2, 2, 3, \mathbb Z$. Read along the columns it gives the second, $2, 3, 2, \mathbb Z$.

When the pieces were simple, each row had only one filled place. Now a row can have several. We claim that they are the pieces into which the first person has cut the step from $H_i$ to $H_{i+1}$:
$$H_{i+1}(H_i \cap K_j) \,/\, H_{i+1}(H_i \cap K_{j+1}) \cong Q_{ij} .$$

If this is true, we are done. For $Q_{ij}$ does not prefer one of the two routes. So the second person gets the same groups, column by column.

To prove it, write $D = H_i \cap K_j$ and $D' = H_i \cap K_{j+1}$ for short, and $H' = H_{i+1}$. Two things must be checked.

*The groups are normal in one another.* $D'$ is normal in $D$, because $K_{j+1}$ is normal in $K_j$. And $H'$ is normal in $H_i$, which contains everything. So $H'D$ and $H'D'$ are subgroups. An element of $D$ carries $H'$ to $H'$ and $D'$ to $D'$ by conjugation, so it carries $H'D'$ to itself. An element $h$ of $H'$ does so too: modulo $H'$ it is trivial, so it carries every coset of $H'$ in $H_i$ to itself, and $H'D'$ is made of such cosets.

*The quotient is $Q_{ij}$.* Map $D$ to $H'D/H'D'$ by taking cosets. This is onto, because the elements of $H'$ do not count. What is lost? An element $x$ of $D$ with $x = hd$, where $h$ is in $H'$ and $d$ in $D'$. Then $h = xd^{-1}$ lies in $K_j$. So $h$ lies in $H' \cap K_j$, and
$$x \in (H_{i+1} \cap K_j)(H_i \cap K_{j+1}) .$$
Conversely all these elements are lost. So [the quotient is isomorphic to $Q_{ij}$](/read/dev.grp.homs.first-isomorphism.dividing-out-the-kernel).

This is a famous lemma. If one draws all the groups that occur, the picture looks like a butterfly.

:::atom grp.homs.butterfly | The butterfly lemma
Let $A_0$ be normal in $A$ and $B_0$ normal in $B$, all of them subgroups of one group. Then
$$\frac{A_0(A \cap B)}{A_0(A \cap B_0)} \;\cong\; \frac{A \cap B}{(A_0 \cap B)(A \cap B_0)} \;\cong\; \frac{B_0(A \cap B)}{B_0(A_0 \cap B)} .$$
:::

:::atom grp.series.schreier-refinement | Schreier's refinement theorem
Any two subnormal series of a group, each with at least one step, have refinements that are equivalent.
:::

If the routes are already complete, nothing can be inserted, and the refinements only repeat groups. Each repetition gives a piece with one element. The two refinements have equally many of these, because their pieces agree and the others all have more elements. Strike them out, and the original pieces agree. So [the theorem on complete routes](/atom/grp.series.jordan-holder) is a special case.

:::pause
Do the refinements also pass through the same *groups*?
+++
No. The first passes through $4\mathbb Z$ and the second through $6\mathbb Z$, and they still do so in the end. Only the pieces agree.
:::

:::atom grp.series.false-two-series-have-a-common-refinement | One route that refines both?
"Any two subnormal series of a group have a common refinement."

No. The group $V = \lbrace e, a, b, c \rbrace$ of the rectangle has the routes $V > \lbrace e, a \rbrace > \lbrace e \rbrace$ and $V > \lbrace e, b \rbrace > \lbrace e \rbrace$. Nothing can be inserted into either, and they are different.
:::

::drills butterfly

## A number that nobody can change

What is this good for, if there are no last pieces? Look at all routes through $\mathbb Z$ that we have seen. The finite pieces were $4$, or $6$, or $2, 2, 3$. But the piece $\mathbb Z$ came exactly once each time.

*Refining cannot change this.* Let an infinite cyclic piece be cut further, by a chain $\mathbb Z = A_0 \ge A_1 \ge \dots \ge A_r = 0$. Let $A_j$ be the last group that is not $0$. It is $a\mathbb Z$ with $a \ne 0$, so $A_j/0$ is infinite cyclic. All steps before go from one such group to another, because [every subgroup of $\mathbb Z$ except $0$ has this form](/read/dev.grp.foundations.subgroups-of-z.least-element). And a step from $a\mathbb Z$ to $ab\mathbb Z$ with $b \ge 1$ has only $b$ cosets. So *an infinite cyclic piece, however it is cut, leaves exactly one infinite piece*. And a finite cyclic piece leaves none.

Now take any two routes with cyclic pieces through the same group. Refine them until the pieces agree. The number of infinite pieces has not changed in either. So it was the same from the beginning. It is called the *Hirsch length* of the group.

:::atom grp.pieces.infinite-pieces | The number of infinite pieces
Let a group $G$ have a subnormal series with cyclic factors. Then all such series of $G$ have the same number $h(G)$ of infinite factors. If $N$ is a normal subgroup of $G$, then $h(G) = h(N) + h(G/N)$. For the group $\mathbb Z^m$ of all vectors with $m$ whole entries $h(\mathbb Z^m) = m$. So $\mathbb Z^m \cong \mathbb Z^n$ only if $m = n$.
:::

The number behaves [like a dimension](/read/dev.lin.dimension.size.changing-places). But it exists also for groups that are not commutative.

:::pause
Find $h$ for the group of the maps $x \mapsto \pm x + b$ of the whole numbers, which two mirrors on a line generate.
+++
The shifts $x \mapsto x + b$ form a normal subgroup isomorphic to $\mathbb Z$, and the quotient has two elements. So $h = 1$.
:::

If two groups have different numbers $h$, they are not isomorphic. If the numbers are equal, nothing follows: $\mathbb Z$ and $\mathbb Z \times C_2$ both have $h = 1$.

:::recall guess
They reach the pieces $2, 2, 3$ and $\mathbb Z$. The numbers that come in are $2$ and $12$, the greatest common divisor and the least common multiple of $4$ and $6$.
:::

::drills infinite-number

:::write whole-proof proof | The middle quotient, from memory
Let $A_0$ be normal in $A$ and $B_0$ normal in $B$, all subgroups of one group. You may use that $A_0(A \cap B_0)$ is a normal subgroup of $A_0(A \cap B)$. Show that the quotient of these two is isomorphic to $(A \cap B)/(A_0 \cap B)(A \cap B_0)$. Why is this enough for the butterfly lemma?
+++ hint
Map $A \cap B$ to the quotient and find the kernel.
+++
Let $f : A \cap B \to A_0(A \cap B)/A_0(A \cap B_0)$ carry $x$ to its coset. An element of the right side is the coset of $ax$ with $a \in A_0$ and $x \in A \cap B$. Since the subgroup is normal and contains $a$, the coset of $a$ is trivial, and this is the coset of $x$. So $f$ is onto.

Let $x$ be in the kernel. Then $x = ad$ with $a \in A_0$ and $d \in A \cap B_0$. Then $a = xd^{-1}$ lies in $B$, so $a \in A_0 \cap B$. So $x \in (A_0 \cap B)(A \cap B_0)$. Conversely every such product lies in $A_0(A \cap B_0)$. So the kernel is $(A_0 \cap B)(A \cap B_0)$, and the claim follows.

The middle quotient does not change if the letters $A$ and $B$ are exchanged. So the third quotient of the lemma is isomorphic to it as well.
:::

## What to take with you

- If two things cannot be compared, refine both, and let each use the steps of the other.
- To insert a group between $H_{i+1}$ and $H_i$, first intersect with $H_i$, then multiply by $H_{i+1}$.
- A quantity that no refinement changes belongs to the group and not to the route.
- That a number is the same does not show that the groups are.

## Problems

:::write partitions proof | Two ways to measure a stick
A stick of length $1$ is cut into pieces of the lengths $a_1, \dots, a_m$. A second stick of the same length is cut into pieces $b_1, \dots, b_n$.

(a) Show that both sticks can be cut further so that they have the same pieces, up to order, and that at most $m + n - 1$ pieces of positive length are needed.

(b) Compare this with the theorem on routes. What corresponds to $H_i \cap K_j$, and what is easier here?

(c) Now two sticks have been cut into pieces, and the second person has thrown the pieces into a bag, so that their order is lost. Show that the sticks can still be cut further until the pieces agree. What does the group theorem say in this situation?
+++ hint
Lay the sticks beside each other. Where are the cuts?
+++
(a) Lay the sticks side by side. The first has $m - 1$ cuts and the second $n - 1$. Cut each also at the places where the other is cut. Then both are cut at the same at most $m + n - 2$ places, so into the same at most $m + n - 1$ pieces, even in the same order.

(b) If the route is the stick from the top to the bottom, $H_i \cap K_j$ corresponds to the shorter of the two rests, from the later one of two cuts to the end. For sticks one of two rests always contains the other, so there *is* a common refinement. Among the subgroups of a group neither of two need contain the other. So one gets only the same pieces and not the same places, and a table with $mn$ places in place of a line with $m + n - 1$.

(c) Take the pieces out of the bag in any order and lay them in a row. They have the length $1$ together. Then use (a). In a group one cannot do this: the pieces do not say in which order they can be put together again. That is why the group theorem speaks of two routes through the *same group* and not of two lists.
:::

:::write heisenberg proof | Three infinite pieces
Let $G$ be the group of the matrices
$$\begin{pmatrix} 1 & a & c \\ 0 & 1 & b \\ 0 & 0 & 1 \end{pmatrix}$$
with whole numbers $a, b, c$. Show that $h(G) = 3$. Is $G$ isomorphic to $\mathbb Z^3$?
+++ hint
Multiply two such matrices. Which homomorphism from $G$ to $\mathbb Z^2$ do you see?
+++
The product of the matrices with $(a, b, c)$ and $(a', b', c')$ has the entries $a + a'$, $b + b'$ and $c + c' + ab'$. So $(a, b, c) \mapsto (a, b)$ is a homomorphism onto $\mathbb Z^2$. Its kernel consists of the matrices with $a = b = 0$, and these are multiplied by adding $c$. So the kernel is isomorphic to $\mathbb Z$. Since $\mathbb Z$ and $\mathbb Z^2$ have series with cyclic factors, $G$ has one as well, and $h(G) = 1 + 2 = 3$.

But $G$ is not commutative: for $(1, 0, 0)$ and $(0, 1, 0)$ the last entry of the product is $1$ in one order and $0$ in the other. So $G$ is not isomorphic to $\mathbb Z^3$, although both have $h = 3$.
:::
