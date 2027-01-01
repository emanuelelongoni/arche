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

A *subnormal series*, or a *route*, goes down from a group to $\lbrace e \rbrace$ in finitely many steps through subgroups, each of them normal in the one before. The same group may occur twice in a row. The quotients of neighbours are its *factors*, or its *pieces*.

One person goes down from $\mathbb Z$ to the multiples of $4$ and then to $0$. Another one goes to the multiples of $6$ and then to $0$.

The first finds the pieces $C_4$ and $\mathbb Z$, because the multiples of $4$ look like $\mathbb Z$. The second finds $C_6$ and $\mathbb Z$. Neither has made a mistake. And [there are no last pieces that one could compare](/read/dev.grp.series.composition-series-iff-chain-conditions.no-last-piece), since one can go on for ever.

Now each of them may insert more groups. But they must not invent any. They may only use $4\mathbb Z$ and $6\mathbb Z$, and what one gets from these by adding and by intersecting.

:::write guess line
Can the two reach the same pieces? Which numbers will come in?
:::

## Use the steps of the other

Let the first route be $G = H_0 \ge H_1 \ge \dots \ge H_m = \lbrace e \rbrace$ and the second $G = K_0 \ge K_1 \ge \dots \ge K_n = \lbrace e \rbrace$, each with at least one step. In the step from $H_i$ to $H_{i+1}$ the first person wants to go in the same small steps as the second. The groups $H_i \cap K_j$ fall with $j$, from $H_i$ to $\lbrace e \rbrace$. Why not insert these?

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
A subnormal series is a *refinement* of another one if it arises from it by inserting further groups between neighbours. All the old ones stay, and a group may be repeated. Two series are *equivalent* if they have the same number of factors and the factors agree up to order and isomorphism.
:::

:::note
*A trick with the numbers.* If any groups may be inserted, there is a shorter way in $\mathbb Z$. Both insert the multiples of the product $4 \cdot 6 = 24$: $\mathbb Z > 4\mathbb Z > 24\mathbb Z > 0$ has the pieces $4, 6, \mathbb Z$, and $\mathbb Z > 6\mathbb Z > 24\mathbb Z > 0$ has $6, 4, \mathbb Z$. Because $24$ is the product, $4\mathbb Z/24\mathbb Z$ has $6$ elements and $6\mathbb Z/24\mathbb Z$ has $4$, so each gets the piece of the other. With $12$, which is a multiple of both too, the pieces would be $4, 3, \mathbb Z$ and $6, 2, \mathbb Z$. Intersections and products work in every group.
:::

::live grp-pieces/refine

::drills insert

## One place, seen from two sides

Why do the two lists agree? Look at [the table of the two routes][^grid]. In row $i$ and column $j$ stands the quotient that we know from [complete routes](/read/dev.grp.series.jordan-holder.two-routes-down):
$$Q_{ij} = (H_i \cap K_j) \,/\, (H_{i+1} \cap K_j)(H_i \cap K_{j+1}) .$$

[^grid]: ![grid]
  The table for $4$ and $6$. Read along the rows it gives the first list, $2, 2, 3, \mathbb Z$. Read along the columns it gives the second, $2, 3, 2, \mathbb Z$.

When the pieces were simple, each row had only one filled place. Now a row can have several. We claim that each place in the row is one of the pieces into which the first person has cut the step from $H_i$ to $H_{i+1}$. The empty places are the pieces with one element, which come from repeated groups:
$$H_{i+1}(H_i \cap K_j) \,/\, H_{i+1}(H_i \cap K_{j+1}) \cong Q_{ij} .$$

If this is true, we are done. For $Q_{ij}$ does not prefer one of the two routes. The two groups $H_{i+1} \cap K_j$ and $H_i \cap K_{j+1}$ are normal in $H_i \cap K_j$, so their product is the same in both orders. So the second person gets the same groups, column by column.

To prove it, write $D = H_i \cap K_j$ and $D' = H_i \cap K_{j+1}$ for short, and $H' = H_{i+1}$. Two things must be checked.

*$H'D'$ is a normal subgroup of $H'D$.* $D'$ is normal in $D$, because $K_{j+1}$ is normal in $K_j$. And $H'$ is normal in $H_i$, which contains everything. So $H'D$ and $H'D'$ are subgroups. An element of $D$ carries $H'$ to $H'$ and $D'$ to $D'$ by conjugation, so it carries $H'D'$ to itself. An element $h$ of $H'$ does so too: modulo $H'$ it is trivial, so it carries every coset of $H'$ in $H_i$ to itself, and $H'D'$ is made of such cosets.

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

Let two routes through a group be already complete. For the group with one element both have no step, and there is nothing to show. In every other group both have at least one step. No new group can be inserted, and the refinements only repeat groups. Each repetition gives a piece with one element. The two refinements have equally many of these, because their pieces agree and the others all have more elements. Strike them out, and the original pieces agree. So [the theorem on complete routes](/atom/grp.series.jordan-holder) is a special case.

:::pause
Do the refinements also pass through the same *groups*?
+++
No. The first passes through $4\mathbb Z$ and the second through $6\mathbb Z$, and they still do so in the end. What always agrees is the list of the pieces, if one does not look at their order. The groups agree only sometimes: the routes $\mathbb Z > 4\mathbb Z > 0$ and $\mathbb Z > 2\mathbb Z > 0$ both become $\mathbb Z > 2\mathbb Z > 4\mathbb Z > 0$, if one strikes out repetitions.
:::

:::atom grp.series.false-two-series-have-a-common-refinement | One route that refines both?
"Any two subnormal series of a group have a common refinement."

No. The group $V = \lbrace e, a, b, c \rbrace$ of the rectangle has the routes $V > \lbrace e, a \rbrace > \lbrace e \rbrace$ and $V > \lbrace e, b \rbrace > \lbrace e \rbrace$. Only repetitions can be inserted into either. A common refinement would have to contain both $\lbrace e, a \rbrace$ and $\lbrace e, b \rbrace$, and neither of these contains the other.
:::

::drills butterfly

## A number that nobody can change

What is this good for, if there are no last pieces? Look at the routes through $\mathbb Z$ that we have seen. In the two at the beginning the finite pieces were $4$ or $6$, and in their refinements from the table $2, 2, 3$ up to order. But the piece $\mathbb Z$ came exactly once each time, and so it did in all the others.

*Refining cannot change this.* Let $H/N$ be an infinite cyclic piece, and let groups be inserted, $H = U_0 \ge U_1 \ge \dots \ge U_r = N$. The new pieces are $U_j/U_{j+1} \cong (U_j/N)/(U_{j+1}/N)$, because [one may divide by $N$ first](/atom/grp.homs.third-isomorphism). So we can count inside $H/N$, which is a copy of $\mathbb Z$. There we have a chain $\mathbb Z = A_0 \ge A_1 \ge \dots \ge A_r = 0$. Let $A_j$ be the last group that is not $0$. It is $a\mathbb Z$ with $a \ne 0$, so $A_j/0$ is infinite cyclic. All steps before go from one such group to another, because [every subgroup of $\mathbb Z$ except $0$ has this form](/read/dev.grp.foundations.subgroups-of-z.least-element). And a step from $a\mathbb Z$ to $ab\mathbb Z$ with $b \ge 1$ has only $b$ cosets. So *an infinite cyclic piece, however it is cut, leaves exactly one infinite piece*. And a finite cyclic piece leaves none.

The group with one element has only trivial pieces, so there the number is always $0$. Now take any two routes with cyclic pieces through the same larger group. Each has at least one step. Refine them until the pieces agree. The number of infinite pieces has not changed in either. So it was the same from the beginning. It is called the *Hirsch length* of the group.

:::atom grp.pieces.infinite-pieces | The number of infinite pieces
Let a group $G$ have a subnormal series with cyclic factors. Then all such series of $G$ have the same number $h(G)$ of infinite factors. If $N$ is a normal subgroup of $G$, then $h(G) = h(N) + h(G/N)$. For the group $\mathbb Z^m$ of all vectors with $m$ entries from $\mathbb Z$ $h(\mathbb Z^m) = m$. So $\mathbb Z^m \cong \mathbb Z^n$ only if $m = n$.
:::

The number behaves [like a dimension](/read/dev.lin.dimension.size.changing-places). But it exists also for groups that are not commutative.

:::pause
Find $h$ for the group of the maps $x \mapsto \pm x + b$ from $\mathbb Z$ to $\mathbb Z$, with $b$ in $\mathbb Z$. Two mirrors on a line generate it: $x \mapsto -x$ and $x \mapsto 1 - x$.
+++
The shifts $x \mapsto x + b$ form a normal subgroup isomorphic to $\mathbb Z$, and the quotient has two elements. So $h = 1$.
:::

If two groups have different numbers $h$, they are not isomorphic. If the numbers are equal, the groups need not be isomorphic: $\mathbb Z$ and $\mathbb Z \times C_2$ both have $h = 1$, but only the second contains an element of order two.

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

Exchange the letters $A$ and $B$. The middle quotient becomes $(A \cap B)/(A \cap B_0)(A_0 \cap B)$. Both $A_0 \cap B$ and $A \cap B_0$ are normal in $A \cap B$, so their product is the same in both orders, and this is the same quotient. So the third quotient of the lemma is isomorphic to it as well.
:::

## What to take with you

- If two things cannot be compared, refine both, and let each use the steps of the other.
- Between $H_i$ and $H_{i+1}$ insert the whole chain of the groups $H_{i+1}(H_i \cap K_j)$, for $j = 1, \dots, n - 1$ in this order: first intersect with $H_i$, then multiply by $H_{i+1}$. Each of them is normal in the one before it. It need not be normal in $H_i$, so one of them alone may not do.
- If a number depends only on which pieces there are and how often each occurs, not on their order, and if no refinement changes it, then it belongs to the group and not to the route. (Only the group with one element must be looked at by itself.)
- That a number is the same does not show that the groups are.

## Problems

:::write partitions proof | Two ways to measure a stick
A stick of length $1$ is cut into pieces of the lengths $a_1, \dots, a_m$. A second stick of the same length is cut into pieces $b_1, \dots, b_n$.

(a) Show that both sticks can be cut further so that they have the same pieces, up to order, and that at most $m + n - 1$ pieces of positive length are needed.

(b) Compare this with the theorem on routes. What corresponds to $H_i \cap K_j$, and what is easier here?

(c) Now two sticks have been cut into pieces, and the second person has thrown the pieces into a bag, so that their order is lost. Show that the sticks can still be cut further until the pieces agree. Now take the pieces of two routes through the same group, each with at least one step, and forget their order. Can these pieces still be cut further until they agree? Can one put them together again in any order?
+++ hint
Lay the sticks beside each other. Where are the cuts?
+++
(a) Lay the sticks side by side. The first has $m - 1$ cuts and the second $n - 1$. Cut each also at the places where the other is cut. Then both are cut at the same at most $m + n - 2$ places, so into the same at most $m + n - 1$ pieces, even in the same order.

(b) If the route is the stick from the top to the bottom, $H_i \cap K_j$ corresponds to the shorter of the two rests, from the later one of two cuts to the end. For sticks one of two rests always contains the other, so there *is* a common refinement. Among the subgroups of a group neither of two need contain the other. So one is sure only of the same pieces and not of the same places. And the table has $mn$ places, where the line has at most $m + n - 1$ parts, and fewer if two cuts fall together.

(c) Take the pieces out of the bag in any order and lay them in a row. They have the length $1$ together. Then use (a). The pieces of the two routes can still be cut further until they agree, up to order and isomorphism. For apply the theorem to the routes from which they came. If groups are inserted between $H$ and $N$, divide these groups by $N$. This gives a route through the old piece $H/N$, and its pieces are isomorphic to the new ones. So each old piece is cut by itself, and its place in the route does not matter.

But one cannot put the pieces together again in any order. In $S_3 > A_3 > \lbrace e \rbrace$ the piece $C_2$ comes first and then $C_3$. The other order would need a normal subgroup with two elements, and $S_3$ has none, because its three exchanges are conjugate. In $C_6$ both orders occur. So we may not lay the pieces in a row as we did with the stick, and the proof begins with the two routes and not with two lists.
:::

:::write heisenberg proof | Three infinite pieces
Let $G$ be the group of the matrices
$$\begin{pmatrix} 1 & a & c \\ 0 & 1 & b \\ 0 & 0 & 1 \end{pmatrix}$$
with $a, b, c$ in $\mathbb Z$. Show that $h(G) = 3$. Is $G$ isomorphic to $\mathbb Z^3$?
+++ hint
Multiply two such matrices. Which homomorphism from $G$ to $\mathbb Z^2$ do you see?
+++
The product of the matrices with $(a, b, c)$ and $(a', b', c')$ has the entries $a + a'$, $b + b'$ and $c + c' + ab'$. So $(a, b, c) \mapsto (a, b)$ is a homomorphism onto $\mathbb Z^2$. Its kernel consists of the matrices with $a = b = 0$, and these are multiplied by adding $c$. So the kernel is isomorphic to $\mathbb Z$.

Let $G_1$ consist of the matrices with $a = 0$, and $G_2$ of those with $a = b = 0$. On $G$ the map to $a$ is a homomorphism onto $\mathbb Z$ with the kernel $G_1$. On $G_1$ the map to $b$ is one with the kernel $G_2$. And $G_2 \cong \mathbb Z$. So $G > G_1 > G_2 > \lbrace e \rbrace$ is a route with three infinite cyclic pieces, and $h(G) = 3$.

But $G$ is not commutative: for $(1, 0, 0)$ and $(0, 1, 0)$ the last entry of the product is $1$ in one order and $0$ in the other. So $G$ is not isomorphic to $\mathbb Z^3$, although both have $h = 3$.
:::
