---
id: dev.grp.series.operator-jordan-holder-equivalence.kept-by-the-turn
title: What did the proof use of groups?
status: draft
commission: the reading "how-same-argument-used-for" of the inquiry "jordan-holder" in docs/proposals/levels
mathematics: dev.grp.series.operator-jordan-holder-equivalence.kept-by-the-turn/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

Turn the plane by a quarter, $A(x, y) = (-y, x)$. Over the real numbers no line through $0$ comes back to itself.

Now calculate with $x$ and $y$ modulo a prime number $p$. The plane has $p^2$ points. A line through $0$ consists of the $p$ multiples of a point.

:::write guess line
Which lines does the turn carry to themselves for $p = 2$, for $p = 3$ and for $p = 5$? Try it.
:::

## Three small planes

Let the line be spanned by $v = (x, y)$. It is kept if $Av$ is a multiple of $v$, so $(-y, x) = \lambda(x, y)$. Then $x = \lambda y$ and $-y = \lambda x = \lambda^2y$. Here $y$ is not $0$, because otherwise $x$ would be $0$, too. So
$$\lambda^2 = -1,$$
and the line is spanned by $(\lambda, 1)$. *A kept line needs a square root of $-1$.*

Modulo $5$ there are two, $2$ and $3$. Modulo $3$ there is none. Modulo $2$ there is one, namely $1$. So [the turn keeps two lines, no line, one line][^planes].

[^planes]: ![planes]
  The planes with $4$, $9$ and $25$ points, and the lines through $0$ that the quarter turn keeps.

::live grp-pieces/turn-lines

As a group, forgetting the turn, the plane is $C_p \times C_p$ and has two pieces every time. But suppose that one allows *only subgroups that the turn carries into themselves*. Then for $p = 3$ nothing can be inserted between the plane and $0$. It is a single piece.

:::atom grp.pieces.quarter-turn | A quarter turn of a small plane
Let $p$ be a prime number and $A(x, y) = (-y, x)$ on the plane modulo $p$. If $p$ leaves the remainder $1$ on division by $4$, there are exactly two kept lines, and $A$ multiplies by different numbers on them. If $p$ leaves the remainder $3$, there is none. For $p = 2$ there is exactly one.
:::

::drills kept-lines

## Read the proof again

Is there a theorem on routes for this new game? One could prove it anew. But let us rather read the [old proof](/read/dev.grp.series.jordan-holder.two-routes-down) once more, with a pencil. Wherever it says *subgroup*, we ask whether it is an *allowed* subgroup.

:::pause
Which subgroups did the proof produce from those of the two routes?
+++
The intersections $G_i \cap H_j$. The products $(G_{i+1} \cap H_j)(G_i \cap H_{j+1})$. The images $B_j$ in the pieces $G_i/G_{i+1}$. Nothing else.
:::

- *Intersections.* If $A$ carries $U$ into $U$ and $W$ into $W$, it carries $U \cap W$ into both. So the intersection is allowed.
- *Products.* $A(uw) = A(u)A(w)$, because $A$ is a homomorphism. So the product of two allowed subgroups is allowed, if it is a subgroup.
- *Images.* If $N$ is normal and allowed, $A$ also acts on the quotient $G/N$, by $gN \mapsto A(g)N$. The image of an allowed subgroup is allowed there.
- *The isomorphisms* in the proof come from one map: it goes from $G_i \cap H_j$ to $B_j/B_{j+1}$ and carries $d$ first to $dG_{i+1}$ and then to the coset of that. Both steps respect $A$. So the isomorphism that one gets by dividing by the kernel respects $A$, and so does its inverse. For the columns it is the same.

That is all. So the theorem holds in the new game, at no cost, and it says even a little more.

:::atom grp.series.operator-group | Groups with maps
Let $W$ be a set. A group $G$ *with operators $W$* is a group in which to every $w$ in $W$ belongs a homomorphism from $G$ to $G$. A subgroup is *allowed* if all these homomorphisms carry it into itself. An isomorphism between two groups with the same operators *respects* them if $f(w(x)) = w(f(x))$ for all $w$ and $x$.
:::

:::atom grp.series.operator-composition-series | Pieces with maps
A *composition series with operators* is a subnormal series of allowed subgroups in which each factor has no allowed normal subgroups except itself and $\lbrace e \rbrace$, and is not trivial.
:::

:::atom grp.series.operator-jordan-holder-equivalence | The theorem on routes, with maps
Let a group with operators be given, so that both the group and what each $w$ does are fixed. Any two of its composition series with operators have the same number of factors, and the factors agree up to order by isomorphisms *that respect the operators*.
:::

The proof uses that the maps are homomorphisms: in the second point, and in the third, where they act on the quotients. For other maps the second point can fail.

:::pause
Find a map from a group to itself that is no homomorphism, and two subgroups that it carries into themselves, while it does not carry their product into itself.
+++
Take the triples of numbers modulo $2$. Let the map leave everything alone, except that it carries $(1, 1, 0)$ to $(0, 0, 1)$. The subgroups $\lbrace 0, (1,0,0) \rbrace$ and $\lbrace 0, (0,1,0) \rbrace$ are carried into themselves. Their product contains $(1,1,0)$ and not $(0,0,1)$.
:::

::drills read-again

## The pieces remember more

For $p = 5$ the plane has two kept lines, and so two pieces with five elements. As groups they are isomorphic. But on the line of $(2, 1)$ the turn multiplies by $2$, and on the line of $(3, 1)$ by $3$. There is no isomorphism $f$ between them that respects the turn. For $f(2v) = 2f(v)$, and it would have to be $3f(v)$. *The theorem keeps the two apart.* On every complete route one finds one piece on which $A$ is multiplication by $2$, and one on which it is multiplication by $3$.

If one knows [eigenvalues](/read/dev.lin.invariant.lines.ten-times), one sees that the theorem has found them.

:::atom grp.series.false-operator-length-equals-composition-length | Does the number of pieces remain the same?
"A group with operators has as many pieces as without them."

No. The plane with nine points has two pieces as a group. With the quarter turn as operator it has one.
:::

A further map can forbid subgroups, but it never allows new ones. So if the group has a complete route with $n$ pieces without the new map, then a route that the new map allows is one of the old routes, and without repetitions it has [at most $n$ steps](/atom/grp.series.operator-jordan-holder). The longest one is complete for the new game. So there can be fewer pieces, but never more. If there was no complete route before, there may be one now: $\mathbb Q$ with addition has none, and with all multiplications by rational numbers as maps it is a single piece.

What happens with other choices of the maps? [One proof covers them all](/atom/grp.series.one-refinement-argument-three-settings).

| the group | the maps | the allowed subgroups | the pieces |
|---|---|---|---|
| any group | none | all subgroups | simple groups |
| any group $G$ | all conjugations $x \mapsto gxg^{-1}$ | normal subgroups of $G$ | quotients $H/K$ of normal subgroups $K < H$ of $G$, with no normal subgroup of $G$ strictly between them |
| [a module](/read/dev.mod.first.action.what-a-ring-does) over a ring | the multiplications by elements of the ring | submodules | simple modules |
| a vector space | the multiplications by numbers of the field | subspaces | lines |
| a vector space | the numbers and a matrix $A$ | subspaces that $A$ keeps | for $C_p \times C_p$ and the quarter turn: lines or the whole plane |

:::pause
Take $S_4$ with all conjugations as maps. What are the pieces?
+++
A normal subgroup consists of whole classes of conjugate elements, and $e$ is one of them. The classes have $1$, $3$, $6$, $6$ and $8$ elements: $e$, the double exchanges, the exchanges, the circles of four and the circles of three. A sum that contains the $1$ and divides $24$ is $1$, $1 + 3 = 4$, $1 + 3 + 8 = 12$ or $24$. So the normal subgroups are $S_4$, $A_4$, $V$ and $\lbrace e \rbrace$. So there is one complete route, and the pieces have $2$, $3$ and $4$ elements. Without the maps $V$ fell into two pieces. Now it is one, because the conjugations exchange the three subgroups with two elements.
:::

## A field, and the dimension

Look at the fourth line of the table. Let $V$ be a vector space with a basis $v_1, \dots, v_n$. Let $V_i$ be the subspace that $v_{i+1}, \dots, v_n$ span. Then
$$V = V_0 > V_1 > \dots > V_n = 0 .$$

Each quotient $V_{i-1}/V_i$ is spanned by a single vector, so it is a line, and a line has no subspaces except itself and $0$. So the route is complete, and it has $n$ steps.

And if there is a second basis with $m$ vectors, it gives a complete route with $m$ steps. By the theorem $m = n$.

:::atom grp.series.dimension-from-jordan-holder | Two bases are equally large
If a vector space has a basis with $n$ vectors, then every finite basis has exactly $n$ vectors, and $n$ is the number of pieces of the space, with the numbers of the field as operators.
:::

Over a field there is only one kind of piece, the line. So the list of the pieces is nothing but a number. That is the *dimension*. [Usually one proves this by exchanging vectors one by one](/read/dev.lin.dimension.size.changing-places).

:::recall guess
Two lines for $p = 5$, none for $p = 3$, one for $p = 2$. And the proof used only intersections, products and images.
:::

## Prime numbers that fall apart

The three cases $p = 2, 3, 5$ are old friends of number theory. Read the point $(x, y)$ as the number $x + y\mathrm i$. Then $A$ is multiplication by $\mathrm i$, because $\mathrm i(x + y\mathrm i) = -y + x\mathrm i$. The numbers $x + y\mathrm i$ with whole $x$ and $y$ are [the Gaussian integers](/read/dev.nt.whole.gaussian-table.when-i-is-admitted), and there
$$5 = (2 + \mathrm i)(2 - \mathrm i), \qquad 2 = -\mathrm i\,(1 + \mathrm i)^2, \qquad 3 \text{ stays prime.}$$

Two different factors, one factor twice, a single factor. That is just what we have found.

It is no accident. A subgroup of the Gaussian integers that multiplication by $\mathrm i$ carries into itself is an *ideal*. The kept subspaces of the plane modulo $p$ correspond to the ideals that contain $p$. Every ideal of the Gaussian integers consists of the multiples of a single number $d$, and it contains $p$ exactly if $d$ divides $p$. So each step of a complete route down through the plane splits off one prime factor of $p$. *Which prime numbers stay prime among the Gaussian integers was a question about pieces.*

:::write whole-proof proof | The number of vectors in a basis
Let $V$ be a vector space with a finite basis $v_1, \dots, v_n$ and another finite basis $w_1, \dots, w_m$. Prove with the theorem on routes with operators that $m = n$. Say which group, which maps and which allowed subgroups you take, and why the routes are complete.
+++ hint
Which subspaces lie between $V_i$ and $V_{i-1}$?
+++
The group is $V$ with addition. For each number $c$ of the field take the map $v \mapsto cv$. It is a homomorphism, because $c(v + v') = cv + cv'$. The allowed subgroups are the subspaces. All are normal, since addition is commutative.

Let $V_i$ be spanned by $v_{i+1}, \dots, v_n$. Then $V_{i-1}$ is spanned by $V_i$ and $v_i$, and $v_i$ does not lie in $V_i$, because the vectors are independent. Let $U$ be a subspace with $V_i \subsetneq U \subseteq V_{i-1}$. It contains a vector $cv_i + u$ with $u \in V_i$ and $c \ne 0$. So it contains $cv_i$, and after division by $c$ also $v_i$. So $U = V_{i-1}$. So no subspace lies between, and the route $V = V_0 > \dots > V_n = 0$ is complete. It has $n$ steps.

In the same way the second basis gives a complete route with $m$ steps. By the theorem $m = n$.
:::

## What to take with you

- When a proof is finished, read it again and ask what it has used. Often it proves more than it says.
- The proof of the theorem on routes works for allowed subgroups, because every subgroup that it makes is allowed and every isomorphism in it respects the maps.
- More maps can forbid subgroups. If there was a complete route before, there can then be fewer pieces, and never more.
- The pieces remember how the maps act on them. For a matrix this gives the eigenvalues.

## Problems

:::write equations proof | Three differential equations
Let $V$ be the set of all complex-valued functions $f$ on the real line that satisfy the given equation. In each case $V$ is a vector space of dimension two, which you may use, and the derivative $D$ carries $V$ into itself. Find all lines in $V$ that $D$ keeps.

(a) $f'' = -f$.

(b) $f'' = 2f' - f$.

(c) Now take only real-valued solutions of $f'' = -f$, and real numbers.

Compare with the planes modulo $5$, $2$ and $3$.
+++ hint
A line is kept if $f' = \lambda f$ for some $f \ne 0$ in it. Which functions satisfy this?
+++
If the line of $f \ne 0$ is kept, then $f' = \lambda f$. The derivative of $e^{-\lambda x}f(x)$ is $e^{-\lambda x}(f'(x) - \lambda f(x)) = 0$. So this function is constant, and $f(x) = f(0)\,e^{\lambda x}$. Conversely the line of $e^{\lambda x}$ is kept if this function satisfies the equation.

(a) $e^{\lambda x}$ satisfies the equation exactly if $\lambda^2 = -1$. So there are two kept lines, those of $e^{\mathrm ix}$ and $e^{-\mathrm ix}$. This is like $p = 5$.

(b) Now $\lambda^2 = 2\lambda - 1$, so $(\lambda - 1)^2 = 0$ and $\lambda = 1$. There is one kept line, that of $e^x$. The space also contains $xe^x$, since $(xe^x)' = xe^x + e^x$ and $(xe^x)'' = xe^x + 2e^x = 2(xe^x + e^x) - xe^x$. On the quotient by the line $D$ multiplies by $1$ again, because $D(xe^x) = xe^x + e^x$. So there are two pieces that are isomorphic also with $D$, and only one complete route. This is like $p = 2$.

(c) There is no real $\lambda$ with $\lambda^2 = -1$. So no line is kept, and $V$, spanned by $\cos$ and $\sin$, is one piece. This is like $p = 3$.
:::

::problem x.grp.series.groups-with-operators.10
