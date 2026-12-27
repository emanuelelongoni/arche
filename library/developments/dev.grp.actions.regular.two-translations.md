---
id: dev.grp.actions.regular.two-translations
title: What does Cayley's embedding look like among all permutations?
status: draft
commission: translations in docs/proposals/levels/designs/coset-actions.yaml
purpose: >-
  For a reader who knows Cayley's theorem: how the left translations sit among all permutations of the group, how to
  recognise a regular action, and why the left and the right translations are exactly what commutes with each other.
mathematics: dev.grp.actions.regular.two-translations/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes:
  - {atom: grp.permutations.cayley, capability: apply}
  - {atom: grp.actions.stabiliser, capability: apply}
  - {atom: grp.actions.transitive-orbit-stabiliser, capability: apply}
  - {atom: grp.actions.equivariant-map, capability: apply}
---

Write down the multiplication table of $S_3$. Use $r = (1\,2\,3)$ and $s = (1\,2)$, with $sr = r^2s$. In the row of $a$ and the column of $b$ stands $ab$.

$$\begin{array}{c|cccccc}
 & e & r & r^2 & s & rs & r^2s \\ \hline
e & e & r & r^2 & s & rs & r^2s \\
r & r & r^2 & e & rs & r^2s & s \\
r^2 & r^2 & e & r & r^2s & s & rs \\
s & s & r^2s & rs & e & r^2 & r \\
rs & rs & s & r^2s & r & e & r^2 \\
r^2s & r^2s & rs & s & r^2 & r & e
\end{array}$$

Each element stands once in every row. So each row is a permutation of the six elements: the row of $r$ sends $e$ to $r$, then $r$ to $r^2$, and so on. In the same way each column is a permutation.

Take a row and a column, for instance the row of $r$ and the column of $s$. Apply first the one permutation and then the other, to any element you like. Then do it [in the other order][^graph].

[^graph]: ![graph]
  The row of $r$ moves the six elements along the arrows. The column of $s$ exchanges the two ends of each short line. It does not matter which of the two one does first.

You get the same result. And this is so for every row and every column, although $S_3$ is not commutative. Why?

:::pause
What does the row of $a$ do to an element $x$, and what does the column of $b$ do to it?
+++
The row of $a$ sends $x$ to $ax$, and the column of $b$ sends $x$ to $xb$. Whatever the order, the result is $axb$. We have only used that $(ax)b = a(xb)$.
:::

So the rows commute with the columns because multiplication is associative. We now ask how far this goes. Are there other permutations of the six elements that commute with all rows?

:::write guess line
There are $720$ permutations of six elements. Guess how many of them commute with all six rows, and whether the rows themselves are among them.
:::

::drills rows

## Two copies of the group

Let $G$ be any group, and let $\operatorname{Sym}(G)$ be the group of all permutations of its elements. For $g$ in $G$ define two permutations of $G$,

$$\lambda(g)(x) = gx, \qquad \rho(g)(x) = xg^{-1} .$$

They are the *left translation* and the *right translation* by $g$. The first sends the group into $\operatorname{Sym}(G)$ without losing anything; this is Cayley's theorem.

:::aloud
$\lambda(g)(x) = gx$ | lambda of g, at x, is g x
$\rho(g)(x) = xg^{-1}$ | rho of g, at x, is x g inverse
$\operatorname{Sym}(G)$ | the symmetric group of the set G
:::

:::pause
Why is there an inverse in $\rho(g)$? Compute $\rho(g)(\rho(h)(x))$.
+++
It is $xh^{-1}g^{-1} = x(gh)^{-1}$, so $\rho(g)\rho(h) = \rho(gh)$. Without the inverse we would get $xhg$, the product in the other order.
:::

In the table, $\lambda(g)$ is the row of $g$, and $\rho(g)$ is the column of $g^{-1}$. Since $\rho(g)$ sends $e$ to $g^{-1}$, different elements give different permutations. So $\rho(G)$ is a second copy of $G$ in $\operatorname{Sym}(G)$. Among the $720$ permutations of the six elements of $S_3$ we have two subgroups with six elements each. They are different, for $S_3$ is not commutative: if $gx = xh$ for all $x$, then $x = e$ gives $g = h$, and so $g$ commutes with everything. If the two subgroups were equal, every $g$ would do so.

::drills two-copies

::live grp-actions/two-sides

For $S_3$ the two subgroups have [only one permutation in common][^copies], because only $e$ commutes with all elements.

[^copies]: ![two-copies]
  For $G = S_3$. Six left translations, six right ones, and only the one that moves nothing is both.

What do subgroups like $\lambda(G)$ and $\rho(G)$ look like?

## Regular actions

The left translations carry every element to every other: $yx^{-1}$ carries $x$ to $y$. And only one translation does so. In particular, only $\lambda(e)$ leaves any element in its place.

An action with these properties has a name. An action on a non-empty set is *regular* if it is transitive and no element of the group except $e$ leaves any point in its place. The rotations of a square act regularly on the four corners. The whole symmetry group of the square does not, for the reflection in a diagonal leaves two corners where they are.

To see whether a transitive action is regular, it is enough to look at one point. The other stabilisers are conjugate to its stabiliser.

:::atom grp.actions.regular-criteria | How to recognise a regular action
Let $G$ act transitively on $X$, and let $x$ be a point. The following say the same.

- The action is regular.
- Only $e$ leaves $x$ in its place.
- The map $g \mapsto g \cdot x$ is a bijection from $G$ to $X$.

If $G$ is finite, they also say the same as $|G| = |X|$.
:::

Here is the reason. We have $g \cdot x = h \cdot x$ exactly when $h^{-1}g$ leaves $x$ in its place. So the map in the third line is injective exactly when only $e$ does this, and it reaches all points because the action is transitive. If $G$ is finite, a map from $G$ onto $X$ is a bijection exactly when $|G| = |X|$. The count can also replace transitivity: if only $e$ leaves any point in its place, the map is injective, and if also $|X| = |G|$ is finite, it reaches all points.

But without either condition the count proves nothing.

:::atom grp.actions.false-equal-sizes-means-regular | Is it enough to count?
*"If a finite group $G$ acts on a set with $|G|$ points, and only $e$ moves nothing, then the action is regular."*

The four permutations $e$, $(1\,2)$, $(3\,4)$ and $(1\,2)(3\,4)$ form a group that acts on four points. But [nothing carries $1$ to $3$][^orbits], and $(3\,4)$ leaves $1$ in its place.
:::

[^orbits]: ![two-orbits]
  The two orbits. The element $(1\,2)$ moves the dark points of the one and leaves the light points of the other in their places.

::drills regular

If the action is regular, choose a point $x$ and [give each point the name][^names] of the element that carries $x$ to it.

:::atom grp.actions.regular-is-the-group-itself | A regular action is the group itself
Let $G$ act regularly on $X$, and choose a point $x$. The bijection

$$G \longrightarrow X, \qquad g \longmapsto g \cdot x$$

respects the action, if $G$ moves its own elements by left multiplication.
:::

[^names]: ![names]
  The corners of a square, with the lower left corner as the chosen point. On the left the rotations give the names, and $r$ is now the anticlockwise quarter turn. On the right the half turn $b$ and the reflections $a$ and $c$ in the two middle lines do.

::drills another-origin

So up to the names of the points there is only one regular action of a group: that by its left translations. In the picture two different groups with four elements act regularly on the corners of the square. The first is cyclic, and the second is not.

:::pause
The right translations of $G$ are regular too. Find a renaming of the elements of $G$ that leaves $e$ its name and carries $\lambda(g)$ to $\rho(g)$ for every $g$.
+++
Choose $e$ as the point. The element $g$ carries it to $\rho(g)(e) = g^{-1}$. So give $g^{-1}$ the name $g$. The renaming is [$\iota(x) = x^{-1}$][^inverses]. And indeed

$$\iota(\lambda(g)(\iota(x))) = (gx^{-1})^{-1} = xg^{-1} = \rho(g)(x) .$$
:::

[^inverses]: ![inverses]
  The map $\iota$ for $S_3$. It exchanges $r$ and $r^2$. The other elements are their own inverses.

So $\lambda(G)$ and $\rho(G)$ are conjugate subgroups of $\operatorname{Sym}(G)$. As far as the way they move points is concerned, neither is better than the other.

## What commutes with the left translations

Back to the question. The permutations that commute with every element of a subgroup form a group, its *centraliser*. We know that all right translations are in the centraliser of $\lambda(G)$.

:::pause
Let $f$ be a permutation of $G$ that commutes with all left translations. So $f(gx) = gf(x)$ for all $g$ and $x$. Suppose that you know $f(e)$. What is $f(g)$?
+++
Put $x = e$. Then $f(g) = gf(e)$. So $f$ multiplies every element on the right by $f(e)$.
:::

:::atom grp.permutations.regular-representations-centralise | Each is the centraliser of the other
Let $G$ be any group. The centraliser of $\lambda(G)$ in $\operatorname{Sym}(G)$ is $\rho(G)$. The centraliser of $\rho(G)$ is $\lambda(G)$.
:::

:::atom grp.permutations.regular-representations-centralise.proof-a-map-commuting-with-left-translations-is-a-right-translation | One value decides
If $f$ commutes with all left translations, we have seen that $f(g) = gc$ with $c = f(e)$. So $f = \rho(c^{-1})$. Conversely, every right translation commutes with every left translation, because $(gx)h^{-1} = g(xh^{-1})$.

If $f$ commutes with all right translations, then $f(xh^{-1}) = f(x)h^{-1}$. Put $x = e$ and let $c = f(e)$ again. Since $h^{-1}$ runs through all of $G$, we get $f(y) = cy$ for every $y$. So $f = \lambda(c)$.
:::

Among the $720$ permutations of the elements of $S_3$, exactly six commute with all rows of the table, and they are the six columns.

:::recall guess
Were the rows in your guess? A row commutes with all rows only if its element commutes with all elements.
:::

::drills what-commutes

For the second half of the theorem, on the centraliser of $\rho(G)$, there is also a short way. Conjugation by $\iota$ exchanges $\lambda(G)$ and $\rho(G)$, and so it exchanges their centralisers. The computation shows which left translation $f$ is. The conjugation says why the two halves are really one.

One can also read the theorem as a statement on symmetries. The permutations that commute with all left translations are the symmetries of the action of $G$ on itself. They form a group that is again a copy of $G$.

:::pause
Suppose that $G$ is abelian. What does the theorem say then about the permutations that commute with all left translations?
+++
In an abelian group $xg^{-1} = g^{-1}x$, so $\rho(g) = \lambda(g^{-1})$, and $\rho(G) = \lambda(G)$. So the left translations are their own centraliser: whatever commutes with all of them is one of them.
:::

For the rotations of a square, this says that a permutation of the four corners that commutes with the quarter turn is itself a rotation. For it commutes with all powers of the quarter turn, and these act regularly on the corners.

## What to take with you

- Read a table by rows and by columns. If two kinds of operation commute, there may be a law behind it, here the associative law.
- A map that commutes with a transitive group is known from one value. Ask first where one point goes.
- When the group moves the points regularly, choose a point and call the points by the names of the group elements. The choice is free, so check that what you conclude does not depend on it.
- For a finite group the count $|X| = |G|$ can take the place of one of the two conditions. The other one has to be checked.

:::write whole-proof proof | The theorem from memory
Let $G$ be a group. Prove that a permutation $f$ of the set $G$ commutes with all left translations $x \mapsto gx$ if and only if there is a $c$ in $G$ with $f(x) = xc$ for all $x$. Then say in one sentence what this gives if $G$ is abelian.
+++ hint
Look at $f(g \cdot e)$.
+++
Suppose that $f(gx) = gf(x)$ for all $g$ and $x$. Put $x = e$ and $c = f(e)$. Then $f(g) = gc$ for every $g$ in $G$.

Conversely, let $f(x) = xc$. Then $f(gx) = (gx)c = g(xc) = gf(x)$, by the associative law.

If $G$ is abelian, then $xc = cx$. So a permutation that commutes with all translations is itself a translation.
:::

## Problems

Here $Z(G)$ is the centre of $G$, the set of the elements that commute with all others. An action is *free* if no element except $e$ leaves any point in its place, and *faithful* if no element except $e$ leaves every point in its place.

::problem x.grp.permutations.cayley.11

::problem x.grp.permutations.cayley.12

::problem x.grp.actions.transitive-and-regular.08
