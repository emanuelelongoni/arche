---
id: dev.grp.self.centreless.when-the-tower-stops
title: Do the symmetries of the symmetries go on for ever?
status: draft
commission: the reading "symmetries-of-symmetries" of the inquiry "aut" in docs/proposals/levels
mathematics: dev.grp.self.centreless.when-the-tower-stops/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

The symmetries of a group, its *automorphisms*, form a group. This has symmetries again, and so on. Let us count.

| begin with | elements | symmetries | symmetries of these | once more |
|---|---|---|---|---|
| $C_7$ | $7$ | $6$ | $2$ | $1$ |
| the group of the regular pentagon | $10$ | $20$ | $20$ | $20$ |
| $A_5$ | $60$ | $120$ | $120$ | $120$ |
| the group of the square | $8$ | $8$ | $8$ | $8$ |
| the group of the regular octagon | $16$ | $32$ | $64$ | $2048$ |

Such a row is called the *automorphism tower* of the group. Three rows seem to stand still, and the last one runs away.

:::write guess line
Why do the rows of the pentagon and of $A_5$ stand still? And is the square a case of the same kind?
:::

The numbers were found with a computer program. We want to understand them.

## What it means to stop

Every element $g$ gives a symmetry, the [conjugation](/read/dev.grp.self.no-three.exactly-three) $c_g$. So there is always a map from a group to the next one, $g \mapsto c_g$. *The sequence has come to rest if this map is an isomorphism.* Then the next group is nothing new. It is the old one, looked at in another way.

:::pause
Is this so for the square? Let $G$ be the group of its eight motions. The group of the symmetries of $G$ also has eight elements, and the two groups are even isomorphic.
+++
No. The half turn $r^2$ commutes with everything. So conjugation by $r^2$ is the identity, and $g \mapsto c_g$ is not injective. The two groups are isomorphic by another map. [Send the quarter turn $r$](/atom/grp.zoo.d4-automorphisms) to the symmetry that leaves $r$ alone and carries a reflection $s$ to $rs$, and send $s$ to the symmetry that carries $r$ to $r^{-1}$ and leaves $s$ alone. The first has order four, the second has order two, and conjugation by the second turns the first into its inverse.
:::

:::atom grp.permutations.complete-group | Complete groups
A group is called *complete* if only $e$ commutes with all its elements and every symmetry is a conjugation by an element of the group.
:::

The first condition says that $g \mapsto c_g$ is injective, the second that it reaches everything.

$S_3$ is complete. The trivial group is complete, and so the row of $C_7$ comes to rest at the end. The group of the square is not complete, although its numbers stand still.

:::atom grp.homs.false-centreless-means-complete | Is one condition enough?
"If only $e$ commutes with everything, every symmetry is a conjugation from inside."

No. In the group of the pentagon only $e$ commutes with everything. So there are ten conjugations from inside. But there are $20$ symmetries.
:::

::drills complete

:::write own short | A row of your own
Begin with a group that is not in the table. Is it complete? If not, which of the two conditions fails?
:::

## Repair it

So the pentagon needs at least one step. After this step the numbers stand still, and we shall see that the row really is at rest. *Why should the symmetries of a group be more perfect than the group itself?*

Let $G$ be a group in which only $e$ commutes with everything. Let $A$ be the group of its symmetries, and $I$ the group of the conjugations $c_g$. Then $I$ is a copy of $G$ that lies in $A$. And there is one rule that we know already:
$$f\,c_g\,f^{-1} = c_{f(g)} \qquad\text{for } f \in A .$$

It says that *inside $A$ every symmetry of $G$ is a conjugation*. That is the whole secret. The rest is putting things right.

First: who in $A$ commutes with all conjugations? If $f$ does, then $c_{f(g)} = c_g$, so $f(g) = g$ for all $g$. So only the identity. In particular only the identity of $A$ commutes with everything in $A$.

Now let $\beta$ be a symmetry *of $A$*. We should like to show that it is conjugation by an element of $A$. We do not know much about $\beta$. But suppose that it carries the conjugations to conjugations, $\beta(I) = I$. Then for every $g$ there is exactly one $\alpha(g)$ with $\beta(c_g) = c_{\alpha(g)}$, and $\alpha$ is a symmetry of $G$. So $\alpha$ is an element of $A$.

:::pause
Compare $\beta(c_g)$ with $\alpha c_g \alpha^{-1}$.
+++
They are the same. By the rule $\alpha c_g\alpha^{-1} = c_{\alpha(g)}$, and that is $\beta(c_g)$.
:::

So on the conjugations $\beta$ does the same as conjugation by $\alpha$. We take this away. Let $\gamma(f) = \alpha^{-1}\beta(f)\alpha$. This is a symmetry of $A$ that leaves every $c_g$ alone. *Does it leave everything alone?*

:::pause
Apply $\gamma$ to both sides of the rule $fc_gf^{-1} = c_{f(g)}$.
+++
One gets $\gamma(f)\,c_g\,\gamma(f)^{-1} = c_{f(g)}$, since $\gamma$ leaves the conjugations alone. So $\gamma(f)$ and $f$ do the same with all conjugations. Then $f^{-1}\gamma(f)$ commutes with all of them, and it is the identity. So $\gamma(f) = f$.
:::

So $\beta$ is conjugation by $\alpha$. Every symmetry of $A$ that keeps $I$ comes from inside.

:::atom grp.self.centreless | When the symmetries are complete
Let $G$ be a group in which only $e$ commutes with everything, $A$ the group of its symmetries and $I$ the group of its conjugations.

(a) Only the identity of $A$ commutes with all elements of $I$.

(b) $A$ is complete exactly if [every symmetry of $A$ keeps $I$](/read/dev.grp.homs.characteristic-in-normal.without-pointing).

(c) If $G$ is simple and not commutative, $A$ is complete.
:::

A subgroup that every symmetry keeps is called *characteristic*. So (b) asks whether $I$ is characteristic in $A$. One direction is still missing, and it is easy: if every symmetry of $A$ is a conjugation, it keeps $I$, because $I$ is normal in $A$.

## The pentagon and $A_5$

*The pentagon.* We have to see that $I$, with ten elements, can be described in $A$, with twenty. $A$ is a copy of the group of [all maps $x \mapsto ax + b$ modulo $5$](/atom/grp.portrait.polygon-relabellings) with $a \ne 0$, and $I$ consists of those with $a = \pm1$.

The five maps $x \mapsto x + b$ form a normal subgroup $T$, and $A/T$ is a copy of the cyclic group of the four numbers $a$. A subgroup with ten elements contains an element of order five, by [Cauchy's theorem](/atom/grp.actions.cauchy), and [the elements $x$ with $x^5 = e$ are exactly those of $T$](/atom/grp.homs.normal-hall-characteristic). So it contains $T$. In the cyclic group $A/T$ there is only one subgroup with two elements. So $I$ is the *only* subgroup with ten elements, and every symmetry keeps it. By (b) $A$ is complete, and the row stands still.

*And $A_5$.* Here one need not know what $A$ looks like. Let $G$ be simple and not commutative. The elements that commute with everything form a normal subgroup, which is not $G$, so only $e$ does. Let $\beta$ be a symmetry of $A$. Then $I$ and $\beta(I)$ are both normal in $A$, and both are copies of the simple group $G$. What do they have in common?

:::pause
Suppose they have only the identity in common. Let $x$ be in $I$ and $y$ in $\beta(I)$. Look at $xyx^{-1}y^{-1}$.
+++
It is $x \cdot (yx^{-1}y^{-1})$ and lies in $I$. It is also $(xyx^{-1}) \cdot y^{-1}$ and lies in $\beta(I)$. So it is the identity, and $x$ and $y$ commute. So everything in $\beta(I)$ commutes with all conjugations. By (a) $\beta(I)$ is trivial. But it is a copy of $G$. This is a contradiction.
:::

So they have something in common. The common part is normal in both, and both are simple. So it is all of $I$ and all of $\beta(I)$, and $\beta(I) = I$.

[The tower ends after one step][^tower] at the latest, for every simple group that is not commutative. For $A_5$ it ends with $120$ elements. [This is $S_5$](/atom/grp.zoo.a5-automorphisms), but we have not needed it.

[^tower]: ![tower]
  Three sequences. The double line is an isomorphism $g \mapsto c_g$. For the square the numbers are equal, but the map is none.

::live grp-aut/towers

:::recall own
This was your group. If only $e$ commutes with all its elements, the step to its symmetries keeps this property. If some other element does, too, the map $g \mapsto c_g$ is not injective already at the first step, and the theorem says nothing about the groups that follow.
:::

::drills repair

## And the octagon?

For the octagon the theorem says nothing. In its group the half turn commutes with everything, and so the assumption fails at the first step. The numbers $16, 32, 64, 2048$ were calculated. How the row goes on we do not say here.

For finite groups in which only $e$ commutes with everything, more is known. Wielandt proved in 1939 that the sequence [always reaches a complete group](/atom/grp.self.eg-towers) after finitely many steps. We only report this. For infinite groups it can take longer than all finite steps, and the last problem has an example.

:::recall guess
After one step the pentagon has reached a group with $20$ elements and $A_5$ one with $120$. Every symmetry of these new groups is conjugation by exactly one of their elements. So from there on the rows stand still. For the square every group in the row is a copy of the first one, but at every step the half turn goes to the identity. So the row never comes to rest.
:::

:::write whole-proof proof | A complete group splits off
Let $N$ be a normal subgroup of a group $G$, and let $N$ be complete. Let $C$ be the group of all elements of $G$ that commute with every element of $N$. Show that every $g$ in $G$ can be written as $g = nc$ with $n$ in $N$ and $c$ in $C$, in exactly one way, and that $G$ is a copy of $N \times C$.
+++ hint
What does conjugation by $g$ do on $N$?
+++ hint
Correct $g$ by an element of $N$, as $\beta$ was corrected by $\alpha$.
+++
Let $g$ be in $G$. Since $N$ is normal, $x \mapsto gxg^{-1}$ is a symmetry of $N$. Since $N$ is complete, there is an $n$ in $N$ with $gxg^{-1} = nxn^{-1}$ for all $x$ in $N$. Then $c = n^{-1}g$ commutes with all $x$ in $N$, so it lies in $C$, and $g = nc$.

An element of $N$ that also lies in $C$ commutes with everything in $N$, so it is $e$. If $nc = n'c'$, then $n'^{-1}n = c'c^{-1}$ lies in both, so $n = n'$ and $c = c'$.

The map $N \times C \to G$, $(n, c) \mapsto nc$, is therefore bijective. It respects products, because $c$ commutes with $n'$: $nc \cdot n'c' = nn' \cdot cc'$.
:::

This, too, is [a theorem with a name of its own: a complete normal subgroup is a direct factor](/atom/grp.series.complete-normal-subgroup-is-a-direct-factor). Whoever builds a larger group in which $S_3$ or $S_5$ is *normal* gets only a product.

## What to take with you

- Equal numbers do not mean that a process has stopped. Ask for the map.
- Complete: only $e$ commutes with everything, and every symmetry comes from inside.
- The rule $fc_gf^{-1} = c_{f(g)}$ turns symmetries into conjugations, one floor higher.
- *Correct and compare.* If an unknown map agrees on a part with a known one that can be undone, undo the known one afterwards. What is left does nothing on this part. Often it then does nothing at all.

## Problems

:::write pairs proof | Five persons and their pairs
Five persons are given. A drawing has a point for each of the ten pairs of persons, and a line between two pairs if they have a person in common. A symmetry of the drawing is a permutation of its points that carries lines to lines and gaps to gaps.

(a) Each permutation of the persons gives a symmetry. Show that every symmetry of the drawing comes from exactly one permutation of the persons.

(b) Do the same with four persons and six pairs. Show that now there are symmetries that come from no permutation of the persons.
+++ hint
For (a): find all sets of four points of the drawing in which any two are joined.
+++ hint
For (b): which pair is not joined to a given pair?
+++
(a) Take four pairs of which any two have a person in common. If $\lbrace 1, 2 \rbrace$ and $\lbrace 1, 3 \rbrace$ are two of them, any other one contains $1$ or is $\lbrace 2, 3 \rbrace$. For a pair without $1$ must meet both, so it contains $2$ and $3$. If $\lbrace 2, 3 \rbrace$ is among them, there is no fourth: a further pair would be $\lbrace 1, x \rbrace$ with $x$ different from $2$ and $3$, and this does not meet $\lbrace 2, 3 \rbrace$. So all four contain $1$. So the sets of four points joined to one another are the five *stars* $S_x$, the four pairs that contain the person $x$.

A symmetry $\beta$ carries such sets to such sets. So there is a permutation $\alpha$ of the persons with $\beta(S_x) = S_{\alpha(x)}$. The pair $\lbrace x, y \rbrace$ is the only point that lies in $S_x$ and in $S_y$. So it goes to the only point in $S_{\alpha(x)}$ and $S_{\alpha(y)}$, which is $\lbrace \alpha(x), \alpha(y) \rbrace$. So $\beta$ comes from $\alpha$. And $\alpha$ is known from $\beta$, because the five stars are different.

(b) With four persons each pair is joined to all others except one, the pair of the two remaining persons. So the six points form three couples that are not joined, and every permutation that carries couples to couples is a symmetry. There are $3! \cdot 2^3 = 48$ of them. But there are only $24$ permutations of the persons. The exchange of $\lbrace 1, 2 \rbrace$ and $\lbrace 3, 4 \rbrace$ alone comes from none: a permutation of the persons that leaves $\lbrace 1, 3 \rbrace$, $\lbrace 1, 4 \rbrace$, $\lbrace 2, 3 \rbrace$ and $\lbrace 2, 4 \rbrace$ alone leaves everybody alone.
:::

::problem x.grp.self.dihedral-tower
