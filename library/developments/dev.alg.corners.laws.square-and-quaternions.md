---
id: dev.alg.corners.laws.square-and-quaternions
title: Can two different finite things obey exactly the same laws?
status: draft
commission: the reading "can-different-things-obey-same-laws" of the inquiry "varieties" in docs/proposals/levels/designs/varieties.yaml
mathematics: dev.alg.corners.laws.square-and-quaternions/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

The [symmetries of a square][^square] form a group with eight elements, and so do the quaternions $1, -1, i, -i, j, -j, k, -k$, with $i^2 = j^2 = k^2 = ijk = -1$. Call the first group $D$ and the second $Q$.

[^dual]: Write $x \cap y$ and $x \vee y$ in any lattice where $x \cap (y \vee z) = (x \cap y) \vee (x \cap z)$. Then $(x \vee y) \cap (x \vee z) = x \vee \big((x \vee y) \cap z\big) = x \vee (x \cap z) \vee (y \cap z) = x \vee (y \cap z)$.

[^square]: The four turns and the four reflections.

They are quite different. In $D$ the four reflections and the half turn have order $2$. In $Q$ only $-1$ has.

:::write guess line
So look for a law, in as many letters as you like, that holds in one of the two groups and not in the other. For instance, $x^2 = e$ fails in both, and $x^4 = e$ holds in both. What would you try next? Write down one try.
:::

::live alg-corners/two-groups

No law will do it, neither a longer one nor one with more letters. The two groups [obey exactly the same laws](/atom/alg.corners.eg-square-quaternions). How can one know this about infinitely many laws?

## Build one from the other

[Laws pass to parts, images and products](/read/dev.alg.laws.preserved.none-and-some). So if one can build $D$ out of $Q$ in these ways, every law of $Q$ holds in $D$.

What is missing in $Q$ are reflections: many elements with square $1$. The element $i$ has the square $-1$. *If only there were an element $t$ that commutes with everything and also has the square $-1$!* Then $(it)^2 = i^2 t^2 = (-1)(-1) = 1$.

So we give it to the quaternions. Let $T = \{1, t, t^2, t^3\}$ be a cyclic group with four elements. In the product $Q \times T$ every element of $Q$ commutes with $t$. But $t^2$ is not yet $-1$. The element $(-1, t^2)$ has order $2$ and commutes with everything. So $\{(1, 1), (-1, t^2)\}$ is a normal subgroup. Divide by it, and call the quotient $P$. In $P$ we have $-1 = t^2$.

:::pause
Calculate in $P$. What are $j^4$, $(it)^2$ and $(it)\, j\, (it)^{-1}$? Which group do $it$ and $j$ generate?
+++
$j^4 = 1$ and $(it)^2 = 1$. As $t$ commutes with everything, $(it)\, j\, (it)^{-1} = i j i^{-1} = -j = j^{-1}$.

So $j$ behaves like a quarter turn, and $it$ like a reflection: it turns every rotation round. The element $j$ has order $4$ also in $P$, and $it$ is no power of $j$. So [together they generate eight elements][^plane], and this group is isomorphic to $D$.
:::

[^plane]: ![plane]
  The eight elements $j^m$ and $j^m (it)$ in $P$. The arrows multiply by $j$ from the left.

:::pause
Now collect. Why do all laws of $Q$ hold in $D$?
+++
$T$ is isomorphic to the part $\{1, i, -1, -i\}$ of $Q$. So all laws of $Q$ hold in $T$, in the product $Q \times T$, in its image $P$, and in the part of $P$ that $it$ and $j$ generate. This part is a copy of $D$.
:::

The way back is the same trick. In $D$ let $\rho$ be a quarter turn and $\sigma$ a reflection. A reflection has the square $1$. Give $D$ an element $t$ that commutes with everything and satisfies $t^2 = \rho^2$. Then $(\sigma t)^2 = \rho^2$ and $(\sigma t)\rho(\sigma t)^{-1} = \rho^{-1}$, and $\sigma t$ and $\rho$ generate a copy of $Q$. So the laws of $D$ hold in $Q$.

*Even all laws of a group together need not tell how many solutions an equation has.* Here $x^2 = e$ has six solutions in $D$ and two in $Q$.

And which laws are these? Beside the laws of groups two are enough: $x^4 = e$ and $x^2 y = y x^2$. Both hold in $D$ and in $Q$, since every square there is $e$ or the one element of order $2$ that commutes with everything.

:::pause
Let squares commute with everything, and let $x^4 = e$ always hold. Write $[x, y] = x y x^{-1} y^{-1}$. Check that $[x, y] = x^2 (x^{-1} y)^2 y^{-2}$. Show that $[x, y]$ commutes with everything and that $[x, y]^2 = e$. To what form can one bring every term in $x$ and $y$?
+++
We have $x^2 (x^{-1} y)^2 y^{-2} = x^2 x^{-1} y x^{-1} y y^{-2} = x y x^{-1} y^{-1} = [x, y]$. So $[x, y]$ is a product of squares, and it commutes with everything. We have $x y x^{-1} = [x, y]\, y$. Square both sides: $x y^2 x^{-1} = [x, y]^2 y^2$. But $y^2$ commutes with $x$, so $[x, y]^2 = e$. Hence $yx = xy\,[x, y]$. So one can sort the letters, and every term becomes $x^a y^b [x, y]^c$ with $a, b$ from $0$ to $3$ and $c$ from $0$ to $1$.
:::

A law $t = t'$ says the same as $t\,t'^{-1} = e$. So let $x^a y^b [x, y]^c = e$ be a law of $D$. With $y = e$ it says $x^a = e$, and a quarter turn gives $a = 0$. In the same way $b = 0$. For a quarter turn and a reflection $[x, y]$ is the half turn, so $c = 0$. In $Q$ the same test works with $i$ and $j$, where $[i, j] = -1$. With more letters there is one such factor for each pair of letters, and one puts $e$ for all letters but two.

*So both groups have exactly the laws that follow from these two.* This is a second proof, and it builds nothing.

::drills build

## Is it because they are made of the same pieces?

$\mathbb{Z}/4$ and $\mathbb{Z}/4 \times \mathbb{Z}/2$ obey the same laws too, and there nobody is surprised. The second is a part of $\mathbb{Z}/4 \times \mathbb{Z}/4$, so it is made of copies of the first.

But $D$ and $Q$ cannot be taken apart. [An algebra cannot be taken apart](/read/dev.alg.structures.distributive.eight-cases), or is *irreducible*, if among its congruences other than equality there is a least one. For a group this means that there is a least normal subgroup other than $\{e\}$.

:::pause
Find it in $D$ and in $Q$. You may use that a normal subgroup other than $\{e\}$ in a group with $8$ elements [contains an element other than $e$ that commutes with everything](/atom/grp.pgroups.normal-meets-centre).
+++
In $D$ only $e$ and the half turn commute with everything, and in $Q$ only $1$ and $-1$. So every normal subgroup other than $\{e\}$ contains the half turn, or $-1$. Hence $\{e, \rho^2\}$ and $\{1, -1\}$ are the least ones.
:::

So two finite groups that cannot be taken apart can have the same laws and be different. For groups the laws do not know the pieces.

## With a vote they do

For lattices it is otherwise. The reason is a term. Lattices have a [*majority term*][^majority] $m$, and a group with more than one element has none.

[^majority]: A term with $m(x, x, y) = m(x, y, x) = m(y, x, x) = x$. For lattices $(x \wedge y) \vee (y \wedge z) \vee (z \wedge x)$ does it. [When is it enough to check two at a time?](/read/dev.alg.corners.vote.middle-one)

:::atom alg.corners.small-pieces | With a majority the laws know the small pieces
Let $A$ be a finite algebra with a majority term.

(a) Let $B$ be an irreducible algebra with the same operations as $A$, in which all laws of $A$ hold. Then $B$ is an image of a part of $A$. In particular $B$ has at most as many elements as $A$.

(b) If $A$ and $B$ have the same operations, are both finite and irreducible and obey the same laws, then they are isomorphic.
:::

Part (a) was found by Bjarni Jónsson in $1967$. Compare it with what [Birkhoff's theorem](/read/dev.alg.closure.models-laws.two-lists) says of any algebra $B$ with the laws of $A$: it is an image of a part of a *product* of copies of $A$. Now $B$ is irreducible, and *the product has disappeared*.

:::pause
Deduce (b) from (a).
+++
$B$ satisfies the laws of $A$, so it has a majority term as well, the same one. By (a) $B$ has at most as many elements as $A$, and $A$ at most as many as $B$. So they have equally many. By (a) $B$ is an image of a part $S$ of $A$. Then $S$ has at least as many elements as $B$, so $S = A$, and the map from $A$ onto $B$ identifies nothing.
:::

## Which places decide?

Why does the product disappear? Let first $B$ be finite. By Birkhoff $B$ is an image of a part $C$ of $A \times A \times \cdots \times A$, and since $A$ and $B$ are finite, [finitely many factors are enough][^finitely]. So the elements of $C$ are rows with entries in $A$. Two rows may become equal in $B$. Write $\theta$ for the congruence on $C$ that relates two rows exactly when this happens. It may relate each row only to itself.

[^finitely]: Take one letter for each element of $B$, and one place for each way to give values in $A$ to these letters. There are finitely many ways. The rows are the values of the terms in the letters.

Now ask: *which places decide?* We say that a set $J$ of places decides if two rows that agree at all places in $J$ always become equal in $B$. All places together decide. The empty set does not, since $B$ has more than one element.

:::pause
Suppose that $J \cup K$ decides, for two sets $J$ and $K$ of places. We claim that $J$ decides or $K$ does. Write $\eta_J$ for the congruence "the rows agree at all places in $J$". Translate the claim into congruences.
+++
$J$ decides exactly if $\eta_J \subseteq \theta$. And two rows agree on $J \cup K$ exactly if they agree on $J$ and on $K$, so $\eta_{J \cup K} = \eta_J \cap \eta_K$. The claim is: if $\eta_J \cap \eta_K \subseteq \theta$, then $\eta_J \subseteq \theta$ or $\eta_K \subseteq \theta$.
:::

Here the vote enters. It makes the congruences on $C$ [distributive](/read/dev.alg.corners.vote.middle-one), so

$$\theta = \theta \vee (\eta_J \cap \eta_K) = (\theta \vee \eta_J) \cap (\theta \vee \eta_K) .$$

This is the distributive law with $\cap$ and $\vee$ exchanged. It follows from the other one: [spread out the right side][^dual].

:::pause
Finish it. Why must one of the two congruences on the right be $\theta$ itself?
+++
$C/\theta$ is $B$, and $B$ is irreducible. So among the congruences on $C$ that are larger than $\theta$ there is a least one, $\mu$. If both on the right were larger than $\theta$, both would contain $\mu$, and so would their intersection. But this is $\theta$. So for example $\theta \vee \eta_J = \theta$, and this means $\eta_J \subseteq \theta$.
:::

So of two sets that decide together one decides alone. Now cut. All places together decide. Divide them into two halves: one of them decides. Divide it again. [In the end a single place decides.][^places]

[^places]: ![places]
  Seven places. Each time one of the two parts decides. In the end one place is left.

If the place $i$ decides, then a row becomes in $B$ what its entry at the place $i$ says. So $B$ is an image of the set of all entries that occur at the place $i$, and this is a part of $A$. $\blacksquare$

*The places vote. If there are finitely many of them, there is one that decides alone. There can be more than one such place. If a second place always has the same entry as one that decides, it decides too.*

## If there are infinitely many places

For an infinite $B$ there may be infinitely many places, and dividing need not come to an end. Then one does not look for one place, but for a system of large sets.

Choose a family $U$ of sets of places with these properties: all of them decide; with two sets also their intersection belongs to $U$; with a set also each larger one does. There is such a family, for example the one that contains only the set of all places. If any two of some families of this kind are comparable, that is one contains the other, their union is again such a family, because any two of its sets lie together in one of them. So [Zorn's lemma](/atom/alg.corners.small-pieces.proof) gives a family that cannot be enlarged. Take it.

:::pause
Let $J$ be any set of places. Then $J$ or its complement belongs to $U$. Why? Show first: if neither did, there would be sets $V$ and $W$ in $U$ such that neither $V \cap J$ nor $W \setminus J$ decides.
+++
Suppose that $V \cap J$ decides for every $V$ in $U$. Then all sets that contain some $V \cap J$ form a family with the three properties. It contains $U$ and $J$, so by the choice of $U$ it is $U$, and $J$ belongs to $U$. The same holds for the complement.

So if neither belongs to $U$, there are such $V$ and $W$. Let $X = V \cap W$. It belongs to $U$, so it decides. It is the union of $X \cap J$ and $X \setminus J$. So one of the two decides. But $X \cap J \subseteq V \cap J$ and $X \setminus J \subseteq W \setminus J$, and a set that contains a deciding one decides as well. So $V \cap J$ decides or $W \setminus J$ does, a contradiction.
:::

Now take any row. It has only finitely many different entries, because $A$ is finite. The sets of places at which the entry is $a$, one for each $a$ in $A$, are disjoint, and together they are everything. So [exactly one of them belongs to $U$][^one]. *Let its $a$ be the result of the vote.* This gives a homomorphism from $C$ to $A$. For an operation with $k$ places take $k$ rows, and for each of them the set of places with its result. The $k$ sets have their intersection in $U$, and there the new row has the value that the operation gives for the results. If two rows have the same result, they agree on a set in $U$, and this decides. So $B$ is an image of the set of all results, a part of $A$.

[^one]: If none did, all complements would belong to $U$, and so would their intersection, which is empty. But the empty set does not decide. Two disjoint sets cannot both belong to $U$ for the same reason.

So there is no infinite irreducible algebra with the laws of $A$. This had not been clear before.

::drills decide

## Laws that nobody has written down

[The pentagon and the diamond][^two] are two lattices with five elements. Both are irreducible.

[^two]: ![two]
  Left the pentagon, with $a < c$ and $b$ apart, right the diamond. A line leads up from an element to the next larger ones.

:::pause
Is there a law that holds in the diamond and not in the pentagon? And one that holds in the pentagon and not in the diamond?
+++
Yes, in both directions, and one need not find them. If all laws of the pentagon held in the diamond, then by (a) the diamond would be an image of a part of the pentagon. Both have five elements, so they would be isomorphic. They are not: in the pentagon two of the three middle elements can be compared. Exchange the roles for the other direction.
:::

For the first direction there is a famous one, the *modular law*
$$x \wedge \bigl( y \vee (x \wedge z) \bigr) = (x \wedge y) \vee (x \wedge z) .$$
[It holds for the normal subgroups of every group](/atom/grp.cosets.normal-lattice-modular), and the diamond consists of the subgroups of $\{0, 1\} \times \{0, 1\}$. In the pentagon put $x = c$, $y = b$, $z = a$. Then the left side is $c$ and the right side is $a$. For the other direction one can take
$$x \vee \Bigl( y \wedge \bigl( x \vee (z \wedge (x \vee y)) \bigr) \Bigr) = x \vee (y \wedge z) .$$
It holds in the pentagon, as one sees by trying all values. In the diamond let $x, y, z$ be the three middle elements. Then the left side is the largest element, and the right side is $x$. *The theorem says that both laws exist before anybody has written one down.*

The smallest example is the lattice $\{0, 1\}$. An irreducible lattice with all its laws is an image of a part of it. So it has two elements. [Every lattice that satisfies the laws of $\{0, 1\}$ is therefore made of copies of $\{0, 1\}$](/read/dev.alg.structures.distributive.eight-cases).

::drills pieces

:::write whole-proof proof | One place decides
Let $A$ be an algebra with a majority term, and let $C$ be a part of $A^n$ with $n \ge 1$. Let $B$ be irreducible, and let $h : C \to B$ be a homomorphism that is onto. Prove that there is a place $i$ such that $h(c)$ depends only on the entry of $c$ at $i$. You may use that the congruences on $C$ form a distributive lattice.
+++ hint
Let $J$ be a deciding set with as few places as possible.
+++
Let $\theta$ relate $c$ and $c'$ if $h(c) = h(c')$, and let $\eta_J$ relate them if they agree at all places in $J$. Say that $J$ decides if $\eta_J \subseteq \theta$. The set of all places decides, since $\eta_J$ is equality if $J$ contains all places. As $B$ is irreducible, it has more than one element, so the empty set does not decide.

Let $J$ be a deciding set with as few places as possible. Suppose that $J$ has at least two. Write $J = K \cup L$ with two smaller sets that are not empty. Then $\eta_K \cap \eta_L = \eta_J \subseteq \theta$. By the distributive law, with $\cap$ and $\vee$ exchanged,
$$\theta = \theta \vee (\eta_K \cap \eta_L) = (\theta \vee \eta_K) \cap (\theta \vee \eta_L) .$$
The congruences on $C$ that contain $\theta$ correspond to those on $B$. As $B$ is irreducible, there is a least one, $\mu$, among those that are larger than $\theta$. If both $\theta \vee \eta_K$ and $\theta \vee \eta_L$ were larger than $\theta$, both would contain $\mu$, and so would $\theta$. This is impossible. So one of them is $\theta$, and $K$ or $L$ decides. This contradicts the choice of $J$.

So $J$ has exactly one place $i$. If $c$ and $c'$ have the same entry there, then $h(c) = h(c')$.
:::

:::recall guess
This was your law:
:::

Did it hold in both groups? Then it follows from the laws of groups together with $x^4 = e$ and $x^2 y = y x^2$. Did it fail in one? Then it fails in the other. *There is no third case.*

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- The symmetries of a square and the quaternions obey the same laws, because each can be built from the other by products, images and parts.
- A law is a sentence about all values. Even all laws together need not tell how many solutions an equation has.
- If a finite algebra has a majority term, every irreducible algebra with the same operations and with its laws is an image of one of its parts. The product is not needed.
- The reason: if two sets of places decide together, one of them decides alone.
- So two finite irreducible algebras with the same operations, a majority term and the same laws are isomorphic. Without the majority term this can fail, as the two groups show.
:::

## Problems

::problem x.alg.corners.same-laws

:::write three-chain proof | A chain and its laws
1. Show that the chain $0 < 1 < 2$ and the chain $0 < 1$, with $\wedge$ and $\vee$, obey the same laws.
2. Why does this not contradict part (b) of the theorem?
3. Name the middle element of the first chain: let $u$ be an operation without places with the value $1$. In the chain $0 < 1$ let $u$ be $0$. Do both still obey the same laws?
+++ hint
For the first part look at the pairs $(0, 0)$, $(0, 1)$, $(1, 1)$.
+++
1. The chain $0 < 1$ is a part of $0 < 1 < 2$. Conversely, the pairs $(0, 0)$, $(0, 1)$, $(1, 1)$ are a part of the product of two copies of $\{0, 1\}$, and they are a chain with three elements. So each obeys the laws of the other.
2. The chain with three elements is not irreducible. The congruence with the classes $\{0, 1\}, \{2\}$ and the one with $\{0\}, \{1, 2\}$ have only equality in common, and neither is equality. So there is no least one.
3. No. In the chain $0 < 1$ with $u = 0$ the law $x \wedge u = u$ holds. In $0 < 1 < 2$ with $u = 1$ it fails for $x = 0$.
:::

:::write more-twins proof | The same trick once more
Let $G$ be a group with an element $z$ of order $2$ that commutes with everything, and let $G$ have a part that is cyclic with four elements. Let $N$ be a normal subgroup of $G$ of index $2$ with $z \in N$. Let $T = \{1, t, t^2, t^3\}$ be cyclic with four elements, and let $P$ be the quotient of $G \times T$ by $\{(e, 1), (z, t^2)\}$.

1. Show that the elements of $N$ and the elements $gt$ with $g$ in $G$ but not in $N$ form a subgroup $H$ of $P$. How many elements has it, if $G$ is finite?
2. Show that all laws of $G$ hold in $H$.
3. What is $H$ if $G$ is the group $D$ of the square and $N$ consists of the four rotations? And if $N = \{e, \rho^2, \sigma, \rho^2 \sigma\}$?
+++ hint
For the last question count the elements of order $2$ in $H$, and see how two generators exchange places.
+++
1. In $P$ we have $t^2 = z$, since $(z, t^2)$ is neutral and $z^{-1} = z$. Let $g, g'$ lie outside $N$. Then $gg'$ lies in $N$, and $gt \cdot g't = gg'z$ lies in $N$. The products of $n$ in $N$ with $gt$ are $ngt$ and $gnt$, and $ng$, $gn$ lie outside $N$. And $(gt)^{-1} = g^{-1}t^{-1} = g^{-1}zt$, because $t^{-1} = t^3 = zt$. So $H$ is a subgroup. An element of $G \times T$ is related to exactly one other one, which has the second entry multiplied by $t^2$. So the elements $n$ and $gt$ are all different in $P$, and $H$ has as many elements as $G$.
2. $T$ is isomorphic to a part of $G$. So the laws of $G$ hold in $T$, in $G \times T$, in $P$ and in $H$.
3. For the rotations $H$ consists of the rotations and the elements $\sigma' t$ for the four reflections $\sigma'$. Their squares are $\sigma'^2 t^2 = \rho^2$. So only $\rho^2$ has order $2$. Moreover $(\sigma' t)\rho(\sigma' t)^{-1} = \rho^{-1}$. So $H$ is not cyclic, and it is isomorphic to $Q$, as in the text. In the second case $N$ has four elements, and $e$ is the only one whose order is not $2$. Outside $N$ lie $\rho$, $\rho^3$ and two reflections. We get $(\rho t)^2 = \rho^2 \rho^2 = e$, and in the same way for $\rho^3 t$. The squares of the two reflections with $t$ are $\rho^2$. So $H$ has $3 + 2 = 5$ elements of order $2$. Moreover $\sigma$ and $\sigma' t$ with a reflection $\sigma'$ outside $N$ satisfy $\sigma (\sigma' t) \sigma = \sigma \sigma' \sigma t = (\sigma' t)^{-1}$, because $\sigma \sigma' \sigma = \rho^2 \sigma'$. So $H$ is isomorphic to $D$ again.
:::
