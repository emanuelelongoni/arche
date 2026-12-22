---
id: dev.grp.actions.coset-spaces.conjugate-subgroups
title: When do two subgroups give the same action?
status: draft
commission: the entry "conjugate" in docs/vision/maps/coset-actions.md (inquiry "coset actions", issue 583, the spine)
checks: dev.grp.actions.coset-spaces.conjugate-subgroups/checks/
purpose: >-
  For a reader who knows that a transitive action is the action on the cosets of a point
  stabiliser, and that the stabiliser depends on the point: when the coset spaces of two
  subgroups are the same action under other names. The answer is conjugacy. The transitive
  actions of a group are then listed by listing its subgroups up to conjugacy, which is done for
  the symmetric group on three letters, and the reader sees why isomorphic subgroups are not
  enough.
assumes:
  - {atom: grp.actions.transitive-is-coset-action, capability: state}
  - {atom: grp.actions.stabilisers-conjugate, capability: apply}
  - {atom: grp.actions.stabilisers-under-equivariant-maps, capability: apply}
  - {atom: grp.cosets.conjugate-subgroup, capability: read}
  - {atom: grp.actions.coset-action, capability: read}
  - {atom: grp.actions.left-coset-action-transitive, capability: apply}
  - {atom: grp.actions.equivariant-map, capability: read}
  - {atom: grp.actions.transitive-action, capability: read}
  - {atom: grp.cosets.coset-equality, capability: apply}
  - {atom: grp.cosets.index, capability: read}
  - {atom: grp.permutations.conjugacy-is-cycle-type, capability: apply}
  - {atom: grp.permutations.a4-no-subgroup-of-order-6, capability: state}
---

You know that a transitive action is an action on cosets. If a group $G$ acts transitively on a set $X$ and $x$ is a point of $X$, then

$$G/G_x \longrightarrow X, \qquad gG_x \longmapsto g \cdot x ,$$

is an isomorphism of actions, where $G$ acts on the cosets of the stabiliser $G_x$ by left multiplication. So the action on $X$ is known as soon as the one subgroup $G_x$ is known.

But the subgroup was found by choosing a point, and the action does not tell us which point to choose. Take another point $y$. Since the action is transitive, $y = g \cdot x$ for some $g \in G$, and you know what happens to the stabiliser: $G_y = g\,G_x\,g^{-1}$. The same theorem, applied at $y$, says that $X$ is isomorphic to $G/G_y$ as well.

::check check-01

So one action has been described by two subgroups, and they may be different subgroups. Being isomorphic is an equivalence relation on the actions of $G$, so the two descriptions are isomorphic to each other: $G/G_x \cong G/G_y$.

We can say this without mentioning $X$. Let $H$ be any subgroup of $G$ and take for $X$ the coset space $G/H$ itself, which is a transitive action. The stabiliser of its point $H$ is $H$, and the stabiliser of its point $aH$ is $aHa^{-1}$. The theorem at the point $aH$ therefore gives an isomorphism

$$G/aHa^{-1} \longrightarrow G/H, \qquad g\,(aHa^{-1}) \longmapsto g \cdot aH = gaH ,$$

for every $a \in G$. The coset spaces of conjugate subgroups are isomorphic actions.

That is half of an answer to the question of this development, which is: for subgroups $H$ and $K$ of $G$, when is $G/H \cong G/K$? Conjugate subgroups give isomorphic coset spaces. What we do not yet know is whether anything else does. Could two subgroups that are not conjugate give the same action under other names?

## 1. A first guess

Some pairs can be set aside at once. An isomorphism of actions is in particular a bijection, so $G/H \cong G/K$ requires the two coset spaces to have the same number of points: $[G : H] = [G : K]$. For a finite group that means $|H| = |K|$.

Suppose then that $H$ and $K$ agree in much more than their order: suppose they are isomorphic as groups. If $G$ is finite the two actions then have the same number of points, and in any case the stabiliser of the point $H$ in the one and of the point $K$ in the other are isomorphic groups. It is natural to guess that nothing more is needed.

::atom grp.actions.false-isomorphic-stabilisers-isomorphic-actions

Test the guess on a small group. Let $V_4 = \lbrace e, a, b, c \rbrace$ be the Klein four-group: each of $a, b, c$ has order $2$, and the product of any two of them is the third. The subgroups $\langle a \rangle = \lbrace e, a \rbrace$ and $\langle b \rangle = \lbrace e, b \rbrace$ are both cyclic of order $2$. The cosets of $\langle a \rangle$ are $\lbrace e, a \rbrace$ and $\lbrace b, c \rbrace$; those of $\langle b \rangle$ are $\lbrace e, b \rbrace$ and $\lbrace a, c \rbrace$.

::check check-02

The element $a$ fixes two points of $V_4/\langle a \rangle$ and no point of $V_4/\langle b \rangle$. Now an isomorphism of actions preserves, for each element of the group, the number of points that the element fixes. So the two actions are not isomorphic, although the two subgroups are.

::atom grp.actions.false-isomorphic-stabilisers-isomorphic-actions.witness

The witness reaches the same conclusion through the kernels, the sets of elements that fix every point, and it gives a second pair, in $D_4$, to which we shall come back. Its last paragraph says what went wrong with the guess, and names the theorem we are about to read. A stabiliser is a subgroup of $G$, and an isomorphism of actions keeps it as that subgroup: the stabiliser of a point and the stabiliser of its image are equal, not merely isomorphic.

## 2. The theorem

::atom grp.actions.coset-actions-isomorphic-iff-conjugate

Read part 1 first; parts 2 and 3 will be wanted in a moment.

Part 1 answers our question. The "if" half is what we found at the start by moving the base point, and it now comes with a formula. The "only if" half is new: no pair of subgroups that are not conjugate gives isomorphic coset spaces.

Look at the formula in an example before the proof. Let $S_3$ act on the points $1, 2, 3$. The stabiliser of the point $3$ is $H = \langle (1\,2) \rangle$ and the stabiliser of the point $1$ is $K = \langle (2\,3) \rangle$. They are the stabilisers of two points in one orbit, so they are conjugate, and the theorem promises an element $a$ with $K = a^{-1}Ha$. Products of permutations are read from right to left, so that $(1\,3)(1\,2) = (1\,2\,3)$.

::check check-03

Take $a = (1\,3)$. The isomorphism of part 1 is $gH \mapsto g\,(1\,3)\,K$, and it can be read without any computation. Two permutations $g$ and $g'$ send $3$ to the same point exactly when $g'^{-1}g$ fixes $3$, that is, when $gH = g'H$. So the coset $gH$ is the set of all permutations that send $3$ to the point $g(3)$. In the same way a coset of $K$ is the set of all permutations that send $1$ to one given point, and the coset $g\,(1\,3)\,K$ is the set of those that send $1$ to $g\bigl((1\,3)(1)\bigr) = g(3)$. The map therefore sends

$$\lbrace \text{permutations sending } 3 \text{ to } p \rbrace \longmapsto \lbrace \text{permutations sending } 1 \text{ to } p \rbrace$$

for each point $p$. Both cosets are names for the point $p$, one given from the base point $3$ and the other from the base point $1$, and the map exchanges the two names.

Notice on which side the element $a$ stands. The group acts on cosets by multiplying on the left, and the map multiplies the representative on the right. A rule that looks just as reasonable may fail to be a map at all.

::check check-04

## 3. The proof

::atom grp.actions.coset-actions-isomorphic-iff-conjugate.proof-compare-stabilisers

Steps 1 to 3 prove part 1 and speak of coset spaces only.

Step 1 is the half that was new, and it is short because the work was done in what you already know: an isomorphism keeps the stabiliser of every point, and the stabilisers of the points of $G/K$ are the conjugates of $K$. The argument does not choose the conjugating element. It finds it: $a$ is a representative of the coset to which the isomorphism sends the point $H$.

Steps 2 and 3 prove the half we had already, in a different way. At the start we obtained an isomorphism $G/aHa^{-1} \to G/H$ from the theorem that a transitive action is the coset space of a point stabiliser. Steps 2 and 3 use no theorem about transitive actions. They write the map down and check by hand that it is well defined, equivariant and invertible. The two routes arrive at the same maps. In Step 3 the inverse is $f'(gK) = ga^{-1}H$; and $K = a^{-1}Ha$ is the stabiliser of the point $a^{-1}H$ of $G/H$, so $f'$ sends $gK$ to $g \cdot a^{-1}H$, which is the isomorphism of the earlier theorem for the action on $G/H$ and the point $a^{-1}H$.

Steps 4 to 6 prove parts 2 and 3, and here actions appear that are not given as coset spaces.

::check check-05

Part 2 is the statement with which we began, now complete. A transitive action $X$ offers one stabiliser for each of its points, and they are all conjugate to one another. Part 2 says that this family of conjugate subgroups is all that is needed to recognise the action up to isomorphism: another transitive action $Y$ is isomorphic to $X$ exactly when its stabilisers belong to the same family.

Part 3 counts. Each transitive action is isomorphic to some $G/H$, and $G/H$ and $G/K$ are isomorphic exactly when $H$ and $K$ are conjugate. So to list the transitive actions of $G$ up to isomorphism it is enough to list the subgroups of $G$ up to conjugacy, and the action belonging to a class of subgroups of index $n$ has $n$ points. The proof never divides one order by another, and the statement holds whether $G$ is finite or not.

::check check-06

## 4. Listing the transitive actions of a group

The classification can be carried out completely for a small group.

::atom grp.actions.eg-transitive-actions-of-s3

Two things in this example are taken from elsewhere, and are not proved in this development. The first is the column of kernels, for which the example cites a theorem about the core of a subgroup. The column can also be checked directly here. The stabiliser of the coset $xL$ is $xLx^{-1}$, so an element fixes every coset of $L$ exactly when it lies in every conjugate of $L$. For $L = \langle (1\,2) \rangle$ the conjugates are the three subgroups of order $2$, which have only $e$ in common; for the three other subgroups, each of which is its own only conjugate, the elements fixing every coset are those of $L$. The second is the sentence that every action of $S_3$ is made of the four pieces, which rests on the theorem cited there. What does follow from our theorem alone is the rest of that sentence: the indices of the subgroups of $S_3$ are $1$, $2$, $3$ and $6$, so no transitive action of $S_3$ has $4$ or $5$ points, and since exactly one class of subgroups has index $3$, there is one transitive action on $3$ points up to isomorphism.

In an abelian group the list is simpler to make. If $G$ is abelian then $aHa^{-1} = H$ for every subgroup $H$ and every $a$, so each subgroup is alone in its conjugacy class, and the transitive actions of $G$ up to isomorphism correspond to the subgroups of $G$ themselves.

::check check-07

In $S_3$, of order $6$, the transitive actions have $1$, $2$, $3$ and $6$ points: every divisor of the order occurs. In $V_4$ they have $1$, $2$ and $4$ points, and again every divisor occurs. One might expect this of every finite group.

::atom grp.actions.false-transitive-action-of-every-divisor-size

::atom grp.actions.false-transitive-action-of-every-divisor-size.witness

The number of points of a transitive action of a finite group divides the order of the group, since it is the index of a subgroup. The witness shows that a divisor need not occur as such a number.

::check check-08

## 5. Isomorphic is not conjugate

Return to the guess of section 1. Part 1 of the theorem tells us exactly what it was asking for. For two subgroups $H$ and $K$ of $G$, the coset spaces are isomorphic actions exactly when $H$ and $K$ are conjugate. So a pair of isomorphic subgroups refutes the guess exactly when the two subgroups are not conjugate, and for finite groups the guess is the following claim in another form.

::atom grp.actions.false-isomorphic-subgroups-are-conjugate

::atom grp.actions.false-isomorphic-subgroups-are-conjugate.witness

Each pair in this witness therefore gives two coset spaces that are not isomorphic as actions. The subgroups $V$ and $W$ of $S_4$ have index $24/4 = 6$, so $S_4/V$ and $S_4/W$ are two transitive actions of $S_4$ on six points, with isomorphic stabilisers, and they are not isomorphic. The pair in $D_4$ is the second witness of section 1, where the two actions were told apart by looking at them. They can now be told apart in two ways.

::check check-09

The witnesses in $S_4$ may still surprise. In a symmetric group, conjugation is a relabelling of the points, and one might hope that there, at least, two subgroups with the same structure differ only by a relabelling.

::atom grp.permutations.false-isomorphic-subgroups-of-sn-are-conjugate

::atom grp.permutations.false-isomorphic-subgroups-of-sn-are-conjugate.witness

In $S_n$ there is a test that often settles the matter. Conjugate elements have the same cycle type, and if $K = \sigma H \sigma^{-1}$ then the elements of $K$ are the conjugates by $\sigma$ of the elements of $H$. So conjugate subgroups of $S_n$ contain the same number of elements of each cycle type. In the other direction, to show that two subgroups are conjugate one exhibits a $\sigma$.

::check check-10

To sum up. A transitive action determines its stabilisers only as a family of conjugate subgroups, and it is determined by that family up to isomorphism. Two subgroups give the same action exactly when they are conjugate. Whether they are isomorphic as groups is a different question: conjugate subgroups are isomorphic, and isomorphic subgroups need not be conjugate.

## Work

The first problem asks you to assemble the proof of part 1. The second carries out the classification for $D_4$, a group with ten subgroups. The third asks for examples. In the second and third, *faithful* means that only the identity fixes every point; to decide it, use the description of section 4, that an element fixes every coset of $L$ exactly when it lies in every conjugate of $L$. The solution of the second cites a theorem in its place: the elements that fix every coset of $L$ form the core of $L$, which is the intersection of the conjugates of $L$, so the two say the same. The solution of the third takes its two faithful actions from the second problem, which it calls Exercise 4; for the rest it needs only a normal subgroup $L$, which is its own only conjugate, so that the elements fixing every coset are those of $L$. The last problem shows another way of changing an action, and finds that it changes a coset space up to isomorphism only when it moves the subgroup out of its conjugacy class.

::problem x.grp.actions.actions-on-cosets.08

::problem x.grp.actions.actions-on-cosets.04

::problem x.grp.actions.actions-on-cosets.09

::problem x.grp.actions.actions-on-cosets.16
