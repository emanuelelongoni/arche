---
id: dev.grp.actions.coset-action.every-transitive-action
title: Is every transitive action an action on cosets?
status: draft
commission: the entry "transitive" in docs/vision/maps/coset-actions.md (inquiry "coset actions", issue 583, the spine)
checks: dev.grp.actions.coset-action.every-transitive-action/checks/
purpose: >-
  For a reader who knows that the points of an orbit correspond to the left cosets of a
  stabiliser: the set of left cosets of any subgroup carries an action of the group, by
  multiplication on the left, and the reader sees why the rule does not depend on the name of
  the coset, that the action is transitive, and that the stabiliser of aH is the conjugate of H
  by a. Then the converse. The correspondence of orbit and cosets was a bijection of sets; here it
  is shown to respect the action, so that an orbit is known, as an action, from one stabiliser.
  The right cosets are the test: multiplying them on the left is not a rule at all unless the
  subgroup is normal.
assumes:
  - {atom: grp.cosets.coset-equality, capability: apply}
  - {atom: grp.actions.transporter-is-coset, capability: apply}
  - {atom: grp.actions.orbit-stabiliser-bijection, capability: state}
  - {atom: grp.actions.orbit-stabiliser-index, capability: state}
  - {atom: grp.actions.orbit-stabiliser-finite-count, capability: state}
  - {atom: grp.actions.action, capability: read}
  - {atom: grp.actions.orbit, capability: read}
  - {atom: grp.actions.stabiliser, capability: read}
  - {atom: grp.actions.orbit-map, capability: read}
  - {atom: grp.actions.natural-action-s3, capability: read}
  - {atom: grp.actions.conjugation-action, capability: read}
  - {atom: grp.actions.permutation-representation, capability: read}
  - {atom: grp.cosets.coset-space, capability: read}
  - {atom: grp.cosets.normal-subgroup, capability: read}
  - {atom: grp.cosets.index-multiplicative, capability: read}
---

Let a group $G$ act on a set $X$, and fix a point $x$ of $X$. You know what the map $g \mapsto g \cdot x$ does to $G$. The elements that it sends to one point of the orbit form a left coset of the stabiliser $G_x$, and so the cosets of $G_x$ and the points of the orbit correspond, one to one.

::atom grp.actions.orbit-stabiliser-bijection

This has been used as a count, $|G \cdot x| = [G : G_x]$, and as a bijection between two sets. There is something more in it, and this development is about that.

The orbit is not only a set. The group acts on it: if $y = h \cdot x$ is a point of the orbit and $g$ is any element, then $g \cdot y = (gh) \cdot x$ is again a point of the orbit, so the rule $(g, y) \mapsto g \cdot y$ never leads out of $G \cdot x$, and the two laws of an action hold on the orbit because they hold on $X$. On the other side of the bijection stands $G/G_x$, which so far is only a set. Is there an action of $G$ on it too, and does the bijection carry the one action to the other? If so, the orbit would be reproduced, action and all, from a subgroup of $G$ and nothing else.

Both answers will be yes. The first takes a construction: for any subgroup $H$ of $G$, an action of $G$ on the set $G/H$ of left cosets. The second takes a definition, of what it is for a map between two sets on which $G$ acts to respect the actions. Then the theorem is short. An action with a single orbit is called transitive, and the theorem will say that a transitive action is, up to such a map, the action on the cosets of one of its stabilisers. At the end we turn to the right cosets, where the obvious rule is not a rule at all unless $H$ is normal, and ask why.

Begin with a small case. The group $S_3$ acts on $\lbrace 1, 2, 3 \rbrace$ by $\sigma \cdot i = \sigma(i)$, products being read from right to left. Sort its six elements into piles by where they send the point $3$. (You may have sorted them before by where they send $1$; this is the same action, looked at from another point.) The stabiliser of $3$ is $H = \lbrace e, (1\,2) \rbrace$, and its left cosets are the three piles of elements that send $3$ to $3$, to $1$ and to $2$:

$$H = \lbrace e, (1\,2) \rbrace, \qquad (1\,3)H = \lbrace (1\,3), (1\,2\,3) \rbrace, \qquad (2\,3)H = \lbrace (2\,3), (1\,3\,2) \rbrace .$$

Take one of these sets and multiply each of its two elements on the left by $(1\,2\,3)$.

::check check-01

Each pile is carried to a pile. The pile over $3$ goes to the pile over $1$, that over $1$ to that over $2$, and that over $2$ to that over $3$; and $(1\,2\,3)$ sends $3$ to $1$, $1$ to $2$ and $2$ to $3$. This is no accident of the example: if $a$ sends $3$ to $i$, then $ga$ sends $3$ to $g(i)$. The element $(1\,2\,3)$ moves the piles as it moves the points they lie over.

## 1. A rule given on a name

In the example we multiplied sets. In practice a coset is handled through a name: one writes $xH$ and means the coset that contains $x$. The rule we have just used is then written

$$a \cdot xH = axH ,$$

and written in this way it raises a question. A coset has as many names as it has members, for $xH = yH$ whenever $y$ lies in $xH$. The right-hand side is formed from the name. Had the same coset been called $yH$, the rule would have returned $ayH$. Is that the same coset as $axH$? Until this is settled, no map has been defined.

Here is the theorem in full.

::atom grp.actions.coset-action

A word on what this development takes from it. Conclusions 1 to 4 are our subject. Conclusion 5 speaks of the kernel of the action and of the core of $H$. Neither notion has been introduced here, and nothing below depends on that conclusion. The closing paragraph, on subgroups of finite index, points to a theorem that is not part of this development. Both appear because the theorem is shown whole.

Before reading the proof, find its first step yourself. You have the criterion for two names to name one coset: $xH = yH$ exactly when $y^{-1}x \in H$.

::problem x.grp.actions.actions-on-cosets.03

::atom grp.actions.coset-action.proof-well-defined-then-axioms

Steps 6 and 7 prove conclusion 5 from two results that are cited and not shown here. Steps 1 to 5 are complete as they stand, and they are worth a second look for how little each one uses.

::check check-02

So the criterion for equal cosets enters in two steps, and each time to do the same thing: to turn an equation between cosets into a membership in $H$. In Step 1 the element to be tested is unchanged when $a$ is put in front of both names. In Step 5 it is the membership itself that is wanted, and it comes out as $a^{-1}ga \in H$: the stabiliser of $aH$ is the conjugate $aHa^{-1}$, which need not be $H$.

::check check-03

Compare the answers with the piles. The coset $(1\,3)H$ is the pile over the point $1$, and its stabiliser is the stabiliser of the point $1$; the coset $(2\,3)H$ is the pile over $2$, and its stabiliser is the stabiliser of $2$. We shall see in section 3 that this had to be so.

The check in Step 1 can be avoided altogether, and the way of avoiding it is the way we began. In the check at the beginning nothing was named: a set was multiplied by an element. The theorem has a second proof that stays with sets throughout.

::atom grp.actions.coset-action.proof-orbit-of-the-translation-action

Three things in this proof are cited, and each is a line. That $g \cdot S = gS$ is an action on the subsets of $G$: $eS = S$, and $g(hS) = \lbrace g(hs) : s \in S \rbrace = \lbrace (gh)s : s \in S \rbrace = (gh)S$, by associativity. That the action restricted to an orbit is an action: this was the remark at the beginning, that the rule never leads out of an orbit; and it is transitive there, since the orbit is not empty and every point of it is $h \cdot x$. That $a$ and $a^{-1}$ act by mutually inverse permutations: $a \cdot (a^{-1} \cdot y) = (aa^{-1}) \cdot y = e \cdot y = y$, and the same with $a$ and $a^{-1}$ exchanged.

The two proofs differ in where the work is done. In the first, a rule is given on a name and must be shown not to depend on it. In the second, the rule is given on the set, where there is nothing to show, and the work is to see that the sets in question, the left cosets of $H$, are carried to one another; that is Step 2. As its closing remark says, the second proof reaches conclusions 1 to 4 and not conclusion 5.

Now two cases to work through by hand. The first is the one we began with.

::atom grp.actions.pair-cosets-of-s3-and-d4

The closing paragraphs look ahead in three places. The sentence "every transitive action looks like this" is the theorem of section 3. The elements that move no coset, and the core, belong to conclusion 5, which we have set aside. And the question of when two coset actions match is raised again at the end of this development and is not answered in it. What the two cases establish for us now is this: the labelling of cosets by points did something, and we do not yet have a word for what it did.

## 2. When two actions are the same

In $S_3$ the three cosets of $H$ were labelled by the points $3, 1, 2$, and $g$ moved the labels as it moved the points. Two different sets, the set of cosets and the set of points, and on each an action of the same group; a bijection between them; and the bijection turns the one action into the other. The property of the bijection that matters can be stated for any map.

::atom grp.actions.equivariant-map

The first two parts are what we need. The third says the same thing in terms of permutation representations and may be read as a gloss on the second. The fourth, on disjoint unions, is not used in this development.

You have met an equivariant map already, under that name. The orbit map $\omega_x(g) = g \cdot x$ satisfies $\omega_x(hg) = h \cdot \omega_x(g)$, where $G$ acts on itself by left multiplication. It is equivariant and in general it is not an isomorphism, since it need be neither injective nor surjective.

::check check-04

An isomorphism of actions is meant to be a renaming of the points under which nothing about the action changes. That intention can be tested: whatever is defined from the action alone should be the same on both sides. The next proposition says what an equivariant map does in general, and then that an isomorphism passes the test.

::atom grp.actions.stabilisers-under-equivariant-maps

::atom grp.actions.stabilisers-under-equivariant-maps.proof-apply-f-to-both-sides

Most of the steps are the move named in the idea, made once. Two steps draw on results from outside this development: Step 7 on the multiplicativity of the index, and Step 10 on a description of the kernel of an action, a notion we have not introduced. We shall use parts 1, 2 and 3, and from part 5 the statements about stabilisers, orbits and fixed points.

Part 2 deserves a moment. An equivariant map can only enlarge a stabiliser: whatever fixes $x$ fixes $f(x)$. The orbit map shows that the enlargement can be as great as one likes, for the stabiliser of every element $g$ under left multiplication is trivial, and the stabiliser of $\omega_x(g) = g \cdot x$ is whatever the action on $X$ makes it. And if $f$ is injective, there is no enlargement at all.

## 3. Every orbit is a coset space

The word for an action with one orbit was in the definition of an orbit. Here it is on its own, in three equivalent forms.

::atom grp.actions.transitive-action

By conclusion 3 of the theorem of section 1, the action of $G$ on $G/H$ is transitive, for every subgroup $H$. The question in our title is whether there are any others.

::atom grp.actions.transitive-is-coset-action

The map $\varphi$ is the bijection we began with. What is new is the word "equivariant", and with it the conclusion that $\varphi$ is an isomorphism of actions and not only a bijection of sets.

::atom grp.actions.transitive-is-coset-action.proof-orbit-map-is-equivariant

Step 1 is the lemma on transporters, and Steps 1 to 3 give again the bijection we began with. Step 5 cites a proposition for the fact that $G$ acts on the orbit; we argued that at the beginning. Step 7 refers to conclusions 3 and 4 of the theorem of section 1. The one new step is Step 4, and it is a single line.

::check check-05

The two well-definedness arguments of this development are the same argument. In section 1 the rule $a \cdot xH = axH$ was written with a name and had to be shown independent of it; here the rule $\varphi(gG_x) = g \cdot x$ is written with a name and has to be shown independent of it; each time, equality of two cosets is turned into a membership, $y^{-1}x \in H$ there and $g' \in gG_x$ here, and the membership is seen to be what is needed. When a rule is given on a representative, this check is owed. When it is given on the set itself, as in the second proof of section 1, it is not.

What has been gained over the bijection? By part 5 of the proposition of section 2, an isomorphism of actions preserves stabilisers, orbits and their sizes, and the number of points fixed by each subgroup and by each element. So each of these, for the action of $G$ on the orbit of $x$, can be read on $G/G_x$, a set made from the group and the one subgroup $G_x$. In this sense a transitive action is known, up to isomorphism of actions, as soon as one stabiliser is known.

"One stabiliser" hides a choice. The isomorphism $\varphi$ was built from the point $x$, and its source is the coset space of the stabiliser of that point. Begin from another point and the isomorphism changes, and its source may change with it.

::check check-06

In the last check the stabiliser was $\lbrace e, (1\,3) \rbrace$, and not the subgroup $\lbrace e, (2\,4) \rbrace$ of the pair of cases, which is the stabiliser of the corner $1$. The two are related in a way you have seen.

::atom grp.actions.stabilisers-conjugate

::atom grp.actions.stabilisers-conjugate.proof-move-the-condition

With the theorem in hand this formula can be read in a second way. The isomorphism $\varphi$ sends the coset $gG_x$ to the point $g \cdot x$, and an isomorphism preserves stabilisers. The stabiliser of the coset $gG_x$, for the action on cosets, is $gG_xg^{-1}$ by conclusion 4 of the theorem of section 1. So the stabiliser of the point $g \cdot x$ is $gG_xg^{-1}$. The conjugacy of stabilisers along an orbit and the conjugates that appeared as stabilisers of cosets are one fact, seen on the two sides of $\varphi$. That is why, in the check on stabilisers in section 1, each coset had the stabiliser of the point it lay over.

For a transitive action the general theorems now take a simple form.

::atom grp.actions.transitive-orbit-stabiliser

::atom grp.actions.transitive-orbit-stabiliser.proof-one-orbit

Part 3 is addressed to a reader who has met the orbit equation. If you have not, pass over it and over Step 6; Step 7, that a transitive action on more than one point has no fixed point, needs only the definition of an orbit.

## 4. Recognising a coset space

The theorem is used by finding an action that is already there, checking that it is transitive, and computing one stabiliser. Two examples follow. In the first the set is inside the group.

::atom grp.actions.eg-conjugacy-class-as-coset-space

The first paragraph is the theorem applied to an orbit of an action that is in general not transitive: it is the orbit, with $G$ acting on it, that is the coset space. The last sentence of the second paragraph, that the isomorphism is the only one, rests on a theorem about the automorphisms of a coset space which is not part of this development; take it as a pointer.

::check check-07

In the second example the set is geometric.

::atom grp.actions.eg-lines-in-the-plane

The first part is what concerns us: a transitive action, one stabiliser, and the count $|\mathcal{L}| \cdot |B| = |G|$ as a confirmation. The second part computes the kernel, and uses conclusion 5 of the theorem of section 1; it belongs with that conclusion.

::check check-08

## 5. The right cosets

Everything so far has been done with left cosets. A subgroup has right cosets $Ha$ as well, and there are as many of them. Let us make $G$ act on those. The first idea is to do exactly what was done before.

::atom grp.actions.false-left-multiplication-on-right-cosets

Before reading why it is false, go back to Step 1 of the first proof in section 1 and try to carry it out for this rule. The criterion for right cosets is $Ha = Hb$ exactly when $ab^{-1} \in H$.

::atom grp.actions.false-left-multiplication-on-right-cosets.witness

The failure is of the first kind we met: the rule depends on the name. Nothing has gone wrong with the laws of an action, because there is no map yet of which to ask whether it satisfies them. And the witness shows a failure for one subgroup and one element $g$; it does not say that the rule fails for every $g$. For $g = e$ it never fails, in any group.

What is true is this.

::atom grp.actions.right-cosets-need-the-inverse

Part 1 again names the kernel and the core; as before, that clause is not used here.

::atom grp.actions.right-cosets-need-the-inverse.proof-check-the-axioms-and-a-failing-case

Two changes were made to the false rule, and each answers a different failure. Moving $g$ to the right answers the dependence on the name: the test element $ab^{-1}$ is unchanged by a right factor (Step 1) and conjugated by a left one (Step 9). But the rule $g \cdot Ha = Hag$, with $g$ on the right and no inverse, brings a difficulty of another kind. It is well defined, and for it $g \cdot (k \cdot Ha) = Hakg$, which is what the element $kg$ gives, while the second law asks for what $gk$ gives. So it need not satisfy the second law; the next check has a case in $S_3$ where it does not. The inverse puts the order right, as Step 2 shows.

::check check-09

Notice also on which side the conjugation falls. The stabiliser of the left coset $aH$ is $aHa^{-1}$; the stabiliser of the right coset $Ha$ is $a^{-1}Ha$.

::check check-10

Part 2 of the theorem says that the action on right cosets is the action on left cosets under other names. The second proof starts from there.

::atom grp.actions.right-cosets-need-the-inverse.proof-transport-along-inversion

Step 5 cites, for the kernel, a theorem that is not shown here; the rest of the proof uses the proposition of section 2 and conclusion 4 of the theorem of section 1. Observe that this proof, like the second proof of section 1, makes no check on representatives: the map $S \mapsto S^{-1}$ is given on sets.

::atom grp.actions.right-cosets-need-the-inverse.proof-transport-along-inversion.comparison

## 6. What is settled and what is not

Is every transitive action an action on cosets? Up to isomorphism of actions, yes: if $G$ acts transitively on $X$ and $x$ is a point of $X$, then $X \cong G/G_x$. And every action on cosets is transitive. So to give a transitive action of $G$, up to isomorphism, it is enough to give a subgroup. The construction and its uses have a name as a method.

::atom tech.act-on-cosets

The second paragraph of the method concerns the kernel, which we have left aside throughout.

One question has been opened and not closed. A transitive action $X$ is isomorphic to $G/G_x$ for each of its points $x$, and different points can have different stabilisers. So different subgroups can give isomorphic coset spaces. We can say exactly which pairs arise in this way. If $y = g \cdot x$, then $X \cong G/G_x$ and $X \cong G/G_y$, and $G_y = gG_xg^{-1}$; since isomorphism of actions is an equivalence relation (part 1 of the proposition of section 2), $G/G_x \cong G/gG_xg^{-1}$. Apply this to the action of $G$ on $G/H$ and its point $H$, whose stabiliser is $H$: for every subgroup $H$ and every $g \in G$,

$$G/H \cong G/gHg^{-1} .$$

Conjugate subgroups give isomorphic coset spaces. Whether two subgroups that are not conjugate can also do so is a question this development does not answer.

## Work

The first problem tests the stabilisers of section 1. Its parts (c) and (d) are about the kernel and belong with conclusion 5 of the theorem; do (a) and (b) now. The second is about equivariant maps and what they do to stabilisers. In the third an action is changed by an automorphism of the group, and the theorem of section 3 identifies the result. Its part (d) asks you to show that two actions are not isomorphic. The solution compares kernels. Stabilisers serve as well: $V_4$ is abelian, so every point of $V_4/\langle a \rangle$ has stabiliser $\langle a \rangle$; in the changed action the point $\langle a \rangle$ is fixed by $g$ exactly when $\alpha(g) \in \langle a \rangle$, that is, when $g \in \langle b \rangle$; and an isomorphism of actions preserves stabilisers (part 5 of the proposition of section 2).

::problem x.grp.actions.actions-on-cosets.02

::problem x.grp.actions.actions-on-cosets.06

::problem x.grp.actions.actions-on-cosets.16
