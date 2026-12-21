---
id: dev.grp.pgroups.centre.fixed-by-conjugation
title: Why must a group of prime power order have a centre?
status: draft
commission: the entry "centre" in docs/vision/maps/orbit-sums.md (inquiry "orbit sums", issue 581, the spine)
checks: dev.grp.pgroups.centre.fixed-by-conjugation/checks/
purpose: >-
  For a reader who can use the fixed-point congruence and can state the class equation: why a
  group of order a power of a prime, other than the trivial group, has central elements other
  than the identity. The group conjugates itself, the fixed points are the central elements, and
  the identity is one fixed point known beforehand. The proof by the class equation is the same
  count with the class sizes left in view. The same argument on a normal subgroup shows that it
  meets the centre. The theorem fails for a group whose order involves two primes and for an
  infinite group.
assumes:
  - {atom: grp.actions.fixed-point-exists, capability: apply}
  - {atom: grp.actions.fixed-point-congruence, capability: apply}
  - {atom: grp.actions.class-equation, capability: state}
  - {atom: grp.actions.conjugation-action-properties, capability: read}
  - {atom: grp.pgroups.p-group, capability: read}
  - {atom: grp.cosets.centre, capability: read}
  - {atom: grp.cosets.normal-subgroup, capability: read}
  - {atom: grp.actions.orbit-stabiliser-index, capability: apply}
  - {atom: grp.cosets.lagrange, capability: apply}
  - {atom: grp.products.semidirect-product, capability: read}
---

An element of a group is central when it commutes with every element, and the centre $Z(G)$ is the set of central elements. The identity is always central. Whether anything else is depends on the group. In an abelian group every element is central. In $S_3$ the identity is the only central element ([[grp.pgroups.eg-two-primes-centreless]]). Nothing in the definition of a group suggests that the size of the centre can be predicted from the order of the group, and in general it cannot: $S_3$ and the cyclic group of order $6$ have the same order, and their centres have $1$ and $6$ elements.

There is a family of orders for which a prediction can be made. If the order of $G$ is a power of a prime and $G$ is not the trivial group, then $G$ has a central element other than the identity. This development is about why. The reason is a count, and you already have it. When a group of order $p^n$ acts on a finite set $X$, the number of points fixed by the whole group is congruent to $|X|$ modulo $p$ ([[grp.actions.fixed-point-congruence]]). What remains is to choose the set and to say what a fixed point is. Here the choice costs nothing, because the set is the group.

One convention before we begin. Throughout, $p$ is a prime, and a *finite $p$-group* is a finite group whose order is $p^n$ for some $n \ge 0$. That is the formulation by order in the definition of a $p$-group, and it is all we need until section 5. Since $p^0 = 1$, such a group is trivial exactly when $n = 0$.

## 1. The set that is already there

A group acts on its own elements by conjugation, $g \cdot x = g x g^{-1}$. You have met this action and what its orbits, stabilisers and fixed points are.

::atom grp.actions.conjugation-action-properties

Part (c) is the one this development lives on. The condition $g x g^{-1} = x$ is the condition $gx = xg$ with $g^{-1}$ moved across. So "$x$ is fixed by every element of the group" and "$x$ commutes with every element of the group" are one condition, and a question about the centre has become a question about the fixed points of an action.

Take the group $D_4$ of the eight symmetries of a square, with $r$ a quarter turn and $s$ a reflection, so that $r^4 = s^2 = e$ and $s r s^{-1} = r^{-1}$. Its elements are $r^i$ and $r^i s$ for $0 \le i \le 3$.

::check check-01

Two rows of the table have an orbit of one point: those of $e$ and $r^2$. They are the fixed points of the action, so $Z(D_4) = \lbrace e, r^2 \rbrace$. Each of the other orbits has two points, and $2$ is the prime of which the order $8$ is a power.

The translation we have just made, from a fixed point to a property of an element, is a step that will be taken again with other sets, and it has a name.

::atom tech.interpret-the-fixed-points

Only the middle clause concerns us here: an element fixed under conjugation by the whole group is central.

## 2. The theorem

::atom grp.pgroups.centre-nontrivial

The second part of the statement says that no hypothesis can be dropped. Section 5 takes that up. For the moment, be sure of what the hypotheses ask.

::check check-02

The cyclic group of order $6$ shows that the theorem gives a sufficient condition and not a necessary one: its centre is the whole group, and the theorem has nothing to say about it.

Now the proof. Let $G$ have order $p^n$ with $n \ge 1$, acting on itself by conjugation. The set acted on has $p^n$ points, a multiple of $p$. The congruence then says that the number of fixed points is a multiple of $p$, and a multiple of $p$ may be $0$. That is not an idle worry. Let the same group act on itself by left multiplication, $g \cdot x = gx$. The set again has $p^n$ points, and no point is fixed: if $gx = x$ then $g = e$, and $G$ has elements other than $e$. So the size of the set alone decides nothing. What decides the matter is that for conjugation one fixed point is known before any counting is done, namely $e$, since $g e g^{-1} = e$ for every $g$. You have seen what the congruence gives in that situation.

::atom grp.actions.fixed-point-exists

::check check-03

Part 2 is the reading we need: $p$ divides the size of the set, one fixed point is known, so there are at least $p$.

::atom grp.pgroups.centre-nontrivial.proof-fixed-points-of-conjugation

With the convention we fixed at the start, step 1 needs no theorem: the order is $p^n$ by definition, and $n \ge 1$ because $G$ is not trivial. The theorem that step 1 names is for a reader who starts from the elements: for a finite group, to have order a power of $p$ is the same as to have every element of order a power of $p$. Nothing in sections 1 to 4 depends on it.

Steps 2 and 3 set up the action and say what its fixed points are. Step 1 records the order, and step 4 is where the order is used: the congruence asks for a group whose order is a power of $p$, and its conclusion is a divisibility because $p$ divides the size of the set. Step 5 brings in the fixed point known beforehand. The counting is quoted and not done. What is particular to conjugation is the action itself, the sentence that says what a fixed point is, and the remark that $e$ is one.

The second remark after the proof deserves a moment. The congruence used in step 4 must have been proved without the help of this theorem, or the argument would run in a circle. It can be: [[grp.actions.fixed-point-congruence.proof-orbit-sizes-are-powers-of-p]] uses the sizes of orbits and nothing about a centre. The warning is needed because the congruence has another proof, [[grp.actions.fixed-point-congruence.proof-one-central-step-at-a-time]], which begins by taking a central element from the theorem we have just proved.

::check check-04

The theorem says that $p$ divides $|Z(G)|$, and it says no more about the size of the centre than that. In $D_4$ the centre has $2$ elements, the least the theorem allows for $p = 2$. In an abelian group of order $4$ it has $4$.

## 3. The same count with the class sizes in view

The congruence was applied in step 4 as a finished result, and the orbits of the action were never looked at. For conjugation the orbits have a name, the conjugacy classes, and the sum of their sizes is an equation you can state.

::atom grp.actions.class-equation

Before reading a proof from it, look at two groups whose orders are powers of a prime. The first you have just worked with.

::atom grp.pgroups.pair-dihedral-and-heisenberg

The last paragraph of the example is already an argument for the theorem. Written out with every step in its place, it is this.

::atom grp.pgroups.centre-nontrivial.proof-class-equation

::check check-05

We now have two proofs. It is natural to ask whether we have two reasons.

::atom grp.pgroups.centre-nontrivial.proof-fixed-points-of-conjugation.comparison

So there is one reason. The proof of the congruence divides the set into orbits and discards, modulo $p$, every orbit with more than one point. The proof by the class equation does the same division for the one action in hand and writes the orbits down. The terms of one proof translate into the terms of the other.

::check check-06

The second part of the comparison says what is gained by leaving the count in view: the sizes of the classes are known, and not only their sum modulo $p$. The second group of the pair shows how much can then be said, for every prime at once.

::atom grp.pgroups.eg-heisenberg-class-equation

In $H_p$ the centre has exactly $p$ elements. So for every prime $p$ there is a group of order $p^3$ whose centre is as small as the theorem permits.

## 4. A normal subgroup in place of the group

The proof in section 2 used three things about the set $G$: that conjugation by an element of $G$ carries the set into itself, that the set has a number of points divisible by $p$, and that $e$ is one of its points. A subset of $G$ with those three properties would serve as well. A normal subgroup $N \ne \lbrace e \rbrace$ is such a subset. Conjugation carries it into itself because that is what normal means. Its order divides $p^n$ by Lagrange's theorem and is not $1$, so it is divisible by $p$. And it contains $e$. The fixed points are now the central elements that lie in $N$.

::atom grp.pgroups.normal-meets-centre

::atom grp.pgroups.normal-meets-centre.proof-fixed-points-of-conjugation

The group that acts is still $G$, and only the set has changed. When $N = G$ the statement is the theorem of section 2. This theorem also has a proof with the class sizes in view, [[grp.pgroups.normal-meets-centre.proof-union-of-classes]], which counts $N$ class by class.

::atom tech.count-fixed-points-mod-p.eg-normal-subgroup-meets-centre

::check check-07

The subgroup $\lbrace e, s \rbrace$ of $D_4$ has order $2$ and contains $e$, and it meets the centre $\lbrace e, r^2 \rbrace$ only in $e$. This does not contradict the theorem, because the subgroup is not normal: $r s r^{-1} = r^2 s$, which is not in it. Of the three properties listed at the head of this section it has the second and the third and lacks the first. Conjugation does not carry the set into itself, so there is no action of $D_4$ on it by conjugation and nothing to count. The hypothesis that $N$ is normal cannot be dropped.

One consequence is worth drawing. Let $N$ be a normal subgroup of order $p$ in a finite $p$-group $G$. The theorem gives at least $p$ elements in $N \cap Z(G)$, and $N$ has only $p$ elements. So $N \cap Z(G) = N$: every element of $N$ is central.

## 5. Where the theorem stops

The statement in section 2 listed three hypotheses and said that none can be dropped. We take them in turn.

*The group is not trivial.* The trivial group has order $p^0$ for every prime $p$, and its centre has one element. This is the case $n = 0$, in which $p$ does not divide the size of the set.

*The order is a power of one prime.* The opening of this development used $S_3$. Here it is with a second group.

::atom grp.pgroups.eg-two-primes-centreless

It may seem that the proof by the class equation needs less than it assumes: only that each class with more than one element has a size divisible by a prime. That is not enough.

::atom grp.pgroups.false-prime-power-class-sizes

::atom grp.pgroups.false-prime-power-class-sizes.witness

::check check-08

For each prime dividing the order of $S_3$ or of $A_4$, some class with more than one element has a size which that prime does not divide. Reduction modulo the prime does not remove that class, and the sum no longer isolates $|Z(G)|$. The last sentence of the witness says what would be enough: one prime that divides the order of the group and the size of every class with more than one element. An order that is a power of $p$ supplies that prime for a reason that requires no knowledge of the classes.

*The group is finite.* Here the convention we began with has to be widened, because an infinite group has no order to be a power of $p$. The definition of a $p$-group has a second formulation, which speaks of elements and makes sense for any group.

::atom grp.pgroups.p-group

For a finite group the theorem of section 2 holds under either formulation, since the two agree. That they agree is the theorem named in step 1 of both proofs, and it is quoted here, not proved: from the order to the elements it is Lagrange's theorem, and the other direction takes more. For an infinite group only the element-wise formulation is available.

::atom grp.pgroups.false-infinite-p-group-has-centre

::atom grp.pgroups.false-infinite-p-group-has-centre.witness

::check check-09

So the action is still there, and its fixed points are still the central elements. What is lost is the count. The congruence is a statement about a finite set, and for $W$ the set acted on is infinite. An infinite $p$-group may have a trivial centre. It need not: the group $A$ from which $W$ was built is an infinite $p$-group ([[grp.pgroups.eg-infinite-p-groups]]), and it is abelian, so it is its own centre.

## 6. What was known beforehand

Look back at how the congruence $|\operatorname{Fix}_G(X)| \equiv |X| \pmod p$ was used. Both of its sides were in play, and they played different parts. The size of the set was known to be a multiple of $p$: it is $p^n$ with $n \ge 1$ in section 2, and the order of $N$, a power of $p$ greater than $1$, in section 4. Of the fixed points, one was known. The congruence turned one known fixed point into at least $p$. In each case the group and the set were given by the problem, and the only work was to say what a fixed point is.

The congruence can be read in other ways, according to which of its two sides is known beforehand. [[grp.actions.fixed-point-counts-compared]] sets seven arguments side by side, each with its group, its set and its reading. Its first two rows are the two proofs by fixed points in this development.

## Work

The first problem is practice with class equations of groups of order a power of $2$. The second asks you to assemble the proof of section 2 from its sentences, among which two do not belong. In the third the set acted on is changed once more; its parts (b) and (c) recover the theorems of sections 2 and 4.

::problem x.grp.pgroups.centre.01

::problem x.grp.pgroups.centre.11

::problem x.grp.pgroups.centre.09
