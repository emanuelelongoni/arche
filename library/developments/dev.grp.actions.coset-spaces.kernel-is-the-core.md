---
id: dev.grp.actions.coset-spaces.kernel-is-the-core
title: What does the action on cosets forget?
status: draft
commission: the entry "kernel" in docs/vision/maps/coset-actions.md (inquiry "coset actions", issue 583, the spine)
checks: dev.grp.actions.coset-spaces.kernel-is-the-core/checks/
purpose: >-
  For a reader who knows the action of a group on the left cosets of a subgroup and the
  stabilisers of its points: which elements of the group move no coset. They are the elements
  lying in every conjugate of the subgroup, and they form its core, the largest normal subgroup
  of the group inside it. The reader finds the core twice, once by intersecting stabilisers and
  once without computing any stabiliser but one, and then reads the two ends: a normal subgroup
  is its own core, and the trivial subgroup gives Cayley's theorem. Between the ends, the group
  modulo the core acts faithfully, and a faithful transitive action on a given number of points
  is the same thing as a subgroup of that index with trivial core.
assumes:
  - {atom: grp.actions.coset-action, capability: read}
  - {atom: grp.actions.pair-cosets-of-s3-and-d4, capability: read}
  - {atom: grp.actions.eg-dihedral-on-vertices, capability: read}
  - {atom: grp.actions.action, capability: read}
  - {atom: grp.actions.stabiliser, capability: read}
  - {atom: grp.actions.transitive-action, capability: read}
  - {atom: grp.actions.stabilisers-conjugate, capability: state}
  - {atom: grp.actions.transitive-is-coset-action, capability: state}
  - {atom: grp.actions.orbits-partition, capability: state}
  - {atom: grp.actions.orbit-stabiliser-index, capability: state}
  - {atom: grp.cosets.coset-space, capability: read}
  - {atom: grp.cosets.conjugate-subgroup, capability: read}
  - {atom: grp.cosets.conjugation-respects-meets-and-joins, capability: state}
  - {atom: grp.cosets.normal-subgroup, capability: apply}
  - {atom: grp.cosets.quotient-group, capability: state}
  - {atom: grp.cosets.lagrange, capability: apply}
  - {atom: grp.homs.homomorphism, capability: read}
  - {atom: grp.homs.kernel-normal, capability: state}
  - {atom: grp.homs.kernel-image-subgroups, capability: state}
  - {atom: grp.foundations.intersection-of-subgroups, capability: state}
  - {atom: grp.foundations.translations-are-bijections, capability: state}
  - {atom: grp.permutations.sym-depends-only-on-cardinality, capability: state}
  - {atom: grp.permutations.conjugation-relabels, capability: apply}
---

You know how a group acts on the cosets of one of its subgroups. Let $H$ be a subgroup of a group $G$. An element $a$ of $G$ moves the left coset $xH$ to the left coset $axH$, and what is known about this rule is the following.

::atom grp.actions.left-coset-action-transitive

The last sentence of that statement names a conclusion it leaves out, and that conclusion is our subject. To say what the question is, we need to look at an action from the side of the group.

::atom grp.actions.permutation-representation

So the action on cosets is a homomorphism from $G$ to the group of permutations of the set $G/H$. It is a picture of $G$, drawn on as many points as $H$ has cosets, and a picture may show less than the thing itself. The second part of the definition says exactly how much less: two elements of $G$ are drawn as the same permutation when they differ by an element of the kernel $K$, and never otherwise. The kernel is what the picture forgets. Our question is which elements of $G$ lie in the kernel of the action on $G/H$: which elements move no coset.

Three small cases will be with us throughout. Permutations are composed from right to left, so that $(1\,3)(1\,2) = (1\,2\,3)$.

In $S_3$ let $H = \lbrace e, (1\,2) \rbrace$. It has three left cosets:

$$H = \lbrace e, (1\,2) \rbrace, \qquad (1\,3)H = \lbrace (1\,3), (1\,2\,3) \rbrace, \qquad (2\,3)H = \lbrace (2\,3), (1\,3\,2) \rbrace .$$

In the group $D_4$ of the eight symmetries of a square, with the corners numbered $1, 2, 3, 4$ in order and each symmetry written as a permutation of the corners, let $r = (1\,2\,3\,4)$ be a quarter turn and $s = (2\,4)$ the reflection that fixes the corners $1$ and $3$. Every element of $D_4$ is $r^i$ or $r^i s$ for some $i$ among $0, 1, 2, 3$ (`grp.actions.eg-dihedral-on-vertices`, which describes the symmetries of any regular polygon in this way). We shall use two subgroups of order $2$ in it, $\lbrace e, s \rbrace$ and $\lbrace e, r^2 \rbrace$, where $r^2 = (1\,3)(2\,4)$ is the half turn. Each has four cosets.

::check check-01

One answer suggests itself at once, and it is as well to have it out of the way.

::atom grp.actions.false-kernel-of-coset-action-is-h

::atom grp.actions.false-kernel-of-coset-action-is-h.witness

The witness refers to an example in which the coset $aH$ of our first case is labelled by the point $a(3)$; the count you have just made shows the same thing without the labels, since only $e$ fixed all three cosets. The elements of $H$ do fix one point, the coset $H$, and that is all that being in $H$ gives. The witness also says, in passing, what the kernel is. We shall now find it for ourselves.

## 1. Intersecting the stabilisers

An element is in the kernel when it fixes every point, and the elements fixing one point are the stabiliser of that point. For any action whatever, this gives the kernel as an intersection.

::atom grp.actions.kernel-is-intersection-of-stabilisers

::atom grp.actions.kernel-is-intersection-of-stabilisers.proof-unwind-the-definitions

A second proof of the same statement, `grp.actions.kernel-is-intersection-of-stabilisers.proof-conjugate-directly`, obtains the normality by conjugating an element of the kernel and makes no use of the homomorphism.

For the action on $G/H$ the stabilisers are known. The points are the cosets $aH$, and by item (d) of the statement we began with, the stabiliser of $aH$ is $aHa^{-1}$. So the kernel of the action on $G/H$ is

$$\bigcap_{a \in G} aHa^{-1} ,$$

the set of elements that lie in every conjugate of $H$. An element $h$ of $H$ fixes the coset $aH$ exactly when it lies in $aHa^{-1}$. In our first case the conjugates of $H$ by $(1\,3)$ and by $(2\,3)$ are $\lbrace e, (2\,3) \rbrace$ and $\lbrace e, (1\,3) \rbrace$, and $(1\,2)$ lies in neither: it fixed the coset $H$ alone.

The intersection of all the conjugates of a subgroup can be formed whether or not anything is acting, and it has a name of its own.

::atom grp.cosets.core

The second part is a theorem about subgroups, and it is proved without any action.

::atom grp.cosets.core.proof-conjugate-family

Putting the pieces together, we have the answer to our question.

::atom grp.actions.kernel-of-left-coset-action

All three parts are now proved. For the first, the kernel is the intersection of the stabilisers, the stabilisers are the conjugates $aHa^{-1}$, their intersection is the core by definition, and the core is the largest normal subgroup of $G$ inside $H$ by the theorem just shown. For the second, the action is faithful exactly when its kernel is $\lbrace e \rbrace$. If the kernel is $\lbrace e \rbrace$, then every normal subgroup of $G$ inside $H$, being contained in the kernel, is $\lbrace e \rbrace$. In the other direction, the kernel is itself a normal subgroup of $G$ inside $H$, so if $\lbrace e \rbrace$ is the only one, the kernel is $\lbrace e \rbrace$. For the third, if $H$ is normal then $aHa^{-1} = H$ for every $a \in G$, so every term of the intersection is $H$ and the intersection is $H$. This route, from the stabilisers to their intersection, is the one taken in the last two steps of `grp.actions.coset-action.proof-well-defined-then-axioms`, the proof that constructs the action and reads off its properties in turn.

::check check-02

In these five cases the kernel was either trivial or the whole of $H$. It can lie strictly between. Let $D_6$ be the group of the twelve symmetries of a regular hexagon, with the corners numbered $1$ to $6$ in order and each symmetry written as a permutation of the corners; let $r = (1\,2\,3\,4\,5\,6)$ be a turn through a sixth of a circle and $s = (2\,6)(3\,5)$ the reflection that fixes the corners $1$ and $4$. Every element of $D_6$ is $r^i$ or $r^i s$ for some $i$ among $0, \dots, 5$. The half turn is $r^3 = (1\,4)(2\,5)(3\,6)$. Conjugating a permutation by $a$ applies $a$ to each letter of its cycles (`grp.permutations.conjugation-relabels`), so $s r^3 s^{-1} = (1\,4)(6\,3)(5\,2) = r^3$; and $r^3$ commutes with $r$, being a power of it. So $r^3$ commutes with every $r^i$ and every $r^i s$, that is, with every element of $D_6$. Put

$$H = \lbrace e,\ r^3,\ s,\ r^3 s \rbrace , \qquad r^3 s = (1\,4)(2\,3)(5\,6) .$$

This is a subgroup: $r^3$ and $s$ have order $2$ and commute, so the four elements are closed under products and inverses. It has order $4$ and so index $3$. The subgroup $\lbrace e, r^3 \rbrace$ is normal in $D_6$, since $a r^3 a^{-1} = r^3$ for every $a$, and it lies in $H$; so it lies in the core of $H$. On the other hand $r s r^{-1} = (3\,1)(4\,6)$ and $r (r^3 s) r^{-1} = (2\,5)(3\,4)(6\,1)$, so that

$$rHr^{-1} = \lbrace e,\ r^3,\ (1\,3)(4\,6),\ (1\,6)(2\,5)(3\,4) \rbrace , \qquad H \cap rHr^{-1} = \lbrace e, r^3 \rbrace ,$$

and the core, which lies in both $H$ and $rHr^{-1}$, has at most these two elements. So $\operatorname{core}_{D_6}(H) = \lbrace e, r^3 \rbrace$. The action of $D_6$ on the three cosets of $H$ forgets the half turn and nothing else: two symmetries move the three cosets in the same way exactly when they are equal or differ by the half turn.

## 2. The same answer without the stabilisers

The route of section 1 needed the stabiliser of every coset, and then the theorem on the core to say what their intersection is. But the answer, as it stands in the first part of the theorem, can be said without a single conjugate: the kernel is the largest normal subgroup of $G$ inside $H$. A statement that mentions no conjugates ought to have a proof that computes none. Here is one. It uses the stabiliser of one point only, the coset $H$ itself.

::atom grp.actions.coset-action.proof-kernel-is-largest-normal-subgroup-inside

Steps 1 to 3 do not mention the core. They show that the kernel is a normal subgroup of $G$ inside $H$ which contains every other one, and only Step 4 gives it the name it already had. Step 5 then draws the second and third parts of the theorem from those three steps, where section 1 drew them from the intersection.

::check check-03

::check check-10

The two routes are compared in the following note, which was written for the theorem that also constructs the action. Its first paragraph is about that construction and about two proofs of it which are not shown here. The "direct check" of its second paragraph is the route of our section 1.

::atom grp.actions.coset-action.proof-kernel-is-largest-normal-subgroup-inside.comparison

The remark at the end of its second paragraph deserves to be spelt out. Section 1, before it called on the theorem about the core, had shown that the kernel is the intersection of the conjugates of $H$. Steps 1 to 3 of the second proof show that the kernel is the largest normal subgroup of $G$ inside $H$, and they do not use that theorem either. So the two together prove that the intersection of the conjugates of $H$ is the largest normal subgroup of $G$ inside $H$. That is the theorem about the core, obtained from the action. We shall come back to the last paragraph of the note in section 4.

## 3. The two ends

The core of $H$ contains $\lbrace e \rbrace$ and is contained in $H$. We have seen it at each end and, in the hexagon, strictly between. Each end is worth reading by itself.

### When nothing is lost but $H$

The false claim with which we began was that the kernel is $H$. The third part of the theorem says that the claim is true of a normal subgroup. It is true of no other, and there is more than one way to see from the action that a subgroup is normal.

::atom grp.actions.normality-on-the-coset-space

::atom grp.actions.normality-on-the-coset-space.proof-once-round-the-four-conditions

Since the kernel of the action is the core of $H$, the equivalence of (a) and (c) says that $\operatorname{core}_G(H) = H$ exactly when $H$ is normal in $G$. Condition (b) is the step that failed in the false claim: the elements of $H$ all fix the coset $H$, and they all fix every other coset only when $H$ is normal. Condition (d) says the same of the stabilisers: in general they are the different conjugates of $H$, and they are one subgroup exactly when $H$ is normal.

::check check-04

The second part of the statement says what the action is at this end. When $H$ is normal, the set $G/H$ is a group, and an element $g$ moves the cosets as multiplication by the single element $gH$ of that group does. Two elements of $G$ move the cosets in the same way exactly when they lie in the same coset of $H$, as the definition of the kernel of an action says they must when the kernel is $H$.

### When nothing is lost at all

At the other end is the trivial subgroup. Let $H = \lbrace e \rbrace$. The left coset $a \lbrace e \rbrace$ is the set $\lbrace a \rbrace$ with one element, so the points of $G / \lbrace e \rbrace$ are the elements of $G$, each inside a pair of braces, and the action is $g \cdot \lbrace a \rbrace = \lbrace ga \rbrace$. The core of $\lbrace e \rbrace$ is contained in $\lbrace e \rbrace$, so by the theorem of section 1 the kernel of this action is $\lbrace e \rbrace$: the action is faithful. Nothing was assumed about $G$; it may be infinite.

Now remove the braces. An element $g$ sends $\lbrace a \rbrace$ to $\lbrace ga \rbrace$, so, written on the elements of $G$ themselves, the permutation by which $g$ acts is $a \mapsto ga$. These permutations have a name.

::atom grp.permutations.regular-representation

So $\lambda(g)$ is the permutation by which $g$ acts on the cosets of the trivial subgroup, written without the braces. The map $\lambda$ respects products because the action does: $(gh) \cdot \lbrace a \rbrace = g \cdot (h \cdot \lbrace a \rbrace)$ says $(gh)a = g(ha)$ for every $a$, which is $\lambda(gh) = \lambda(g)\lambda(h)$. It is injective because the action is faithful: if $\lambda(g) = \lambda(h)$ then $ga = ha$ for every $a \in G$, so $g$ and $h$ move every coset $\lbrace a \rbrace$ in the same way, and $g = h$. That is the first assertion of a theorem with a name.

::atom grp.permutations.cayley

The theorem is usually proved without any mention of cosets, as follows.

::atom grp.permutations.cayley.proof-left-multiplication

It is instructive to set this proof beside the second proof of section 2 with $H = \lbrace e \rbrace$. Steps 1 and 2 of the proof just shown verify that left multiplication gives permutations and that $\lambda$ respects products. For a general subgroup these facts are item (b) of the statement we began with, and item (a), that the rule is well defined, has to come before them; for the trivial subgroup item (a) has nothing to check, since a coset with one element has one name. Step 3 is Step 2 of the earlier proof in another form: an element of the kernel fixes the coset $H$, so it lies in the stabiliser of that coset, which is $H$. Here the coset $H$ is the point $e$, and an element $g$ that fixes it has $ge = e$, so $g = e$. With $H$ trivial there is nothing more to do, because a kernel inside $\lbrace e \rbrace$ is $\lbrace e \rbrace$. Steps 3 and 4 of the earlier proof, which find how much of $H$ the kernel contains, have no work left.

::check check-05

Cayley's theorem pictures a group of order $n$ on $n$ points. It does not say that fewer will not do.

::atom grp.permutations.false-cayley-degree-is-least

::atom grp.permutations.false-cayley-degree-is-least.witness

Our first case shows the same thing. The action of $S_3$ on the three cosets of $\lbrace e, (1\,2) \rbrace$ is faithful, so its permutation representation is an injective homomorphism from $S_3$ into the group of permutations of a set of three points, where Cayley's theorem uses six. What made it faithful was not that the subgroup is trivial but that its core is.

## 4. Between the ends

### What is left of the group

An action with kernel $K$ cannot tell two elements of one coset of $K$ apart. One would expect it, then, to be an action of the cosets of $K$, and to forget nothing about them. The following holds for every action, not only for actions on cosets.

::atom grp.actions.quotient-acts-faithfully

::atom grp.actions.quotient-acts-faithfully.proof-let-the-quotient-act

Another proof, `grp.actions.quotient-acts-faithfully.proof-first-isomorphism`, obtains the same statement from the first isomorphism theorem. The one shown does not need that theorem.

For the action on $G/H$ the kernel is $\operatorname{core}_G(H)$. So the group $G / \operatorname{core}_G(H)$ acts faithfully on the cosets of $H$, and the permutations of the cosets that the elements of $G$ produce are as many as the cosets of the core, since $gK \mapsto \rho(g)$ is injective and has the same image as $\rho$. In the hexagon the core has order $2$, so the twelve symmetries produce $[D_6 : \lbrace e, r^3 \rbrace] = 6$ permutations of the three cosets of $H$. There are only $3! = 6$ permutations of three things, so every one of them is produced.

::check check-06

When $H$ has finite index $n$, the second part of the statement applies to the action on the $n$ cosets of $H$: the core of $H$ has finite index in $G$, and that index divides $n!$. This holds even if $G$ is infinite.

### Any transitive action

The note of section 2 ended by saying what generalises: in a transitive action, the kernel is the largest normal subgroup inside a single point stabiliser. Here is that statement in full, with what remains of it when the action is not transitive.

::atom grp.actions.kernel-of-transitive-action

::atom grp.actions.kernel-of-transitive-action.proof-conjugate-one-stabiliser-round-the-orbit

When the set is $G/H$ and the point $x$ is the coset $H$, whose stabiliser is $H$, the first part is the theorem of section 1 again. The proof shown does not use that theorem: it goes through the stabilisers, as section 1 did, with the points of an orbit in place of the cosets.

The second part says what remains true when the action is not transitive, and Step 6 shows that one point may then not be enough. The kernel must fix the points of every orbit, and the core of the stabiliser of $x$ is the set of elements fixing the points of the orbit of $x$, as Step 2 shows.

::check check-07

::check check-08

### Counting the points

We can now say on how many points a group can be pictured without loss, if the picture is to be transitive.

::atom grp.actions.faithful-transitive-iff-trivial-core

::atom grp.actions.faithful-transitive-iff-trivial-core.proof-points-to-stabilisers-subgroups-to-cosets

The first part turns a question about actions into a question about subgroups. To find the faithful transitive actions of $G$ on $n$ points, one looks for the subgroups of index $n$ and asks of each whether it contains a normal subgroup of $G$ other than $\lbrace e \rbrace$. For a finite group, Cayley's theorem is the answer that is always available, the trivial subgroup; for $S_3$ a subgroup of order $2$ does better. The example of $C_6$ in the third part shows that the first part alone does not give the least number of points on which a group acts faithfully: for that, actions with several orbits must be allowed, and they are governed by several subgroups at once.

::check check-09

## Work

The first problem asks you to find the error in an argument for the false claim of the opening. The second tests the theorem of section 1 and the conditions of section 3 against four statements. In the third, the proof of Cayley's theorem is to be put in order, with two lines that do not belong.

The printed solutions of the first two cite, for the kernel, part 5 of the theorem on the action on left cosets, `grp.actions.coset-action`; that part is the theorem of section 1. Where the solution of the second says "Case 1 of the pair" and "the pair lists the three cosets", it means the example of $S_3$ and $\lbrace e, (1\,2) \rbrace$, our first case.

::problem x.grp.actions.actions-on-cosets.05

::problem x.grp.actions.actions-on-cosets.02

::problem x.grp.permutations.cayley.09
