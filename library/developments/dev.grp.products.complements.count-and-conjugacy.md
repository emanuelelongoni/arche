---
id: dev.grp.products.complements.count-and-conjugacy
title: How many copies of the quotient are there, and when are they conjugate?
status: draft
commission: the entry "count" in docs/vision/maps/complements.md (inquiry "complements", issue 584, the spine)
checks: dev.grp.products.complements.count-and-conjugacy/checks/
proof_structure: dev.grp.products.complements.count-and-conjugacy/proof-structure.yaml
purpose: >-
  For a reader who knows that a complement of a normal subgroup N is the image of a homomorphic
  section of G → G/N, and who has one complement in hand: what the others are and how they are
  related to it. All complements are isomorphic and a conjugate of a complement is a complement,
  but two complements need not be conjugate. With one complement H fixed, any other meets the
  coset Nh in one point d(h)h, and the function d is a crossed homomorphism; this is a bijection.
  Conjugating by an element of N changes d by an explicit formula, which for abelian N is
  multiplication by a principal crossed homomorphism, and the class of H has [N : C_N(H)] members.
  Four groups are counted this way, the count is seen to be the number of crossed homomorphisms and
  not the number of classes, and for abelian N the complements are found to form a torsor, so that
  the bijection depends on the complement chosen first.
assumes:
  - {atom: grp.products.split-iff-section, capability: reconstruct}
  - {atom: grp.products.complement, capability: state}
  - {atom: grp.products.section-of-quotient-map, capability: state}
  - {atom: grp.products.complement-is-transversal-subgroup, capability: apply}
  - {atom: grp.products.internal-semidirect-product, capability: apply}
  - {atom: grp.products.semidirect-unique-factorisation, capability: apply}
  - {atom: grp.products.semidirect-finite-criterion, capability: apply}
  - {atom: grp.cosets.coset-equality, capability: apply}
  - {atom: grp.homs.first-isomorphism, capability: apply}
  - {atom: grp.cosets.normaliser, capability: read}
  - {atom: grp.cosets.centraliser, capability: read}
  - {atom: grp.homs.conjugation-automorphism, capability: read}
  - {atom: grp.permutations.conjugacy-is-cycle-type, capability: read}
  - {atom: grp.actions.torsor, capability: read}
  - {atom: grp.actions.torsor-choice-of-origin, capability: read}
  - {atom: grp.actions.sections-of-a-family-of-torsors, capability: read}
---

Let $N$ be a normal subgroup of a group $G$. A complement of $N$ is a subgroup $H$ with $NH = G$ and $N \cap H = \lbrace e \rbrace$ ([[grp.products.complement]]). You know two other ways of saying this. A subgroup is a complement of $N$ exactly when it contains exactly one element of each coset of $N$ ([[grp.products.complement-is-transversal-subgroup]]). And the complements of $N$ are the images of the homomorphic sections of the projection $\pi : G \to G/N$, each complement being the image of exactly one of them ([[grp.products.split-iff-section]]). In each form, a complement is a copy of the quotient $G/N$ placed inside $G$.

None of these says that there is only one such copy. In $S_3$, each of the three transpositions generates a subgroup of order $2$ that meets $A_3$ only in $e$, and $3 \cdot 2 = 6$, so each of the three subgroups is a complement of $A_3$ ([[grp.products.semidirect-finite-criterion]]). In the group $V_4 = \lbrace e, a, b, ab \rbrace$, in which every element other than $e$ has order $2$, the subgroup $\langle a \rangle$ has the complements $\langle b \rangle$ and $\langle ab \rangle$ for the same reason. So a normal subgroup that has a complement may have several, and three questions follow. Given one complement, how are the others found? How many are there? And how are two of them related?

The reader who has studied torsors already holds a first answer, for sections that are not asked to be homomorphisms. The projection $\pi$, with $N$ acting on $G$ by left multiplication, is a family of $N$-torsors ([[grp.products.eg-quotient-map-as-family-of-torsors]]), and once one section $s$ of such a family is chosen, the sections are the maps $x \mapsto c(x)\, s(x)$, one for each function $c : G/N \to N$ ([[grp.actions.sections-of-a-family-of-torsors]]). Two sections differ by a function into $N$, and every function occurs. The question of this development is what is left of that sentence when both sections are homomorphisms. Nothing below depends on having met it: the comparison of two complements is made directly in section 2.

## 1. What all the copies have in common

::atom grp.products.complements-are-isomorphic

The first part repeats something known. The second and third are new, and they point in two directions. The second gives a way of making complements out of one complement: conjugate it. The third says how far that way can lead: conjugating by all of $G$ produces nothing that conjugating by $N$ does not.

::atom grp.products.complements-are-isomorphic.proof-conjugate-by-the-n-part

::check check-01

Five conjugating elements gave two subgroups. That is what the third part says must happen when two elements have the same factor in $N$, as $r$ and $rs$ do. It also happened for elements whose factors in $N$ are different: $r$ and $r^3 s$ gave the same subgroup. So the conjugates of $H$ are the subgroups $nHn^{-1}$ with $n \in N$, but different $n$ may give the same one; how many different ones there are is taken up in section 4.

Conjugation makes complements from a complement. Does it make all of them?

::atom grp.products.false-complements-conjugate

The group $V_4$ already refutes the claim. It is abelian, so $gHg^{-1} = H$ for every subgroup $H$ and every $g$: a subgroup is conjugate only to itself. But $\langle b \rangle$ and $\langle ab \rangle$ are two different complements of $\langle a \rangle$. They are isomorphic, as the theorem requires, and they are not conjugate. The catalogue's own account of this witness has a second half, which says where an attempted proof of the claim breaks; it uses a word we have not yet needed, and we show it at the end of section 3.

So conjugation does not always reach every complement, and something else is needed to find them all.

## 2. A second complement, measured against the first

Fix a complement $H$ of $N$, and let $K$ be any complement of $N$. We have nothing to compare the two with except the cosets of $N$, so we use them. The subgroup $H$ contains exactly one element of each coset of $N$; so each coset of $N$ is $Nh$ for exactly one $h \in H$. The subgroup $K$ also contains exactly one element of each coset. The element of $K$ in the coset $Nh$ is $mh$ for exactly one $m \in N$, and we put $d(h) = m$. So $K$ determines a function $d : H \to N$, and

$$K = \lbrace d(h)\, h : h \in H \rbrace .$$

The complement $H$ itself gives the function with constant value $e$. In $V_4$, with $H = \langle b \rangle$ and $K = \langle ab \rangle$, the function is $d(e) = e$, $d(b) = a$.

Which functions can arise? So far we have used only that $K$ meets each coset once. It is also closed under multiplication. Take two of its elements and multiply them, moving $h$ to the right past $d(k)$:

$$\bigl(d(h)\, h\bigr)\bigl(d(k)\, k\bigr) = d(h)\, \bigl(h\, d(k)\, h^{-1}\bigr)\, hk .$$

Since $N$ is normal, $h\, d(k)\, h^{-1}$ lies in $N$, so the product lies in the coset $N hk$. It also lies in $K$, and $K$ has only one element in that coset, namely $d(hk)\, hk$. Therefore

$$d(hk) = d(h)\, \bigl(h\, d(k)\, h^{-1}\bigr) \qquad \text{for all } h, k \in H .$$

Without the conjugation by $h$ this would say that $d$ is a homomorphism. With it, the rule involves the way $H$ acts on $N$: for each $h \in H$ the map $\varphi_h : n \mapsto hnh^{-1}$ is an automorphism of $N$, and $h \mapsto \varphi_h$ is a homomorphism $H \to \operatorname{Aut}(N)$ ([[grp.products.internal-semidirect-product]]). A function obeying a rule of this shape has a name, and the definition is made for any action, not only for conjugation.

::atom grp.products.crossed-homomorphism

::check check-02

In the two rows with the trivial action, the crossed homomorphisms are the homomorphisms and the only principal one is trivial, as the definition says of every trivial action. In the other two rows every one of the functions with $d(e) = e$ is crossed, and the principal ones are all of them for $C_5$ and half of them for $C_6$.

We have shown that every complement $K$ gives a crossed homomorphism $d$ with $K = \lbrace d(h)h \rbrace$. The theorem says that this is the whole story, and then says what conjugation does.

::atom grp.products.complements-and-crossed-homomorphisms

The first two parts answer the first two of our questions. The complements of $N$ are found from $H$ by solving the crossed rule, and there are exactly as many of them as there are crossed homomorphisms $H \to N$. The third part brings conjugation back: conjugating $H_d$ by $n \in N$ changes $d$ in a way that can be written down, and the conjugates of $H$ itself are the complements $H_{\delta_n}$ of the principal crossed homomorphisms. The fourth part, for abelian $N$, sorts the complements into classes. The fifth says that the same holds in a semidirect product built from an action.

::check check-03

## 3. Two proofs, and what each of them proves

The catalogue holds two proofs here, and they do not prove the same statement. The first takes the point of view of sections. It proves the first two parts of the theorem and nothing about conjugation, and the statement it proves is recorded separately, in a shorter form. In that statement, "$G = N \rtimes H$ internally" means that $H$ is a complement of $N$ in $G$ ([[grp.products.semidirect-decomposition]]).

::atom grp.products.crossed-homomorphisms-parametrise-complements

::atom grp.products.complements-and-crossed-homomorphisms.proof-measure-the-section

Step 3 contains the computation we made in section 2, read for sections instead of subsets. Step 1 is the remark made at the start for sections of any kind. Write $s_H$ for the homomorphic section with image $H$; it sends the coset $hN$ to $h$. Another section $s$ is $x \mapsto c(x)\, s_H(x)$ for one function $c : G/N \to N$, and in the notation of the proof $c(hN) = d(h)$, since $s(hN) = \sigma(h) = d(h)\, h$. So the proof answers the question we began with: when one of two sections is the homomorphic section $s_H$, the other is a homomorphism exactly when the function by which they differ, read as a function on $H$, is a crossed homomorphism.

::check check-04

The second proof works with the subsets $H_d$ themselves. It proves the theorem as stated in section 2, apart from two things that the statement takes by citation: the size of the class of $H$ when $N$ is not abelian, which is proved in section 4, and the last part, which is carried over to external products by the recognition theorem.

::atom grp.products.complements-and-crossed-homomorphisms.proof-one-point-in-each-coset

::atom grp.products.complements-and-crossed-homomorphisms.proof-measure-the-section.comparison

So what the theorem says about conjugation, and about classes when $N$ is abelian, rests on Steps 6 to 9 of the second proof and on nothing in the first.

We can now show the witness for the false claim of section 1 in full.

::atom grp.products.false-complements-conjugate.witness

Its second part is the theorem read in $V_4$. The group is abelian, so $\langle b \rangle$ acts trivially on $\langle a \rangle$. The crossed homomorphisms are then the homomorphisms from $\langle b \rangle$ to $\langle a \rangle$, of which there are two, and by the bijection there are two complements. The only principal crossed homomorphism is the trivial one, so the conjugates of $\langle b \rangle$ by elements of $N$ are $\langle b \rangle$ alone. The complement $\langle ab \rangle$ is $H_d$ for the homomorphism $d$ with $d(b) = a$, which is not principal.

## 4. How large a class is

When $N$ is abelian, the fourth part of the theorem says that each class of complements has $[N : C_N(H)]$ members. The subgroup $C_N(H)$ appeared there as a kernel: it is the set of $n \in N$ whose principal crossed homomorphism is trivial, that is, by the third part, the set of $n \in N$ with $nHn^{-1} = H_{\delta_n} = H$. That description does not mention the group structure of $Z^1(H, N)$, and the count of the class of $H$ does not need it. The next statement finds the conjugates of $H$ with no assumption on $N$.

::atom grp.products.conjugates-of-a-complement

::atom grp.products.conjugates-of-a-complement.proof-normalising-elements-centralise

In the dihedral group of order $8$ of check 1, the conjugates of the complement $\langle s \rangle$ of $\langle r \rangle$ are the subgroups $r^j \langle s \rangle r^{-j} = \langle r^{2j} s \rangle$, and there are two of them, $\langle s \rangle$ and $\langle r^2 s \rangle$. Here $C_N(H)$ consists of the powers $r^j$ with $s r^j s^{-1} = r^j$, that is $r^{-j} = r^j$: they are $e$ and $r^2$, and the index is $4/2 = 2$.

::check check-05

The statement counts the class of the complement $H$ that appears in it. When $N$ is abelian the theorem of section 2 says that every class has that same number of members. When $N$ is not abelian, the statement can still be applied to each complement $K$ in turn, and gives $[N : C_N(K)]$ members for the class of $K$; nothing proved here makes these indices equal for different $K$. The next check is about what the hypothesis that $N$ is abelian is used for.

::check check-06

## 5. Four groups, counted

In each of the four examples that follow, the complements of a normal subgroup are found and sorted into classes. The first is the group of check 1, now with the method of section 2.

::atom grp.products.eg-complements-in-d4

Here $N$ is abelian, and the whole of the theorem applies: four crossed homomorphisms, two of them principal, two classes of two.

::atom grp.products.eg-complements-of-an-in-sn

For $n \ge 4$ the group $A_n$ is not abelian (the $3$-cycles $(1\,2\,3)$ and $(1\,2\,4)$ do not commute), so the part of the theorem on classes does not apply, and the example does not use it: it finds the complements and their classes directly, from the description of conjugacy in $S_n$. The statement of section 4 does apply, and check 5 confirmed its count in three cases. From $n = 6$ on the complements of $A_n$ fall into more than one class, although they are all groups of order $2$.

::atom grp.products.eg-complements-of-klein-in-s4

Here there is one class, and it has $|N| = 4$ members because $C_N(H)$ is trivial.

::atom grp.products.eg-infinite-dihedral-complements

Nothing in the theorem or in the statement of section 4 asks for a finite group, and this example has infinitely many complements in two classes. For $H = \langle \rho_0 \rangle$, the formula $t_m \rho_0 t_m^{-1} = \rho_{2m}$ shows that the translation $t_m$ normalises $H$ only when $m = 0$. So $C_N(H) = \lbrace t_0 \rbrace$, the index $[N : C_N(H)]$ is infinite, and the cosets of $C_N(H)$ in $N$ are the single translations, matched with the conjugates $\langle \rho_{2m} \rangle$ of $H$ as the statement says.

::check check-07

## 6. What the number of complements is, and what it is not

For abelian $N$ the theorem gives two numbers, and they should be kept apart. The complements correspond to the elements of the group $Z^1(H, N)$. The classes of complements correspond to the elements of the quotient group $Z^1(H, N) / B^1(H, N)$. That quotient is the first cohomology group and is written $H^1$; it is defined, in additive notation and under the name of derivations, in [[grp.extensions.derivation]]. Because $H^1$ is the group that carries a name, it is easy to credit it with the wrong count.

::atom grp.extensions.false-h1-counts-complements

::atom grp.extensions.false-h1-counts-complements.witness

The numbers in the witness can be confirmed from what has been proved here. In $S_3$ take $H = \langle (1\,2) \rangle$. There are three complements of $A_3$, so by the bijection $|Z^1(H, A_3)| = 3$. Conjugation by $(1\,2)$ inverts each element of $A_3$, so no element of $A_3$ other than $e$ commutes with $(1\,2)$, and $C_{A_3}(H) = \lbrace e \rbrace$. The homomorphism $n \mapsto \delta_n$ therefore has trivial kernel, and its image $B^1(H, A_3)$ has $3$ elements. So $B^1 = Z^1$, the quotient has one element, and the three complements form one class. The statement the witness cites for the count, [[grp.extensions.complements-and-h1]], is written for an abelian normal subgroup $A$ and a quotient $Q$ in additive notation, and says that there are $|Z^1(Q, A)|$ complements in all, in classes of $|B^1(Q, A)|$ members. In the witness, $A^Q$ denotes the set of elements of $A$ fixed by every element of $Q$; for the action by conjugation, an element is fixed exactly when it commutes with every element of the complement, so $A^Q$ is the subgroup written $C_N(H)$ here.

::check check-08

In two of the lines the numbers agree, and in both the action is trivial: that is the case by which the false claim was tempted.

## 7. No complement comes first

One thing in the theorem of section 2 is not a property of $G$ and $N$. The bijection $d \mapsto H_d$ begins from a complement $H$ that we chose, and it sends the trivial crossed homomorphism to $H$. Had we begun from another complement, the same complements would have received other labels. When $N$ is abelian this can be said exactly, and the statement is one you know from torsors: a set on which a group acts freely and transitively, in which any two points have a difference and no point is marked.

::atom grp.products.eg-homomorphic-sections-form-a-torsor

For any torsor, the choice of a point $x_0$ gives a bijection from the group to the torsor that sends $e$ to $x_0$, and two points give bijections that differ by a translation of the group by the difference of the two points ([[grp.actions.torsor-choice-of-origin]]). The example finds this for complements: once $G/N$ is identified with $H$, the bijection of section 2 is the one that the choice of $H$ gives, and choosing $H' = c \cdot H$ instead multiplies every label by $c^{-1}$: since $d \cdot H' = (dc) \cdot H$, a complement labelled $d$ from $H'$ is labelled $dc$ from $H$. The example also completes the remark from which we started. All the sections of $\pi$ form a torsor for the group of all functions $G/N \to N$; the crossed homomorphisms are a subgroup of that group, and the homomorphic sections are one orbit of that subgroup.

The example assumes that $N$ is abelian, and it uses the assumption to let the quotient $G/N$ act on $N$ without a choice of representatives and to make $Z^1$ a group. For $N$ not abelian, what this development has shown is the bijection from a chosen complement and the count of its conjugates.

::check check-09

## Work

The first problem asks for the step on which the computation of section 2 turns. The second counts homomorphic sections in a group met in section 5. The third continues an example of section 5 to the first cases with two classes. In the fourth the normal subgroup is abelian and the group acts trivially on it. The fifth is an infinite group in which you are to find the complements and their classes yourself.

::problem x.grp.products.complements-and-splitting.17

::problem x.grp.products.complements-and-splitting.04

::problem x.grp.products.complements-and-splitting.07

::problem x.grp.products.complements-and-splitting.13

::problem x.grp.products.complements-and-splitting.16
