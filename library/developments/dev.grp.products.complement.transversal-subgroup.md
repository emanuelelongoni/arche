---
id: dev.grp.products.complement.transversal-subgroup
title: When is a set of coset representatives a subgroup?
status: draft
commission: the entry "copy" in docs/vision/maps/complements.md (inquiry "complements", issue 584, the spine)
checks: dev.grp.products.complement.transversal-subgroup/checks/
purpose: >-
  For a reader who knows the quotient group G/N and its projection: when the quotient can be
  found again inside G, as a subgroup with exactly one element in each coset of N. Two quotients
  of order 2 give the two answers. A complement is defined, and the first theorem says what the
  definition means: NH = G says that every coset meets H, and N ∩ H = {e} that no coset meets it
  twice. Unique factorisation g = nh and the isomorphism of H with G/N follow, and in a finite
  group a count tests a given subgroup. The reader meets three near misses.
assumes:
  - {atom: grp.foundations.subgroup, capability: apply}
  - {atom: grp.foundations.order-of-group, capability: read}
  - {atom: grp.cosets.coset, capability: read}
  - {atom: grp.cosets.coset-equality, capability: apply}
  - {atom: grp.cosets.transversal, capability: recognise}
  - {atom: grp.cosets.transversal-unique-factorisation, capability: apply}
  - {atom: grp.cosets.normal-subgroup, capability: apply}
  - {atom: grp.cosets.index-two-normal, capability: apply}
  - {atom: grp.cosets.product-set, capability: read}
  - {atom: grp.cosets.product-formula, capability: apply}
  - {atom: grp.cosets.lagrange, capability: apply}
  - {atom: grp.cosets.quotient-group, capability: apply}
  - {atom: grp.homs.homomorphism, capability: read}
  - {atom: grp.homs.first-isomorphism, capability: apply}
  - {atom: grp.homs.second-isomorphism, capability: apply}
  - {atom: grp.permutations.alternating-group, capability: read}
  - {atom: grp.zoo.v4, capability: read}
  - {atom: grp.zoo.q8, capability: read}
  - {atom: grp.zoo.dn, capability: read}
---

Let $N$ be a normal subgroup of a group $G$. You know two things about its cosets. The first is that they can be represented: a *transversal* of $N$ is a subset of $G$ with exactly one element in each coset, and one always exists, because an element can be chosen from each coset ([[grp.cosets.transversal]]). The second is that, because $N$ is normal, the cosets themselves form a group, the quotient $G/N$, and the map

$$\pi : G \to G/N, \qquad \pi(g) = gN,$$

is a surjective homomorphism: the rule $(aN)(bN) = abN$ by which cosets are multiplied ([[grp.cosets.quotient-group]]) says that $\pi(a)\pi(b) = \pi(ab)$, and every coset is $gN$ for some $g$.

The two facts do not speak to each other. A transversal is a set of representatives of the elements of a group, and it is chosen with no regard to the multiplication of that group. The product of the representatives of two cosets $aN$ and $bN$ lies in the coset $abN$, but it need not be the representative that was chosen there.

This development asks when the choice can be made so that this never happens: so that the chosen elements, one from each coset, are closed under the multiplication of $G$ and form a subgroup. When it can, the group $G/N$, which was built out of $G$ as a set of subsets, is found again inside $G$ as a set of elements. We begin with quotients of order $2$, the smallest after the trivial one.

::atom grp.products.pair-c4-and-s3-over-c2

The last part of the example has run ahead and given the successful choices a name. Before we take the name up, try the same search where the quotient has three elements.

::check check-01

## 1. A copy of the quotient

It is worth saying exactly in what sense a successful choice is the quotient "found again". Let $H$ be a subgroup of $G$, and restrict $\pi$ to it. The restriction $h \mapsto hN$ is a homomorphism $H \to G/N$, being the restriction of one. The coset $hN$ is the one that contains $h$, so for a coset $C$ of $N$ the elements of $H$ that the restriction sends to $C$ are the elements of $H$ that lie in $C$. So the restriction is onto exactly when every coset contains at least one element of $H$, and it is one-to-one exactly when no coset contains two. A homomorphism is an isomorphism exactly when it is both. Hence

> a subgroup $H$ contains exactly one element of each coset of $N$ if and only if $h \mapsto hN$ is an isomorphism $H \to G/N$.

A subgroup of this kind is a copy of the quotient in a strong sense: the isomorphism is the projection itself, restricted to $H$. This is more than being isomorphic to $G/N$ by some map or other. In the cyclic group of order $4$ the subgroup $N = \lbrace e, a^2 \rbrace$ is isomorphic to the quotient, since both have two elements, but the projection sends both of its elements to the one coset $N$. The example put it this way: a subgroup isomorphic to the quotient is not enough.

Here is the definition.

::atom grp.products.complement

The definition imposes two conditions on the pair, $NH = G$ and $N \cap H = \lbrace e \rbrace$. Neither of them mentions cosets, and the second part announces that together they say what we have been asking for. Its first part also uses the words *extension* and *internal semidirect product*; of these we shall need only the notation $G = N \rtimes H$, in section 4. The sections and retractions of its third part are not needed for the argument that follows.

::check check-02

## 2. One condition for "at least one", one for "at most one"

The definition has two conditions, and "exactly one element in each coset" has two halves. The first theorem says that they correspond, half for half.

::atom grp.products.complement-is-transversal-subgroup

::atom grp.products.complement-is-transversal-subgroup.proof-one-condition-at-a-time

::check check-03

Each condition can hold without the other, and both can fail. The next check has one subgroup of each kind.

::check check-04

Step 1 never multiplied two elements of $H$, and Step 2 did: it formed $h' h^{-1}$ and needed it to lie in $H$, and for the converse it needed $e \in H$. The next check shows that this is a real use.

::check check-05

The library's record of this proof also notes that none of its steps uses the normality of $N$: Steps 1 and 2 are about the right cosets $Ng$. The statement is nevertheless made for a normal subgroup, because the definition of a complement is, and that is the only way we shall use it.

## 3. Looking for complements among the transversals

The theorem turns the search for complements into a search among transversals. When $N$ has index $2$ the search can be carried out completely.

::atom grp.products.eg-which-transversals-are-subgroups

::check check-06

The table of the example separates two questions that are easy to run together. Transversals exist for every subgroup, and in the four groups of the example there were four or nine of them. A complement is a transversal that is also a subgroup, and whether any transversal is one depends on the group and not only on the orders: in the table the number of them ran from none to three.

The count of transversals that happen to be subgroups can also be made for a subgroup that is not normal, and the library has such a count.

::atom grp.order.eg-transversals-in-s3

In that example the subgroup $\lbrace e, (1\,2) \rbrace$ is not normal: its left coset $\lbrace (1\,3), (1\,2\,3) \rbrace$ is not a right coset, since the right coset containing $(1\,3)$ is $\lbrace (1\,3), (1\,2)(1\,3) \rbrace = \lbrace (1\,3), (1\,3\,2) \rbrace$, with products composed from right to left. So the definition of a complement, which is made for a normal subgroup, does not apply to it, and we draw no conclusion about it from the theorem of section 2. Read the other way round, the pair is one we know: $A_3$ is normal in $S_3$, and $\lbrace e, (1\,2) \rbrace$ is one of its three complements.

## 4. What a complement gives

Suppose now that $H$ is a complement of $N$. There is a notation for this situation.

::atom grp.products.semidirect-decomposition

Of this definition we use the first part. The conjugation action of the second part is named there; this development makes no use of it beyond the elements $h n h^{-1}$ that appear in the proofs below.

By section 2, $H$ has exactly one element in each coset of $N$, and by section 1 the map $h \mapsto hN$ is therefore an isomorphism $H \to G/N$. There is more to be had, because a transversal gives coordinates. Since $N$ is normal its cosets are the right cosets $Ng$, so $H$ is a right transversal of $N$, and by the statement on right representatives in [[grp.cosets.transversal-unique-factorisation]] every $g \in G$ is $nh$ with $n \in N$ and $h \in H$ in one way only.

The proofs below reach the same uniqueness by another road, and they use a phrase we should fix. For subgroups $A$ and $B$ of $G$, the product set $AB$ *has unique representation* if each of its elements is $ab$, with $a \in A$ and $b \in B$, for one pair $(a, b)$ only. This holds exactly when $A \cap B = \lbrace e \rbrace$, which is the statement [[grp.products.unique-representation-iff-trivial-intersection]]. The argument is short. If $ab = a'b'$, then $a'^{-1} a = b' b^{-1}$ lies in $A \cap B$; when the intersection is trivial this gives $a = a'$ and $b = b'$. Conversely, an element $x \ne e$ of $A \cap B$ is both $x \cdot e$ and $e \cdot x$, which are two different pairs. No normality is involved.

The theorem collects what a complement gives.

::atom grp.products.semidirect-unique-factorisation

::atom grp.products.semidirect-unique-factorisation.proof-second-isomorphism

::check check-07

The third part of the theorem contains two maps: the isomorphism $h \mapsto hN$ out of $H$, and the projection $\pi(nh) = h$ onto $H$. (The letter $\pi$, which we used for the map $G \to G/N$, is used in the theorem for this map $G \to H$; the proof above writes $q$ for the map to the quotient.) The proof above obtained the first map from the second isomorphism theorem and the projection last, as a composite. One can go the other way: build the projection first and read the isomorphism off it. The library states what that route proves as a separate, shorter statement.

::atom grp.products.semidirect-projection-and-quotient

::atom grp.products.semidirect-unique-factorisation.proof-project-onto-h

This second proof is aimed at the short statement and stops when it is reached. The first proof draws out three further conclusions, and each is now a short step away. Every $g$ is $h n'$ in one way: $nh = h(h^{-1} n h)$ is such an expression, and $h n' = (h n' h^{-1}) h$ shows that $h$, and then $n'$, is determined by $g$ through the factorisation of Step 1. Each coset holds one element of $H$: by section 1 this says the same as that $h \mapsto hN$ is an isomorphism. And all complements of $N$ are isomorphic to each other, since each is isomorphic to $G/N$. The long statement holds two things besides, which are in the steps of neither proof. One is the converse, that a subgroup with exactly one element in each coset of $N$ is a complement; we have it from the theorem of section 2. The other is that the coordinate $nh \mapsto n$ need not be a homomorphism, which the statement shows with an example in $S_3$. The library compares the two proofs.

::atom grp.products.semidirect-unique-factorisation.proof-project-onto-h.comparison

## 5. In a finite group, a count

To show that a given subgroup $H$ is a complement of $N$ one must check two things, and the first of them, $NH = G$, can be laborious. In a finite group one of the two can be replaced by a count.

::atom grp.products.semidirect-finite-criterion

::atom grp.products.semidirect-finite-criterion.proof-count-the-product-set

Two examples follow. The first uses the criterion by name. The second passes from $s \notin R$ straight to $D_4 = R \rtimes \langle s \rangle$, and the step it leaves out is the criterion: $\langle s \rangle = \lbrace e, s \rbrace$ and $s \notin R$ give $R \cap \langle s \rangle = \lbrace e \rbrace$, and $|R| \cdot |\langle s \rangle| = 4 \cdot 2 = 8 = |D_4|$; the same two lines serve for $V$. Both examples go on to rename the factors, by a relabelling and, in the first example, by the recognition theorem. Those belong to the study of the semidirect product as a construction, which this development does not take up; what is needed from the examples here is the first step of each, where a complement is recognised.

::atom grp.products.eg-sn-by-a-transposition

::atom grp.products.eg-d4-two-ways

The second example makes a point about the word. "Complement" is said of a pair: $\langle s \rangle$ is a complement of $\langle r \rangle$ and also of $V$, two different normal subgroups of $D_4$.

::check check-08

It is as well to be clear about what the count does. It tests a subgroup $H$ that has been given. It does not say whether $N$ has a complement: for that one has to search, as in section 3, and in the cyclic group of order $4$ the search fails although a subgroup of the right order, $N$ itself, is there.

As with the first theorem, the library has a second proof, and again it is the proof of a shorter statement. Read the hypotheses of the two statements side by side: the short one is about any two subgroups of a finite group and brings in normality only in its last sentence, and it says nothing about coprime orders.

::atom grp.products.finite-product-set-two-of-three

::atom grp.products.semidirect-finite-criterion.proof-injective-multiplication-map

::atom grp.products.semidirect-finite-criterion.proof-injective-multiplication-map.comparison

## 6. Three near misses

A complement of $N$ is a subset with three properties: it is a subgroup, every coset of $N$ contains at least one of its elements, and no coset contains two. Each can fail while the other two hold.

*A transversal that is not a subgroup.* This was section 3. In the cyclic group of order $4$ the set $\lbrace e, a \rbrace$ has one element in each coset of $\lbrace e, a^2 \rbrace$ and is not closed under the product.

*A subgroup that meets no coset twice, and misses some.* Such an $H$ has $N \cap H = \lbrace e \rbrace$, and by section 1 the projection is one-to-one on it and not onto $G/N$. It can still be isomorphic to $G/N$, and the following false claim is the advice one is then tempted to follow.

::atom tech.recognise-a-product-from-inside.false-a-copy-of-the-quotient-is-a-complement

::atom tech.recognise-a-product-from-inside.false-a-copy-of-the-quotient-is-a-complement.witness

In the terms of section 1, the subgroup $\lbrace 0 \rbrace \times 2\mathbb{Z}$ is isomorphic to the quotient, and the projection is one-to-one on it, but the projection does not map it onto the quotient. The claim's own account of its temptation says where the finite case differs: there $H \cong G/N$ gives $|N| \cdot |H| = |G|$, which is condition (c), and from (a) and (c) the finite criterion of section 5 gives (b).

*A subgroup that meets every coset, and some coset twice.* Now $NH = G$ and $N \cap H \ne \lbrace e \rbrace$. The library's example is in the quaternion group. The false claim it refutes is phrased with the external semidirect product $N \rtimes_\varphi H$ and the multiplication map $\mu$, which this development does not define; what we need is the pair of subgroups in the first part of the witness.

::atom grp.products.false-trivial-intersection-not-needed

::atom grp.products.false-trivial-intersection-not-needed.witness

Here $N = \langle i \rangle = \lbrace 1, i, -1, -i \rbrace$ and $H = \langle j \rangle = \lbrace 1, j, -1, -j \rbrace$. The cosets of $N$ are $N$ and $jN = \lbrace j, -k, -j, k \rbrace$, since $ji = -k$. The subgroup $H$ has the two elements $1, -1$ in the first and the two elements $j, -j$ in the second. So every coset of $N$ contains an element of $H$, and each contains two: condition (a) of the theorem of section 2 holds and condition (b) fails.

::check check-09

## Looking back

The question was when a set of coset representatives of a normal subgroup $N$ is a subgroup. Such a set is a subgroup $H$ on which the projection $G \to G/N$ is an isomorphism, and the two halves of "exactly one element in each coset" are the two conditions $NH = G$ and $N \cap H = \lbrace e \rbrace$ that define a complement. When $H$ is a complement, every element of $G$ is $nh$ in one way, the coordinate $h$ is a homomorphism of $G$ onto $H$ with kernel $N$, and the coordinate $n$ is in general not a homomorphism. In a finite group, a given $H$ can be tested by checking one of the two conditions together with $|N| \cdot |H| = |G|$.

What the development has not given is a way to decide whether a complement exists, beyond searching. In the cyclic group of order $4$ the search of section 3 found none, and in $S_3$ over $A_3$ it found three. Nor has it asked how $G$ is rebuilt from $N$ and $H$: unique factorisation gives a bijection of $G$ with $N \times H$, and the theorem of section 4 warns that the coordinate in $N$ is in general not a homomorphism.

## Work

The first problem asks you to find the false step in an argument that treats the two coordinates alike. The second is another argument with a false step, about the third near miss. The third and fourth are searches: they ask for all the complements, and also for their conjugacy classes or for a total count, in several small groups.

::problem x.grp.products.complements-and-splitting.18

::problem x.grp.products.internal-semidirect-product.14

::problem x.grp.products.complements-and-splitting.01

::problem x.grp.products.internal-semidirect-product.05
