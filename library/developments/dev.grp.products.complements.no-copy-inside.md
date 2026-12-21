---
id: dev.grp.products.complements.no-copy-inside
title: What stops a quotient from coming back?
status: draft
commission: the entry "absent" in docs/vision/maps/complements.md (inquiry "complements", issue 584, the spine)
checks: dev.grp.products.complements.no-copy-inside/checks/
purpose: >-
  The claim that every normal subgroup has a complement, and three groups in which it fails: the
  cyclic group of order four, the quaternion group and the integers. Two statements about
  arbitrary groups explain the failures. One looks at the orders of the elements of a single
  coset, the other at whether two non-trivial subgroups can meet only in the identity. The reader
  sees which witness defeats each weaker form of the claim, why finding a lift of the right order
  for each generator is not enough, and that a complement passes to subgroups in between and not
  to a smaller normal subgroup.
assumes:
  - {atom: grp.products.complement-is-transversal-subgroup, capability: reconstruct}
  - {atom: grp.products.complement, capability: state}
  - {atom: grp.products.semidirect-unique-factorisation, capability: apply}
  - {atom: grp.cosets.quotient-group, capability: read}
  - {atom: grp.homs.canonical-projection, capability: read}
  - {atom: grp.cosets.order-in-quotient, capability: apply}
  - {atom: grp.foundations.order-of-element, capability: apply}
  - {atom: grp.zoo.q8-subgroup-lattice, capability: read}
  - {atom: grp.cosets.dedekind-law, capability: read}
  - {atom: grp.products.section-of-quotient-map, capability: read}
---

Let $N$ be a normal subgroup of $G$. The cosets of $N$ are the elements of the quotient group $G/N$. A *complement* of $N$ is a subgroup $H$ of $G$ with $NH = G$ and $N \cap H = \lbrace e \rbrace$ ([[grp.products.complement]]), and you know what the two conditions say about cosets: $H$ is a complement exactly when it contains exactly one element of each coset of $N$ ([[grp.products.complement-is-transversal-subgroup]]). You also know what a complement is as a group: the map $h \mapsto hN$ is an isomorphism from $H$ onto $G/N$ ([[grp.products.semidirect-unique-factorisation]]). So a complement is a copy of the quotient inside the group, placed so that it meets every coset once.

In $S_3$ the subgroup $A_3$ has one. Its cosets are $A_3$ and the set of the three transpositions, and $\lbrace e, (1\,2) \rbrace$ is a subgroup with one element in each.

It is natural to expect this always. The quotient was built out of $G$, and one element can be chosen from each coset whatever $N$ is. The only thing in doubt is whether the chosen elements can form a subgroup.

::atom grp.products.false-quotient-lifts-to-subgroup

This development is about the groups in which the claim fails. We want more than a list of them. For a given $N$ we want a reason why no complement exists, and we want the reason in a form that can be used on the next group. There will be two such reasons. Each is a statement about arbitrary groups, and we shall watch each of them at work in three groups: the cyclic group of order $4$, the quaternion group $Q_8$, and the integers.

You are assumed to be able to prove that a complement is a transversal that is a subgroup, to use the isomorphism of a complement with the quotient, and to compute the order of a coset as an element of $G/N$. The subgroups of $Q_8$ are taken from [[grp.zoo.q8-subgroup-lattice]]. Dedekind's law is needed in section 6 and the definition of a section of the quotient map in one part of section 2; neither is needed elsewhere.

Before reading the witness, try the smallest case by hand.

::check check-01

## 1. The cyclic group of order four

::atom grp.products.false-quotient-lifts-to-subgroup.witness

The first paragraph settles the matter, and it does so by looking at every subgroup of $C_4$. That was possible because $C_4$ has three subgroups. The second paragraph names two statements that give the same conclusion without the list. The rest of this development is those two statements. The last paragraph says where the hope went wrong: the transversal $\lbrace 0, 1 \rbrace$ exists, and it is not closed.

## 2. A coset with no element of the right order

Look again at the coset $\lbrace 1, 3 \rbrace$ of $N = \lbrace 0, 2 \rbrace$ in $C_4$. As an element of $G/N$ it has order $2$: it is not the identity coset $N$, and $1 + 1 = 2$ lies in $N$. A complement would be a group of order $2$ containing one of the elements $1$ and $3$, so that element would have order $2$. But $1$ and $3$ have order $4$. Nothing in this argument asked for the list of subgroups. It compared the order of a coset with the orders of its elements, and that comparison can be made in any group.

::atom grp.products.complement-lifts-element-orders

::atom grp.products.complement-lifts-element-orders.proof-restrict-the-projection

The proof is short because the work was done before: a complement is isomorphic to the quotient by the map $h \mapsto hN$, and an isomorphism keeps orders. What the statement adds is the direction of use. To apply it one needs a single coset, its order in $G/N$, and the orders of its elements.

::check check-02

Both conditions on a complement are used in Step 1, through the isomorphism. The next check asks what goes wrong when one of them is dropped.

::check check-03

Instance (c) of the statement deserves a second look, because there the orders being compared are not both finite. In $\mathbb{Z}$ the coset $1 + n\mathbb{Z}$ has finite order $n$, and each of its elements has infinite order. The statement was written to include infinite orders, so the test applies.

::check check-04

### The test can only refute

The last part of the statement is a warning, and it is easy to forget. A coset that fails the test rules a complement out. A coset that passes proves nothing, and neither do all the cosets passing together.

There is also a weaker test, which looks only at a set of generators of the quotient, and it is a natural one to invent. To state it we need the language of sections. A *section* of the projection $\pi : G \to G/N$ is a map $s : G/N \to G$ that sends each coset to one of its elements, and it is a *homomorphic section* if it is a homomorphism ([[grp.products.section-of-quotient-map]]). The complements of $N$ are exactly the images of the homomorphic sections of $\pi$ ([[grp.products.split-iff-section]]). So "$\pi$ has a homomorphic section", which is also written "$\pi$ splits", says that $N$ has a complement. The claim below is stated for any surjective homomorphism $\pi : G \to Q$. Read it with $Q = G/N$ and $\pi$ the projection; a *lift* of an element $x$ of $G/N$ is then an element of the coset $x$.

::atom tech.split-with-a-section.false-generators-lift-to-their-orders

::atom tech.split-with-a-section.false-generators-lift-to-their-orders.witness

Two things in this witness concern us. The first is the dihedral group $D_4$ over its centre $Z = \lbrace e, r^2 \rbrace$. The two generators $x$ and $y$ of the quotient have lifts of order $2$, and still there is no complement. The witness says which coset gives this away: the lifts of $xy = rZ$ are $r$ and $r^3$, of order $4$, while $rZ$ has order $2$ in the quotient, because $r^2 \in Z$. So the test of this section, applied at the coset $rZ$, does rule out a complement of $Z$ in $D_4$. Testing generators only had looked at the wrong cosets.

The second is the group of order $16$ in the last part. There every coset of $N$ contains an element of its own order, and $N$ has no complement. This is the group that the statement above cites when it says that its converse is false. The witness proves that there is no complement by a different route, through the squares.

The witness also says which orders are the least possible. One of those remarks rests on a computer check which, the witness says, is kept with its source lesson. This development uses neither of them.

::check check-05

## 3. Subgroups that cannot avoid each other

In $Q_8 = \lbrace \pm 1, \pm i, \pm j, \pm k \rbrace$ the centre is $\lbrace \pm 1 \rbrace$, and by instance (b) of the last section it has no complement: the coset $\lbrace i, -i \rbrace$ has order $2$ and its elements have order $4$. There is a second way to see this. It looks at subgroups and not at elements, and it deals at once with every normal subgroup of $Q_8$ other than $\lbrace 1 \rbrace$ and $Q_8$.

::atom grp.products.eg-q8-no-pair

A complement $H$ of $N$ must satisfy $N \cap H = \lbrace e \rbrace$. In $Q_8$ two subgroups other than $\lbrace 1 \rbrace$ never do. So if $N \ne \lbrace 1 \rbrace$, the only subgroup that avoids $N$ is $\lbrace 1 \rbrace$, and then $NH = N$, which is all of $Q_8$ only when $N$ is. The argument used nothing about $Q_8$ except that its non-trivial subgroups all meet.

::atom grp.products.no-complement-when-subgroups-all-meet

::atom grp.products.no-complement-when-subgroups-all-meet.proof-the-complement-meets-the-subgroup

::check check-06

The proof has three steps, and the two conditions on a complement are not used in the same place.

::check check-07

The library keeps the lists of subgroups for three of these groups together.

::atom grp.products.eg-no-decomposition

Compare the two statements we now have. The first examines one coset of one normal subgroup $N$, and it needs to know orders of elements. The second examines the subgroups of $G$, and when its hypothesis holds it rules out a complement for every normal subgroup other than $\lbrace e \rbrace$ and $G$. The second is silent about a group such as $D_4$, as its last sentence says, and yet the centre of $D_4$ has no complement: we saw this in section 2. So neither statement is a criterion. Each gives a sufficient reason for the absence of a complement.

### The centre

The claim that every normal subgroup has a complement might be thought too ambitious, and one might hope that a strong hypothesis on $N$ rescues it. Here is the first such hypothesis: $N$ is the centre of $G$.

::atom grp.products.false-centre-has-complement

::atom grp.products.false-centre-has-complement.witness

For $Q_8$ the witness quotes the statement of this section. For $SL_2(\mathbb{F}_3)$ it argues differently, and it has to. By the witness, a complement of the centre of $SL_2(\mathbb{F}_3)$ would have order $12$ and the centre has order $2$, so the group has order $24$. A group of order $24$ has an element of order $3$ by Cauchy's theorem ([[grp.actions.cauchy]]), and the subgroup that element generates has order $3$, so by Lagrange's theorem it meets the centre only in the identity. So the hypothesis of the statement fails in $SL_2(\mathbb{F}_3)$. What the witness shows instead is narrower and is enough: every subgroup of the one order a complement could have contains the element $-I$ of the centre.

That is the general shape of the second reason, and the library records both reasons as one technique with two forms.

::atom tech.rule-out-a-complement-by-element-orders

## 4. The integers

The subgroups of $\mathbb{Z}$ are the sets $m\mathbb{Z}$ with $m \ge 0$, as the next example uses, so they cannot be read off a finite list.

::atom grp.products.eg-integers-do-not-split

Both of our reasons apply to $\mathbb{Z}$, and each statement lists it among its instances. For the first, instance (c) of section 2 is the coset $1 + n\mathbb{Z}$, of finite order with elements of infinite order. For the second, instance (c) of section 3 shows that two non-zero subgroups of $\mathbb{Z}$ always share a non-zero element. It also shows that $\mathbb{Z}$ has no non-zero subgroup lying inside every non-zero subgroup. This is why the second statement takes as its hypothesis that any two non-trivial subgroups meet, and gives the subgroup $M$ only as a way of checking it: the form with $M$ covers $C_4$ and $Q_8$ and does not cover $\mathbb{Z}$.

The example ends by setting two facts beside the failure. An infinite cyclic quotient always comes back ([[grp.products.infinite-cyclic-quotient-splits]]). And a finite cyclic quotient may come back or not: the order of the quotient does not decide.

## 5. Two more hypotheses that do not rescue the claim

We have seen that $N$ being the centre does not force a complement. Here are two more hypotheses of the same kind. The first is on the quotient.

::atom grp.products.false-cyclic-quotient-splits

::atom grp.products.false-cyclic-quotient-splits.witness

The witness is the group of section 1 again. Its second part refers to the proof that an infinite cyclic quotient splits, which this development does not assume. What it says about $C_4$ is the content of section 2: both elements of the coset that generates $C_4/N$ have order $4$, and the coset has order $2$.

The second hypothesis is on the whole group: $G$ is abelian. Then every subgroup is normal and every subgroup is central. The witness below treats "direct summand" as "subgroup that has a complement", and that is how we read the claim.

::atom grp.abelian.false-every-subgroup-is-a-summand

::atom grp.abelian.false-every-subgroup-is-a-summand.witness

The first two objects of the witness are groups we have met, $\mathbb{Z}$ and the cyclic group of order $4$. Its third object and its second part speak of divisible groups and of the group $\mathbb{Z}(p^\infty)$, which this development does not assume. They are not needed for what follows.

Notice that one group defeats both claims of this section. The cyclic group of order $4$ is abelian, and the quotient by its subgroup $N$ of order $2$ has order $2$, so it is cyclic of prime order. It does not defeat the claim about the centre. $N$ is central in $C_4$, but the centre of $C_4$ is $C_4$ itself, and that has the complement $\lbrace 0 \rbrace$. So the witnesses differ in which hypotheses they satisfy, and the next check sorts them.

::check check-08

## 6. What passes along, and what does not

Suppose now that $N$ does have a complement in $G$. The last question of this development is what that tells us about other subgroups.

::atom grp.products.complements-in-intermediate-and-quotient

::atom grp.products.complements-in-intermediate-and-quotient.proof-dedekind-on-the-factorisation

Part 1 can be read backwards, and in that direction it belongs to this development. Let $N \trianglelefteq G$ and $N \le K \le G$. If $N$ has no complement in $K$, then it has none in $G$, since a complement $H$ in $G$ would give the complement $K \cap H$ in $K$. So a failure found in a small group persists in every larger group in which $N$ is still normal.

The statement ends by saying what does not pass along.

::atom grp.products.false-complement-passes-to-smaller-normal

::atom grp.products.false-complement-passes-to-smaller-normal.witness

The witness gives two reasons why $M = \langle r^2 \rangle$ has no complement in $D_4$: the three subgroups of order $4$ all contain $r^2$, and the coset $\lbrace r, r^3 \rbrace$ fails the test of section 2. The remark we have just made gives a third. $M$ is normal in $D_4$ and lies in $N = \langle r \rangle$, and $N$ is a cyclic group of order $4$ in which $M$ is the subgroup of order $2$. The only subgroup of order $2$ of $N$ is $M$, so by the argument of section 1, $M$ has no complement in $N$; the witness says this too, in its second part. So by part 1, read backwards with $M$ in the place of the normal subgroup and $N$ in the place of $K$, it has none in $D_4$.

The witness says that no witness with $N$ proper has order below $8$, and for this it cites a computer check that is not in the library. This development does not use that remark.

::check check-09

## Looking back

The question was what stops a quotient from coming back as a subgroup with one element in each coset. We found two answers, each a statement about arbitrary groups.

- A complement is isomorphic to the quotient by $h \mapsto hN$, so it supplies, in every coset, an element whose order is the order of that coset. A coset with no such element rules a complement out. This asks for the orders of the elements of one coset.
- A complement of $N$ meets $N$ only in the identity, and it is not trivial unless $N = G$. In a group whose non-trivial subgroups all meet, no such subgroup exists for any $N$ other than $\lbrace e \rbrace$ and $G$. This asks for the subgroups of $G$, and it is usually checked by finding one subgroup $M \ne \lbrace e \rbrace$ inside all the others.

The cyclic group of order $4$ fails for both reasons, and so does $Q_8$ over its centre, and so does $\mathbb{Z}$ over $n\mathbb{Z}$ with $n \ge 2$. Neither statement is a criterion. A normal subgroup can pass the first test at every coset and have no complement, as the group of order $16$ shows. The second says nothing about $D_4$, whose centre has no complement.

The hypotheses that might have rescued the claim did not. A cyclic quotient, a quotient of prime order and an abelian group are all present in $C_4$ over its subgroup of order $2$, and $Q_8$ shows that being the centre does not help either.

And a complement of $N$, when there is one, gives a complement of $N$ in every subgroup between $N$ and $G$. It need not give one for a normal subgroup of $G$ inside $N$.

## Work

The first problem is a run of small cases. The second tests four extra hypotheses on $N$; its part (d) names a theorem that this development does not reach. The third asks you to check the hypothesis of section 3 in two families of groups. The last is about passing complements along, and its part (a) continues section 6.

::problem x.grp.products.complements-and-splitting.03

::problem x.grp.products.internal-semidirect-product.07

::problem x.grp.products.complements-and-splitting.10

::problem x.grp.products.complements-and-splitting.08
