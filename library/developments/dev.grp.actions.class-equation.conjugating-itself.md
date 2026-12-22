---
id: dev.grp.actions.class-equation.conjugating-itself
title: What does a group learn by conjugating itself?
status: draft
commission: the entry "classes" in docs/vision/maps/orbit-sums.md (inquiry "orbit sums", issue 581, the spine)
checks: dev.grp.actions.class-equation.conjugating-itself/checks/
proof_structure: dev.grp.actions.class-equation.conjugating-itself/proof-structure.yaml
purpose: >-
  For a reader who has the orbit equation for an action on a finite set: what it says when a
  finite group acts on its own elements by conjugation. The orbits are the conjugacy classes,
  the stabilisers are the centralisers and the fixed points are the centre, so the order of the
  group is the order of its centre plus the indices of some centralisers. The reader computes
  class equations of small groups, recognises a normal subgroup as a union of classes, and sees
  what the equation does not say: the number of classes need not divide the order, not every
  sum of divisors is a class equation, and the equation does not determine the group.
assumes:
  - {atom: grp.actions.orbit-equation, capability: reconstruct}
  - {atom: grp.actions.orbit-stabiliser-index, capability: apply}
  - {atom: grp.actions.orbit-stabiliser-finite-count, capability: apply}
  - {atom: grp.actions.orbit-stabiliser-bijection, capability: state}
  - {atom: grp.actions.orbits-partition, capability: apply}
  - {atom: grp.actions.action, capability: read}
  - {atom: grp.actions.orbit, capability: read}
  - {atom: grp.actions.stabiliser, capability: read}
  - {atom: grp.actions.fixed-points, capability: read}
  - {atom: grp.cosets.centraliser, capability: read}
  - {atom: grp.cosets.centre, capability: read}
  - {atom: grp.foundations.subgroup, capability: read}
  - {atom: grp.cosets.index, capability: read}
  - {atom: grp.cosets.coset-equality, capability: apply}
  - {atom: grp.cosets.index-multiplicative, capability: state}
  - {atom: grp.cosets.lagrange, capability: apply}
  - {atom: grp.cosets.normal-subgroup, capability: read}
  - {atom: grp.foundations.conjugation-preserves-order, capability: state}
  - {atom: grp.cosets.quotient-by-centre-cyclic, capability: state}
  - {atom: grp.classification.order-up-to-7, capability: state}
  - {atom: grp.permutations.conjugacy-is-cycle-type, capability: state}
---

You have an equation that holds for every action of a group on a finite set.

::atom grp.actions.orbit-equation

An equation of this kind says something only when an action has been chosen, and so far the actions have come from outside: a set was given, and the group moved it. But every group has one set that need not be looked for, namely itself. What does the equation say when $G$ acts on $G$?

It depends on how. The first rule that comes to mind is multiplication, $g \cdot x = gx$. Here any $x$ is carried to any $y$ by the element $yx^{-1}$, so there is a single orbit, and $gx = x$ forces $g = e$, so every stabiliser is $\lbrace e \rbrace$. For a finite group the first sum of the equation has one term, and it reads $|G| = [G : \lbrace e \rbrace]$. We knew that.

There is a second rule by which a group moves its own elements, and it is much less regular. Before any definition, here is an experiment with two small groups. Read the two tables and work through the questions that follow them before you read the last part.

::atom grp.actions.pair-s3-and-d4-under-conjugation

::check check-01

## 1. The action and its orbits

The experiment collected each element with its conjugates, and its last paragraph claimed that the rule behind the collections is an action. That has to be proved. Here is the definition, then what is claimed about it, then the proof.

::atom grp.actions.conjugation-action

The second part of this definition speaks of automorphisms and of a quotient group. Nothing below uses it.

::atom grp.actions.conjugation-action-properties

::atom grp.actions.conjugation-action.proof-check-the-axioms

From Step 3 on, the proof is one rewriting: $gxg^{-1} = x$ exactly when $gx = xg$. To be fixed by $g$ under this action is to commute with $g$. That is why two objects you have met as sets defined by commuting, the centraliser of an element and the centre, appear here as a stabiliser and as the set of fixed points.

The orbits have a name of their own.

::atom grp.actions.conjugacy-class

::atom grp.actions.conjugacy-class-properties

::atom grp.actions.conjugacy-class.proof-orbits-of-conjugation

So the collections of the experiment are the conjugacy classes of $S_3$ and of $D_4$, and the elements that sat alone are the central ones, as the experiment found.

The last assertion says that the order of an element can be read from its class. It is tempting to read it backwards.

::atom grp.actions.false-same-order-means-conjugate

::atom grp.actions.false-same-order-means-conjugate.witness

## 2. How large is a class?

In both tables of the experiment, the size of a collection multiplied by the number of elements commuting with one of its members gave the order of the group. A class is an orbit and a centraliser is a stabiliser, so this is the count of the points of one orbit. It is stated first for any group, finite or not.

::atom grp.actions.class-size-is-centraliser-index

::atom grp.actions.class-size-is-centraliser-index.proof-orbit-stabiliser-for-conjugation

The first step of this proof is a move that will be made again, and it has a name.

::atom tech.act-by-conjugation-on-elements

The statement holds more than a count. Fix $y \in G$. By the chain of equivalences, $xax^{-1} = yay^{-1}$ exactly when $xC = yC$, that is, exactly when $x$ lies in the coset $yC$. So the elements that conjugate $a$ to one given conjugate form one left coset of $C_G(a)$, and an element that is not a conjugate of $a$ is reached by no $x$ at all.

::check check-02

The same statement can be proved without mentioning an action.

::atom grp.actions.class-size-is-centraliser-index.proof-cosets-of-the-centraliser-directly

::atom grp.actions.class-size-is-centraliser-index.proof-cosets-of-the-centraliser-directly.comparison

For a finite group the index is a quotient of orders, and the products of the experiment are explained.

::atom grp.actions.class-size-finite-order

::atom grp.actions.class-size-finite-order.proof-count-the-conjugation-orbit

::check check-03

## 3. The equation

Now put the conjugation action into the orbit equation. Let $G$ be finite, and take $X = G$. By (a) the orbits are the conjugacy classes. By (b) the stabiliser $G_x$ is $C_G(x)$. By (c) the set $X^G$ of fixed points is $Z(G)$. A set $R'$ of representatives of the non-trivial orbits is a choice of one element from each class that has more than one element; call them $a_1, \dots, a_k$. The second form of the orbit equation then reads

$$|G| = |Z(G)| + \sum_{i=1}^{k} [G : C_G(a_i)] ,$$

and what the orbit equation says of its indices comes with it: each is at least $2$, and each divides $|G|$.

::atom grp.actions.class-equation

::check check-04

Two things in the statement are not in the orbit equation: that there are no terms in the sum exactly when $G$ is abelian, and that each term divides $[G : Z(G)]$. The proof that follows establishes them in its Steps 4 and 6.

Notice also how this proof reaches the equation itself. It does not quote the orbit equation. It begins again from the partition of a set into orbits, and does for this one action what the proof of the orbit equation did for every action: it adds up the sizes of the orbits, sets the orbits of one point apart, and writes each of the others as an index.

::atom grp.actions.class-equation.proof-orbit-equation-for-conjugation

::check check-05

Step 6 is the one place where the centre is used as a subgroup of each centraliser, and not only as the set of fixed points.

Look back at the experiment with the equation in hand. For $S_3$ the centre is $\lbrace e \rbrace$ and the equation is $6 = 1 + 3 + 2$. For $D_4$ the centre is $\lbrace e, r^2 \rbrace$ and the equation is $8 = 2 + 2 + 2 + 2$, the first $2$ being $|Z(D_4)|$; as a list of all the class sizes it is $8 = 1 + 1 + 2 + 2 + 2$.

Every term of the list divides the order of the group. One might hope that the number of terms does too.

::atom grp.actions.false-number-of-classes-divides-order

::atom grp.actions.false-number-of-classes-divides-order.witness

::check check-06

## 4. Normal subgroups are made of classes

Conjugation moves elements, and a normal subgroup is a subgroup that conjugation does not move out of itself. In the language of this development that is a statement about classes.

::atom grp.actions.normal-subgroup-is-union-of-classes

::atom grp.actions.normal-subgroup-is-union-of-classes.proof-closed-under-conjugation

Item 2 has the shape of the class equation, with $G$ acting on the set $N$ in place of the set $G$. The group that acts is still $G$, and that is the point of the last sentence of the statement.

The first half of the theorem gives a way to find normal subgroups by arithmetic, once the class sizes are known.

::atom grp.actions.eg-class-equation-of-a4

This example also shows the last sentence of the theorem at work. Take $N = V_4$ in $A_4$. The centre of $A_4$ is $\lbrace e \rbrace$, so $N \cap Z(A_4) = \lbrace e \rbrace$, and the one other class in $V_4$ has three elements. Item 2 reads $4 = 1 + 3$. The term $3$ divides $|A_4| = 12$, and it does not divide $|N| = 4$.

::check check-07

## 5. What the equation does not say

A class equation, written as the list of all the class sizes, is a way of writing $|G|$ as a sum of divisors of $|G|$, and at least one term is $1$, because the class of $e$ is $\lbrace e \rbrace$. Is every such sum the class equation of some group?

::atom grp.actions.false-any-sum-of-divisors-is-a-class-equation

::atom grp.actions.false-any-sum-of-divisors-is-a-class-equation.witness

The witness passes through the quotient group $G/Z(G)$. Both of its sums can also be excluded with what has been proved here. Let $G$ be a finite group and let $a$ be an element that is not central. The centraliser $C_G(a)$ contains every central element, so $Z(G)$ is a subgroup of $C_G(a)$; and $C_G(a)$ contains $a$, which is not in $Z(G)$. So $Z(G)$ is a proper subgroup of $C_G(a)$, and $[C_G(a) : Z(G)] \ge 2$. Since $[G : Z(G)] = [G : C_G(a)] \cdot [C_G(a) : Z(G)]$, as in Step 6 of the proof of the class equation,

$$|\mathrm{cl}(a)| = [G : C_G(a)] \le \frac{[G : Z(G)]}{2} .$$

Now read the two sums. In $4 = 1 + 1 + 2$ the centre would have order $2$ and index $2$, so no class could have more than one element; but one has two. In $6 = 1 + 1 + 2 + 2$ the centre would have order $2$ and index $3$, so no class of a non-central element could have more than $3/2$ elements; but two classes have two.

::check check-08

That is one way in which the equation says less than one might wish: its shape does not tell which sums occur. Here is another. The equation records the order of the centre and the size of every class. Does it determine the group? To test this we need a second group of order $8$ that is not abelian.

::problem x.grp.actions.class-equation.01

::atom grp.actions.false-class-equation-determines-group

::atom grp.actions.false-class-equation-determines-group.witness

## 6. Looking back

What has the group learned by conjugating itself? It has learned its own order as a sum, $|G| = |Z(G)| + \sum [G : C_G(a_i)]$, in which every term after the first is greater than $1$, divides $|G|$ and divides $[G : Z(G)]$. It has learned that its normal subgroups are the subgroups that are unions of classes. The number of its classes is not bound in the same way: it need not divide the order. And two groups that are not isomorphic can learn exactly the same equation.

The equation is not a new theorem. It is the orbit equation for one action, and its proof here was the proof of the orbit equation carried out again for that action. What is new is what the three terms of the orbit equation turned out to be: the fixed points are a subgroup, the centre, and the stabilisers are subgroups that contain it.

The equation is also the first step of a method, which has a name. The uses that this atom lists are in proofs that this development has not shown.

::atom tech.class-equation

In the groups above that are not abelian and whose centre was found, which are $S_3$, $D_4$, $A_4$ and $Q_8$, the centre had one element or two. Here are the two in which it had one.

::atom grp.pgroups.eg-two-primes-centreless

So the term $|Z(G)|$ of the equation can be as small as $1$. Whether there are groups in which the arithmetic of the equation forces it to be larger is a question this development leaves open.

## Work

::problem x.grp.actions.class-equation.07

::problem x.grp.actions.class-equation.09

Part (b) of the next problem extends the inequality of section 5, proved there for an element that is not central, to every class of a finite group that is not abelian.

::problem x.grp.actions.class-equation.14
