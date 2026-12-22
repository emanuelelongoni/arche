---
id: dev.grp.actions.cauchy.rotating-tuples
title: Why does a prime that divides the order give an element of that order?
status: draft
commission: the entry "cauchy" in docs/vision/maps/orbit-sums.md (inquiry "orbit sums", issue 581, the spine)
checks: dev.grp.actions.cauchy.rotating-tuples/checks/
purpose: >-
  For a reader who can use the fixed-point congruence when the group and the set are handed over:
  how to prove Cauchy's theorem, where neither is. A set is built for the purpose, the tuples of
  elements of $G$ with product $e$; a group of order $p$ brought in from outside rotates them; the
  fixed tuples are the solutions of $x^p = e$. The count gives an element of order $p$, and then
  the number of such elements and of the subgroups of order $p$, modulo $p$. For $p = 2$ it is the
  pairing of each element with its inverse, and for a composite divisor it fails at two places.
assumes:
  - {atom: grp.actions.fixed-point-exists, capability: apply}
  - {atom: grp.actions.fixed-point-congruence, capability: state}
  - {atom: grp.actions.action, capability: read}
  - {atom: grp.actions.fixed-points, capability: read}
  - {atom: grp.actions.orbits-partition, capability: read}
  - {atom: grp.foundations.order-of-element, capability: read}
  - {atom: grp.foundations.cyclic-group, capability: read}
  - {atom: grp.cosets.lagrange, capability: state}
  - {atom: grp.cosets.order-of-element-divides, capability: state}
  - {atom: grp.cosets.prime-order-cyclic, capability: state}
---

Lagrange's theorem forbids. In a finite group the order of every element divides the order of the group, so a group of order $12$ has no element of order $5$, and none of order $8$. It says nothing in the other direction: that $3$ divides $12$ does not, by Lagrange's theorem, put an element of order $3$ into a group of order $12$. This development is about the other direction. Given a divisor $d$ of $|G|$, must $G$ have an element of order $d$?

Two groups are enough to see what the answer can be. Before reading the last part of the example that follows, answer its prompt yourself.

::atom grp.actions.pair-element-orders-in-s3-and-a4

So the answer is "no" for divisors in general, and the two tables suggest that it is "yes" for primes. They also suggest how a proof might go. An element $x$ satisfies $x^p = e$ exactly when its order divides $p$, and for a prime $p$ that means order $1$ or order $p$. Only $e$ has order $1$. An element of order $p$ is therefore a solution of $x^p = e$ other than $e$, and to find one it is enough to show that the solutions are more than one in number. The four counts in the example were not merely more than one: each was a multiple of $p$.

::check check-01

Here is the theorem. The rest of this development proves it, finds what else the proof gives, and then removes the word "prime" to watch it fail.

::atom grp.actions.cauchy

## 1. What would be enough

We want to show that the number of solutions of $x^p = e$ in $G$ is a multiple of $p$. You know a theorem whose conclusion has this shape. Recall it, and read part 2 with care.

::atom grp.actions.fixed-point-exists

Part 2 would prove Cauchy's theorem at once if we had four things: a group whose order is a power of $p$; a finite set on which it acts, with a number of points that $p$ divides; a way of matching the points that the group fixes with the solutions of $x^p = e$; and one fixed point known in advance. The last is no trouble, since $e$ is a solution.

Nothing in the hypotheses supplies the first three. The only group in sight is $G$, and all we know of its order is that $p$ divides it; it need not be a power of $p$, as $6$ and $12$ are not powers of $2$ or of $3$. Nor can we ask $G$ for a subgroup of order $p$: that there is one is part of what we want to prove. So we shall bring in the group that acts from outside, and the set will have to be made.

## 2. A set made for the purpose

What should the set be? Its fixed points are to be the solutions of $a^p = e$. Write such a solution out as a product, $a \cdot a \cdots a = e$ with $p$ factors, and look at it as a list: the list $(a, a, \dots, a)$ of length $p$ has product $e$. Among all lists of length $p$, the ones with every entry the same are those that do not change when the list is turned round by one place. That is a description of them as fixed points. It asks for the set of all lists of length $p$ with product $e$, and for rotation as the action.

The construction does not need the length to be prime, and it is clearer without that assumption. Here it is for every length $n \ge 1$. From here on the letter $\rho$ is the rotation, and no longer the remainder that it named in the proposition of section 1.

::atom grp.actions.rotation-of-tuples-with-product-e

Step 2 is the point at which the construction could have failed. In a group that is not abelian a product can change when its factors are rearranged, and a set of lists defined by their product has no reason to be preserved by a rearrangement. Rotation is special: moving the first factor to the end conjugates the product, and $e$ has no conjugate but itself.

::check check-02

::check check-03

For $n = 2$ the set is a familiar one. A pair $(x, y)$ has $xy = e$ exactly when $y = x^{-1}$, so $X_2$ consists of the pairs $(x, x^{-1})$, one for each element $x$ of $G$, and rotation exchanges $(x, x^{-1})$ with $(x^{-1}, x)$. We shall come back to this in section 5.

## 3. The prime

Take $n = p$. Of the four things wanted in section 1, the construction gives the group, of order $p$; the set, with $|G|^{p-1}$ points; and the matching of fixed points with solutions of $a^p = e$. The proof of the theorem can now be read. Its Steps 1 to 4 are the construction you have just read, with $n = p$; what is new is in its first step, where $p$ divides the number of tuples, and in Steps 5 and 6.

::atom grp.actions.cauchy.proof-rotate-tuples-with-product-e

Step 5 is part 2 of the proposition of section 1: the number of points is a multiple of $p$, one fixed point is known, so there are at least $p$. The proof takes it from the congruence directly.

Notice where the element of order $p$ comes from. The proof does not name it. It counts a set in which such an element would show itself as a fixed tuple other than $(e, \dots, e)$, and the count leaves no room for there to be none.

::check check-04

An example shows the orbits that the proof never needs to look at.

::atom grp.actions.eg-rotation-proof-in-s3

::check check-05

## 4. What the count says besides

The proof used less than it found. It needed the number of solutions of $x^p = e$ to be more than one, and it showed that number to be a multiple of $p$. That is a theorem in its own right, and two more follow from it.

::atom grp.actions.solutions-of-x-to-the-p

Statement 3 speaks of subgroups, and the count was of elements. To pass from one to the other we need to know how the elements of order $p$ are distributed among the subgroups of order $p$. The answer needs no action, and the group need not be finite.

::atom grp.actions.count-of-elements-of-order-p

::atom grp.actions.count-of-elements-of-order-p.proof-partition-by-generated-subgroup

Now the theorem can be proved. Its first step is the count of section 3, taken this time from the construction and not from the proof of Cauchy's theorem.

::atom grp.actions.solutions-of-x-to-the-p.proof-read-off-the-fixed-tuples

The theorem gives both numbers modulo $p$ and neither of them exactly. A table of small cases shows how much that leaves open.

::atom grp.actions.eg-elements-of-order-p-in-small-groups

::check check-06

Two mistakes lie close to the theorem. The first reads "congruent to $1$" as "equal to $1$".

::atom grp.actions.false-unique-subgroup-of-order-p

::atom grp.actions.false-unique-subgroup-of-order-p.witness

The second takes a set whose size is a multiple of $p$ for a subgroup.

::atom grp.actions.false-solutions-of-x-to-the-p-form-a-subgroup

::atom grp.actions.false-solutions-of-x-to-the-p-form-a-subgroup.witness

## 5. The prime two

For $p = 2$ the theorem says that a finite group of even order has an element of order $2$, and it can be proved in two lines by a device that looks nothing like a set of tuples.

::atom grp.actions.eg-p-equals-two-by-inverses

The second part of the example is the remark that closed section 2: the set $X_2$ is a copy of $G$, and rotation is inversion. So the pairing of each element with its inverse is not a different proof for the prime $2$. It is the rotation proof, in the one case where the set that had to be built turns out to be the group itself.

The result for $p = 2$ is usually stated on its own, with a converse.

::atom grp.foundations.even-order-has-involution

An involution is an element of order $2$. The example above proves part 1, in the form "$|G|$ minus the number of solutions of $x^2 = e$ is even", and from it part 3 and one half of part 2: if $|G|$ is even, there is an involution. The other half of part 2 is the direction we set aside at the start: an involution has order $2$, and the order of an element divides the order of the group.

## 6. Why a prime

The opening example showed composite divisors that are the order of no element. Here is the claim as a claim, with the smallest group that refutes it.

::atom grp.actions.false-element-of-every-divisor-order

::atom grp.actions.false-element-of-every-divisor-order.witness

The witness names two places at which the rotation argument breaks for $d = 4$. They are different in kind, and the next two checks take them one at a time. The first is about the orbits.

::check check-07

So the argument of Step 5 fails for $d = 4$: there are orbits of two tuples, and the sizes of the orbits no longer show that the fixed tuples are a multiple of $4$ in number. In $V_4$ their number is a multiple of $4$ all the same. The second check asks what is then left of the proof.

::check check-08

The method of the proof, apart from the particular set, has been recorded on its own.

::atom tech.cyclic-shift-on-tuples

Statement 2 of the theorem of section 4 fails for a composite number as well. Step 2 of its proof used that a solution of $x^p = e$ other than $e$ has order $p$. For a composite $d$, a solution of $x^d = e$ other than $e$ need not have order $d$: in $V_4$ every element is a solution of $x^4 = e$, and none has order $4$.

::atom grp.actions.false-elements-of-order-d-congruence

::atom grp.actions.false-elements-of-order-d-congruence.witness

With both hypotheses in view, state the theorem once more.

::check check-09

Cauchy's theorem is a partial converse to Lagrange's, and the two together settle a question about groups of prime power order that neither settles alone.

::atom grp.actions.prime-power-order-by-elements

::atom grp.actions.prime-power-order-by-elements.proof-lagrange-one-way-cauchy-the-other

::check check-10

## 7. The proof among its neighbours

The fixed-point congruence has now been used once more, and it is worth setting this use beside the others. The comparison that follows has seven rows. The third is the proof of section 3. The first two concern the centre of a group of prime power order, and the last four concern subgroups of order a power of $p$ in a group whose order need not be such a power; if you have not met those arguments, read the three readings, the third row, and the second paragraph of "What the table shows".

::atom grp.actions.fixed-point-counts-compared

In the third row the group that acts was not looked for inside $G$. It was chosen for its order alone, and any cyclic group of order $p$ would serve, since the action was defined through the powers of a generator. The set was not given either. What the hypotheses of the theorem supplied was one number, $|G|$, and the fact that $p$ divides it; the set was made so that this fact would become a statement about its size.

## Work

The first problem is practice with the construction, on two groups. The second tests the theorem of section 4 and what it does not say. The third asks for a smallest example and a proof that it is smallest. The fourth is a use of Cauchy's theorem in one line.

::problem x.grp.actions.cauchy.01

::problem x.grp.actions.cauchy.04

::problem x.grp.actions.cauchy.16

::problem x.grp.actions.cauchy.12
