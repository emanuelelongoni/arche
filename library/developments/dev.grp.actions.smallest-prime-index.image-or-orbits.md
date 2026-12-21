---
id: dev.grp.actions.smallest-prime-index.image-or-orbits
title: Why is a subgroup of smallest prime index normal?
status: draft
commission: the entry "smallest-prime" in docs/vision/maps/coset-actions.md (inquiry "coset actions", issue 583, the spine)
checks: dev.grp.actions.smallest-prime-index.image-or-orbits/checks/
purpose: >-
  For a reader who knows that a subgroup of index 2 is normal and has met the action of a group
  on the cosets of a subgroup: what takes the place of 2 at a larger index. In a finite group a
  subgroup whose index is the smallest prime dividing the order is normal. The theorem is proved
  twice on the one action, first by the order of the group of permutations that the subgroup
  produces and then by the sizes of its orbits. Each proof is run where the hypothesis fails,
  the two are compared, and the first is used as a method at an index that is not a prime.
assumes:
  - {atom: grp.actions.n-factorial, capability: state}
  - {atom: grp.actions.coset-action, capability: read}
  - {atom: grp.cosets.lagrange, capability: apply}
  - {atom: grp.actions.orbit-stabiliser-finite-count, capability: apply}
  - {atom: grp.actions.orbits-partition, capability: apply}
  - {atom: grp.cosets.index-two-normal, capability: state}
  - {atom: grp.cosets.normal-subgroup, capability: read}
  - {atom: grp.cosets.coset-equality, capability: apply}
  - {atom: grp.cosets.index, capability: read}
  - {atom: grp.cosets.double-coset, capability: read}
  - {atom: grp.cosets.product-formula, capability: apply}
---

A subgroup of index $2$ is normal. You have met this, and it is worth a second look, because the reason usually given for it cannot be repeated at any other index.

::atom grp.cosets.index-two-normal

The reason is in the first conclusion. There is only one place for a second coset to be: a left coset other than $H$ is the complement of $H$, and so is a right coset other than $H$. With three cosets the complement of $H$ is made of two left cosets, and there is more than one way to cut a set in two. So the argument gives nothing at index $3$. That does not yet show that the conclusion fails there. Try it in $S_3$.

::check check-01

::atom grp.actions.false-prime-index-is-normal

So a prime index is not enough, and yet the prime $2$ is. The question of this development is what $2$ has that $3$ lacked in $S_3$. For finite groups the answer will be that $2$, when it divides the order of a group, is the smallest prime that does, and that $3$ was not the smallest prime dividing the order of $S_3$; and the way to that answer is a proof for index $2$ that does not count the complement.

## 1. Index two, by an action

A group $G$ acts on the set of left cosets of a subgroup $H$ by left multiplication, $x \cdot yH = xyH$. The kernel of this action, the set of elements that move no coset, is a normal subgroup of $G$. The theorem on index $2$ has a proof that uses nothing else.

The proof below was written as the third of three proofs of that theorem, and its heading and one phrase show it. "Part 2" is the second conclusion above. What it takes from "Proof A" is that $H$ has two left cosets, $H$ and $G \setminus H$, which is in the first conclusion above.

::atom grp.cosets.index-two-normal.proof-action-on-the-two-cosets

Find the sentence that used the number two. It is the last but one of the paragraph headed "$H \subseteq N$": a permutation of a two-point set that fixes one point must fix the other. The rest would read the same at any index. If $x$ moves no coset then $xH = H$ and $x \in H$; and an element $h$ of $H$ fixes the coset $H$, since $hH = H$.

So let $H$ have $p$ cosets. An element of $H$ fixes one of them and permutes the other $p - 1$, and $H$ is the kernel, and so is normal, exactly when no element of $H$ moves any of those $p - 1$ cosets. When $p = 2$ there is one coset left and nowhere to move it. When $p > 2$ something must be known that prevents the movement, and there are two things to measure: the group of permutations of the $p - 1$ cosets that the elements of $H$ produce, and the orbits into which $H$ sorts those cosets. Each measurement gives a proof of one theorem.

## 2. The theorem

::atom grp.actions.smallest-prime-index

::check check-02

The theorem on index $2$ asked nothing of $G$. This one speaks of $|G|$, and so of a finite group. For a given group it speaks of one index only.

::check check-03

Before the proofs, here is the case we started from, seen as a case of the theorem.

::atom tech.use-the-smallest-prime-divisor.eg-index-two

## 3. First proof: the permutations that the subgroup produces

Let $N$ be the kernel of the action of $G$ on the cosets of $H$. The study of that action (`grp.actions.n-factorial`) found that $N$ is the core of $H$.

::atom grp.cosets.core

So $N$ is a normal subgroup of $G$ inside $H$, and $H$ is normal exactly when $H = N$: if $H = N$ then $H$ is normal because $N$ is, and if $H$ is normal then $H$ is a normal subgroup of $G$ contained in $H$, so it lies in the largest such, which is $N$. The same study bounded the distance from $H$ down to $N$.

::atom grp.actions.coset-stabiliser-core-factorial-index

The second paragraph of that statement says where $n - 1$ comes from. It is worth saying what the number $[H : N]$ counts. Two elements $h$ and $h'$ of $H$ permute the cosets of $H$ in the same way exactly when $h^{-1}h'$ moves no coset, that is, when $h^{-1}h' \in N$, that is, when $hN = h'N$. So $[H : N]$ is the number of different permutations of the cosets that the elements of $H$ produce. This is the first of the two measurements.

Try the statement at small indices. For $n = 2$ it says that $[H : N]$ divides $1! = 1$. So $H = N$, which is normal: the theorem on index $2$ once more, and still for any group, since the statement asks only that the index be finite. For $n = 3$ it says that $[H : N]$ divides $2$, so that $[H : N]$ is $1$ or $2$. In $S_3$ with $H = \lbrace e, (1\,2) \rbrace$ it is $2$: the first check found a conjugate of $H$ other than $H$, and two different subgroups of order $2$ have only $e$ in common, so $N = \lbrace e \rbrace$.

What could exclude the value $2$? Suppose that $G$ is finite. By Lagrange's theorem $[H : N]$ divides $|H|$, and $|H|$ divides $|G|$. So if $G$ has odd order and $H$ has index $3$, then $[H : N]$ is odd and divides $2$; it is $1$, and $H$ is normal. In $S_3$ the order is even and the argument has nothing to say. What made it work was that the primes dividing $2!$ did not divide $|G|$. Here is the same argument for any prime.

::atom grp.actions.smallest-prime-index.proof-index-of-core-divides-p-minus-one-factorial

::check check-04

## 4. Second proof: the orbits of the subgroup

The first proof never looked at a coset. It took one divisibility from the earlier study and did arithmetic. The second proof looks at where the cosets go. Let $G$ stop acting and let only $H$ act on the cosets of $H$. The cosets then fall into orbits of $H$. One orbit is known, the coset $H$ by itself. Before the proof, see the orbits in the example that failed.

::check check-05

In $S_3$ there is an orbit of two cosets, and two divides the order of the group. The proof shows that under the hypothesis of the theorem no size is available to an orbit except $1$.

::atom grp.actions.smallest-prime-index.proof-orbits-of-h-on-cosets-are-points

::check check-06

Step 4 can be read apart from the theorem. It uses neither $p$ nor finiteness: for a subgroup $H$ of any group, if $H$ fixes every coset of $H$ then $H$ is normal. The converse holds as well. If $H$ is normal then $a^{-1}ha \in H$ for all $h \in H$ and $a \in G$, and $a^{-1}ha \in H$ says that $haH = aH$. So a subgroup $H$ is normal exactly when $H$, acting on its own cosets, fixes each of them. (The library has this as conditions (a) and (b) of `grp.actions.normality-on-the-coset-space`.) This is what the proof for index $2$ showed directly, and what the first section asked for: that no element of $H$ moves a coset.

Both proofs can now be run where the hypothesis fails, to see the step at which each stops.

::atom grp.actions.false-prime-index-is-normal.witness

The last part of that witness is about the order of a subgroup, not its index, and it leads to another subject; nothing here depends on it.

The smallest prime is one extreme. The same sentence with the largest prime is false.

::atom grp.actions.false-largest-prime-index-is-normal

::atom grp.actions.false-largest-prime-index-is-normal.witness

::check check-07

## 5. Two measurements on one action

The two proofs share their beginning and their arithmetic, and it is fair to ask whether they are one proof told twice.

::atom grp.actions.smallest-prime-index.proof-orbits-of-h-on-cosets-are-points.comparison

::check check-08

The orbits that the second proof measures have appeared before under another name.

::atom grp.actions.orbits-on-cosets-are-double-cosets

Read it with $K = H$. The union of the cosets in the orbit of $aH$ is the double coset $HaH$, and the orbit of $aH$ has $[H : H \cap aHa^{-1}]$ points. When the orbit of $aH$ is the single coset $aH$, its union is $aH$, so $HaH = aH$. In these terms the second proof shows that, under the hypothesis of the theorem, every double coset $HaH$ is a single left coset. And the last formula of the statement, with $[G : H] = p$, is the sum that the proof studies: $p$ is a sum of indices $[H : H \cap g_i H g_i^{-1}]$, one for each orbit. One of them is $1$, the term of the coset $H$. Each is the index of a subgroup of $H$, and so divides $|H|$ when $H$ is finite. The proof shows that such a sum, under the hypothesis, has $p$ terms all equal to $1$. In $S_3$ the sum was $3 = 1 + 2$.

## 6. When the index is not a prime

Look again at step 3 of either proof. A prime $q$ was found that is smaller than the index and divides a certain number, and the hypothesis on $p$ was used to say that there is no such prime. The number was $[H : N]$ in the first proof and the size of an orbit of $H$ in the second, and in both proofs it divides $|H|$: step 2 of the first proof writes $|H| = m\,|N|$, and step 2 of the second says that $|O|$ divides $|H|$. Nothing in this required the index to be a prime. What was needed is that no prime smaller than the index divides $|H|$.

::atom grp.actions.small-primes-missing-from-h

It has two proofs, as the theorem had. Here is the one by the core; its last part names the other.

::atom grp.actions.small-primes-missing-from-h.proof-squeeze-the-index-of-the-core

The two divisibilities of that proof are there whether or not the hypothesis on the primes holds, and they can be used as a method.

::atom grp.actions.eg-normal-by-core-arithmetic

::check check-09

Where the greatest common divisor is not $1$ the method decides nothing in either direction. It does not say that $H$ is normal, and it does not say that $H$ is not.

## 7. What the theorem does not say

Three readings of the theorem go beyond it. The first is that the subgroup it speaks of exists.

::atom grp.actions.false-smallest-prime-index-exists

::atom grp.actions.false-smallest-prime-index-exists.witness

The second is the converse.

::atom grp.actions.false-normal-only-if-smallest-prime

::atom grp.actions.false-normal-only-if-smallest-prime.witness

The third is that the smallest prime may be replaced by its square. To see what goes wrong, make the squeeze of the first proof on $[G : N]$ in place of $[H : N]$. The study of the action on cosets gives that $[G : N]$ divides $n!$ when $[G : H] = n$, and $[G : N]$ divides $|G|$ when $G$ is finite.

::atom tech.use-the-smallest-prime-divisor.eg-index-p

::atom tech.use-the-smallest-prime-divisor.false-index-p-squared

::atom tech.use-the-smallest-prime-divisor.false-index-p-squared.witness

The step that both proofs share, a prime that would have to be smaller than the smallest, is recorded in the library as a technique of its own. Of the three uses it lists, the first is the theorem of this development. The other two are not treated here.

::atom tech.use-the-smallest-prime-divisor

## Work

The first problem asks for three decisions, each with a proof or a witness. The second applies the theorem where every prime in sight is the same. The third needs section 6. In the fourth a proof is to be put in order, and two of the lines offered do not belong to it.

::problem x.grp.actions.n-factorial.03

::problem x.grp.actions.n-factorial.04

::problem x.grp.actions.n-factorial.06

::problem x.grp.actions.n-factorial.09
