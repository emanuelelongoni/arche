---
id: dev.grp.cosets.product-formula.ambiguity
title: How many ways can an element of HK be written?
status: draft
trial: stage 1 gluing trial; see docs/vision/gluing-trial.md
purpose: >-
  For a reader who has met the product formula and one proof of it, and wants command of it:
  what the division by |H ∩ K| counts, where each hypothesis is spent, the same count in three
  coordinate systems, and the first place the count goes wrong.
assumes:
  - {atom: grp.foundations.subgroup, capability: apply}
  - {atom: grp.foundations.intersection-of-subgroups, capability: apply}
  - {atom: grp.cosets.coset-equality, capability: apply}
  - {atom: grp.cosets.lagrange, capability: apply}
  - {atom: grp.actions.orbit-stabiliser-bijection, capability: state}
  - {atom: grp.cosets.product-formula, capability: state}
---

You have seen the formula

$$|HK| = \frac{|H| \cdot |K|}{|H \cap K|}$$

for finite subgroups $H$ and $K$ of a group, and you have seen it proved. This development assumes as much. Its subject is what remains to be understood once the proof has been checked.

A formula of this shape says that something has been counted $|H \cap K|$ times too often. We shall ask what, exactly, is being overcounted, and we shall insist on an answer more precise than a number. The answer will turn out to be visible in three different ways, each of which makes one of the others look like a change of coordinates. At the end we shall alter the problem slightly and watch the count fail, which is the surest test of whether we knew why it worked.

Everything turns on the set of products.

::atom grp.cosets.product-set

Only the first sentence is needed at once. The rest will be drawn on as we go.

::check
In $S_3$ take $H = \lbrace e, (1\,2) \rbrace$ and $K = \lbrace e, (1\,3) \rbrace$. There are four pairs $(h, k)$. Write down the four products $hk$. How many different elements do you get?

Now take $H = K = A_3 = \lbrace e, (1\,2\,3), (1\,3\,2) \rbrace$. There are nine pairs. How many different products?
::answer
In the first case the products are $e$, $(1\,2)$, $(1\,3)$ and $(1\,2)(1\,3) = (1\,3\,2)$: four pairs, four elements, each written once. In the second, $HK = A_3$: nine pairs, three elements. Each element of $A_3$ is written three times, for instance $e = e \cdot e = (1\,2\,3)(1\,3\,2) = (1\,3\,2)(1\,2\,3)$.
::end

In the first case $H \cap K$ has one element, and every product is written once. In the second it has three, and every product is written three times. That each element should be written *the same number of times* is not obvious, and it is the whole content of the formula. A sum of unequal contributions would give no formula at all.

## 1. One element with two addresses

Suppose an element of $HK$ has been written in two ways,

$$hk = h'k', \qquad h, h' \in H, \quad k, k' \in K .$$

What can be said about the relation between the two expressions?

::check
Before reading on: from the equation $hk = h'k'$, produce a single element of $G$ which you can show lies in $H$ and also lies in $K$.
::answer
Move the letters from $H$ to the left and the letters from $K$ to the right. Multiplying on the left by $h^{-1}$ and on the right by $k'^{-1}$ gives

$$k k'^{-1} = h^{-1} h' .$$

The right-hand side is built from elements of $H$, the left-hand side from elements of $K$. It is one element, so it lies in $H \cap K$.
::end

The equation had the letters of $H$ and of $K$ interleaved. There is essentially one thing to do with such an equation, which is to sort the letters, and sorting them produces an element with two addresses. Call it $x$. Then $h' = hx$, and a line of algebra gives $k' = x^{-1}k$. So any second expression is obtained from the first by passing an element of $H \cap K$ across the gap between the two factors:

$$hk = (hx)(x^{-1}k) .$$

Read from right to left, this is something you could have written down at the start: inserting $x x^{-1}$ in the middle of $hk$ changes nothing, and if $x$ lies in both subgroups, the two new factors are again in $H$ and in $K$. What the sorting argument adds is that there is no other way for two products to agree.

::atom grp.cosets.product-fibres

::atom grp.cosets.product-fibres.proof-solve-for-the-overlap

::check
In $S_3$ with $H = K = A_3$, start from the expression $(1\,2\,3) = e \cdot (1\,2\,3)$. Use the lemma to write down the other two expressions of $(1\,2\,3)$ as a product, without searching for them.
::answer
Pass each $x \in A_3$ across. With $x = (1\,2\,3)$: $\bigl(e \cdot (1\,2\,3),\ (1\,2\,3)^{-1}(1\,2\,3)\bigr) = \bigl((1\,2\,3),\ e\bigr)$. With $x = (1\,3\,2)$: $\bigl((1\,3\,2),\ (1\,3\,2)^{-1}(1\,2\,3)\bigr) = \bigl((1\,3\,2),\ (1\,3\,2)\bigr)$, and indeed $(1\,3\,2)^2 = (1\,2\,3)$.
::end

The lemma is usually remembered as a count: each element of $HK$ has $|H \cap K|$ expressions. It says more than that. The set of expressions of a given element is not merely of the same size as $H \cap K$; once one expression has been chosen, the others are *labelled* by the elements of $H \cap K$, with the chosen one labelled by $e$.

::atom grp.cosets.product-fibre-inverse

Notice what is and is not canonical here. The bijection $\varphi$ depends on the pair $(h, k)$ we began with. A different starting expression gives a different labelling of the same set. The set of expressions of $g$ looks like $H \cap K$ from the point of view of any one of its members, but it has no member that is entitled to be called the identity. We shall not pursue this observation here, but it is the right way to remember the lemma.

### Where the hypotheses are spent

It is worth going through the proof of the lemma once more with a single question in mind: at which lines did we use that $H$ and $K$ are subgroups, and not merely subsets?

::check
Find every place in the proof of the lemma where closure of $H$ or $K$ under products or inverses is used. Then say what in the proof used that $G$ is finite, and what used that $HK$ is a subgroup.
::answer
Closure is used three times. To see that $x = h^{-1}h'$ lies in $H$ we need $H$ closed under inverses and products; to see that $x = kk'^{-1}$ lies in $K$ we need the same of $K$. In the converse, $hx \in H$ needs closure of $H$ under products, and $x^{-1}k \in K$ needs closure of $K$ under inverses and products. Finally, distinct $x$ give distinct pairs by cancellation in $G$.

Nothing used that $G$ is finite; the lemma holds with infinite cardinals. Nothing used that $HK$ is a subgroup, and in general it is not one.
::end

So the subgroup hypothesis is spent entirely on making the fibres uniform. Without it the fibres exist but have different sizes, and no division is possible. Here is the smallest case in which that happens.

::atom grp.cosets.false-product-formula-for-subsets

::atom grp.cosets.false-product-formula-for-subsets.witness

## 2. First coordinates: sort the pairs by their product

With the lemma in hand the formula is a matter of bookkeeping. The pairs $(h, k)$ form a set of size $|H| \cdot |K|$; sort them according to the element $hk$ they produce.

::atom grp.cosets.product-formula.proof-fibres-of-multiplication

The move is general and worth carrying away apart from this theorem: to count the domain of a map, add up the sizes of its fibres; and if the fibres all have the same size, the sum is a product. The work is never in the adding up. It is in knowing the fibres, and that was done in the lemma.

The proof asked nothing of the set $HK$ except that it be the image of the multiplication map. In particular it did not ask $HK$ to be a subgroup, and the formula holds when it is not.

::atom grp.cosets.false-product-is-subgroup

::atom grp.cosets.false-product-is-subgroup.witness

In the witness, $|HK| = 2 \cdot 2 / 1 = 4$, as the formula says, in a group of order $6$. This has a use which is easy to overlook. Since $HK$ is a subset of $G$ whether or not it is a subgroup, $|HK| \le |G|$ always, and so two large subgroups of a finite group are forced to meet in a large subgroup.

::problem x.grp.cosets.product-of-subgroups.12

## 3. Second coordinates: slabs of $K$

The first proof never mentions a coset. That is a merit, but it is also a sign that we have not yet looked at $HK$ itself. Let us look at it.

For each $h \in H$ the coset $hK$ lies inside $HK$, and $HK$ is the union of these cosets. So $HK$ is made of whole slabs, each a left coset of $K$ and each of size $|K|$. Different $h$ may give the same slab. The size of $HK$ is therefore $|K|$ times the number of distinct slabs, and everything depends on one question.

::check
For $h, h' \in H$, when is $hK = h'K$? Answer in terms of $h^{-1}h'$, and then say which subgroup of $H$ governs the answer.
::answer
$hK = h'K$ exactly when $h^{-1}h' \in K$. Since $h^{-1}h'$ lies in $H$ in any case, this is the condition $h^{-1}h' \in H \cap K$, which says that $h$ and $h'$ lie in the same left coset of $H \cap K$ in $H$. So the slabs correspond to the cosets of $H \cap K$ in $H$.
::end

The element $h^{-1}h'$ is the same $x$ as before. In the first proof it was the label on a second expression of one element; here it is the difference between two names for one slab.

::atom grp.cosets.product-formula

::atom grp.cosets.product-formula.proof-count-cosets-of-k-in-hk

This proof establishes more than the first. Its first part involves no counting and no finiteness: it is a bijection between two sets of cosets, valid in any group. The formula for $|HK|$ is what the bijection says when the sets happen to be finite. The following exercise lives entirely in the infinite case, where there is no formula to apply and only the bijection is available.

::problem x.grp.cosets.product-of-subgroups.04

::atom grp.cosets.product-formula.proof-count-cosets-of-k-in-hk.comparison

## 4. Third coordinates: an orbit

We have counted by the fibres of a map out of $H \times K$, and found the fibres uniform. You know a general reason for the fibres of a map to be uniform: when the map is an orbit map $g \mapsto g \cdot x$ of a group action, its fibres are the cosets of a stabiliser. The multiplication map $(h, k) \mapsto hk$ is not a homomorphism, since $H \times K$ multiplies its two coordinates independently while $hk \cdot h'k'$ interleaves them. But a map can be an orbit map without being a homomorphism.

::atom tech.fibres-are-cosets

::atom tech.fibres-are-cosets.eg-a-product-set-in-a4

There is a small discrepancy between this and section 1, and it repays attention. The orbit map here is $\pi(h, k) = hk^{-1}$, not our multiplication map $\mu(h, k) = hk$; and its fibre through $(h_0, k_0)$ consists of the pairs $(h_0 x, k_0 x)$, whereas the fibre of $\mu$ through $(h, k)$ consists of the pairs $(hx, x^{-1}k)$. Are these the same fact?

::check
Let $J : H \times K \to H \times K$ be the bijection $J(h, k) = (h, k^{-1})$. Check that $\mu = \pi \circ J$. Then apply $J$ to a typical member $(hx, x^{-1}k)$ of a fibre of $\mu$, and recognise the result.
::answer
$\pi(J(h, k)) = \pi(h, k^{-1}) = h (k^{-1})^{-1} = hk = \mu(h, k)$. And

$$J(hx,\ x^{-1}k) = (hx,\ k^{-1}x) = (h, k^{-1}) \cdot (x, x) .$$

So $J$ carries the fibre of $\mu$ through $(h, k)$ onto the left coset of the diagonal subgroup $\lbrace (x, x) : x \in H \cap K \rbrace$ through $(h, k^{-1})$, and that diagonal subgroup is the stabiliser of $e$.
::end

So the first proof *is* the orbit–stabiliser count, written in coordinates in which the second factor has been inverted. This also explains why the resemblance did not hand us a homomorphism: $J$ is a bijection of sets, and inversion in $K$ does not respect multiplication unless $K$ is abelian.

The three accounts now line up. The same element $x$ of $H \cap K$ appears as the label on an expression (section 1), as the difference between two names of a slab (section 3), and as an element $(x, x)$ of a stabiliser (here). None of the three is the true one. But they are not equally strong, and it is useful to know what each can do that the others cannot: the first needs nothing but the group axioms and gives only the finite count; the second gives a statement about arbitrary groups; the third says *why* the fibres had to be uniform, and tells us where to look when they are not.

## 5. Where the count goes wrong

A count that we understand should fail when we expect it to. Change the map slightly: fix $g \in G$ and consider

$$(h, k) \longmapsto hgk$$

from $H \times K$ onto the double coset $HgK$. For $g = e$ this is the multiplication map. It is tempting to suppose that the fibres are again of size $|H \cap K|$.

::check
Before reading on, run the argument of section 1 on the equation $hgk = h'gk'$. Sort the letters as before. In which two subgroups does the resulting element lie?
::answer
Multiplying on the left by $h^{-1}$ and on the right by $k'^{-1}g^{-1}$ gives

$$h^{-1}h' = g\,(k k'^{-1})\,g^{-1} .$$

The left side lies in $H$. The right side lies in $gKg^{-1}$, not in $K$. So the element with two addresses lives in $H \cap gKg^{-1}$.
::end

::atom tech.count-two-ways.false-double-coset-size

::atom tech.count-two-ways.false-double-coset-size.witness

Nothing went wrong with the method. Sorting the letters still produces an element with two addresses; what changed is one of the addresses. The orbit picture says the same thing in its own terms: the stabiliser moved.

::atom grp.actions.orbits-on-cosets-are-double-cosets

The product formula is the case $g = e$ of the third part. It is the one double coset in which the two subgroups being intersected are the two we started with.

## Work

The problems below are in increasing order of demand. The first asks only for the lemma. The second uses the formula as a constraint on a group, in the manner of the earlier exercise with orders $12$ and $18$. The third is harder and its method is not announced. The last is an investigation, and you should expect it to take more than one sitting.

::problem x.grp.cosets.product-of-subgroups.10

::problem x.grp.cosets.product-of-subgroups.13

::problem x.grp.cosets.product-of-subgroups.17

::problem x.grp.cosets.product-of-subgroups.19
