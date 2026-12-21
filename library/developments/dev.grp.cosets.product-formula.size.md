---
id: dev.grp.cosets.product-formula.size
title: How large is the set of products HK?
status: draft
checks: dev.grp.cosets.product-formula.size/checks/
proof_structure: dev.grp.cosets.product-formula.size/proof-structure.yaml
purpose: >-
  A first meeting with the product of two subgroups: the set HK, the fact that it need not be a
  subgroup, the formula for its size found by experiment and proved once by cutting HK into
  cosets of K, and the formula put to work at once.
assumes:
  - {atom: grp.foundations.subgroup, capability: apply}
  - {atom: grp.foundations.intersection-of-subgroups, capability: apply}
  - {atom: grp.cosets.coset-equality, capability: apply}
  - {atom: grp.cosets.cosets-same-size, capability: apply}
  - {atom: grp.cosets.lagrange, capability: apply}
  - {atom: grp.cosets.index, capability: read}
  - {atom: grp.order.uniform-fibres, capability: state}
---

Two subgroups $H$ and $K$ of a group $G$ always have a largest subgroup inside both of them, their intersection $H \cap K$. In the other direction matters are less tidy. The union $H \cup K$ is seldom a subgroup, and any subgroup that contains both $H$ and $K$ must contain every product $hk$ with $h \in H$ and $k \in K$. So the first thing to look at, on the way up from $H$ and $K$, is the set of these products.

This development asks the plainest question about that set: how many elements has it? The answer is a formula, which we shall find by experiment, prove once, and put to work at once. A second question will keep presenting itself beside the first, namely whether the set of products is a subgroup. It has no answer as clean as a formula, but it turns out that counting is one of the best ways to settle it.

Throughout, $G$ is a group with identity $e$, written multiplicatively unless we say otherwise.

## 1. The set of products

::atom grp.cosets.set-product

Only the first display is needed now. The cosets you know are the case in which one of the two sets is a single element, and the case we are after is the opposite one, in which both sets are subgroups: $S = H$ and $T = K$. There are then $|H| \cdot |K|$ products $hk$ to form, one for each pair $(h, k)$, and nothing in the definition says that they are different elements of $G$.

Start with the smallest group in which a product of two subgroups can fail to be a subgroup. In $S_3$ permutations are multiplied as maps, the right-hand factor acting first, so that $(1\,2)(2\,3)$ sends $3$ to $2$ and then to $1$.

::check check-01

Four pairs gave four different elements. That settles the size of this $HK$, and it settles something else as well. A subgroup of $S_3$ has order dividing $6$, by Lagrange's theorem, and $4$ does not divide $6$. So this set of products is not a subgroup, and we know it without testing closure. If you would like to see closure fail: $(1\,2\,3)$ lies in $HK$ and its square $(1\,3\,2)$ does not.

Any two different subgroups of order $2$ in $S_3$ would have served: they share only $e$, so they give four different products, and four is not a divisor of six. The library's record of the failure uses $(1\,3)$ where the check used $(2\,3)$.

::atom grp.cosets.false-product-is-subgroup

::atom grp.cosets.false-product-is-subgroup.witness

The witness names the obstruction, and the obstruction is the order of the factors. A product of two elements of $HK$ is $(hk)(h'k')$, with $kh'$ standing in the middle the wrong way round. In an abelian group that is no trouble. In general everything depends on how the set $KH$ sits relative to $HK$, and the two can differ: for the subgroups of the check, $KH = \lbrace e, (1\,2), (2\,3), (1\,3\,2) \rbrace$, which has $(1\,3\,2)$ where $HK$ has $(1\,2\,3)$.

There is a quick way to see that $KH$ must enter. The inverse of $hk$ is $k^{-1}h^{-1}$, an element of $KH$, and every element $kh$ of $KH$ is the inverse of the element $h^{-1}k^{-1}$ of $HK$. So the inverses of the elements of $HK$ are exactly the elements of $KH$. A subgroup contains the inverse of each of its elements, and each of its elements is the inverse of one of them; so if $HK$ is a subgroup, then $HK = KH$. The converse holds too.

::atom grp.cosets.product-is-subgroup

We have just proved that (a) implies (e). The step back from (e) to (a) is a short calculation with whole sets. It uses two of the rules for products of subsets ([[grp.cosets.set-product-laws]]): such products are associative, $(ST)U = S(TU)$, and a subgroup satisfies $HH = H$. Here is the calculation, with one reason left for you to supply.

::problem x.grp.cosets.product-of-subgroups.03

Condition (e) is an equality of sets. It says that each $kh$ can be rewritten as some $h'k'$, and it does not say that $hk = kh$. In an abelian group it always holds, so there $HK$ is always a subgroup. In general it has to be checked, and checking it by listing both sets is laborious. We shall return to the question with a quicker instrument in hand.

## 2. The evidence

How large is $HK$? It is the set of values of $|H| \cdot |K|$ products, so it has at most that many elements, and in the check it had exactly that many. At the other extreme take $K = H$: then $HK = HH = H$, and $|H|^2$ products give only $|H|$ elements. What happens between the extremes is best found by trying.

Two of the examples below are in $D_4$, the group of the eight symmetries of a square. Write $r$ for a quarter turn and $s$ for one of the reflections. The elements are $e, r, r^2, r^3$ and the four reflections $s, sr, sr^2, sr^3$, and they are multiplied by the rules $r^4 = e$, $s^2 = e$ and $rs = sr^{-1}$.

::check check-02

Put the numbers side by side with the orders of the subgroups:

$$\begin{array}{ccc} |H| \cdot |K| & |H \cap K| & |HK| \\ \hline 4 & 1 & 4 \\ 6 & 1 & 6 \\ 8 & 2 & 4 \\ 16 & 2 & 8 \end{array}$$

In every row the last number is the first divided by the second. That is a conjecture,

$$|HK| = \frac{|H| \cdot |K|}{|H \cap K|} ,$$

and four rows are not a proof. Notice that the third and fourth rows are of different kinds: in the third $H$ is contained in $K$ and $HK$ is just $K$, while in the fourth neither subgroup contains the other and $HK$ is the whole group.

## 3. Slabs

To see why the conjecture should be true, look at how $HK$ is put together. One more example, this time in the additive group $\mathbb{Z}/12$, where the set of products is written $H + K$ and a coset $h + K$. Let

$$H = \lbrace 0, 2, 4, 6, 8, 10 \rbrace, \qquad K = \lbrace 0, 3, 6, 9 \rbrace .$$

For each $h \in H$ the whole coset $h + K$ lies in $H + K$, and every element $h + k$ of $H + K$ lies in one of these cosets. So $H + K$ is a union of cosets of $K$, one for each element of $H$. Call them slabs. The slab of $0$ is $K$ itself, $\lbrace 0, 3, 6, 9 \rbrace$.

::check check-03

Six elements of $H$ name only three slabs, each slab twice, and $H + K$ has $3 \times 4 = 12$ elements. The pairs of names for one slab are $0$ and $6$, $2$ and $8$, $4$ and $10$: two elements of $H$ name the same slab exactly when they differ by $0$ or $6$, and $\lbrace 0, 6 \rbrace$ is $H \cap K$.

All of this is general. For subgroups $H$ and $K$ of any group, $HK$ is the union of the cosets $hK$ with $h \in H$. Two cosets of $K$ are equal or disjoint, and each has as many elements as $K$. So the size of $HK$ is $|K|$ times the number of different slabs, and the one thing to find out is when two elements $h$ and $h'$ of $H$ name the same slab. You have a criterion for that, $hK = h'K$ exactly when $h^{-1}h' \in K$, and here $h^{-1}h'$ is in $H$ as well.

::atom grp.cosets.product-formula

In part 1, $[H : H \cap K]$ is the index of $H \cap K$ in $H$: the number of left cosets of the subgroup $H \cap K$ of the group $H$. In the example it was $6 / 2 = 3$.

::atom grp.cosets.product-formula.proof-count-cosets-of-k-in-hk

::check check-04

The proof never asked whether $HK$ is a subgroup, and it could not have used the answer. The cosets of $K$ were taken in $G$, where they are known to be disjoint and of one size; the group in which Lagrange's theorem was applied is $H$. This is why the theorem can say "whether or not $HK$ is a subgroup", and why the formula gave the right count in $S_3$ for a set that is not a subgroup.

The counting in step 5 has a shape you have seen before. Send each $h \in H$ to its slab $hK$. Step 3 says that two elements have the same image exactly when they lie in the same coset of $H \cap K$, so the elements sent to any one slab form a coset of $H \cap K$ in $H$, and there are $|H \cap K|$ of them whichever slab it is. A map all of whose non-empty fibres have $m$ elements has a domain $m$ times as large as its image, by [[grp.order.uniform-fibres]]. Here that reads $|H| = |H \cap K| \cdot (\text{number of slabs})$, which is Lagrange's theorem for $H \cap K$ in $H$ met from the other side. The same principle, applied to the map sending each element of $HK$ to the slab it lies in, gives $|HK| = |K| \cdot (\text{number of slabs})$. The proof is one step taken twice.

Finally, part 1 of the theorem needs no finiteness. It is a one-to-one correspondence between two sets of cosets, and it holds for infinite subgroups as well as finite ones. We shall not use that here.

## 4. The formula at work

First make sure of the statement.

::check check-05

::check check-06

With the formula, the products of subgroups of a small group can be surveyed without multiplying anything. Here is all of $S_3$.

::atom grp.cosets.eg-products-in-s3

### Two large subgroups must meet

The set $HK$ lies inside $G$. So when $G$ is finite, $|HK| \le |G|$, which by the formula says $|H| \cdot |K| / |H \cap K| \le |G|$. Read as a statement about the intersection, this is a lower bound: subgroups that are large compared with $G$ cannot avoid each other.

::atom grp.cosets.intersection-lower-bound

Here $H$ and $K$ are subgroups of the finite group $G$. The bound is at its best when used together with Lagrange's theorem, which limits $|H \cap K|$ from the other side: it divides both $|H|$ and $|K|$.

::check check-07

### Recognising a factorisation

In the last check the count came out as $|HK| = |G|$. A subset of a finite set with as many elements as the whole set is the whole set, so there $G = HK$: every element of $G$ is a product $hk$. One says that $G$ *factorises* as $HK$. For a finite group the formula turns this into a condition on four numbers.

::atom grp.cosets.factorisation

::atom grp.cosets.factorisation-reverses

::atom grp.cosets.factorisation-iff-count

As before, $H$ and $K$ are subgroups of $G$. The reversal is the inversion argument of section 1 once more: the inverses of the elements of $HK$ are the elements of $KH$, and the inverses of the elements of $G$ are the elements of $G$. The numerical test is the count: $HK = G$ exactly when $|HK| = |G|$, that is, when $|H| \cdot |K| / |H \cap K| = |G|$.

A factorisation $G = HK$ is called *exact* when moreover $H \cap K = \lbrace e \rbrace$. For a finite group the criterion then reads $|G| = |H| \cdot |K|$: the $|H| \cdot |K|$ pairs $(h, k)$ give $|G|$ different products, as many as there are pairs, so every element of $G$ is $hk$ for exactly one pair.

::atom grp.cosets.eg-a5-as-a-product

::atom grp.cosets.eg-factorisations-of-s4

In none of these was a single product $hk$ computed. To show that sixty, or twenty-four, elements are all products, it was enough to find the intersection.

### A test for a subgroup, in one direction

We left open in section 1 how to decide whether $HK$ is a subgroup without listing $HK$ and $KH$. In a finite group the count decides many cases. If $HK$ is a subgroup, its order divides $|G|$. So if $|H| \cdot |K| / |H \cap K|$ does not divide $|G|$, then $HK$ is not a subgroup; this is how the four-element set in $S_3$ was dismissed. And if the count equals $|G|$, then $HK = G$, which is certainly a subgroup. When the count is a proper divisor of $|G|$, divisibility alone does not settle the question. Sometimes the other numbers do: if $|H \cap K| = |H|$, then $H$ lies in $K$ and $HK = K$. But in general they do not.

::atom grp.cosets.false-product-size-divides-means-subgroup

::atom grp.cosets.false-product-size-divides-means-subgroup.witness

::check check-08

## 5. What the proof did not ask

We set out to count $HK$ and we have counted it. It is worth being exact about what the division by $|H \cap K|$ has been shown to count, because the formula suggests more than the proof said.

In the proof the divisor counted names. Each slab $hK$ is named by exactly $|H \cap K|$ elements of $H$, the members of one coset of $H \cap K$ in $H$, and that is why there are $|H| / |H \cap K|$ slabs. So far the division is understood.

The formula can also be read another way. There are $|H| \cdot |K|$ pairs $(h, k)$ and $|H| \cdot |K| / |H \cap K|$ elements of $HK$. So, for finite $H$ and $K$, an element of $HK$ is a product $hk$ in $|H \cap K|$ ways *on average*. An average settles little: six things can be sent onto three with $1$, $2$ and $3$ of them going to the three targets just as well as with $2$, $2$ and $2$. Is every element of $HK$ a product in exactly $|H \cap K|$ ways, the same number for each? The proof did not ask. It counted the names of slabs and never set two products $hk$ and $h'k'$ side by side. It also treated the two subgroups differently, cutting $HK$ into cosets of $K$ and counting them inside $H$, although the formula does not change when $H$ and $K$ are exchanged.

The answer is not far from what we already have, and it does not depend on anything being finite. That question, in how many ways an element of $HK$ can be written and why, is the subject of the development that follows this one.

## Work

The first problem is a computation in $D_4$ of the kind done in section 1. The second asks you to find the false step in an argument that would make every $HK$ a subgroup. The third uses the formula in $S_4$, where listing is no longer attractive. The fourth takes the proof of part 1 of the theorem apart and asks you to reassemble it. The last is a factorisation of $S_n$ to be proved.

::problem x.grp.cosets.product-of-subgroups.01

::problem x.grp.cosets.product-of-subgroups.08

::problem x.grp.cosets.product-of-subgroups.05

::problem x.grp.cosets.product-of-subgroups.09

::problem x.grp.cosets.product-of-subgroups.14
