---
id: dev.grp.cosets.product-formula.without-finiteness
title: What survives of the formula when nothing is finite?
status: draft
checks: dev.grp.cosets.product-formula.without-finiteness/checks/
proof_structure: dev.grp.cosets.product-formula.without-finiteness/proof-structure.yaml
purpose: >-
  For a reader who can reproduce the proof of the product formula that counts the cosets of K
  inside HK: the bijection at the heart of that proof in an arbitrary group, what it gives when
  indices take the place of orders, and a test of each consequence against infinite groups, to
  learn which statements about orders have an index form and which do not.
assumes:
  - {atom: grp.cosets.index, capability: state}
  - {atom: grp.cosets.index-multiplicative, capability: apply}
  - {atom: grp.cosets.product-formula.proof-count-cosets-of-k-in-hk, capability: reconstruct}
  - {atom: grp.cosets.coset-equality, capability: apply}
  - {atom: grp.cosets.product-set, capability: read}
---

The product formula

$$|HK| = \frac{|H| \cdot |K|}{|H \cap K|}$$

is a statement about finite subgroups. Put two subgroups of $\mathbb{Z}$ into it, say $6\mathbb{Z}$ and $10\mathbb{Z}$, and every symbol on the page becomes "infinite"; the right-hand side is a quotient that means nothing. One is inclined to say that the formula does not apply and to leave it there.

But one of the proofs of the formula, the one you can reproduce, was not really about sizes. It cut $HK$ into slabs, the cosets $hK$ with $h \in H$, and it found which $h$ give the same slab. Only in its last line did it multiply the number of slabs by the size of a slab. Everything before that line was a statement about sets of cosets, true in any group, and it was remarked at the time that this first part "involves no counting and no finiteness".

This development takes that remark seriously. We shall put the last line aside, keep the rest, and ask what it is worth on its own. The answer is a small theory: the same facts that the formula gives for finite subgroups reappear, in a group of any size, for subgroups of finite *index*. And since we are leaving the finite world deliberately, each fact will be tested against infinite groups before we believe it. Some pass. Some fail, and each failure shows where a proof was quietly counting.

First, the slabs in $\mathbb{Z}$, where nothing can be counted except cosets.

::check check-01

## 1. The bijection, on its own

Here is the first part of the slab proof, stated without the formula it was once a step towards. Throughout, $H$ and $K$ are subgroups of a group $G$, and $HK$ is the set of products $hk$; nothing is assumed finite unless it is said.

::atom grp.cosets.index-of-intersection

::atom grp.cosets.index-of-intersection.proof-inject-cosets

The element $h^{-1}h'$ is the one you met in the slab proof, the difference between two names of one slab. Nothing in the first two paragraphs of the proof cares how many slabs there are.

The same bijection turns up in two other places, and it is worth knowing why it keeps being rediscovered. It is the first part of the product formula. And it is what is left of the second isomorphism theorem, $H/(H \cap K) \cong HK/K$, when the hypothesis that $K$ is normal in $G$ is taken away. Without that hypothesis neither quotient group is guaranteed to exist: $H \cap K$ need not be normal in $H$, and $HK$ need not even be a subgroup. (Either may happen to exist in a particular case; nothing guarantees it.) The map between the two sets of cosets needs no such guarantee. It is always there, and it is always a bijection onto the cosets of $K$ inside $HK$. That story belongs with the comparison between the product formula and Grassmann's formula for dimensions, and is told there; here we only use the map.

The theorem has two numbered consequences, and they are not of the same kind. The first asks for nothing. The second begins "if $[G:K]$ is finite". When a hypothesis of finiteness appears in the middle of a theorem about arbitrary groups, the right reflex is to ask what exactly it is paying for.

::check check-02

Statement 2 uses the finiteness of $[G:K]$ twice, and the two uses are worth telling apart. The first is harmless: a set that injects into a finite set is finite, so $[H : H \cap K]$ is a whole number at most $[G:K]$. Without finiteness this simply becomes statement 1, an inequality between cardinals. The second is the one that matters: the inference from *the two sets have the same size* to *this particular injection between them is onto*. For finite sets that inference is free. For infinite sets it is false, and $2\mathbb{Z}$ and $\lbrace 0 \rbrace$ in $\mathbb{Z}$ are the witness: the two sets of cosets are both countably infinite, and $\varphi$ misses every odd number.

Notice what did survive. *The map $\varphi$ is a bijection if and only if $HK = G$*: that sentence is true in every group and mentions no number. The version with numbers, $[H : H \cap K] = [G:K]$ if and only if $HK = G$, is the shadow it casts when the sets are finite. This will be the pattern of the whole development, and it is worth stating with some care. An injection gives an inequality between cardinals, and a bijection an equality; those pass to infinite sets unharmed. What does not pass is the return journey, from an equality of sizes to a conclusion about a particular map. Every failure we shall meet in an infinite group is a failure of that return journey, or of an induction asked to cover infinitely many cases.

The habit of mind has a name in the library.

::atom tech.test-against-infinite-groups

It is worth pausing on the phrase "nothing is finite", because the bijection does not care what is finite, and different hypotheses of finiteness draw different things from it.

- $H$ and $K$ may be finite, in a group of any size. Then $H/(H \cap K)$ is finite, and so is the set it is in bijection with, the *image* of $\varphi$: the cosets of $K$ inside $HK$. Multiplying their number by $|K|$ gives the product formula. The target $G/K$ may perfectly well be infinite. Among the symmetries of the real line, the reflections $x \mapsto -x$ and $x \mapsto 1 - x$ each generate a subgroup of order $2$, the two subgroups meet in the identity, and their product set has $2 \cdot 2 / 1 = 4$ elements; it consists of two cosets of $K$, out of infinitely many.
- $H$ and $K$ may have finite index, again in a group of any size. Now the target $G/K$ is finite, and the arithmetic of whole numbers becomes available for indices. This is the case the rest of the development works out. The subgroups are large, not small, and they are measured from the top of the group downwards.
- Neither need hold, and the theorem is still not empty. Its first statement is then an inequality between cardinals, and a relative index may be finite even so: in $\mathbb{Z} \times \mathbb{Z}$, the subgroups $H = \mathbb{Z} \times \lbrace 0 \rbrace$ and $K = 2\mathbb{Z} \times \lbrace 0 \rbrace$ are infinite and of infinite index, and $[H : H \cap K] = 2$. Or take $H = \mathbb{Z} \times \lbrace 0 \rbrace$ and $K = \lbrace 0 \rbrace \times \mathbb{Z}$ in the same group. Here $HK = G$, so $\varphi$ is a bijection from $H$, whose intersection with $K$ is trivial, to the set of cosets of $K$: these are the vertical lines, and the horizontal axis meets each of them exactly once. That is a true and useful sentence in which both sets are infinite.

Before going on, it is as well to see the theorem at work in a finite group where $HK$ is not a subgroup, so that "the cosets of $K$ inside $HK$" cannot be confused with the cosets of $K$ in some subgroup.

::check check-03

## 2. From the top of the group: Poincaré's inequality

The bijection compares $H$ with $G$ by way of $K$. To make it speak about $H \cap K$ as a subgroup of $G$ we need one more tool, and it is the one you already have for passing between a group and a subgroup: the tower law. Go down from $G$ to $H$, and then from $H$ to $H \cap K$. The first step costs $[G:H]$ and the second costs $[H : H \cap K]$, which the bijection has just bounded.

::atom grp.cosets.poincare

::atom grp.cosets.poincare.proof-tower-then-inject

In a finite group this theorem is something you knew under another description. Divide through: with all orders finite, $[G : H \cap K] \le [G:H]\,[G:K]$ says

$$\frac{|G|}{|H \cap K|} \le \frac{|G|}{|H|} \cdot \frac{|G|}{|K|}, \qquad\text{that is,}\qquad \frac{|H| \cdot |K|}{|H \cap K|} \le |G| .$$

The left-hand side is $|HK|$. So for a finite group Poincaré's inequality says that $HK$ fits inside $G$, which is the humblest remark one can make about the product formula, and which you may have used to show that two large subgroups of a finite group must meet. What is new is that the inequality, unlike the remark, makes sense and is true when $G$ is infinite. It then says something that no statement about orders could say: *two subgroups of finite index cannot avoid one another*. Their intersection is again of finite index, so in an infinite group it is infinite. In $\mathbb{Z}$ this is the familiar fact that any two non-zero integers have a common multiple.

The proof used the tower law for the chain $H \cap K \le H \le G$, and it is tempting to shorten it by applying a "tower law" directly to $K$ and $H$, which are not in a chain.

::atom grp.cosets.false-tower-without-containment

::atom grp.cosets.false-tower-without-containment.witness

The tower law gives divisibility as well as size, and the two together pin the index down more closely than either does alone.

::check check-04

How far does the theorem reach? Its last sentence speaks of finitely many subgroups, and the proof gets there by induction. An induction reaches every finite number and stops. This is the second place to test.

::atom grp.cosets.false-infinite-intersection-finite-index

::atom grp.cosets.false-infinite-intersection-finite-index.witness

## 3. The same inequality, seen from both sides at once

The proof in the last section treats $H$ and $K$ differently: it walks down through $H$ and uses $K$ only to measure the second step. The statement is symmetric, and there is a proof that is symmetric too. It needs to know how cosets of $H$ and cosets of $K$ sit across one another.

::atom grp.cosets.intersection-of-cosets

Part 3 contains the set $HK$ again, in a new role. It is the set of differences $a^{-1}b$ for which the coset $aH$ and the coset $bK$ have a point in common. In $\mathbb{Z}$ a coset is a congruence class, and part 3 is the criterion for two congruences to have a common solution.

::check check-05

::atom grp.cosets.poincare.proof-inject-into-pairs-of-cosets

The map $\psi$ lays the cosets of $H \cap K$ out on a grid, with the cosets of $H$ along one side and the cosets of $K$ along the other; each coset of $H \cap K$ occupies one cell, and no cell holds two. The earlier map $\varphi$ is one row of this picture, the row of the coset $H$ itself. The last check looked at another row, that of $1 + 6\mathbb{Z}$, and found the same number of occupied cells in it. That is no accident, and it is the tower law seen as a count by fibres: the map $g(H \cap K) \mapsto gH$ sends the cosets of $H \cap K$ onto the cosets of $H$, the fibre over $H$ is $H/(H \cap K)$, and translation by $a$ carries that fibre onto the fibre over $aH$. Every row has $[H : H \cap K]$ occupied cells, and there are $[G:H]$ rows.

::atom grp.cosets.poincare.proof-inject-into-pairs-of-cosets.comparison

## 4. When the bound is attained

An inequality invites the question of equality. For Poincaré's inequality both proofs answer it, each in its own terms: the grid is full, or the row of $H$ is full.

::atom grp.cosets.index-of-intersection-equality

::atom grp.cosets.index-of-intersection-equality.proof-tower

For a finite group this is once more a remark in disguise. The equality $[G : H \cap K] = [G:H][G:K]$ becomes $|HK| = |G|$ after the same division as before, and a subset of a finite set with as many elements as the whole set is the whole set. Put that way, one can see in advance where an infinite group will object: a subset of an infinite set can be as large as the whole set and still not be all of it.

::atom grp.cosets.false-equality-criterion-infinite-index

::atom grp.cosets.false-equality-criterion-infinite-index.witness

As in section 1, something survives, and it is the statement about the map. With no finiteness at all, $\psi$ is onto if and only if $HK = G$. For the pair $(aH, bK)$ is $\psi(g(H \cap K))$ exactly when $g$ lies in both $aH$ and $bK$, so it is in the image exactly when those two cosets meet, and by part 3 of the proposition on intersections of cosets that is when $a^{-1}b \in HK$. Every pair is in the image, then, exactly when every element $a^{-1}b$ of $G$ lies in $HK$. That argument counts nothing. The grid is full exactly when $HK = G$, in every group. Only the translation of "the grid is full" into an equation between numbers needs the numbers to be finite.

When the bound is not attained, one would like to know by how much it fails. In $\mathbb{Z}$ the answer is exact.

::atom grp.cosets.eg-lcm-and-gcd-in-z

Here the product formula has come back whole, in index form. For a finite group, divide $|G|^2$ by both sides of $|H| \cdot |K| = |H \cap K| \cdot |HK|$:

$$\frac{|G|}{|H|} \cdot \frac{|G|}{|K|} = \frac{|G|}{|H \cap K|} \cdot \frac{|G|}{|HK|} .$$

Three of the four factors are indices. The fourth, $|G| / |HK|$, is an index only if $HK$ is a subgroup; otherwise the symbol $[G : HK]$ has no meaning, and the quotient need not even be a whole number. So the product formula can be *written* with four indices exactly when $HK$ is a subgroup. The division above proves it only for a finite group, but it is then true in any group, and the proof is short enough to give here. Suppose $L = HK$ is a subgroup. Inside the group $L$ the product of $H$ and $K$ is everything, so the bijection of section 1, applied in $L$, is onto: $[H : H \cap K] = [L : K]$. Now use the tower law for $H \cap K \le H \le G$ and then for $K \le L \le G$:

$$[G : H \cap K]\,[G : L] = [G:H]\,[H : H \cap K]\,[G : L] = [G:H]\,[L : K]\,[G : L] = [G:H]\,[G:K] .$$

Nothing was divided or cancelled, so this is an identity between cardinals, valid whatever is infinite. When the indices of $H$ and $K$ are finite it is an identity between whole numbers, and it shows in addition that $[G : H \cap K]$ divides $[G:H][G:K]$. That finite case is the theorem as the library records it.

::atom grp.cosets.index-of-intersection-divides

::atom grp.cosets.false-index-of-intersection-divides-product

::atom grp.cosets.false-index-of-intersection-divides-product.witness

The witness shows that the divisibility can fail when $HK$ is not a subgroup. It does not have to: the subgroup hypothesis is what the proof needs, not what the conclusion needs, and there are pairs with $HK$ not a subgroup for which $[G : H \cap K]$ divides $[G:H][G:K]$ all the same. (In $S_4$ the subgroups generated by $(1\,2)$ and by $(1\,3)$ have index $12$ each and meet in the identity, of index $24$, which divides $144$; their product set has four elements and is not a subgroup.) This is the one place where the finite formula says more than its index form can. For finite subgroups the formula never needed $HK$ to be a subgroup, because a set has a size whether or not it is a subgroup. It does not have an index. What the bijection offers in exchange is the number of slabs, $[H : H \cap K]$, which is always defined and which is $[HK : K]$ whenever that symbol means anything.

## 5. Coprime indices

There is one situation in which equality is forced by arithmetic alone.

::atom grp.cosets.coprime-indices

::atom grp.cosets.coprime-indices.proof-both-indices-divide

::check check-06

It is instructive to set this beside its counterpart for orders. If $H$ and $K$ are finite subgroups of coprime orders, then $H \cap K$ is trivial, because its order divides both $|H|$ and $|K|$; and so $|HK| = |H| \cdot |K|$, the largest value the formula allows. That is Lagrange's theorem used twice, from the bottom of the group: $\lbrace e \rbrace \le H \cap K \le H$ and $\lbrace e \rbrace \le H \cap K \le K$. The theorem on coprime indices is the tower law used twice from the top: $H \cap K \le H \le G$ and $H \cap K \le K \le G$. In both, the two subgroups turn out to be as independent as their sizes permit. But notice that the two theorems are not translations of one another, even in a finite group. In the cyclic group of order $30$, the subgroups of orders $2$ and $3$ have coprime orders and indices $15$ and $10$; the subgroups of orders $6$ and $10$ have coprime indices and orders that are not coprime. Orders measure a subgroup from below and indices from above, and coprimality from one end says nothing about the other. The index form is not the order form rewritten. It is a second theorem that the same bijection yields when it is read from the other end.

The converse is tempting, since in $\mathbb{Z}$ it is true.

::atom grp.cosets.false-converse-of-coprime-indices

::atom grp.cosets.false-converse-of-coprime-indices.witness

## 6. What survived

We set out to see what remains of the product formula when its last line, the multiplication by $|K|$, is taken away. It is time to make the list, and the list is best made by trying it first.

::check check-07

Here is the account, sorted by what each statement needed.

*True in every group, as statements about maps.* The map $h(H \cap K) \mapsto hK$ is injective, its image is the set of cosets of $K$ inside $HK$, and it is a bijection exactly when $HK = G$. The map $g(H \cap K) \mapsto (gH, gK)$ is injective, and it is onto exactly when $HK = G$. No test against an infinite group disturbs these.

*True in every group, as statements about cardinals.* Whatever a map gives directly: $[H : H \cap K] \le [G:K]$ from the first injection; $[G : H \cap K] \le [G:H][G:K]$ from the second, which is Poincaré's inequality with no finiteness assumed; the tower law; and, when $HK$ is a subgroup, the identity $[G:H][G:K] = [G : H \cap K][G : HK]$. When a cardinal in them is infinite they say less than they seem to, since a product of two non-zero cardinals of which one is infinite is just the larger of the two; but they are true.

*True for subgroups of finite index, in a group of any size.* What needs the arithmetic of whole numbers: that the index of $H \cap K$ is finite, and a multiple of the least common multiple of the two indices; the equality criterion, in which an equation between numbers is turned back into a statement about a map; the theorem on coprime indices; and the divisibility when $HK$ is a subgroup. In a finite group each can be rewritten as a statement about orders, by dividing into a power of $|G|$. Each was proved here from the two injections and the tower law, and from nothing else.

*True for orders, with no index form.* The formula for $|HK|$ when $HK$ is not a subgroup: the set has a size and no index, and the divisibility that an index form would assert is false in $S_3$.

*False when the indices are infinite.* That an equality of cardinals forces $HK = G$. The proof inferred from two sets having the same size that an injection between them is onto, which holds only for finite sets, and the test against $\mathbb{Z}$ found it.

*False for infinitely many subgroups, though every index is finite.* That their intersection has finite index. Here nothing was wrong with the sizes; an induction was asked to go on for ever, and $\mathbb{Z}$ found that too.

The product formula has other proofs than the one by slabs. It can be proved by sorting the pairs $(h, k)$ according to their product $hk$, each element of $HK$ arising from exactly $|H \cap K|$ pairs; and it can be proved by letting $H \times K$ act on $G$ by $(h, k) \cdot g = hgk^{-1}$, when $HK$ is the orbit of $e$. If you have not met these, nothing here depends on them. If you have, it is fair to ask how they would have served. Their first steps are also free of finiteness: the pairs with a given product $hk$ are in bijection with $H \cap K$ by $x \mapsto (hx, x^{-1}k)$ in any group, and the orbit map is a bijection from the cosets of the stabiliser onto $HK$ in any group. So all three proofs begin with a bijection that survives. What differs is which sets the bijection compares. Those two compare $H \times K$, or a quotient of it, with $HK$, and say how often each product is written; the slab proof compares two sets of *cosets*, $H/(H \cap K)$ and a part of $G/K$. Sets of cosets are exactly what an index counts, and they can be finite when the subgroups are not. That is why the slab proof, and not the others, led directly to Poincaré's inequality and the arithmetic that followed. It is a fair measure of a proof to ask not only whether it establishes the theorem but how far beyond the theorem its first step is still true, and what that first step is about.

## Work

The problems are in increasing order of demand. The first asks you to decide four statements, two of which connect this development to what you know about orders. The second is a small theorem about an arbitrary group, to be proved with no counting of elements. The third and fourth test whether you know which numbers the three indices can be, and why a plausible proof of divisibility is wrong. The fifth is an exercise in testing against infinite groups. Its solution refers at one point to "Exercise 14"; that is the last problem here, which is harder than the others and has a use of its own. For it you will want Poincaré's inequality for several subgroups at once: if $H_1, \dots, H_r$ have finite index in $G$, then $[G : H_1 \cap \dots \cap H_r] \le [G:H_1] \cdots [G:H_r]$, which follows from the case of two subgroups by induction on $r$.

::problem x.grp.cosets.poincare.04

::problem x.grp.cosets.poincare.10

::problem x.grp.cosets.poincare.05

::problem x.grp.cosets.poincare.07

::problem x.grp.cosets.poincare.15

::problem x.grp.cosets.poincare.14
