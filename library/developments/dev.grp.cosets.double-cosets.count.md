---
id: dev.grp.cosets.double-cosets.count
title: What becomes of the count in a double coset?
status: draft
checks: dev.grp.cosets.double-cosets.count/checks/
proof_structure: dev.grp.cosets.double-cosets.count/proof-structure.yaml
follows: dev.grp.cosets.product-formula.ambiguity
purpose: >-
  For a reader who has followed the count of HK down to its fibres and seen it go wrong for
  (h, k) ↦ hgk: what the fibres of that map are, how the double cosets HgK sit in the group as
  orbits, why |G| is now a sum and not a product, and why no theorem of Lagrange holds for
  double cosets.
assumes:
  - {atom: grp.cosets.product-fibres, capability: reconstruct}
  - {atom: grp.cosets.product-formula, capability: state}
  - {atom: grp.cosets.lagrange, capability: apply}
  - {atom: grp.actions.orbit-stabiliser-bijection, capability: apply}
  - {atom: grp.actions.orbits-partition, capability: apply}
  - {atom: grp.actions.coset-action, capability: read}
  - {atom: grp.cosets.conjugate-subgroup, capability: read}
---

The study of the product $HK$ ended on a disturbance. We had counted $HK$ by the fibres of the multiplication map $(h, k) \mapsto hk$, found every fibre to be a copy of $H \cap K$, and divided. Then we put a fixed element $g$ between the two factors, and the same division gave a wrong answer. The fibres of

$$(h, k) \longmapsto hgk$$

were copies of $H \cap gKg^{-1}$, a subgroup with $g$ in its name.

That was said in a page, as the last test of a method. Here it is the subject. Three questions were left standing, and they are the three parts of what follows. What exactly are the fibres of this map, and is there a lemma for them as clean as the one for $hk$? How do the images of these maps, one for each $g$, lie in $G$ and fit together? And what replaces the formula: if division by one number is no longer available, what is the count?

The answer to the last question can be said now, so that you know where we are going. In everything so far, in Lagrange's theorem, in the orbit–stabiliser count and in the product formula, a single subgroup served every fibre, and the size of the whole was a product. Here each piece of $G$ has its own subgroup, and nothing obliges the subgroups of different pieces to have the same order. The count survives inside each piece. Across the pieces there is in general no common size, and what remains of the product is a sum.

One convention, to save repeating it. Whenever we count the elements of a set or divide one order by another, $H$ and $K$ are finite, and so is $G$ wherever $|G|$ enters. The statements about bijections and about indices need less, and say what they need.

First the sets themselves.

::atom grp.cosets.double-coset

We shall write $g$ for the element in the middle, so that in symbols

$$HgK = \lbrace hgk : h \in H,\ k \in K \rbrace .$$

For $g = e$ the double coset is the product $HK$. When $H$ is trivial, $HgK$ is the left coset $gK$, and when $K$ is trivial it is the right coset $Hg$; this accounts for the name.

::check check-01

So $HeK$ has four elements, each written once, and $H(2\,3)K$ has two, each written twice. Inside either set the expressions are evenly shared, as they were in $HK$. Between the two sets they are not. Notice also which of the two is the larger. Since $H \cap K$ is trivial, the product formula gives $|HK| = 4$, and one might have guessed that inserting $g$ can only spread the products further apart. It brought them together.

## 1. The lemma, with $g$ in the middle

You know how to find all the expressions of an element of $HK$: from $hk = h'k'$, sort the letters, find an element $x$ with two addresses, and read off $h' = hx$, $k' = x^{-1}k$. Run the same argument on

$$hgk = h'gk' .$$

Put $x = h^{-1}h'$, which lies in $H$. Solving the equation for it gives $x = g\,(kk'^{-1})\,g^{-1}$. The second address of $x$ is therefore not $K$ but the conjugate subgroup $gKg^{-1}$: the letters from $K$ reach $x$ only through $g$. Recall that $gKg^{-1}$ is a subgroup of $G$, with as many elements as $K$, and that $x \in gKg^{-1}$ says exactly that $g^{-1}xg \in K$.

The first half of the conclusion is as before, $h' = hx$. The second half must change, and it is worth finding its new form before reading it.

::check check-02

::atom grp.cosets.double-coset-fibres

::atom grp.cosets.double-coset-fibres.proof-solve-for-the-overlap

Nothing has failed yet, and this should be said plainly, because "the count goes wrong" suggests otherwise. For one fixed $g$ the map $(h, k) \mapsto hgk$ behaves exactly as multiplication did. Its fibres are uniform, every one is labelled by the elements of a single subgroup, and when $H$ and $K$ are finite the size of its image is obtained by division. The proof is the old proof with one line altered. If the product formula is a theorem about $HK$, this is the same theorem about $HgK$, and the product formula is its case $g = e$.

What is new is only that the subgroup carries $g$ in its name. How much does it depend on $g$?

::check check-03

In that example $H$ is the whole group, so $HgK = G$ for every $g$: there is one double coset, with $6 \cdot 2 / 2 = 6$ elements whichever $g$ is used to compute it. The three overlaps are three different subgroups, but they have the same order, as they must if the lemma is not to contradict itself. This is general. An element of $HgK$ other than $g$ may be used in the middle just as well, since it gives the same double coset, and the lemma must then return the same size.

::check check-04

So changing the element in the middle within one double coset replaces the overlap by a conjugate of itself, and by an element of $H$. Conjugate subgroups have the same order. *The overlap, as a subgroup, depends on $g$; its order depends only on the double coset $HgK$.* This is the precise form of "the subgroup changes with $g$", and it tells us where to look for the failure of the count. It cannot be inside a double coset. It must lie in the passage from one double coset to another, and for that we have to know how the double cosets lie in $G$.

## 2. Two actions with corresponding orbits

Cosets of one subgroup are equal or disjoint. Is the same true of the sets $HgK$? From the definition this is not obvious, and a direct proof takes a few lines of the kind we have just written. There is a better way, which you have used already. The count of $HK$ was at one point read as an orbit: $H \times K$ acts on $G$, and $HK$ is the orbit of $e$. Nothing in that action singled out $e$.

::atom grp.actions.double-cosets

Let us check that the rule defines a left action of $H\times K$. The identity $(e, e)$ sends $x$ to $exe^{-1} = x$. Applying $(h', k')$ and then $(h, k)$ to $x$ gives $h h' x k'^{-1} k^{-1} = (hh')\,x\,(kk')^{-1}$, which is the effect of the product $(hh', kk')$. So the rule is an action. The inverse on $k$ is needed in general: under the rule $x \mapsto hxk$ the same computation gives $(hh')\,x\,(k'k)$, with the factors from $K$ in the wrong order, and that agrees with the effect of $(hh', kk')$ only when the factors commute. If $K$ is abelian, as it happens to be in our examples in $S_3$, the rule without the inverse is an action too; for a general $K$ it is not. The orbit of $g$ is the set of all $hgk^{-1}$, and since $k^{-1}$ runs through $K$ as $k$ does, this is $HgK$.

The orbits of an action partition the set acted on. So *the double cosets partition $G$*: every element of $G$ lies in exactly one, and $HgK = Hg'K$ as soon as $g' \in HgK$. The question we could not settle at sight is settled by a theorem we already had.

An orbit comes with a stabiliser, and the orbit–stabiliser bijection then counts the orbit. Before reading on, find the stabiliser of $g$.

::check check-05

The stabiliser of $e$ was the diagonal copy $\lbrace (x, x) \rbrace$ of $H \cap K$. The stabiliser of $g$ is a twisted diagonal, a copy of $H \cap gKg^{-1}$ in which the second coordinate has been carried back into $K$ by $g$. For finite $H$ and $K$ the orbit–stabiliser count gives $|HgK| = |H|\,|K| / |H \cap gKg^{-1}|$, which is the lemma again. And what you found at the end of section 1, that moving $g$ within its double coset conjugates the overlap, now has a familiar name.

::atom grp.actions.stabilisers-conjugate

Here is the connection. The element $agb$, with $a \in H$ and $b \in K$, is $(a, b^{-1}) \cdot g$. So the proposition says that its stabiliser is the stabiliser of $g$ conjugated by $(a, b^{-1})$, and in first coordinates that is the overlap conjugated by $a$.

Along one orbit the stabilisers are conjugate, so they have one order, and the orbit has one size however it is computed. About points in different orbits the proposition says nothing. Their stabilisers may happen to have the same order, but no general principle makes them. This is true of every action, and you have known since you first met orbits that they need not have the same size. *That is all that has happened to the count.* The product formula concerned a single orbit, $HK$, and so never met the difficulty. Lagrange's theorem does concern all the cosets at once, but they are carried onto one another by translation, and that had to be proved. As soon as we ask about all of $G$ here, we are looking at all the orbits of an action together, and an action is under no obligation to treat its orbits alike.

### The corresponding orbits, among the cosets of $K$

There is a second action with the same story to tell, and it is the one that makes double cosets easy to picture. When we counted $HK$ a second time, we cut it into slabs: $HK$ is a union of left cosets $hK$, and we counted the slabs. The double coset $HgK$ is likewise the union of the slabs $hgK$ with $h \in H$. Now the group $G$ acts on the set $G/K$ of all left cosets of $K$ by left multiplication, and we may let only the elements of $H$ act. The slabs of $HgK$ are then exactly the cosets that $H$ can reach from $gK$.

::atom grp.actions.orbits-on-cosets-are-double-cosets

::atom grp.actions.orbits-on-cosets-are-double-cosets.proof-read-off-orbit-and-stabiliser

So a double coset is an orbit in two ways. It is an orbit of $H \times K$ on the elements of $G$, and it is the union of an orbit of $H$ on the cosets of $K$. In the first picture the points are elements, the group is large, and the stabiliser of $g$ is a twisted copy of the overlap. In the second the points are slabs, the group is only $H$, and the stabiliser of the slab $gK$ is the overlap $H \cap gKg^{-1}$ itself, with no twist: an element of $H$ fixes $gK$ exactly when it lies in $gKg^{-1}$. The second picture has divided out by $K$ once and for all, and what remains is the smaller count

$$\text{number of slabs in } HgK \;=\; [H : H \cap gKg^{-1}] .$$

When $H$ and $K$ are finite, multiply by $|K|$, the size of a slab, and the lemma appears a third time.

::check check-06

By symmetry a double coset is also a union of right cosets $Hgk$ of $H$, and these form an orbit of $K$ acting on the right cosets of $H$ by right multiplication. So, for finite $H$ and $K$, $|HgK|$ is a multiple of $|K|$ and a multiple of $|H|$. We shall need this.

## 3. The count becomes a sum

We can now say what the count is. The double cosets partition $G$, and we know the size of each.

::atom grp.cosets.double-coset-counting

::atom grp.cosets.double-coset-counting.proof-sum-over-the-partition

In symbols, with $x$ running over one representative of each double coset,

$$|G| = \sum_{x} \frac{|H| \cdot |K|}{|H \cap xKx^{-1}|} , \qquad [G : K] = \sum_{x} [H : H \cap xKx^{-1}] .$$

Two remarks on the statement. It asks us to choose one representative of each double coset, and a sum that depends on a choice would be worthless; but by section 1 the term $|H|\,|K| / |H \cap xKx^{-1}|$ is the same for every $x$ in one double coset, because it is the size of that double coset. When $G$ is finite, the second formula is the first divided through by $|K|$. But it does not rest on the first. It counts slabs where the first counts elements, and the proof just shown obtains it directly, by adding up the orbits of $H$ on $G/K$. For that reason it does not need $G$ to be finite, only that there be finitely many slabs.

The second formula is an instance of something that holds for every action on a finite set.

::atom grp.actions.orbit-equation

Set this beside the orbit–stabiliser count. Orbit and stabiliser give a product, $|G| = |G \cdot x| \cdot |G_x|$, and that is a statement about one orbit. The orbit equation is a statement about all of them, and it is a sum, with one term for each orbit, each computed from the stabiliser of that orbit's own representative. Division is what a sum becomes when all its terms are equal. Lagrange's theorem and the product formula were sums of this kind in which, for a reason that had to be proved each time, the terms were equal. For double cosets no such reason is available in general. The terms need not be equal, and when they are not, the sum is all there is.

A sum of this kind is less than a formula, but it is still a constraint, and it can be used as the product formula was used: to decide what is possible.

::check check-07

## 4. No theorem of Lagrange

Lagrange's theorem says that the size of a coset divides the order of the group. A double coset is a set built from two subgroups in an evidently symmetrical way, it is a union of cosets of each, and the double cosets partition the group as cosets do. It is natural to expect its size to divide $|G|$ too.

::atom grp.cosets.false-double-coset-size-divides-order

::atom grp.cosets.false-double-coset-size-divides-order.witness

This is the example you met at the end of the study of $HK$, where it refuted a formula. Here it refutes a different conjecture, and a more tempting one, since it proposes no formula at all. The witness says why $S_3$ is the first place it can happen.

It is worth being exact about which part of the proof of Lagrange's theorem has gone. That proof has two steps: the cosets partition $G$, and any two cosets have the same number of elements. The first step survives. The second can fail, and the reason is instructive. Two cosets $aK$ and $bK$ have the same size because left multiplication by $ba^{-1}$ carries one onto the other. So let us multiply a double coset on the left by an element $a$ of $G$:

$$a \cdot HgK \;=\; (aHa^{-1})\,(ag)\,K .$$

The result is a double coset, but of the subgroups $aHa^{-1}$ and $K$. When $a$ normalises $H$, for instance when $a \in H$, it is again a double coset of $H$ and $K$. For other $a$ the computation gives no reason to expect one. So translation does not, in general, supply a bijection between two given double cosets of $H$ and $K$, as it does between two given cosets. No other general device can supply one either, since in the witness two of them have different sizes.

The same computation shows when the comparison does succeed. If $H$ is normal in $G$, then $aHa^{-1} = H$ for every $a$, so $a \cdot HgK = H(ag)K$: translation by $a = g'g^{-1}$ carries $HgK$ onto $Hg'K$, and all the double cosets have the same size. In the language of the second picture this is a general fact about the orbits of a normal subgroup.

::atom grp.actions.normal-subgroup-orbits-equal-size

::atom grp.actions.false-subgroup-orbits-equal-size

::atom grp.actions.false-subgroup-orbits-equal-size.witness

Take $X = G/K$, on which $G$ acts transitively, and $N = H$. If $H$ is normal, every orbit of $H$ on $G/K$ has $[H : H \cap K]$ slabs, so every double coset has $|H|\,|K|/|H \cap K| = |HK|$ elements. If instead $K$ is normal, then $gKg^{-1} = K$ for every $g$ and the lemma gives the same size at once.

In either case more is true. If one of the two subgroups is normal then $HK = KH$: for $H$ normal, $kh = (khk^{-1})\,k$ lies in $HK$ and $hk = k\,(k^{-1}hk)$ lies in $KH$, and for $K$ normal the argument is the same with the roles exchanged. So $HK$ is a subgroup. If $H$ is normal, $HgK = g\,(g^{-1}Hg)\,K = gHK$, a left coset of $HK$. If $K$ is normal, $HgK = H\,(gKg^{-1})\,g = HKg$, a right coset of $HK$. So the double cosets are the cosets of $HK$, on the side that the normal subgroup decides, and Lagrange's theorem for them is Lagrange's theorem for $HK$.

The witness of the false claim about orbits is our example in other clothes. Let $K = \lbrace e, (1\,2) \rbrace$, the stabiliser of the point $3$. The map $gK \mapsto g(3)$ is a bijection from the three cosets of $K$ to the three points, and it carries the action of $S_3$ on cosets to its action on points. Under it the orbits $\lbrace 1, 2 \rbrace$ and $\lbrace 3 \rbrace$ of $H = K$ are an orbit of two cosets and an orbit of one, and the unions of those cosets are the double cosets with four and with two elements.

Although $|HgK|$ need not divide $|G|$, the size of a double coset is far from arbitrary, and you now have everything needed to say what does hold.

::check check-08

So, for finite $H$ and $K$, $|HgK|$ is caught between two divisibilities: it is a common multiple of $|H|$ and $|K|$, and it divides $|H| \cdot |K|$. When $|H|$ and $|K|$ are coprime this leaves no room at all, and every double coset has $|H| \cdot |K|$ elements. In general it leaves a little room, and the group uses it.

## What is left open

We set out to learn what becomes of the count, and the answer has three parts. The fibres of $(h, k) \mapsto hgk$ are as uniform as they ever were, and, when $H$ and $K$ are finite, each double coset is counted by a division. The double cosets are the orbits of an action, in two ways, so they partition $G$. And because each orbit is counted by its own stabiliser, $|G|$ is the sum of their sizes, which need not be equal, and the size of a double coset need not divide $|G|$. Uniformity of fibres was never automatic. In each earlier case it was a fact, with a proof, about one orbit, and here we have for the first time looked at several orbits together.

One question has not been touched. *How many double cosets are there?* When all the pieces had one size, the number of pieces was a quotient: $|G|/|H|$ cosets, by Lagrange. The sum $|G| = \sum_x |HxK|$ does not, in general, determine the number of its terms. Sometimes what we know about the sizes is enough: when $|H|$ and $|K|$ are coprime every term is $|H| \cdot |K|$, and there are $|G| / (|H| \cdot |K|)$ double cosets. But in the check on $A_4$ the sum left two possibilities, and we decided between them by exhibiting one element; that is not a method. There is a way to count the orbits of an action without finding them first, in which the stabilisers enter through an average and not one at a time, and it belongs to a study of its own.

## Work

The first problem is a direct use of the lemma and the sum, in a group large enough that listing is unattractive. The second asks for the number of double cosets as well as their sizes; do it with the tools of this development. Its printed solution counts the double cosets by the average just mentioned, which we have not developed, and you may read it as a preview. One sentence of that solution needs a correction: in part (b), the three products of two transpositions form a normal subgroup $V$ only *together with the identity*, so $V$ has four elements, as the computation that follows assumes. The third problem puts the double cosets in correspondence with the orbits of yet another action, this time of the whole group $G$. Those orbits are not the double cosets themselves, and their sizes are different, but there is exactly one for each double coset; and the problem draws from this a criterion you will meet again.

::problem x.tech.count-two-ways.09

::problem x.grp.actions.orbit-counting.09

::problem x.grp.actions.actions-on-cosets.17
