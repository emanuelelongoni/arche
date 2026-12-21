---
id: dev.grp.cosets.lagrange.equal-cosets
title: Why do all the cosets of a subgroup have the same size?
status: draft
commission: the entry "lagrange" in docs/vision/level-2-map.md (level-2 unit "uniform fibres", wave 1, the spine)
checks: dev.grp.cosets.lagrange.equal-cosets/checks/
proof_structure: dev.grp.cosets.lagrange.equal-cosets/proof-structure.yaml
purpose: >-
  Lagrange's theorem read as a statement about one map, g ↦ gH. Its fibres are the cosets, each
  fibre is H moved by a translation, and so the order of the group is a product. The reader sees
  which hypothesis pays for which part, what remains for an infinite group, why a transversal is
  a choice, and how the tower law is the same count made one level up.
assumes:
  - {atom: grp.foundations.subgroup, capability: apply}
  - {atom: grp.order.equivalence-and-partition, capability: apply}
  - {atom: grp.cosets.coset, capability: read}
---

If $H$ is a subgroup of a finite group $G$, then $|H|$ divides $|G|$. This is Lagrange's theorem, and it is usually the first theorem about groups that surprises. The order of a subgroup of a group of order $12$ must be one of $1, 2, 3, 4, 6$ and $12$. It is never $5$, whatever the group is and however the subgroup arose.

A statement that one number divides another says that something comes in equal portions. The equation $|G| = m \cdot |H|$ says that $G$ can be laid out in $m$ rows with $|H|$ elements in each. This development is about the rows: what they are, why no two of them overlap, and why they all have the same length. We shall arrange the argument so that each of these three questions is answered separately, because they are not equally deep and they do not use the same hypotheses. We shall also arrange it so that the answer can be used again. The same count returns several times in the developments that follow this one, each time with a different subgroup in the place of $H$, and Lagrange's theorem is the one case where that subgroup is in plain view.

You are assumed to work comfortably with subgroups, with equivalence relations and partitions, and to have read the definition of a coset. We begin by looking at two cases.

::atom grp.cosets.pair-residues-and-s3

The pieces have a name.

::atom grp.cosets.coset

::check check-01

In each row the number of cosets times the size of a coset is the order of the group. Three things made that happen: the cosets cover the group, two cosets that meet are equal, and every coset has as many elements as $H$. The plan is to stop treating the cosets as a family of subsets, and to study a single map instead.

## 1. One map

Write $G/H$ for the set of left cosets of $H$ in $G$. Its elements are subsets of $G$. Sending each element $g$ to the coset $gH$ gives a map

$$\pi : G \to G/H, \qquad \pi(g) = gH .$$

It is onto, since every left coset is $gH$ for some $g$. We are treating $G/H$ only as a set. Nothing below requires a group operation on it.

The first thing to ask of any map is when two points have the same image.

::atom grp.cosets.coset-equality

::atom grp.cosets.coset-equality.proof-absorb-into-h

The proof leans on one rule from [[grp.cosets.set-product-laws]]: a subgroup absorbs its own elements, $hH = H$ for $h \in H$. We shall want to know exactly what that rule costs, so here it is in full. The inclusion $hH \subseteq H$ holds because $H$ is closed under products. For the other inclusion, an element $x \in H$ is $h \cdot (h^{-1} x)$, and $h^{-1} x$ lies in $H$ because $H$ contains the inverse of $h$ and is closed under products. So the rule uses closure under products and closure under inverses.

::check check-02

Now read condition (iii) again with the map in mind. Fix $a \in G$. The fibre of $\pi$ over the point $aH$ of $G/H$ is the set of all $b$ with $\pi(b) = \pi(a)$, that is, with $bH = aH$. By the equivalence of (i) and (iii) this is the set of all $b$ with $b \in aH$. So

$$\pi^{-1}(aH) = aH .$$

The symbol $aH$ is doing two jobs in this equation. On the left it is a point of the set $G/H$. On the right it is a subset of $G$. The proposition says that the fibre over the point is the subset. Every left coset of $H$ is a fibre of $\pi$, and every fibre of $\pi$ is a left coset of $H$.

Two of our three facts now come with no further work, because they hold for the fibres of every map. Each element of the domain lies in exactly one fibre, the one over its image ([[grp.order.kernel-of-a-map]]). For $\pi$ this says that every $g \in G$ lies in the coset $gH$, and that two cosets with an element in common are the same coset.

::atom grp.cosets.coset-partitions

The relation "$a$ and $b$ lie in the same fibre of $\pi$", which the proposition writes as $a^{-1} b \in H$, is therefore an equivalence relation, and its classes are the left cosets. This is the correspondence between equivalence relations and partitions that you know, in the form that is most convenient to use: the partition comes from a map.

## 2. Where the subgroup is spent

It may seem that the partition cost nothing. It cost the proposition, and the proposition used that $H$ is a subgroup. To see the price itemised, here is the proof that does not mention $\pi$. It takes the relation $a^{-1} b \in H$ and checks the three properties of an equivalence relation one at a time.

::atom grp.cosets.coset.proof-equivalence-relation

One condition on $H$ pays for each property, as the idea of the proof says. A good way to be sure of this is to remove one condition and predict what breaks.

::check check-03

The library keeps this case as a false claim with its witness.

::atom grp.cosets.false-translates-of-a-submonoid-partition

::atom grp.cosets.false-translates-of-a-submonoid-partition.witness

Here is the companion case, a set that contains inverses and lacks closure under the operation.

::atom grp.cosets.false-translates-of-any-subset-partition

::atom grp.cosets.false-translates-of-any-subset-partition.witness

In both failures the translates $a + S$ still exist and still cover the group. What has been lost is that they are the fibres of a map: no function on $\mathbb{Z}$ has the sets $a + S$ as its fibres when two of them overlap without being equal. That is the service the subgroup conditions perform. They do not make the translates of $H$ exist, and we are about to see that they do not make them equal in size. They make them the fibres of $\pi$.

## 3. Each fibre is $H$, moved

We have the rows and we know that they do not overlap. Now for the question in the title.

::atom grp.cosets.cosets-same-size

::atom grp.cosets.cosets-same-size.proof-translation-is-a-bijection

Look at what this proof used. It used $g^{-1}$, the inverse in $G$ of an element of $G$. It did not use that $H$ is closed under anything. The same two maps, $x \mapsto gx$ and $x \mapsto g^{-1}x$, show that $gS$ has as many elements as $S$ for every subset $S$ of every group. So the equal size of the cosets is the inexpensive part of Lagrange's theorem, although it is the part the theorem is remembered for. Translation by an element of a group is always a bijection. The subgroup conditions were all spent in section 2.

::check check-04

There is one more thing to see in the bijection $\lambda_g : H \to gH$, $\lambda_g(h) = gh$, and it will matter later. It depends on $g$, and unless $H$ is trivial the coset does not determine $g$: every element of a coset is a representative of it. If $g' = g h_0$ is another representative, with $h_0 \in H$, then

$$\lambda_{g'}(h) = g h_0 h = \lambda_g(h_0 h) .$$

So the two labellings of the one coset by the elements of $H$ differ by a translation inside $H$. The representatives of a coset give exactly $|H|$ labellings of this kind, one for each representative $g$, and they are distinct because $\lambda_g(e) = g$. When $H$ is not trivial, nothing in the coset prefers one of them. The exception is the coset $H$ itself, where $e$ offers itself as the representative. Any other coset of a non-trivial $H$ looks like $H$ from the point of view of each of its elements, but it has no element entitled to be called the identity. The library records this as [[grp.actions.eg-cosets-and-transporters-are-torsors]], in the language of group actions, which this development does not assume. We note it and go on.

## 4. The count

We now have a map $\pi : G \to G/H$ that is onto, and every fibre of it is in bijection with one set, namely $H$. From this point nothing about groups is needed. What remains is a fact about maps of sets.

::atom grp.order.uniform-fibres

We shall call this *counting by uniform fibres*. Its proof, [[grp.order.uniform-fibres.proof-pair-each-point-with-its-place]], is bookkeeping: a point of $X$ is known once we know which fibre it lies in and which place it has in that fibre. For the moment we want part 2.

::check check-05

Apply part 2 to $\pi$. Let $G$ be finite. Then $X = G$, the map is $\pi$, its image is all of $G/H$ because $\pi$ is onto, and every fibre has $m = |H|$ elements by section 3. So

$$|G| = |H| \cdot |G/H| .$$

::atom grp.cosets.lagrange

The congruence modulo $H$ in the statement is the relation "same fibre of $\pi$" of section 1.

::atom grp.cosets.lagrange.proof-cosets-equal-size

The library's proof speaks of the blocks of a partition and adds up their sizes. It is the proof we have just given. The blocks are the fibres of $\pi$, and "the sum has $m$ terms, each equal to $|H|$" is part 2 of the counting principle. For the right cosets one uses the map $g \mapsto Hg$ in the same way, or passes from left to right cosets by inversion ([[grp.cosets.left-right-bijection]]).

::check check-06

It is worth setting down what each hypothesis bought.

- That $G$ is a group gave the bijection of $H$ with each of its translates (section 3).
- That $H$ is a subgroup made the translates the fibres of a map, so that they partition $G$ (sections 1 and 2).
- That $G$ is finite was used once, at the very end, to turn a bijection into an equation between whole numbers.

The last step is a move in its own right, and it is the one that the developments after this one repeat.

::atom tech.count-by-fibres

In each of the instances listed there, the work lies in recognising the fibres. For Lagrange's theorem that work was light, because the fibre over $H$ is $H$.

### What the theorem does not say

Lagrange's theorem starts from a subgroup and constrains its order. It is tempting to read it backwards.

::atom grp.cosets.false-converse-of-lagrange

::atom grp.cosets.false-converse-of-lagrange.witness

Notice the method of the witness. It never lists a subgroup. It uses the count to learn that a subgroup of order $6$ would have two cosets, and the criterion for equal cosets to show that three particular cosets would be distinct. The two tools of this development are used as constraints.

## 5. Without finiteness: one choice in each fibre

Suppose now that $G$ is infinite. Sections 1 to 3 never mentioned finiteness. The map $\pi$, its fibres, and the bijection of each fibre with $H$ are all still there. Of the counting principle only part 2 is lost. Part 1 remains: once a bijection $\beta_C : C \to H$ has been chosen for each coset $C$, the map

$$G \to G/H \times H, \qquad g \mapsto \bigl(gH,\ \beta_{gH}(g)\bigr)$$

is a bijection.

Section 3 tells us how such a $\beta_C$ can be chosen. Pick a representative $t$ of $C$ and take the inverse of $\lambda_t$, that is, $\beta_C(x) = t^{-1} x$. So the choice that is needed is one element in each coset, and such a choice has a name.

::atom grp.cosets.transversal

::atom grp.cosets.transversal-unique-factorisation

::atom grp.cosets.transversal.proof-one-representative-per-coset

With a transversal $T$ in hand, $t \mapsto tH$ identifies $T$ with $G/H$, and the bijection of part 1 becomes $g \mapsto (t, h)$, where $g = th$. So $G$ is in bijection with $T \times H$. Seen from the map, a transversal is the image of a function $s : G/H \to G$ with $\pi \circ s$ equal to the identity of $G/H$: a function that picks one point in every fibre. Such a function is called a *section* of $\pi$. Unless $H$ is trivial there are many sections, and the bijection $G \to T \times H$ changes with the one chosen.

::check check-07

The pictures in the next example are worth keeping in mind. In the first of them the cosets are parallel lines, and a line that crosses them all is one example of a transversal.

::atom grp.cosets.eg-geometric-cosets

The size of $G/H$ has a name of its own, and it makes sense whether or not anything is finite.

::atom grp.cosets.index

With this word, what survives for an infinite group is the bijection of $G$ with $G/H \times H$, or in terms of cardinals $|G| = [G:H] \cdot |H|$. What does not survive is the division. For a finite group the two numbers $|G|$ and $|H|$ determine the third. For an infinite group they do not, and the next false claim is the simplest symptom.

::atom grp.cosets.false-proper-subgroup-is-smaller

::atom grp.cosets.false-proper-subgroup-is-smaller.witness

::check check-08

## 6. The same count, one level up

Let $K \le H \le G$. There are now two coset maps out of $G$, one for $K$ and one for $H$. Since $K \subseteq H$, each coset of $K$ lies inside a single coset of $H$: $gK \subseteq gH$. So there is a map between the two sets of cosets,

$$\rho : G/K \to G/H, \qquad \rho(gK) = gH .$$

It is well defined: if $gK = g'K$ then $g^{-1} g' \in K \subseteq H$, so $gH = g'H$, by the criterion for equal cosets used twice. It is onto.

What are its fibres? The fibre over the point $H$ consists of the cosets $hK$ with $hH = H$, that is, with $h \in H$. It is the set $H/K$ of left cosets of $K$ in $H$. The fibre over a point $gH$ is the set of cosets of $K$ that lie inside $gH$, and these are the cosets $ghK$ with $h \in H$. Translation by $g$,

$$H/K \to \rho^{-1}(gH), \qquad hK \mapsto ghK,$$

is a bijection, with translation by $g^{-1}$ as its inverse. This is section 3 again, applied to cosets in place of elements.

So $\rho$ is a map onto $G/H$ whose fibres are all in bijection with one set, $H/K$. The bijection we found for the fibre over $gH$ used the representative $g$. Once a representative has been chosen in every coset of $H$, all at once, part 1 of counting by uniform fibres gives a bijection of $G/K$ with $G/H \times H/K$.

::atom grp.cosets.index-multiplicative

::atom grp.cosets.index-multiplicative.proof-refine-the-partition

Compare this proof with part 1 of the counting principle. The principle asks for a bijection $\beta_C$ of each fibre with $H/K$. The proof supplies them all by choosing one element $\sigma(C)$ in each coset $C$ of $H$, which is a transversal, and letting $\beta_C$ be translation by $\sigma(C)^{-1}$. Its map $\Phi$ is the inverse of the bijection the principle produces, and its three verifications are the steps of the principle's proof carried out by hand. Choosing $\sigma$ supplies the family $\beta_C$ used in this application of the principle, which is why the axiom of choice is mentioned at that point of the proof and nowhere else.

Now take $K = \lbrace e \rbrace$. The cosets of $K$ are the one-element sets $\lbrace g \rbrace$. Identifying $\lbrace g \rbrace$ with $g$, the set $G/K$ is $G$, the map $\rho$ is $\pi$, and the tower law reads $|G| = [G:H] \cdot |H|$. That is Lagrange's theorem with the assumption of finiteness removed, and it is statement 3 of the tower law. The theorem of section 4 was the first rung of a ladder.

::check check-09

## Looking back

The question was why the cosets of a subgroup have one size. The answer has two parts of unequal weight. Each coset is $H$ moved by a translation, and translation is a bijection in any group. That is the equality of sizes, and it asks nothing of $H$. The subgroup conditions do something else: they make the translates of $H$ into the fibres of the map $g \mapsto gH$, so that the translates partition $G$. Counting by uniform fibres then gives $|G| = [G:H] \cdot |H|$, as a bijection that depends on a choice in every fibre, and as an equation between whole numbers when $G$ is finite. The tower law is the same count for the map $gK \mapsto gH$.

In this development the fibres were the cosets of the subgroup we were given, and the fibre over the point $H$ was $H$ itself. In the developments that follow, the fibres have to be found. For the map $g \mapsto g \cdot x$ of a group action they are the cosets of the stabiliser of $x$, and the relation between that count and this one is the subject of [[grp.actions.lagrange-and-orbit-stabiliser-which-proves-which]]. For the multiplication map $H \times K \to HK$ the fibres are in bijection with the intersection $H \cap K$, although they are not in general cosets of a subgroup of $H \times K$. In each case the last step is the count of section 4.

## Work

The problems are in increasing order of demand. The first asks for the criterion for equal cosets and for care about sides. The second asks you to assemble the proof of section 4 from its lines. The third supplies a step of section 6 and the fourth uses the tower law as a tool. The fifth is about transversals in the smallest interesting case. The last is harder, and its method is not announced.

::problem x.grp.cosets.cosets.03

::problem x.grp.cosets.lagrange.05

::problem x.grp.cosets.index.14

::problem x.grp.cosets.index.02

::problem x.grp.cosets.cosets.07

::problem x.grp.cosets.cosets.19
