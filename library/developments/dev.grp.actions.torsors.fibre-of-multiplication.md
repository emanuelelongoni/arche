---
id: dev.grp.actions.torsors.fibre-of-multiplication
title: What is a fibre of multiplication, if it is not a subgroup?
status: draft
inquiry: uniform fibres; a tangent from section 1 of dev.grp.cosets.product-formula.ambiguity. See docs/vision/level-2-map.md, entry "torsor".
checks: dev.grp.actions.torsors.fibre-of-multiplication/checks/
proof_structure: dev.grp.actions.torsors.fibre-of-multiplication/proof-structure.yaml
purpose: >-
  For a reader who knows that the expressions of one element of HK are labelled by H ∩ K once one
  of them is chosen, and was left uneasy by the choice: the set of expressions as an object in its
  own right, a copy of a group that has forgotten its origin; the same object in cosets and
  transporters; and what it means to choose an origin in every fibre of a map at once.
assumes:
  - {atom: grp.cosets.product-fibre-inverse, capability: apply}
  - {atom: grp.actions.transporter-is-coset, capability: apply}
  - {atom: grp.cosets.product-fibres, capability: state}
  - {atom: grp.actions.regular-action, capability: read}
  - {atom: grp.actions.equivariant-map, capability: read}
  - {atom: grp.actions.orbit-map, capability: read}
  - {atom: grp.cosets.transversal, capability: read}
---

In studying the ways of writing an element of $HK$ we met a set, used it, and walked past it. Let $H$ and $K$ be subgroups of a group $G$, and let $g$ be an element of $HK$. The set

$$F_g = \lbrace (h, k) \in H \times K : hk = g \rbrace$$

of expressions of $g$ is the fibre over $g$ of the multiplication map $\mu \colon H \times K \to HK$. We learned its size, and a little more than its size: once one expression has been chosen, the others are labelled by the elements of $H \cap K$.

::atom grp.cosets.product-fibre-inverse

We then remarked that $F_g$ "looks like $H \cap K$ from the point of view of any one of its members, but it has no member that is entitled to be called the identity", and said we would not pursue it. Here we pursue it.

The question in the title can be made sharp. The fibre $F_g$ is a subset of the group $H \times K$, with as many elements as the group $H \cap K$. Is it a subgroup? Over $g = e$ the fibre is $\lbrace (x, x^{-1}) : x \in H \cap K \rbrace$, which does contain the identity $(e, e)$; but

$$(x, x^{-1})(y, y^{-1}) = (xy,\ x^{-1}y^{-1}),$$

and this is again of the form $(z, z^{-1})$ only when $x^{-1}y^{-1} = (xy)^{-1} = y^{-1}x^{-1}$, that is, when $x$ and $y$ commute. Over any other $g$ the fibre does not contain $(e, e)$ at all. Is it at least a coset of a subgroup of $H \times K$? A computation of the same kind shows that it is one only when $H \cap K$ is abelian: if $F_g = (h, k)S$, then $S$ is the set of pairs $(x,\ k^{-1}x^{-1}k)$, and the product of two of these is a third exactly when the two elements $x$ commute; a coset $S(h, k)$ on the other side fares the same. So in general $F_g$ is neither.

And yet it is plainly not a shapeless set with $|H \cap K|$ elements. The lemma finds the whole of $H \cap K$ in it, from every one of its points. What we lack is a name for a set that is like a group in this way, and a statement of what its structure is. Before looking for one, it is worth seeing concretely how far the labelling depends on where one stands.

::check check-01

One expression, three labels. In particular the label $e$, which marks "the identity", went to whichever expression we happened to start from.

## 1. What does not depend on the choice

The labels depend on the starting expression. Something else in the lemma does not. Given *any* expression $(h, k)$ of $g$ and any $x \in H \cap K$, the pair $(hx,\ x^{-1}k)$ is again an expression of $g$: we have passed $x$ across the gap between the factors. This was done to one expression, without reference to any other. So the elements of $H \cap K$ are not, in the first place, labels on $F_g$. They are operations on it. The group does not sit inside the set; it moves the set.

How do these operations compose? Passing $x$ across the gap and then $y$ gives $(hxy,\ y^{-1}x^{-1}k)$, which is the result of passing $xy$. An operation of a group on a set in which doing $x$ and then $y$ is doing $xy$ is a right action, in the sense recorded with the definition of an action. This library speaks of left actions unless it says otherwise, and a right action becomes a left one when each element is made to do what its inverse did. That leaves a small matter of bookkeeping, and it is the kind of bookkeeping that abelian examples cannot check for you.

::check check-02

Two things are true of the action $x \cdot (h, k) = (hx^{-1},\ xk)$, and both were proved before under other names. Any expression of $g$ is carried to any other by some $x$: this is the lemma on when two products agree ([[grp.cosets.product-fibres]]), the half of it that said there is no other way for two products to agree. And only $x = e$ leaves an expression where it is, since $hx^{-1} = h$ forces $x = e$. You have words for both properties. An action on a non-empty set in which any point can be carried to any other is transitive; one in which only the identity fixes a point is free; an action with both properties is regular.

What is new is a change in what we look at. "Regular" is an adjective for the action. We want a noun for the set.

::atom grp.actions.torsor

::check check-03

The definition gives a torsor less than a group has, and it is worth being exact about how much less. In a group one can multiply two elements. The structure of a torsor supplies no multiplication of its points. For the expressions of $g$ there is the multiplication of the surrounding group $H \times K$, but it need not keep the fibre in place: by the computation at the start, $F_g$ is closed under it exactly when $g = e$ and $H \cap K$ is abelian. What two points of a torsor have is a *difference*, and the difference is not a point of the torsor but an element of the group. Differences behave as the notation suggests. Since $\delta(z, y)\,\delta(y, x)$ carries $x$ to $y$ and then to $z$, and only one element carries $x$ to $z$,

$$\delta(z, y)\,\delta(y, x) = \delta(z, x), \qquad \delta(x, y) = \delta(y, x)^{-1} .$$

Instants of time are a familiar case. Two instants have a difference, which is a duration; a duration can be added to an instant; and two instants cannot be added, because the sum would depend on which instant had been called zero. Durations form a group, and instants are a torsor for it. The same holds of the points of a line and the translations along it.

The definition supplies no chosen point, but a particular torsor may come with one from structure it has besides. The group $G$ acting on itself by left multiplication is a $G$-torsor, with $\delta(y, x) = yx^{-1}$, and its underlying set is a group, which has an identity. That point is given by the group structure of the set, not by the action. A torsor has to be recognised by what the action gives it, which is differences.

::check check-04

We can now answer the question in the title.

::atom grp.actions.eg-expressions-of-a-product-form-a-torsor

A fibre of multiplication is an $(H \cap K)$-torsor. It is a subgroup of $H \times K$ precisely when $g = e$ and $H \cap K$ is abelian, and a coset of one only when $H \cap K$ is abelian; but in every case it carries exactly the structure that any two of its points differ by one element of $H \cap K$. The count $|F_g| = |H \cap K|$, with which the product formula is proved, is what remains of that structure when everything except size has been dropped. And the bijection $\varphi$ of the lemma we began with is not an extra piece of structure on $F_g$. It is what the torsor shows when one of its points is singled out.

## 2. What a choice of origin does, and what it cannot do

Let $X$ be a $G$-torsor, and choose a point $x_0$ of it. Every point of $X$ is then $g \cdot x_0$ for exactly one $g$, so the choice gives each point a coordinate in $G$. The coordinate is its difference from $x_0$. What happens to the coordinates when the chosen point is changed?

::check check-05

::atom grp.actions.torsor-choice-of-origin

Part 2 is the exact form of the remark we started from. Two origins give two identifications of $X$ with $G$, and they differ by a right translation $\rho_a$. A right translation by $a \ne e$ is not a homomorphism of $G$, and it does not fix $e$: it sends $e$ to $a$. So the two identifications do not merely name the points differently; they disagree about which point is the identity, and each takes it to be its own origin. That is all that "the identity of $X$" can mean, and it is the choice itself.

Part 3 says why, when $G$ is not the trivial group, no cleverness will find a preferred point by means of the action alone. Suppose some rule, stated in terms of the action alone, singled out a point of $X$. An equivariant bijection of $X$ preserves everything that is stated in terms of the action, so it would have to leave that point where it is. But the equivariant bijections of $X$ are as numerous as $G$, and they carry any point to any other; so if $G$ has more than one element, no point is left in place by all of them. (A torsor for the trivial group is a single point, and there is nothing to choose.) A point may still be distinguished by structure that the set has besides the action, as the identity is in $G$ itself.

::atom grp.actions.torsor-choice-of-origin.proof-compare-orbit-maps

::check check-06

The last line of that table is a warning about a tempting mistake. The symmetries of a $G$-torsor form a group isomorphic to $G$, but they are not the maps $x \mapsto g \cdot x$. Those maps are the *structure*; a symmetry is a map that commutes with all of them, and $x \mapsto g \cdot x$ commutes with all of them only when $g$ is central. In coordinates from an origin $x_0$ the structure is left multiplication and the symmetries are right multiplications, which is the move recorded as [[tech.left-and-right-translations-commute]]; for $G$ acting on itself this is the case $H = \lbrace e \rbrace$ of [[grp.actions.automorphisms-of-a-coset-space]]. When $G$ is abelian the two families of maps coincide, the isomorphism $\Theta_{x_0}$ no longer depends on $x_0$, and one can forget the distinction. It is the non-abelian case that shows there were two groups acting all along.

## 3. Where torsors had already appeared

Once the object has a name it turns out to have been present in each of the earlier developments of this inquiry. The oldest instances are these.

::atom grp.actions.eg-cosets-and-transporters-are-torsors

A coset $gH$ other than $H$ was the first set in the subject that had the size and the shape of a subgroup and was not one. Lagrange's theorem needed only its size. The proof that the fibres of an orbit map are cosets, which you know as the lemma on transporters, needed a little more: that any element carrying $x$ to $y$ may serve as the representative $h$ in $hG_x$. That freedom is the absence of an origin.

A transporter has something a bare torsor does not show at once, namely two groups acting on it, one on each side.

::check check-07

The two stabilisers are conjugate subgroups of $G$, by any element of the transporter, and this is the general situation: a torsor for one group is automatically a torsor for a second, its group of symmetries, and part 3 of the theorem in section 2 is the statement that the second is isomorphic to the first by an isomorphism that depends on a point.

The fibre of multiplication is a transporter in disguise, and so it too has a second group. Let $H \times K$ act on $G$ by $(h, k) \cdot y = hyk^{-1}$. The pairs carrying $e$ to $g$ are those with $hk^{-1} = g$, and inverting the second coordinate turns them into the expressions of $g$. The stabiliser of $e$ is the diagonal copy of $H \cap K$, and it gives the action of section 1. The stabiliser of $g$ consists of the pairs $(a,\ g^{-1}ag)$ with $a \in H \cap gKg^{-1}$, and in terms of expressions it acts by

$$a \ast (h, k) = (ah,\ k\,g^{-1}a^{-1}g) .$$

You can confirm directly that this is an expression of $g$ when $(h, k)$ is, and that it commutes with passing an element of $H \cap K$ across the gap. It also carries $(h, k)$ to any other expression $(h', k')$ of $g$, by $a = h'h^{-1}$, which equals $g\,k'^{-1}k\,g^{-1}$ and so lies in both subgroups. These maps are therefore equivariant bijections of $F_g$, and they are all of them. Fix an expression $p$ and let $f$ be any equivariant bijection; choose $a$ with $a \ast p = f(p)$; then $f$ and $a \ast (-)$ are equivariant maps that agree at $p$, so they agree everywhere, an equivariant map of a torsor being determined by one value. And $a \ast p = p$ gives $ah = h$, so $a = e$: different elements give different maps. So the symmetries of the $(H \cap K)$-torsor $F_g$ are a concrete subgroup of $G$, namely $H \cap gKg^{-1}$. For $g = hk$ this is $h(H \cap K)h^{-1}$: a conjugate of $H \cap K$, by an element that depends on the expression chosen. The same thing happens here as in part 3.

Two further instances will be familiar. The first is the one of which all the others are imitations.

::atom grp.homs.fibres-of-homomorphism

A non-empty fibre of a homomorphism is a torsor for the kernel. In linear algebra this is the rule that the solutions of an inhomogeneous equation $T(v) = b$, when there are any, are one particular solution plus the solutions of $T(v) = 0$: the particular solution is a choice of origin, and no solution is more particular than another. The equation in [[grp.actions.eg-linear-equation-as-a-torsor]] exhibits two choices on the same line. The second instance is that the ordered bases of $F^n$ form a torsor for $GL_n(F)$, by [[grp.linear.ordered-bases-are-a-torsor]]; there the standard basis is an origin supplied by the extra structure of $F^n$ and not by the action, and it is the passage to a vector space with no standard basis that removes it.

## 4. Many torsors at once

The fibre $F_g$ was never alone. There is one for each $g \in HK$, and one group serves them all: the rule $x \cdot (h, k) = (hx^{-1},\ xk)$ is an action of $H \cap K$ on the whole of $H \times K$, it is free, and its orbits are exactly the fibres of $\mu$. The same is true in each place where this inquiry has divided one number by another.

- For a subgroup $H$ of $G$, the map $G \to G/H$, $y \mapsto yH$, with $H$ acting on $G$ by $h \cdot y = yh^{-1}$. The fibres are the left cosets.
- For an action of $G$ and a point $x$, the orbit map $\omega_x \colon G \to G \cdot x$, with $G_x$ acting on $G$ by $s \cdot y = ys^{-1}$. The fibres are the transporters.
- For subgroups $H$ and $K$, the map $\mu \colon H \times K \to HK$, with $H \cap K$ acting as above. The fibres are the sets of expressions.

In each case there is a surjective map $p \colon E \to B$, and a group $D$ acting freely on $E$ whose orbits are the fibres of $p$. Each fibre is then a $D$-torsor, and "the fibres are uniform" has become a statement with no number in it: the fibres are torsors for one and the same group.

When the sets are finite this gives $|E| = |D| \cdot |B|$, and that equation is Lagrange's theorem, the orbit–stabiliser count and the product formula in turn. But an equation between sizes is the trace of a bijection, and here there is no bijection between $E$ and $B \times D$ to be had for nothing. Each fibre is a copy of $D$ only after an origin has been chosen in it. To compare $E$ with $B \times D$ we must choose an origin in every fibre at once.

::atom grp.actions.family-of-torsors

::atom grp.actions.sections-of-a-family-of-torsors

The three parts answer three questions in order. What does a section buy? An equivariant bijection $\Phi_s \colon B \times D \to E$ that lies over $B$; its inverse sends a point $z$ to $\bigl(p(z),\ \delta(z, s(p(z)))\bigr)$, the fibre it lies in and its difference from the origin of that fibre, and under it the action of $D$ becomes multiplication in the second coordinate. Is there any other way to get one? No: every equivariant bijection $B \times D \to E$ over $B$ is $\Phi_s$ for exactly one section $s$. The condition that it lie over $B$ cannot be dropped, since equivariance alone would allow the points of $B$ to be permuted. How much freedom is there in the choice? Exactly a function $B \to D$, which records, fibre by fibre, the difference between the new origin and the old.

A case with nothing finite in it shows what part 1 says.

::atom grp.actions.eg-free-not-transitive

Here $E = \mathbb{R}$, the map $p$ sends a real number to its class modulo $\mathbb{Z}$, and the section is the one whose values lie in $[0, 1)$. The bijection $\Phi_s$ sends a class and an integer $n$ to the representative of the class in $[0,1)$, plus $n$; its inverse splits a real number into its integer part and its fractional part. That familiar decomposition is a trivialisation of a family of $\mathbb{Z}$-torsors, and the choice of $[0, 1)$ over $(-\tfrac12, \tfrac12]$ is a choice of section.

For the first family in the list above, sections are objects you have met under another name.

::atom grp.cosets.transversal

::atom grp.cosets.transversal-unique-factorisation

A left transversal of $H$ is the image of a section of $G \to G/H$, and the equivalence of (i) and (ii) is part 1 for this family: with $H$ acting by $h \cdot y = yh^{-1}$, the bijection is $\Phi_s(tH, h) = th^{-1}$, so that "every $g$ is $th$ in exactly one way" is "$\Phi_s$ is a bijection". Part 3 then says something about transversals that their definition does not make obvious.

::check check-08

::atom grp.actions.sections-of-a-family-of-torsors.proof-measure-against-one-section

The proof uses a section in only one way, to measure against: each point of $E$ is compared with the origin of its own fibre, and a second section is compared with the first. Nothing is asked of a section except that it be a map of sets with one value in each fibre. That is why a surjective map has sections, granted the choice of a point in each fibre, and why there are as many of them as there are functions $B \to D$.

::check check-09

For the family $\mu \colon H \times K \to HK$, a section is a choice of one expression for each element of $HK$. Part 1 then gives a bijection between $H \times K$ and $HK \times (H \cap K)$: the first proof of the product formula, turned from a count into a bijection, at the cost of a choice. There is a systematic way to make the choice.

::atom grp.cosets.product-through-transversals

Part 1 of this proposition describes a section of $\mu$: it sends an element of $HK$ to its one expression $(t, k)$ with $t \in T$, and its image is $T \times K$. A choice made once, of representatives for the cosets of $H \cap K$ in $H$, has become a choice of expression for every element of $HK$.

Every choice that this inquiry has asked of its reader is a section of some map. A transversal is a section of $G \to G/H$. A base point in a torsor $X$ is a section of the map from $X$ to a set with one element. A set of representatives of the double cosets $HgK$ is a section of the map from $G$ to the set of double cosets; there the fibres need not be torsors for one group (they can have different sizes, which settles the matter when it happens), so part 3 cannot be applied in general, and the consequences of that are the subject of the development on double cosets. And a complement of a normal subgroup is the image of a section that has been asked to be a homomorphism as well ([[grp.products.split-iff-section]]), which is a great deal to ask, and is often refused.

A section of sets, for a surjective map, is not refused, though for an infinite $B$ it is the axiom of choice that grants it. But the last sentence of part 3 should not be passed over: the sections of a family of torsors themselves form a torsor, for the group of functions $B \to D$. We introduced sections to supply the origins that the fibres lack. The set of all ways of supplying them is again a set in which any two members have a difference and whose definition names no origin; and unless that group of functions is trivial, in which case there is only one section, none of them is preferred by the structure.

## Work

The first three problems ask you to recognise a torsor, or a family of them, in a situation that does not use the word; say in each case which group acts, on which side, and what the difference of two points is. The fourth is about sections, and its last part is part 3 of the theorem in section 4 in the smallest case that shows anything. The fifth is harder: a group contains a subgroup for which the set acted on is a torsor, and the question is what that does to the group.

::problem x.grp.actions.transitive-and-regular.10

::problem x.grp.cosets.cosets.12

::problem x.grp.cosets.cosets.16

::problem x.grp.cosets.cosets.07

::problem x.grp.actions.transitive-and-regular.16
