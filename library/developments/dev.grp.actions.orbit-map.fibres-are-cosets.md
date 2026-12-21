---
id: dev.grp.actions.orbit-map.fibres-are-cosets
title: Why are the fibres of an orbit map cosets?
status: draft
checks: dev.grp.actions.orbit-map.fibres-are-cosets/checks/
proof_structure: dev.grp.actions.orbit-map.fibres-are-cosets/proof-structure.yaml
purpose: >-
  For a reader who knows Lagrange's theorem as a statement about the map g ↦ gH and has met the
  definition of an action: the non-empty fibres of the map g ↦ g·x are the left cosets of the stabiliser, although nothing
  requires the map to be a homomorphism. That gives a bijection first and a count second. Lagrange's theorem is
  recovered from the count in two ways, and the reader is told which theorem rests on which.
assumes:
  - {atom: grp.actions.action, capability: read}
  - {atom: grp.cosets.index, capability: read}
  - {atom: grp.cosets.coset-equality, capability: apply}
  - {atom: grp.cosets.lagrange, capability: state}
---

Lagrange's theorem can be read as a statement about a map. Send each element $g$ of a group $G$ to its coset $gH$. The elements sent to one coset are the members of that coset; each coset is $H$ moved by a translation; and so $G$ is cut into pieces of one size. In that reading nothing had to be discovered about the pieces. The subgroup $H$ was given in advance, and the pieces were its cosets by definition.

Now let $G$ act on a set $X$, and fix a point $x$ of $X$. There is again a map out of $G$: send $g$ to the point $g \cdot x$. This time no subgroup has been named. Nor is there a kernel to turn to: an action asks nothing of $X$ but that it be a set, so in general the target has no multiplication and the question whether the map is a homomorphism cannot even be put. The map has fibres all the same, and we can ask what they are: *which elements of $G$ send $x$ to the same place?*

Before any theory, look at one case.

::atom grp.actions.natural-action-s3

::check check-01

Three piles of two. The pile over $1$ is a subgroup, the set of permutations that leave $1$ alone. The other two piles are not subgroups, since neither contains $e$. But they have the size of the first, and that is the thing to be explained. If the piles had come out with sizes $3$, $2$ and $1$, nothing in the definition of an action would have been visibly contradicted.

The explanation will be that the piles are the left cosets of the first pile. (A pile may also be empty: if no element sends $x$ to $y$, there is nothing over $y$. Throughout, what is said about the fibres of this map concerns the non-empty ones, those over the points that $x$ can reach.) Once that is known, two things follow in a fixed order. First a bijection, between the points that $x$ can reach and the cosets of a subgroup, which holds in every group and counts nothing. Then, for a finite group, a count. With the count in hand we shall return to Lagrange's theorem, find it inside the new theorem in two different ways, and settle which of the two theorems is entitled to be used in the proof of the other.

## 1. The map and its fibres

The three things in play have names.

::atom grp.actions.orbit

::atom grp.actions.stabiliser

::atom grp.actions.stabiliser-is-subgroup

In the example the orbit of $1$ is all of $\lbrace 1, 2, 3 \rbrace$, and the stabiliser of $1$ is $G_1 = \lbrace e, (2\,3) \rbrace$, the first pile. The map itself is the object of study, so it should have a name too.

::atom grp.actions.orbit-map

The piles of the example are the fibres of $\omega_1$. The definition records three facts about the orbit map. The first two say that the orbit and the stabiliser are both read off it, as its image and as one of its fibres. The third, equivariance, looks like a formality. It is what the orbit map has in place of being a homomorphism, and section 3 will show that, with the group laws in $G$, it is enough.

## 2. One solution gives all the others

Fix a point $y$ of the orbit. The fibre over $y$ is the set of solutions $g$ of the equation $g \cdot x = y$. Suppose two solutions are in hand.

::check check-02

So two elements with the same effect on $x$ differ by something that has no effect on $x$. Turn this round. If one solution $h$ is known, every other solution $g$ can be written $g = hk$, where $k = h^{-1}g$ lies in the stabiliser; and anything of the form $hk$ with $k \in G_x$ is a solution, because $k$ acts first and leaves $x$ alone, and $h$ then carries it to $y$. That is the whole lemma.

::atom grp.actions.transporter-is-coset

::atom grp.actions.transporter-is-coset.proof-translate-back

The proof uses both laws of an action, and it uses that $h$ has an inverse: $h^{-1}$ is applied to both sides of an equation, and then $h$ is applied to undo that. Keep the inverse in mind. Section 7 asks what happens without it.

::check check-03

Two things in that check deserve a word.

The first is that a fibre has as many names as it has members. By the coset criterion, any element of $hG_x$ may replace $h$. In the orbit picture this says that the lemma did not care *which* solution of $g \cdot x = y$ we started from.

The second is the option that failed, and the one beside it that did not. It is natural to expect the side not to matter, and the expectation has been recorded, with this very example as the witness against it.

::atom tech.fibres-are-cosets.false-a-right-coset-of-the-stabiliser

::atom tech.fibres-are-cosets.false-a-right-coset-of-the-stabiliser.witness

So the fibre over $y$ is a left coset of the stabiliser of the point we start from and a right coset of the stabiliser of the point we arrive at. The second half can be seen directly: if $g \cdot x = y$ and $k$ fixes $y$, then $kg$ also carries $x$ to $y$. The two descriptions agree because the two stabilisers are related.

::atom grp.actions.stabilisers-conjugate

Indeed $g\,G_x = (g\,G_x\,g^{-1})\,g = G_{g \cdot x}\,g$. A fibre of the orbit map is thus moved about by one subgroup acting on its right and by another acting on its left, each of them carrying any member of the fibre to any other in exactly one way: for $u$ and $v$ in the fibre, $v = u\,(u^{-1}v)$ with $u^{-1}v \in G_x$, and $v = (vu^{-1})\,u$ with $vu^{-1} \in G_y$. Unless it is the fibre over $x$ itself, it has no member that could be called its identity. Sets of this kind recur throughout this group of developments and have a name, which is not needed here.

## 3. Cosets without a homomorphism

You may know another theorem that says "the fibres are cosets". It concerns a homomorphism $f$ and its kernel, the set of elements that $f$ sends to the identity. The kernel is a *normal* subgroup: one whose left cosets are also its right cosets, $aN = Na$ for every $a$.

::atom grp.homs.fibres-of-homomorphism

The two results look alike, and it is worth being exact about the difference, because the orbit map is the more general of the two and not the other way about.

For a homomorphism $f$ the non-empty fibres are cosets of the kernel, the kernel is a normal subgroup, and each such fibre is a left coset and a right coset at once. The proof turns $f(a) = f(b)$ into $f(a^{-1}b) = e$, and that step multiplies in the target. An action supplies no multiplication on its target and no identity element to compare with. The stabiliser $G_x$ takes the place of the kernel. It need not be normal, and then the non-empty fibres, which are left cosets of it, need not be right cosets of it, as the check in $S_3$ showed. (The fibre over $x$ itself is $G_x$, a left and a right coset of $G_x$ in every case; and when $G_x$ happens to be normal, every non-empty fibre is both.)

What takes the place of $f(a^{-1}b) = f(a)^{-1}f(b)$ is the third fact in the definition of the orbit map, $\omega_x(hg) = h \cdot \omega_x(g)$, together with the value $\omega_x(e) = x$, which is the first law of an action. If $\omega_x(g) = \omega_x(h)$, then

$$\omega_x(h^{-1}g) = h^{-1} \cdot \omega_x(g) = h^{-1} \cdot \omega_x(h) = \omega_x(h^{-1}h) = \omega_x(e) = x ,$$

and this is the proof of the lemma again, written with $\omega_x$. It multiplies and inverts in $G$ only. Nothing is multiplied in $X$.

A homomorphism is a special case. If $f \colon G \to H$ is a homomorphism, let $G$ act on the set $H$ by $g \cdot y = f(g)\,y$. This is an action, because $f(e) = e$ and $f(gg') = f(g)f(g')$. Its orbit map at the point $e$ of $H$ is $g \mapsto f(g)\,e = f(g)$, which is $f$ itself, and the stabiliser of $e$ is $\lbrace g : f(g) = e \rbrace = \ker f$. So the theorem on the fibres of a homomorphism is the lemma on transporters for this action. Nothing passes in the other direction: an orbit map whose stabiliser is not normal has fibres that are not the fibres of any homomorphism out of $G$.

The target of an orbit map may happen to be a group, then, and the orbit map may or may not respect that structure. When it does not, its non-empty fibres are cosets all the same. Here is the standard example.

::check check-04

::atom tech.fibres-are-cosets

The technique names the two cases together. Of the two, the orbit map is the one to remember, since a count by cosets is available whenever a group acts, whether or not anything in sight is a homomorphism.

## 4. A bijection first

The lemma says what one fibre is. Now take all the fibres together. Every element of $G$ lies in exactly one of them, the one over the point it sends $x$ to. There is one non-empty fibre for each point of the orbit, and each is a left coset of $G_x$. Two elements lie in the same fibre exactly when they lie in the same coset. So the non-empty fibres are precisely the left cosets of $G_x$, *all* of them, and each coset has been labelled by a point of the orbit.

::atom grp.actions.orbit-stabiliser-bijection

The proof is the previous paragraph made careful. A map defined on cosets by a formula in a representative has to be shown not to depend on the representative, and the three things to be verified each use a different part of what we know.

::check check-05

::atom grp.actions.orbit-stabiliser.proof-coset-bijection

Nothing was counted, and nothing was assumed finite. The theorem is a statement about two sets, and it holds for the group of all rotations of a sphere acting on the sphere as well as for $S_3$ acting on three points. The next example is of this kind. It was written to follow a theorem in two parts: its "Statement 1" is the bijection just proved, and its "Statement 2" is the count for finite groups, which comes in the next section.

::atom grp.actions.eg-translations-of-the-line

The bijection concerns the image of the orbit map. There is a companion fact about its domain. All the non-empty fibres are in bijection with the one set $G_x$: by the lemma the fibre over $y$ is $hG_x$ for any $h$ with $h \cdot x = y$, and $k \mapsto hk$ is a bijection from $G_x$ to $hG_x$. The general principle for a map with this property was stated in the development on Lagrange's theorem and applies here word for word.

::atom grp.order.uniform-fibres

For the orbit map, part 1 reads as follows. Choose for each point $y$ of the orbit one element $h_y$ with $h_y \cdot x = y$. Then

$$G \longrightarrow (G \cdot x) \times G_x, \qquad g \longmapsto \bigl(g \cdot x,\ h_{g \cdot x}^{-1}\, g\bigr)$$

is a bijection: an element of $G$ is known when we know where it sends $x$ and by which element of the stabiliser it differs from the chosen $h_y$. The choice of the $h_y$ is a choice of one representative in each left coset of $G_x$, which is a transversal; and as with a transversal, a different choice gives a different bijection, and nothing in the action prefers one.

## 5. A count second

If $G$ is finite, sets in bijection have the same number of elements, and the two bijections of the last section each give a number.

::atom grp.actions.orbit-stabiliser-index

::atom grp.actions.orbit-stabiliser-finite-count

There are two ways to reach the second formula, and they differ in what they lean on. The first is part 2 of the principle on uniform fibres, applied to $f = \omega_x$ with $m = |G_x|$. Written out for this map, it is the following proof.

::atom grp.actions.orbit-stabiliser.proof-count-fibres

The second way goes through the image. The orbit has as many points as $G_x$ has cosets, and how the number of cosets of a subgroup is related to the order of the group is a thing we already know.

::atom grp.actions.orbit-stabiliser.proof-coset-bijection-count

The second proof cites Lagrange's theorem and the first does not. That difference is the subject of the next section. First, the formula should be used. Its commonest use is to find the order of a group that is given by what it does and not by a list of its elements: let it act, count an orbit, and find one stabiliser.

::check check-06

::problem x.grp.actions.orbit-stabiliser.03

One caution. The formula is about one point at a time. The non-empty fibres of one orbit map $\omega_x$ are uniform; nothing has been said about different points having stabilisers of the same size, and they need not.

::atom grp.actions.eg-grid-under-quarter-turns

## 6. Which theorem rests on which

The count for a finite group, $|G| = |G \cdot x| \cdot |G_x|$, has the same shape as Lagrange's theorem, $|G| = [G : H] \cdot |H|$, and the second proof above used Lagrange's theorem to obtain it. It is natural to ask whether the dependence runs the other way as well. It does, twice over, and the reader should know both ways before deciding what may be assumed where.

Given a subgroup $H$ of $G$, there are two actions in which $H$ shows itself.

::check check-07

In the first action the count reads $|G| = [G : H] \cdot |H|$. That is Lagrange's theorem, obtained as the count for a single orbit map: the map $g \mapsto gH$ with which this development began is the orbit map at the point $H$ of $G/H$, and its fibres are the cosets of $H$ because they are the cosets of a stabiliser. In the second action the count says that each right coset $Hg$ has $|H| \cdot 1$ elements. The orbits partition $G$, so adding up over them gives $|G| = r \cdot |H|$, where $r$ is the number of *right* cosets. Lagrange's theorem counts left cosets, and a development that has insisted on the side should not let this pass: inversion $g \mapsto g^{-1}$ carries the right coset $Hg$ onto the left coset $g^{-1}H$, and so matches the right cosets with the left cosets one to one. Hence $r = [G : H]$, and Lagrange's theorem follows.

So each theorem can be deduced from the other, and a careless arrangement goes round in a circle. The matter is settled by looking at what each proof uses.

::atom grp.actions.lagrange-and-orbit-stabiliser-which-proves-which

To summarise what to carry away. The bijection of section 4 rests on neither theorem and involves no number. The count has one proof that uses Lagrange's theorem and one that does not. Whoever proves Lagrange's theorem by cutting $G$ into cosets may use it freely to count orbits; whoever wants to *derive* Lagrange's theorem from an action must count orbits by fibres. And under both theorems lies one fact, which each of the two fibre-counting proofs uses directly: a translate of a subgroup has as many elements as the subgroup.

## 7. Where the inverses were spent

One way to understand a proof is to remove a hypothesis it uses and ask two questions: which steps still work, and whether the conclusion survives, by this argument or another. The hypothesis to remove here is that elements of $G$ have inverses. A *monoid* is a set with an associative multiplication and an identity element, in which elements need not have inverses. The first form of the definition of an action, a map $(g, x) \mapsto g \cdot x$ satisfying the two laws (A1) and (A2), mentions no inverse and makes sense word for word for a monoid; so do the definitions of orbit and stabiliser. (The second form, a homomorphism into $\mathrm{Sym}(X)$, does not carry over as it stands, since an element of a monoid need not act by a bijection; the monoid of all maps from $X$ to itself has to replace $\mathrm{Sym}(X)$.) Does the count survive?

Here is a small experiment. Let $X = \lbrace p, q, r \rbrace$, and let $M$ consist of three maps from $X$ to itself: the identity map $\mathrm{id}$, the constant map $c_q$ with value $q$, and the constant map $c_r$ with value $r$. Composing two of these gives one of the three again, so $M$ is a monoid under composition, and it acts on $X$ by applying the map.

::check check-08

::atom grp.actions.false-monoid-orbit-stabiliser

::atom grp.actions.false-monoid-orbit-stabiliser.witness

The fibres of the orbit map still exist, and they still partition $M$. They no longer have one size. Two different things have gone wrong, and this example separates them. An arbitrary member $h$ of a fibre no longer gives the whole fibre as $hM_q$; and a translate $hM_q$ no longer has to be as large as $M_q$. To see exactly which parts of the argument were lost, take its assertions one at a time.

::check check-09

So the inverses were spent in two places: in passing from one solution to all of them, and in knowing that a translate of the stabiliser is as large as the stabiliser. The first is the lemma, the second is the fact that lay under both theorems in section 6. Everything else in the count is bookkeeping, and survives.

A neighbouring theorem shows the same thing. The formula $|HK| = |H| \cdot |K| / |H \cap K|$, for finite subgroups $H$ and $K$ of a group, counts the fibres of the multiplication map $H \times K \to HK$, and its proof needs those fibres to have one size. For subsets that are not subgroups the fibres are still there, but nothing makes them uniform, and the formula can fail: in the integers modulo $5$ under addition, $H = K = \lbrace 0, 1 \rbrace$ gives the sums $0, 1, 1, 2$, with fibres of sizes $1$, $2$ and $1$, and $|H + K| = 3$ where the formula would give $4/2 = 2$. It can also happen to hold: $H = \lbrace 0, 1 \rbrace$ and $K = \lbrace 0, 2 \rbrace$ give four distinct sums. What is lost without the subgroup hypothesis is the reason, not always the conclusion. For subgroups, the reason cannot be that multiplication $H \times K \to G$ is a homomorphism, because it is one only when every element of $H$ commutes with every element of $K$. Whether it is an orbit map in disguise, so that its fibres are uniform for the reason given in this development, is a question taken up in the development on the ways of writing an element of $HK$.

## Work

The first problem is a direct computation of an orbit and a stabiliser. The second asks for a count in which the action is not named, and finding it is the point. The third uses the count repeatedly to find the order of a family of groups. In the last, the group is abelian, and you should ask at each line where that is used.

::problem x.grp.actions.orbit-stabiliser.01

::problem x.grp.actions.orbit-stabiliser.13

::problem x.grp.actions.orbit-stabiliser.14

::problem x.grp.actions.orbit-stabiliser.15
