---
id: lesson.grp.order.well-defined-map
title: Maps on classes, well-definedness and the quotient set
cluster: grp.order
state: draft
assumes:
  - id: grp.order.binary-relation
    reason: Proof A of the theorem on maps on classes builds the graph of the induced map as a relation and uses that a map is a relation that is total and single-valued.
  - id: grp.order.equivalence-and-partition
    reason: The quotient set is defined as the set of classes, which partition the set; the canonical factorisation reads the domain as the disjoint union of the classes of the kernel.
  - id: grp.order.classes-equal-or-disjoint
    reason: Every proof turns an equality of classes [x] = [y] into the relation x ~ y and back.
  - id: grp.order.kernel-of-a-map
    reason: The theorem on maps on classes says when the induced map is injective in terms of the kernel of f, the relation f(x) = f(y), and the canonical factorisation divides by that relation.
  - id: grp.order.one-sided-inverses
    reason: Proof B of the theorem on maps on classes uses that a surjection has a right inverse, and the definition of a transversal uses right inverses of the projection.
  - id: grp.order.equivalence-from-subset
    reason: Proof A of the theorem on congruences on a group, and the solution of Exercise 13, use that 'x^{-1} y lies in N' is an equivalence relation exactly when N is a subgroup.
  - id: grp.order.counting-by-classes
    reason: The canonical factorisation and the solution of Exercise 3 add up the sizes of the fibres of a map on a finite set.
  - id: grp.foundations.group
    reason: The theorems on operations and on congruences are about groups; their proofs multiply by inverses.
  - id: grp.cosets.coset
    reason: The pair, the false statements and Exercises 7, 11 and 12 work with left and right cosets and with the criterion gH = g'H iff g^{-1} g' lies in H.
  - id: grp.cosets.normal-subgroup
    reason: The theorem on congruences on a group identifies congruences with normal subgroups, and Proof B uses gN = Ng.
  - id: grp.cosets.index-multiplicative
    reason: The solution of Exercise 14(b) writes the index of the intersection of H and K in G as the index of H in G times the index of the intersection in H, to see that the index of H, and likewise that of K, divides it.
  - id: grp.homs.homomorphism
    reason: The theorem on maps between quotients is stated for homomorphisms, and the solutions of Exercises 3, 6, 9 and 14 use that a homomorphism carries products to products and multiples to multiples.
techniques: [tech.check-well-definedness, tech.factor-through-the-quotient, tech.fibres-are-cosets, tech.turn-coset-equality-into-membership, tech.bound-the-index-of-an-intersection, tech.count-by-successive-choices, tech.take-least-exponent-and-divide]
connections:
  - from: grp.cosets.coset-multiplication-well-defined
    rel: specialises
    to: grp.order.well-defined-operation
    reason: Multiplication of the cosets of a normal subgroup N is the operation induced on the quotient set by 'x^{-1} y lies in N', whose compatibility on each side is checked with gN = Ng.
  - from: grp.homs.quotient-universal-property
    rel: specialises
    to: grp.order.well-defined-map
    reason: A homomorphism out of G that is trivial on N is constant on the cosets of N, so the theorem gives the induced map on G/N; the extra step is that the induced map is again a homomorphism.
  - from: grp.homs.first-isomorphism
    rel: specialises
    to: grp.order.canonical-factorisation
    reason: For a homomorphism f the classes of the kernel relation are the cosets of the kernel subgroup, so the middle bijection of the canonical factorisation is a bijection from G/ker f onto the image, and it is an isomorphism because it is induced from a homomorphism.
  - from: grp.actions.orbit-stabiliser
    rel: uses
    to: grp.order.well-defined-map
    reason: The bijection gG_x -> g.x is the map induced on the left cosets of G_x by g -> g.x; it is well defined and injective because the kernel of g -> g.x is exactly 'same left coset of G_x'.
  - from: grp.homs.third-isomorphism
    rel: uses
    to: grp.order.map-between-quotients
    reason: For normal subgroups N <= M of G the identity of G induces the surjective homomorphism G/N -> G/M, whose kernel is M/N; Exercise 14 does this.
  - from: grp.order.congruence-on-group
    rel: contrasts-with
    to: grp.order.false-class-of-identity-is-subgroup
    reason: For an arbitrary equivalence relation on a group the class of the identity need not be a subgroup; compatibility with the multiplication is exactly what makes it a normal subgroup.
  - from: grp.order.false-left-coset-to-right-coset
    rel: same-idea-as
    to: grp.cosets.false-gh-to-hg-well-defined
    reason: The two units state the same false statement with the same witness in S_3; this lesson adds the corrected rule gH -> Hg^{-1}.
  - from: grp.order.false-coset-product-any-subgroup
    rel: same-idea-as
    to: grp.cosets.false-quotient-by-any-subgroup
    reason: Both say that the cosets of a subgroup that is not normal cannot be multiplied by representatives; this lesson gives the witness (1 3)H = (1 2 3)H in S_3.
checks:
  scripts: [checks/well_defined_map.py]
  attack: {date: 2026-12-05, objections: 22, open: 0, note: "two rounds: round 1 (2026-12-04) read the whole lesson and raised 17 (1 error, 3 gaps, 7 unclear, 6 nits), all fixed; round 2 (2026-12-05) read the 18 units changed in round 1, which include every unit with an error or gap, and the section on techniques, and raised 5 (1 unclear, 4 nits), all fixed; the round-2 changes have not been attacked again"}
---

# Maps on classes, well-definedness and the quotient set

Throughout, $\sim$ is an equivalence relation on a set $X$, and $[x]$ is the class of $x \in X$, the set of all $y \in X$ with $x \sim y$ ([[grp.order.equivalence-relation]]). Two classes are equal exactly when their elements are related, and otherwise they are disjoint ([[grp.order.classes-equal-or-disjoint]]). For an integer $n \ge 1$, $[x]_n$ is the residue class of the integer $x$ modulo $n$ and $\mathbb{Z}/n$ is the set of these classes. Permutations compose right to left.

## Two cases first

<!-- unit: kind=pair id=grp.order.pair-residues-and-transposition-cosets check=attacked,script -->
**Two ways of adding classes, one of which fails.**

*Case 1: adding residues modulo $6$.* The class $[2]_6$ can be named by $2$ or by $8$, and $[5]_6$ by $5$ or by $-1$. Add the names: $2 + 5 = 7$ and $8 + (-1) = 7$. Here the sums happen to be equal, but they need not be: $8 + 5 = 13$ is a different integer. What does not change is the class of the sum: $7$ and $13$ both lie in $[1]_6$. The reason is that changing a name means adding a multiple of $6$. If $x' = x + 6a$ and $y' = y + 6b$ then $x' + y' = (x + y) + 6(a + b)$, and that lies in the class of $x + y$. So "the class of a sum of names" depends only on the two classes, and the rule $[x]_6 + [y]_6 = [x + y]_6$ is an addition on $\mathbb{Z}/6$.

*Case 2: "multiplying" the left cosets of a subgroup of $S_3$.* Let $H = \lbrace e, (1\,2) \rbrace$ in $S_3$. Its left cosets are

$$H = \lbrace e, (1\,2) \rbrace, \qquad (1\,3)H = \lbrace (1\,3), (1\,2\,3) \rbrace, \qquad (2\,3)H = \lbrace (2\,3), (1\,3\,2) \rbrace .$$

Here $(1\,3)(1\,2) = (1\,2\,3)$: apply $(1\,2)$ first, so $1 \mapsto 2 \mapsto 2$, $2 \mapsto 1 \mapsto 3$, $3 \mapsto 3 \mapsto 1$. So the coset $(1\,3)H$ can be named by $(1\,3)$ or by $(1\,2\,3)$. Try the rule $(xH)(yH) = xyH$ with $yH = (1\,3)H$, named by $(1\,3)$, and $xH = (1\,3)H$ named in its two ways:

$$(1\,3)(1\,3) = e, \qquad (1\,2\,3)(1\,3) = (2\,3) .$$

The first lies in the coset $H$ and the second in the coset $(2\,3)H$. One coset, two names, two different answers: the rule does not define a product of cosets of $H$.

**Prompt.** In each case a rule is given on names (representatives) of classes. What would have to be true of the rule for it to define something on the classes themselves? In Case 1, which property of the relation "differ by a multiple of $6$" did the argument use? In Case 2, which step of the same argument breaks?

<details>
<summary>What the two cases share</summary>

In both, a rule is written in terms of representatives, and it defines something on classes exactly when replacing a representative by another one of the same class does not change the class of the result. That is the only thing to check. In Case 1 it holds because "$x' - x$ is a multiple of $6$" survives adding the same integer: from $x' \sim x$ one gets $x' + y \sim x + y$, and similarly in the second argument. In Case 2 the relation is "$x^{-1} x' \in H$", which survives multiplying on the left, $(zx)^{-1}(zx') = x^{-1} x'$, but not on the right: $(1\,3) \sim (1\,2\,3)$, and multiplying both on the right by $(1\,3)$ gives $e$ and $(2\,3)$, which are not related. The step that breaks is compatibility with multiplication on one side. The theorem on operations below says that compatibility on both sides is exactly what is needed, and the theorem on congruences says that for cosets of a subgroup this happens exactly when the subgroup is normal.

</details>

## Statements

<!-- unit: kind=definition id=grp.order.quotient-set check=attacked -->
**Definition (quotient set, projection, representative).** The *quotient set* of $X$ by $\sim$ is the set of classes,

$$X/{\sim} = \lbrace [x] : x \in X \rbrace ,$$

and the *projection* is the map $\pi : X \to X/{\sim}$, $\pi(x) = [x]$. An element $x$ of a class $C$ is a *representative* of $C$. The projection is surjective, because every class is the class of one of its elements, and $\pi(x) = \pi(y)$ exactly when $x \sim y$, by [[grp.order.classes-equal-or-disjoint]]; so the kernel of $\pi$ ([[grp.order.kernel-of-a-map]]) is $\sim$ itself. Examples: $\mathbb{Z}/n$ is the quotient set of $\mathbb{Z}$ by congruence modulo $n$; for a subgroup $H$ of a group $G$, the set of left cosets of $H$ is the quotient set of $G$ by "$x^{-1} y \in H$", written $G/H$.

<!-- unit: kind=theorem id=grp.order.well-defined-map check=attacked -->
**Theorem (maps on classes).** Let $f : X \to Y$ be a map and $\pi : X \to X/{\sim}$ the projection.

1. There is a map $\bar f : X/{\sim} \to Y$ with $\bar f([x]) = f(x)$ for every $x \in X$, that is with $\bar f \circ \pi = f$, if and only if $f$ is *constant on classes*: $x \sim y$ implies $f(x) = f(y)$.
2. When $\bar f$ exists it is unique, and its image is the image $f(X)$ of $f$. In particular $\bar f$ is surjective exactly when $f$ is.
3. $\bar f$ is injective if and only if, conversely, $f(x) = f(y)$ implies $x \sim y$; that is, if and only if $\sim$ is exactly the kernel of $f$.

When statement 1 applies one says that the rule $[x] \mapsto f(x)$ is *well defined*, and that $f$ *induces* or *factors through* $\bar f$.

<!-- unit: kind=theorem id=grp.order.canonical-factorisation check=attacked -->
**Theorem (canonical factorisation).** Let $f : X \to Y$ be a map, let $\equiv_f$ be its kernel ($x \equiv_f y$ when $f(x) = f(y)$) and let $\pi : X \to X/{\equiv_f}$ be the projection. Then

$$f = \iota \circ \beta \circ \pi ,$$

where $\beta : X/{\equiv_f} \to f(X)$, $\beta([x]) = f(x)$, is a bijection and $\iota : f(X) \to Y$ is the inclusion. The class of $x$ under $\equiv_f$ is the fibre $f^{-1}(f(x))$, so the non-empty fibres of $f$ are in bijection with the image of $f$, the fibre over $y$ going to $y$. If $X$ is finite,

$$|X| = \sum_{y \in f(X)} \left| f^{-1}(y) \right| .$$

<!-- unit: kind=theorem id=grp.order.well-defined-operation check=attacked -->
**Theorem (operations on classes).** Let $X$ carry a binary operation, written $(x, y) \mapsto xy$. The following are equivalent.

- (a) There is a binary operation on $X/{\sim}$ with $[x][y] = [xy]$ for all $x, y \in X$.
- (b) $\sim$ is *compatible* with the operation: $x \sim x'$ and $y \sim y'$ imply $xy \sim x'y'$.
- (c) $\sim$ is compatible on each side separately: $x \sim x'$ implies $zx \sim zx'$ and $xz \sim x'z$ for every $z \in X$.

When they hold the operation in (a) is unique and $\pi(xy) = \pi(x)\pi(y)$. If the operation on $X$ is associative, or commutative, then so is the operation on $X/{\sim}$. If it has an identity $e$, then $[e]$ is an identity of $X/{\sim}$; and if, given that identity, $x$ has an inverse $x^{-1}$, then $[x]^{-1} = [x^{-1}]$. In particular, if $X$ is a group then $X/{\sim}$ is a group and $\pi$ is a surjective homomorphism. An equivalence relation satisfying (b) is called a *congruence*.

The step from (b) to (c) uses that $\sim$ is reflexive, and the step from (c) to (b) uses that it is transitive.

<!-- unit: kind=theorem id=grp.order.congruence-on-group check=attacked -->
**Theorem (congruences on a group).** Let $G$ be a group.

1. If $\sim$ is a congruence on $G$, then the class $N = [e]$ of the identity is a normal subgroup of $G$, and $x \sim y$ if and only if $x^{-1} y \in N$. The classes are the cosets $xN = Nx$.
2. Conversely, if $N \trianglelefteq G$, then "$x \sim_N y$ when $x^{-1} y \in N$" is a congruence on $G$ whose class of $e$ is $N$.

So $N \mapsto {\sim_N}$ is a bijection from the normal subgroups of $G$ to the congruences on $G$, with inverse ${\sim} \mapsto [e]$, and the group $G/{\sim_N}$ given by the theorem on operations is the quotient group $G/N$ ([[grp.cosets.quotient-group]]).

<!-- unit: kind=theorem id=grp.order.map-between-quotients check=attacked -->
**Theorem (maps between quotients).** Let $\sim$ be an equivalence relation on $X$, $\approx$ one on $Y$, and $f : X \to Y$ a map. There is a map $\tilde f : X/{\sim} \to Y/{\approx}$ with $\tilde f([x]) = [f(x)]$ for all $x$ if and only if $x \sim x'$ implies $f(x) \approx f(x')$; it is then unique.

For groups: let $f : G \to K$ be a homomorphism, $N \le G$ and $M \le K$. The rule $gN \mapsto f(g)M$ is a well-defined map from the left cosets of $N$ to the left cosets of $M$ if and only if $f(N) \subseteq M$. If moreover $N \trianglelefteq G$ and $M \trianglelefteq K$, this map is a homomorphism $G/N \to K/M$. Normality is not needed for the map to exist, only for the two coset spaces to be groups.

<!-- unit: kind=definition id=grp.order.transversal check=attacked -->
**Definition and proposition (transversal).** A *transversal* of $\sim$ is a subset $T \subseteq X$ that meets each class in exactly one element. Two formulations are equivalent:

- (i) $T$ meets every class of $\sim$ in exactly one element;
- (ii) $T = s(X/{\sim})$ for some right inverse $s$ of the projection, that is a map $s : X/{\sim} \to X$ with $\pi \circ s = \mathrm{id}$.

The right inverse in (ii) is then determined by $T$, and $\pi$ restricted to $T$ is a bijection $T \to X/{\sim}$. A transversal of "same left coset of $H$" in a group is a *left transversal* of $H$ ([[grp.cosets.transversal]]). That every equivalence relation has a transversal is one form of the axiom of choice ([[grp.order.choice-formulations]]); when there are finitely many classes, or when the classes come with a rule for picking an element (the least non-negative integer in a residue class), no choice is needed.

## Proofs

<!-- unit: kind=proof id=grp.order.well-defined-map.proof-graph-is-single-valued of=grp.order.well-defined-map check=attacked -->
**Proof A of the theorem on maps on classes: the graph is single-valued.**

*Idea.* Whatever $\bar f$ is, its graph must be the set of pairs $([x], f(x))$. That set is always total, and it is single-valued exactly when $f$ is constant on classes. No representative is ever chosen.

Let

$$\Gamma = \lbrace ([x], f(x)) : x \in X \rbrace \subseteq (X/{\sim}) \times Y ,$$

a relation from $X/{\sim}$ to $Y$ ([[grp.order.binary-relation]]). A map from $X/{\sim}$ to $Y$ is a relation that is total and single-valued.

*$\Gamma$ is total.* Every class is $[x]$ for some $x \in X$, and $([x], f(x)) \in \Gamma$.

*$\Gamma$ is single-valued exactly when $f$ is constant on classes.* Two pairs $([x], f(x))$ and $([x'], f(x'))$ of $\Gamma$ have the same first entry when $[x] = [x']$, that is, by [[grp.order.classes-equal-or-disjoint]], when $x \sim x'$. So $\Gamma$ is single-valued if and only if $x \sim x'$ implies $f(x) = f(x')$.

*Every candidate has graph $\Gamma$.* Suppose $g : X/{\sim} \to Y$ is any map with $g \circ \pi = f$. For each $x$ its graph contains $([x], g([x])) = ([x], f(x))$, so it contains $\Gamma$. The graph of $g$ and $\Gamma$ are both total, and the graph of $g$ is single-valued; a single-valued relation that contains a total one on the same domain equals it, because for each class $C$ the one pair of the graph of $g$ with first entry $C$ must be the pair of $\Gamma$ with first entry $C$. So the graph of $g$ is $\Gamma$.

Statement 1 follows: if $f$ is constant on classes, $\Gamma$ is the graph of a map $\bar f$ with $\bar f([x]) = f(x)$; if some $\bar f$ with $\bar f \circ \pi = f$ exists, its graph is $\Gamma$, so $\Gamma$ is single-valued and $f$ is constant on classes. Uniqueness in statement 2 is the last paragraph: there is only one relation $\Gamma$. The image of $\bar f$ is the set of second entries of $\Gamma$, which is $f(X)$; so $\bar f$ is surjective exactly when $f$ is.

For statement 3, $\bar f([x]) = \bar f([y])$ says $f(x) = f(y)$, and $[x] = [y]$ says $x \sim y$. So $\bar f$ is injective exactly when $f(x) = f(y)$ implies $x \sim y$. Since $f$ is constant on classes, $x \sim y$ already implies $f(x) = f(y)$; so $\bar f$ is injective exactly when the two relations $\sim$ and $\equiv_f$ coincide. $\blacksquare$

*Uses.* [[grp.order.binary-relation]], [[grp.order.classes-equal-or-disjoint]], [[grp.order.quotient-set]], [[grp.order.kernel-of-a-map]].
*Packaging.* Direct: the map is built as a set of pairs, and its existence is a property of that set.

<!-- unit: kind=proof id=grp.order.well-defined-map.proof-compose-with-a-section of=grp.order.well-defined-map check=attacked -->
**Proof B of the theorem on maps on classes: go through a transversal.**

*Idea.* Choose one representative of each class, define $\bar f$ as $f$ of the chosen representative, and then show that the answer does not depend on the choice. This is the way the induced map is computed in practice, and it costs a choice that Proof A avoids.

The projection $\pi$ is surjective, so it has a right inverse $s : X/{\sim} \to X$, with $\pi(s(C)) = C$ for every class $C$ ([[grp.order.one-sided-inverses]]). For an arbitrary set $X$ the existence of $s$ is an instance of the axiom of choice ([[grp.order.choice-formulations]]). Its image is a transversal ([[grp.order.transversal]]). Put $g = f \circ s : X/{\sim} \to Y$.

*If $f$ is constant on classes, then $g \circ \pi = f$.* Let $x \in X$. Then $\pi(s([x])) = [x] = \pi(x)$, so $s([x]) \sim x$, and $g([x]) = f(s([x])) = f(x)$ because $f$ is constant on classes.

*If some $\bar f$ satisfies $\bar f \circ \pi = f$, then $f$ is constant on classes.* If $x \sim y$ then $\pi(x) = \pi(y)$, so $f(x) = \bar f(\pi(x)) = \bar f(\pi(y)) = f(y)$.

*Uniqueness, and independence of the choice.* If $\bar f \circ \pi = \bar f' \circ \pi$ then $\bar f(C) = \bar f'(C)$ for every class $C$, since each $C$ is $\pi(x)$ for some $x$: a surjection can be cancelled on the right. In particular, if $s'$ is another right inverse of $\pi$ then $f \circ s$ and $f \circ s'$ both satisfy the equation, so they are equal. Directly: $s(C)$ and $s'(C)$ both lie in $C$, so they are related, and $f$ takes the same value at both.

The image and the criterion for injectivity are read off from $\bar f([x]) = f(x)$ exactly as in the last two paragraphs of Proof A. $\blacksquare$

*Uses.* [[grp.order.one-sided-inverses]], [[grp.order.quotient-set]], [[grp.order.transversal]], and for an arbitrary $X$ the axiom of choice ([[grp.order.choice-formulations]]).
*Packaging.* Direct: a construction, then a check that it does not depend on the choices made.

**Comparing the two proofs.** They rest on different ideas. Proof A never names a representative: the map is the set of pairs $([x], f(x))$, and well-definedness is the statement that this set is single-valued. Proof B names one representative of each class, which needs a choice function for the classes; for $\mathbb{Z}/n$ there is a canonical one (the least non-negative representative), but for the cosets of a subgroup of an arbitrary group there is not. What Proof B shows that Proof A hides is how $\bar f$ is evaluated: by picking any representative, since the answer does not depend on which. What Proof A shows that Proof B hides is that the choice is never needed. In every case, for any sets $X$ and $Y$, the two proofs give the same thing: $f \circ s$ is the induced map $\bar f$ whatever section $s$ is used, by the uniqueness paragraph of Proof B. So when $X$ and $Y$ are groups, $\sim$ is "same coset of a normal subgroup $N$" and $f$ is a homomorphism constant on the cosets of $N$ (that is, $N \subseteq \ker f$), the one line $\bar f([x][y]) = \bar f([xy]) = f(xy) = f(x)f(y) = \bar f([x])\bar f([y])$ shows that $\bar f$ is a homomorphism, however it was built. The section itself usually cannot be chosen to be a homomorphism (the projection $\mathbb{Z} \to \mathbb{Z}/2$ has no right inverse that is one, since $\mathbb{Z}$ has no element of order $2$), but $\bar f$ does not need it to be.

<!-- unit: kind=proof id=grp.order.canonical-factorisation.proof-quotient-by-the-kernel of=grp.order.canonical-factorisation check=attacked -->
**Proof A of the canonical factorisation: divide by the kernel.**

*Idea.* Apply the theorem on maps on classes with $\sim$ equal to the kernel of $f$. Then $f$ is constant on classes by definition, and the induced map is injective because the relation is exactly the kernel.

The kernel $\equiv_f$ is an equivalence relation ([[grp.order.kernel-of-a-map]]). The map $f$ is constant on its classes, since $x \equiv_f y$ means $f(x) = f(y)$. By [[grp.order.well-defined-map]] there is a unique map $\bar f : X/{\equiv_f} \to Y$ with $\bar f([x]) = f(x)$; its image is $f(X)$, and it is injective because the relation is the kernel of $f$ (statement 3). Let $\beta : X/{\equiv_f} \to f(X)$ be $\bar f$ with its target cut down to $f(X)$: it is injective, and surjective onto $f(X)$, so it is a bijection. For every $x$, $\iota(\beta(\pi(x))) = \beta([x]) = f(x)$, so $f = \iota \circ \beta \circ \pi$.

The class of $x$ is $\lbrace y : f(y) = f(x) \rbrace = f^{-1}(f(x))$, and every non-empty fibre $f^{-1}(y)$ with $y = f(x)$ is of this form; $\beta$ sends it to $y$. If $X$ is finite, $X$ is the disjoint union of the classes ([[grp.order.equivalence-and-partition]]), so $|X|$ is the sum of their sizes ([[grp.order.counting-by-classes]]), one for each $y \in f(X)$. $\blacksquare$

*Uses.* [[grp.order.kernel-of-a-map]], [[grp.order.well-defined-map]], [[grp.order.equivalence-and-partition]], [[grp.order.counting-by-classes]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.order.canonical-factorisation.proof-send-each-value-to-its-fibre of=grp.order.canonical-factorisation check=attacked -->
**Proof B of the canonical factorisation: define the inverse first.**

*Idea.* The map from the image to the fibres, $y \mapsto f^{-1}(y)$, is defined on elements of $Y$, not on classes, so it needs no check of well-definedness. Show it is a bijection; its inverse is $\beta$.

Define $\gamma : f(X) \to X/{\equiv_f}$ by $\gamma(y) = f^{-1}(y)$. For $y = f(x)$ the set $f^{-1}(y)$ is the class of $x$ under $\equiv_f$, so $\gamma$ does land in the quotient set; and $\gamma$ is a map with no condition to check, because its input $y$ is a single element. It is surjective: the class of $x$ is $\gamma(f(x))$. It is injective: if $f^{-1}(y) = f^{-1}(y')$ with $y = f(x)$, then $x$ lies in $f^{-1}(y')$, so $y' = f(x) = y$. So $\gamma$ is a bijection, and its inverse $\beta = \gamma^{-1}$ sends the class of $x$ to $f(x)$, because $\gamma(f(x))$ is the class of $x$. The equation $f = \iota \circ \beta \circ \pi$ and the count follow as in Proof A. $\blacksquare$

*Uses.* [[grp.order.kernel-of-a-map]], [[grp.order.one-sided-inverses]] (a bijection has a two-sided inverse), [[grp.order.counting-by-classes]].
*Packaging.* Direct: an explicit bijection in the direction that needs no check.

**Comparing the two proofs.** Proof A is an application of the theorem on maps on classes and so shows the factorisation as a special case of the universal property; it generalises to any relation contained in the kernel, giving a surjection in place of a bijection. Proof B avoids the quotient as a source altogether. It defines the map out of the image, where there is nothing to check, and inverts it. This is the move of defining a map in the direction in which it needs no choice and no check, and it is often the shorter route when an inverse is wanted anyway.

<!-- unit: kind=proof id=grp.order.well-defined-operation.proof-change-one-argument-at-a-time of=grp.order.well-defined-operation check=attacked -->
**Proof A of the theorem on operations: change one argument at a time.**

*Idea.* To pass from $xy$ to $x'y'$, go through $x'y$: change the left factor first, then the right one, using compatibility on one side at each step and transitivity to join the steps.

*(a) implies (b).* Suppose $[x][y] = [xy]$ defines an operation on $X/{\sim}$, and let $x \sim x'$ and $y \sim y'$. Then $[x] = [x']$ and $[y] = [y']$, so $[xy] = [x][y] = [x'][y'] = [x'y']$, that is $xy \sim x'y'$.

*(b) implies (c).* Let $x \sim x'$ and $z \in X$. Since $z \sim z$ by reflexivity, (b) applied to the pairs $z \sim z$, $x \sim x'$ gives $zx \sim zx'$, and applied to $x \sim x'$, $z \sim z$ gives $xz \sim x'z$.

*(c) implies (b).* Let $x \sim x'$ and $y \sim y'$. Compatibility on the right with $z = y$ gives $xy \sim x'y$. Compatibility on the left with $z = x'$ gives $x'y \sim x'y'$. By transitivity, $xy \sim x'y'$.

*(b) implies (a).* The value $[xy]$ is to be assigned to the pair of classes $([x], [y])$. If $([x], [y]) = ([x'], [y'])$ then $x \sim x'$ and $y \sim y'$, so $[xy] = [x'y']$ by (b). So the set of triples $([x], [y], [xy])$ is the graph of a map from $(X/{\sim}) \times (X/{\sim})$ to $X/{\sim}$, as in Proof A of [[grp.order.well-defined-map]]: it is total because every class has a representative, and single-valued by what was just shown. It is unique because $[x][y] = [xy]$ fixes its value on every pair of classes.

*The laws pass to the quotient.* Every element of $X/{\sim}$ is $[x]$ for some $x$, so it is enough to check each law on classes of the form $[x]$. Associativity: $([x][y])[z] = [xy][z] = [(xy)z] = [x(yz)] = [x][yz] = [x]([y][z])$. Identity: $[e][x] = [ex] = [x]$ and $[x][e] = [x]$. Inverses: $[x][x^{-1}] = [xx^{-1}] = [e]$ and $[x^{-1}][x] = [e]$. Commutativity: $[x][y] = [xy] = [yx] = [y][x]$. If $X$ is a group, then so is $X/{\sim}$, and $\pi(xy) = [xy] = [x][y] = \pi(x)\pi(y)$ makes $\pi$ a homomorphism, surjective because every class has a representative. $\blacksquare$

*Uses.* [[grp.order.classes-equal-or-disjoint]], [[grp.order.well-defined-map]] (only the description of a map as a total single-valued relation), [[grp.foundations.group]].
*Packaging.* Direct; a cycle of implications.

<!-- unit: kind=proof id=grp.order.well-defined-operation.proof-product-relation of=grp.order.well-defined-operation check=attacked -->
**Proof B that (a) and (b) are equivalent: an operation is a map on a quotient of $X \times X$.**

*Idea.* A binary operation on $X/{\sim}$ is a map out of the set of pairs of classes, and the pairs of classes are the classes of a relation on $X \times X$. So the theorem on maps on classes, applied once to $X \times X$, gives the equivalence of (a) and (b).

On $X \times X$ let $(x, y) \approx (x', y')$ when $x \sim x'$ and $y \sim y'$. Each of the three properties of an equivalence relation holds in each entry, so $\approx$ is an equivalence relation. Let $p : X \times X \to (X/{\sim}) \times (X/{\sim})$ be $p(x, y) = ([x], [y])$.

*$p$ induces a bijection $\theta : (X \times X)/{\approx} \to (X/{\sim}) \times (X/{\sim})$.* By [[grp.order.classes-equal-or-disjoint]], $p(x, y) = p(x', y')$ exactly when $x \sim x'$ and $y \sim y'$, that is when $(x, y) \approx (x', y')$; so $\approx$ is exactly the kernel of $p$. The map $p$ is surjective, because every class has a representative. By [[grp.order.well-defined-map]], statements 1 to 3, $p$ induces a map $\theta$ with $\theta([(x, y)]) = ([x], [y])$, which is injective and surjective.

*The equivalence.* Let $h : X \times X \to X/{\sim}$ be $h(x, y) = [xy]$. An operation as in (a) is a map $\mu : (X/{\sim}) \times (X/{\sim}) \to X/{\sim}$ with $\mu([x], [y]) = [xy]$ for all $x, y$, that is with $\mu \circ \theta \circ \pi_{\approx} = h$, where $\pi_\approx$ is the projection of $X \times X$. Since $\theta$ is a bijection, $\mu \mapsto \mu \circ \theta$ is a bijection from such maps $\mu$ to maps $\nu : (X \times X)/{\approx} \to X/{\sim}$ with $\nu \circ \pi_\approx = h$. By [[grp.order.well-defined-map]], such a $\nu$ exists, and is then unique, if and only if $h$ is constant on the classes of $\approx$: $x \sim x'$ and $y \sim y'$ imply $[xy] = [x'y']$. That is condition (b). $\blacksquare$

*Uses.* [[grp.order.well-defined-map]], [[grp.order.classes-equal-or-disjoint]].
*Packaging.* Direct: a reduction to the theorem on maps on classes.

**Comparing the two proofs.** Proof A works element by element and gives more: the equivalence with one-sided compatibility (c), which is how compatibility is checked in practice, and the passage of the laws to the quotient. Proof B gives only (a) if and only if (b), but it explains why there is nothing new to learn: an operation on classes is a map on classes of pairs, and every fact about well-defined maps applies to it. Proof B generalises at once to operations with any number of arguments, and to a map $X \times Y \to Z$ defined on two different quotients; Proof A would need one step for each argument changed.

<!-- unit: kind=proof id=grp.order.congruence-on-group.proof-class-of-the-identity of=grp.order.congruence-on-group check=attacked -->
**Proof A of the theorem on congruences: everything is decided by the class of $e$.**

*Idea.* Multiplying $x \sim y$ on the left by $x^{-1}$ moves the question to the identity: $x \sim y$ exactly when $x^{-1} y \sim e$. Compatibility on both sides then makes the class of $e$ closed under products, inverses and conjugation.

*1.* Let $\sim$ be a congruence on $G$ and $N = [e]$. By the theorem on operations ([[grp.order.well-defined-operation]]) $\sim$ is compatible on each side.

*Translation to the identity.* If $x \sim y$, multiply on the left by $x^{-1}$: $e = x^{-1} x \sim x^{-1} y$, so $x^{-1} y \in N$. If $x^{-1} y \in N$, that is $x^{-1} y \sim e$, multiply on the left by $x$: $y \sim x$. So $x \sim y$ if and only if $x^{-1} y \in N$.

*$N$ is a subgroup.* The relation "$x^{-1} y \in N$" is the equivalence relation $\sim$, so $N$ is a subgroup by [[grp.order.equivalence-from-subset]]. (Directly: $e \sim e$; if $n \sim e$ and $m \sim e$ then $nm \sim ee = e$ by compatibility; and if $n \sim e$ then multiplying on the left by $n^{-1}$ gives $e \sim n^{-1}$.)

*$N$ is normal.* If $n \in N$ and $g \in G$, then $n \sim e$; multiply on the left by $g$ and on the right by $g^{-1}$: $g n g^{-1} \sim g e g^{-1} = e$. So $g N g^{-1} \subseteq N$ for every $g$.

*The classes.* The class of $x$ is $\lbrace y : x^{-1} y \in N \rbrace = xN$, and $xN = Nx$ because $N$ is normal ([[grp.cosets.normal-subgroup]]).

*2.* Let $N \trianglelefteq G$ and $x \sim_N y$ when $x^{-1} y \in N$. Since $N$ is a subgroup, $\sim_N$ is an equivalence relation ([[grp.order.equivalence-from-subset]]). It is compatible on the left: $(zx)^{-1}(zy) = x^{-1} z^{-1} z y = x^{-1} y$. It is compatible on the right: $(xz)^{-1}(yz) = z^{-1} (x^{-1} y) z$, which lies in $N$ when $x^{-1} y$ does, because $N$ is normal. By the theorem on operations, (c) implies (b), so $\sim_N$ is a congruence. Its class of $e$ is $\lbrace y : y \in N \rbrace = N$.

*The bijection.* Part 2 sends $N$ to a congruence whose class of $e$ is $N$. Part 1 shows that a congruence $\sim$ equals $\sim_N$ for $N = [e]$. So the two passages are inverse to each other. Finally, the operation that the theorem on operations puts on $G/{\sim_N}$ is $(xN)(yN) = xyN$, which is the quotient group $G/N$ ([[grp.cosets.quotient-group]]). $\blacksquare$

*Uses.* [[grp.order.well-defined-operation]], [[grp.order.equivalence-from-subset]], [[grp.cosets.normal-subgroup]], [[grp.foundations.group]].
*Packaging.* Direct, in two halves, each element by element.

<!-- unit: kind=proof id=grp.order.congruence-on-group.proof-set-product-of-cosets of=grp.order.congruence-on-group check=attacked -->
**Proof B of the theorem on congruences: multiply the classes as sets.**

*Idea.* For subsets $A, B$ of $G$ write $AB = \lbrace ab : a \in A, b \in B \rbrace$. Compatibility of $\sim$ says exactly that the set product of two classes lies inside a single class. For a normal subgroup $N$ the set product of two cosets is a coset, $(xN)(yN) = xyN$, so cosets multiply without any representative being chosen.

*Compatibility in terms of sets.* $\sim$ is compatible if and only if, for all classes $A$ and $B$, the set $AB$ lies inside one class. Indeed, if $a, a' \in A$ and $b, b' \in B$ then $a \sim a'$ and $b \sim b'$, and $ab \sim a'b'$ is what compatibility gives; conversely, if $x \sim x'$ and $y \sim y'$ then $xy$ and $x'y'$ both lie in $[x][y]$. When $AB$ lies inside one class, that class is the class of any one product $ab$.

*1.* Let $\sim$ be a congruence and $N = [e]$. Then $NN$ lies in the class of $ee = e$, so $NN \subseteq N$. For each $x$, the set $[x]N$ lies in the class of $xe = x$, so $xN \subseteq [x]$; likewise $N[x] \subseteq [x]$, so $Nx \subseteq [x]$. The set $[x^{-1}][x]$ lies in one class and contains $x^{-1} x = e$, so $[x^{-1}][x] \subseteq N$; likewise $[x][x^{-1}] \subseteq N$. Now let $y \in [x]$. Then $x^{-1} y \in [x^{-1}][x] \subseteq N$, so $y \in xN$; and $y x^{-1} \in [x][x^{-1}] \subseteq N$, so $y \in Nx$. Hence

$$[x] = xN = Nx \quad \text{for every } x \in G .$$

$N$ is a subgroup: $e \in N$; $NN \subseteq N$; and for $n \in N$, the class $[n^{-1}] = n^{-1} N$ contains $n^{-1} n = e$, so $[n^{-1}] = [e] = N$ and $n^{-1} \in N$. It is normal because $xN = Nx$ for every $x$ ([[grp.cosets.normal-subgroup]]). And $x \sim y$ means $y \in [x] = xN$, that is $x^{-1} y \in N$.

*2.* Let $N \trianglelefteq G$. Since $N$ is a subgroup, $\sim_N$ is an equivalence relation ([[grp.order.equivalence-from-subset]]), and its classes are the left cosets of $N$. For any $x, y$,

$$(xN)(yN) = x(Ny)N = x(yN)N = xy(NN) = xyN ,$$

using that set products are associative, that $Ny = yN$ by normality, and that $NN = N$ because $N$ is a subgroup ($NN \subseteq N$ by closure and $N = eN \subseteq NN$). So the set product of two classes is a class, and $\sim_N$ is compatible by the first paragraph. Its class of $e$ is $eN = N$.

*The bijection.* Part 1 shows that a congruence $\sim$ is $\sim_N$ for $N = [e]$, and part 2 that $\sim_N$ has class of $e$ equal to $N$; so $N \mapsto {\sim_N}$ and ${\sim} \mapsto [e]$ are inverse to each other. The operation that the theorem on operations puts on the classes of $\sim_N$ is $[x][y] = [xy]$, that is $(xN)(yN) = xyN$, which by the computation above is the set product of the two cosets; this is the quotient group $G/N$ ([[grp.cosets.quotient-group]]). $\blacksquare$

*Uses.* [[grp.order.equivalence-from-subset]], [[grp.order.well-defined-operation]], [[grp.cosets.coset]], [[grp.cosets.normal-subgroup]], [[grp.cosets.quotient-group]], [[grp.foundations.group]].
*Packaging.* Direct, in two halves, each by computing with subsets.

**Comparing the two proofs.** Proof A translates every statement to the identity by multiplying by $x^{-1}$; it is short, and it is the proof that one adapts to other algebraic structures. Proof B works with whole classes and shows more than Proof A: in a group the set product of two congruence classes is exactly a class, not merely a subset of one. That is special to groups. In the monoid $(\mathbb{N}, +)$, with $\mathbb{N} = \lbrace 0, 1, 2, \dots \rbrace$, the relation with the two classes $\lbrace 0 \rbrace$ and $\lbrace 1, 2, 3, \dots \rbrace$ is a congruence (Exercise 19), and the sum of the second class with itself is $\lbrace 2, 3, \dots \rbrace$, a proper subset of a class. In the same monoid the class of the identity $0$ is $\lbrace 0 \rbrace$ both for this congruence and for equality, so the class of the identity does not determine a congruence on a monoid. Both proofs fail at the same place there: each multiplies by the inverse $x^{-1}$.

<!-- unit: kind=proof id=grp.order.map-between-quotients.proof-compose-then-factor of=grp.order.map-between-quotients check=attacked -->
**Proof of the theorem on maps between quotients: compose, then factor.**

*Idea.* A map $X/{\sim} \to Y/{\approx}$ with $[x] \mapsto [f(x)]$ is a map induced by the composite $\pi_Y \circ f : X \to Y/{\approx}$, so the theorem on maps on classes applies to that composite.

Let $\pi_Y : Y \to Y/{\approx}$ be the projection and $F = \pi_Y \circ f$, so $F(x) = [f(x)]$. A map $\tilde f$ with $\tilde f([x]) = [f(x)]$ for all $x$ is a map with $\tilde f \circ \pi_X = F$. By [[grp.order.well-defined-map]] it exists, and is then unique, if and only if $F$ is constant on the classes of $\sim$: $x \sim x'$ implies $[f(x)] = [f(x')]$, that is $f(x) \approx f(x')$ ([[grp.order.classes-equal-or-disjoint]]).

*For groups.* Take $\sim$ to be "same left coset of $N$" on $G$ and $\approx$ "same left coset of $M$" on $K$. Two elements of one left coset of $N$ are $g$ and $gn$ with $n \in N$, and $f(gn) = f(g) f(n)$. Now $f(g)f(n)M = f(g)M$ if and only if $f(n) \in M$, by [[grp.cosets.coset]]. If $f(N) \subseteq M$ this holds for every $g$ and $n$, so the condition of the first part holds. Conversely, if the rule is well defined, take $g = e$: the elements $e$ and $n$ lie in the coset $N$, so $f(e)M = f(n)M$, that is $M = f(n)M$, and $f(n) \in M$ for every $n \in N$.

If $N$ and $M$ are normal, then $\tilde f(gN \cdot g'N) = \tilde f(gg'N) = f(gg')M = f(g)f(g')M = f(g)M \cdot f(g')M = \tilde f(gN)\,\tilde f(g'N)$, using the products of [[grp.cosets.quotient-group]] and that $f$ is a homomorphism. $\blacksquare$

*Uses.* [[grp.order.well-defined-map]], [[grp.order.classes-equal-or-disjoint]], [[grp.cosets.coset]], [[grp.cosets.quotient-group]], [[grp.homs.homomorphism]].
*Packaging.* Direct: a reduction to the theorem on maps on classes. No proof by a different idea is offered: every proof known to the writer checks the same condition on representatives.

<!-- unit: kind=proof id=grp.order.transversal.proof-section-and-its-image of=grp.order.transversal check=attacked -->
**Proof that the two formulations of a transversal agree.**

*Idea.* A transversal and a right inverse of the projection carry the same information: the element of $T$ in the class $C$ is $s(C)$.

*(i) gives (ii).* Let $T$ meet every class in exactly one element, and let $s(C)$ be the element of $T \cap C$. Then $s(C) \in C$, so $\pi(s(C)) = C$, and the image of $s$ is $T$ because every element of $T$ lies in some class $C$ and is then $s(C)$.

*(ii) gives (i).* Let $\pi \circ s = \mathrm{id}$ and $T = s(X/{\sim})$. For a class $C$, $s(C)$ lies in $C$ because $\pi(s(C)) = C$; so $T$ meets $C$. If $t \in T \cap C$ then $t = s(D)$ for some class $D$, and $D = \pi(s(D)) = \pi(t) = C$; so $t = s(C)$, and $T$ meets $C$ only once. The same computation shows that $s$ is determined by $T$, and that $\pi$ restricted to $T$ is a bijection onto $X/{\sim}$ with inverse $s$. $\blacksquare$

*Uses.* [[grp.order.quotient-set]], [[grp.order.one-sided-inverses]].
*Packaging.* Direct: two constructions, each checked.

## Examples and false neighbours

<!-- unit: kind=example id=grp.order.eg-residues-between-moduli check=attacked,script -->
**Example (reducing residues to a smaller modulus, and the other way).** The rule $[x]_6 \mapsto [x]_3$ is a map $\mathbb{Z}/6 \to \mathbb{Z}/3$: if $x \equiv x' \pmod 6$ then $6$ divides $x - x'$, so $3$ does. The induced map is surjective and not injective ($[0]_6$ and $[3]_6$ both go to $[0]_3$). The rule $[x]_3 \mapsto [x]_6$ is not a map $\mathbb{Z}/3 \to \mathbb{Z}/6$: $[0]_3 = [3]_3$, but $[0]_6 \ne [3]_6$. The rule $[x]_3 \mapsto [2x]_6$ is a map: if $x' = x + 3a$ then $2x' = 2x + 6a$. It is injective, with image $\lbrace [0]_6, [2]_6, [4]_6 \rbrace$, and it is a homomorphism of additive groups, because it is induced by the homomorphism $x \mapsto 2x$ of $\mathbb{Z}$. Exercise 6 settles every rule $[x]_m \mapsto [kx]_n$.

<!-- unit: kind=example id=grp.order.eg-fractions-sum check=attacked,script -->
**Non-example outside groups (adding the numerator and the denominator).** A fraction is a class of pairs $(a, b)$ of integers with $b \ne 0$, under $(a, b) \sim (c, d)$ when $ad = bc$. The rule $a/b \mapsto a + b$ is not a map from fractions to integers: $1/2 = 2/4$, but $1 + 2 = 3$ and $2 + 4 = 6$. On one class the rule happens to be constant: the pairs representing $-1$ are the pairs $(-k, k)$, and each gives $0$. Being constant on one class is not enough; the rule must be constant on every class.

<!-- unit: kind=example id=grp.order.eg-class-functions check=attacked,script -->
**Example (functions on cosets and on conjugacy classes).**

*The determinant on the cosets of $SL_n$.* Let $F$ be a field, $G = GL_n(F)$ and $N = SL_n(F)$, the matrices of determinant $1$. If $A$ and $B$ lie in one left coset of $N$ then $B = AC$ with $\det C = 1$, so $\det B = \det A$. So $AN \mapsto \det A$ is a well-defined map from $G/N$ to the non-zero elements of $F$; it is injective, since $\det A = \det B$ gives $\det(A^{-1} B) = 1$, and surjective, since the diagonal matrix with entries $\lambda, 1, \dots, 1$ has determinant $\lambda$. It is the bijection of the canonical factorisation of $\det$. For $n = 2$ and $F$ the field with $3$ elements, $GL_2$ has $48$ elements, $SL_2$ has $24$, and the two cosets carry the determinants $1$ and $2$.

*Cycle type and fixed points on conjugacy classes of $S_n$.* Conjugating a permutation relabels the points in its cycles: $\sigma (a_1\, a_2\, \dots\, a_k) \sigma^{-1} = (\sigma(a_1)\, \sigma(a_2)\, \dots\, \sigma(a_k))$, as can be read off by applying both sides to $\sigma(a_i)$, and noting that both sides fix every other point. Conjugating a product of disjoint cycles gives the product of the conjugated cycles, since $\sigma x y \sigma^{-1} = (\sigma x \sigma^{-1})(\sigma y \sigma^{-1})$, and these are still disjoint, because $\sigma$ is injective and so carries disjoint sets of points to disjoint sets. So the cycle type, and with it the number of fixed points (the number of cycles of length $1$), is constant on each conjugacy class, and each defines a map on the set of conjugacy classes. In $S_4$ there are five classes and five cycle types, so the map "cycle type" on the classes of $S_4$ is injective; that it is injective in every $S_n$ is [[grp.permutations.conjugacy-is-cycle-type]].

<!-- unit: kind=example id=grp.order.eg-order-in-quotient check=attacked,script -->
**Example (the order of a coset is defined; the order of "a representative" is not).** Let $N \trianglelefteq G$. The order of $gN$ in the group $G/N$ is a property of the coset, defined with no choice: it is the least $k \ge 1$ with $(gN)^k = N$, that is with $g^k \in N$ ([[grp.cosets.order-in-quotient]]). The order of a representative is not a function of the coset. In $G = \mathbb{Z}$ with $N = 4\mathbb{Z}$, the coset $1 + 4\mathbb{Z}$ has order $4$ in $\mathbb{Z}/4\mathbb{Z}$, while every element of it is a non-zero integer and so has infinite order; the coset $4\mathbb{Z}$ has order $1$ and contains $0$, of order $1$, and $4$, of infinite order. In $G = \mathbb{Z}/8$ with $N = \lbrace 0, 4 \rbrace$, the coset $N$ has order $1$ and contains elements of orders $1$ and $2$; the coset $2 + N = \lbrace 2, 6 \rbrace$ has order $2$, and both its elements have order $4$.

<!-- unit: kind=example id=grp.order.eg-squares-mod-7-and-sign check=attacked,script -->
**Example (canonical factorisation of squaring modulo $7$ and of the sign).** Let $U = \lbrace 1, 2, 3, 4, 5, 6 \rbrace$ be the group of units modulo $7$ and $f(x) = x^2$. The squares are $1^2 = 1$, $2^2 = 4$, $3^2 = 9 \equiv 2$, $4^2 = 16 \equiv 2$, $5^2 = 25 \equiv 4$, $6^2 = 36 \equiv 1$. So the image is $\lbrace 1, 2, 4 \rbrace$, the classes of the kernel are the fibres $\lbrace 1, 6 \rbrace$, $\lbrace 3, 4 \rbrace$, $\lbrace 2, 5 \rbrace$, and $\beta$ sends them to $1$, $2$, $4$. Here $x^2 = y^2$ exactly when $y = x$ or $y = 7 - x$, so the kernel relation is "$y = \pm x$". Squaring is a homomorphism of $U$, with kernel the subgroup $\lbrace 1, 6 \rbrace$, and each fibre is a coset of it: $\lbrace 3, 4 \rbrace = 3 \cdot \lbrace 1, 6 \rbrace$. The count reads $6 = 2 + 2 + 2$.

The sign map $S_3 \to \lbrace 1, -1 \rbrace$ ([[grp.permutations.sign]]) has image $\lbrace 1, -1 \rbrace$ and two fibres: $A_3 = \lbrace e, (1\,2\,3), (1\,3\,2) \rbrace$ over $1$ and the three transpositions over $-1$. The canonical factorisation is the bijection $S_3/A_3 \to \lbrace 1, -1 \rbrace$, followed by the inclusion, which here is the identity because the sign is surjective.

<!-- unit: kind=example id=grp.order.eg-transversals-in-s3 check=attacked,script -->
**Example (the left transversals of $\lbrace e, (1\,2) \rbrace$ in $S_3$).** With $H = \lbrace e, (1\,2) \rbrace$ the left cosets are $H$, $\lbrace (1\,3), (1\,2\,3) \rbrace$ and $\lbrace (2\,3), (1\,3\,2) \rbrace$, as in the pair. A left transversal takes one element from each, so there are $2 \times 2 \times 2 = 8$ of them. One of them is $A_3 = \lbrace e, (1\,2\,3), (1\,3\,2) \rbrace$, and it is the only one that is a subgroup: a subgroup of $S_3$ with three elements has order $3$, and $A_3$ is the only subgroup of order $3$. A transversal that is a subgroup turns the quotient set into a copy of a group sitting inside $G$; whether one exists is the question of complements ([[grp.products.complement]]).

<!-- unit: kind=example id=grp.order.eg-roots-of-unity check=attacked -->
**Example (residues as roots of unity; the line wrapped round the circle).** Let $n \ge 1$. The rule $[k]_n \mapsto e^{2\pi i k/n}$ is a map from $\mathbb{Z}/n$ to the complex numbers: if $k' = k + na$ then $e^{2\pi i k'/n} = e^{2\pi i k/n} (e^{2\pi i})^a = e^{2\pi i k/n}$. It is injective, because $e^{2\pi i k/n} = e^{2\pi i k'/n}$ forces $(k - k')/n$ to be an integer, and its image is the set of $n$-th roots of unity. It turns addition into multiplication, so it is an isomorphism from $\mathbb{Z}/n$ to the group of $n$-th roots of unity. In the same way $t + \mathbb{Z} \mapsto e^{2\pi i t}$ is well defined on $\mathbb{R}/\mathbb{Z}$, injective, and onto the circle of complex numbers of absolute value $1$ ([[grp.zoo.circle]]). In both cases the canonical factorisation of the exponential map produces the isomorphism.

<!-- unit: kind=example id=grp.order.eg-powers-of-two-mod-3 check=attacked,script -->
**Non-example (exponents do not reduce with the base).** The rule $[x]_3 \mapsto [2^x]_3$ is not a map: $[1]_3 = [4]_3$, but $2^1 = 2$ and $2^4 = 16 \equiv 1 \pmod 3$. (For negative $x$, read $2^x$ as a power of $2$ modulo $3$: $2$ is a unit modulo $3$, since $2 \cdot 2 = 4 \equiv 1$, so $2^x$ is defined modulo $3$ for every integer $x$.) The exponent $x$ may be changed only by a multiple of the order of $2$ modulo the target modulus, which is $2$ here, not $3$. Exercise 1(g) tests three more rules of this kind.

<!-- unit: kind=false-statement id=grp.order.false-coset-product-any-subgroup check=attacked,script -->
**False: "for any subgroup $H$ of $G$, $(xH)(yH) = xyH$ defines an operation on the left cosets of $H$."**

*Why it is tempting.* It works for every subgroup of an abelian group, and in particular in every group of order less than $6$, and the rule looks like the one that defines $\mathbb{Z}/n$.

*Witness.* $G = S_3$, $H = \lbrace e, (1\,2) \rbrace$. Then $(1\,3)H = (1\,2\,3)H$, but $(1\,3)(1\,3)H = H$ while $(1\,2\,3)(1\,3)H = (2\,3)H \ne H$. No smaller group will do: every group of order at most $5$ is abelian, and in an abelian group every subgroup is normal, so the rule works.

*Where the argument fails.* "Same left coset of $H$" is compatible with multiplication on the left, always, but compatibility on the right requires $z^{-1} H z \subseteq H$ for every $z$, which is normality. The step "(c) implies (b)" of [[grp.order.well-defined-operation]] has only one of its two hypotheses.

<!-- unit: kind=false-statement id=grp.order.false-left-coset-to-right-coset check=attacked,script -->
**False: "$gH \mapsto Hg$ is a well-defined map from left cosets to right cosets."**

*Why it is tempting.* Left and right cosets of $H$ are equal in number, and $g$ lies in both $gH$ and $Hg$, so pairing the coset $gH$ with the coset $Hg$ looks natural.

*Witness.* $S_3$ with $H = \lbrace e, (1\,2) \rbrace$. The left coset $(1\,3)H = (1\,2\,3)H$ has two names, and $H(1\,3) = \lbrace (1\,3), (1\,3\,2) \rbrace$ while $H(1\,2\,3) = \lbrace (1\,2\,3), (2\,3) \rbrace$.

*Where the argument fails.* Replacing $g$ by $gh$ with $h \in H$ replaces $Hg$ by $Hgh$, and $Hgh = Hg$ requires $g h g^{-1} \in H$. That holds for all $g$ and $h$ exactly when $H$ is normal. The rule that works for every $H$ is $gH \mapsto Hg^{-1}$: the set of inverses of the elements of $gH$ is $Hg^{-1}$, so the rule is defined from the set and not from a name, and it is a bijection ([[grp.cosets.left-right-bijection]]).

<!-- unit: kind=false-statement id=grp.order.false-residues-any-moduli check=attacked,script -->
**False: "$[x]_m \mapsto [x]_n$ defines a map $\mathbb{Z}/m \to \mathbb{Z}/n$ for all $m$ and $n$."**

*Why it is tempting.* The rule does nothing to $x$.

*Witness.* $m = 2$, $n = 3$: $[0]_2 = [2]_2$, but $[0]_3 \ne [2]_3$.

*Where the argument fails.* The rule is a map exactly when $m \mid x - x'$ implies $n \mid x - x'$, that is when $n$ divides $m$ (take $x = m$, $x' = 0$ for one direction). Doing nothing to the representative does not make the rule constant on classes.

<!-- unit: kind=false-statement id=grp.order.false-well-defined-so-injective check=attacked,script -->
**False: "a rule on classes that is well defined gives an injective map."**

*Why it is tempting.* Both conditions compare $[x] = [y]$ with $f(x) = f(y)$, and it is easy to check the wrong direction and believe both have been checked.

*Witness.* $[x]_4 \mapsto [2x]_4$ on $\mathbb{Z}/4$ is well defined ($x' = x + 4a$ gives $2x' = 2x + 8a$) and sends both $[0]_4$ and $[2]_4$ to $[0]_4$.

*Where the argument fails.* Well-definedness is the implication from $x \sim y$ to $f(x) = f(y)$. Injectivity of the induced map is the converse implication, from $f(x) = f(y)$ to $x \sim y$ (statement 3 of [[grp.order.well-defined-map]]).

<!-- unit: kind=false-statement id=grp.order.false-order-of-a-coset check=attacked,script -->
**False: "$gH \mapsto |g|$ is a function on the cosets of $H$."**

*Why it is tempting.* For normal $H$ the coset $gH$ has an order in $G/H$, and that order is a function of the coset.

*Witness.* $G = H = C_2$: the single coset $H$ contains the identity, of order $1$, and the other element, of order $2$. A witness in which the coset is a proper one: in $\mathbb{Z}/4$, the coset $\lbrace 0, 2 \rbrace$ of the subgroup $\lbrace 0, 2 \rbrace$ contains elements of orders $1$ and $2$.

*Where the argument fails.* Nothing makes $|g| = |gh|$ for $h \in H$. For normal $H$, what is defined is the least $k \ge 1$ with $g^k \in H$, which is the order of $gH$ in $G/H$ (see the example on orders in quotients). For $H$ not normal even this depends on the representative: in $S_3$ with $H = \lbrace e, (1\,2) \rbrace$, the coset $(1\,3)H = \lbrace (1\,3), (1\,2\,3) \rbrace$ gives $k = 2$ for $(1\,3)$, since $(1\,3)^2 = e$, and $k = 3$ for $(1\,2\,3)$, since $(1\,2\,3)$ and $(1\,2\,3)^2 = (1\,3\,2)$ lie outside $H$ and $(1\,2\,3)^3 = e$.

<!-- unit: kind=false-statement id=grp.order.false-one-sided-compatibility check=attacked,script -->
**False: "an equivalence relation on a group compatible with multiplication on the left is compatible on the right."** (The hypothesis of compatibility on both sides in [[grp.order.well-defined-operation]] (c), with one side dropped.)

*Why it is tempting.* In abelian groups the two coincide, and the classes of a relation compatible on the left are cosets of a subgroup, which look symmetric.

*Witness.* "Same left coset of $\lbrace e, (1\,2) \rbrace$" on $S_3$, that is $x \sim y$ when $x^{-1} y \in \lbrace e, (1\,2) \rbrace$. It is compatible on the left, because $(zx)^{-1}(zy) = x^{-1} y$. But $(1\,3) \sim (1\,2\,3)$, while multiplying both on the right by $(1\,3)$ gives $e$ and $(2\,3)$, which are not related.

*Where the argument fails.* Compatibility on the left says nothing about $z^{-1}(x^{-1} y) z$, which is what compatibility on the right needs. Exercise 13 shows that the relations compatible on the left are exactly "same left coset of $H$", and the theorem on congruences shows that those compatible on both sides are exactly those with $H$ normal.

## Exercises

<!-- unit: kind=exercise id=x.grp.order.well-defined-map.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** For each rule, decide whether it defines a map. Where it does not, give two representatives of one class with different images.

(a) $[x]_4 \mapsto [3x]_{12}$, from $\mathbb{Z}/4$ to $\mathbb{Z}/12$.
(b) $[x]_6 \mapsto [x^2]_3$.
(c) $[x]_3 \mapsto [x^2]_6$.
(d) $[x]_4 \mapsto [x^2]_8$.
(e) $[x]_4 \mapsto [x^2]_{16}$.
(f) $[x]_8 \mapsto [4x]_6$.
(g) $[x]_3 \mapsto [2^x]_7$, $[x]_4 \mapsto [2^x]_5$ and $[x]_3 \mapsto [2^x]_5$.

<details>
<summary>Solution</summary>

**Answer.** (a) Yes. (b) Yes. (c) No: $[0]_3 = [3]_3$, and $[0]_6 \ne [9]_6 = [3]_6$. (d) Yes. (e) No: $[1]_4 = [5]_4$, and $[1]_{16} \ne [25]_{16} = [9]_{16}$. (f) No: $[0]_8 = [8]_8$, and $[0]_6 \ne [32]_6 = [2]_6$. (g) Yes, yes, no: $[0]_3 = [3]_3$, and $[2^0]_5 = [1]_5 \ne [8]_5 = [3]_5$.

In each case write a second representative of $[x]_m$ as $x' = x + ma$ with $a$ an integer, and ask whether the image changes.

(a) $3x' = 3x + 12a$, so the image does not change.
(b) $x'^2 = x^2 + 12ax + 36a^2$, a change by a multiple of $6$, hence of $3$.
(c) $x'^2 - x^2 = 6ax + 9a^2$, which is not always a multiple of $6$; $x = 0$, $a = 1$ gives $9$.
(d) $x'^2 - x^2 = 8ax + 16a^2$, a multiple of $8$.
(e) The same difference $8ax + 16a^2$ is a multiple of $16$ only when $ax$ is even; $x = 1$, $a = 1$ gives $24$.
(f) $4x' - 4x = 32a$, a multiple of $6$ only when $a$ is a multiple of $3$.
(g) $2$ is a unit modulo $7$ and modulo $5$, so $2^x$ makes sense modulo those numbers for every integer $x$, negative ones included, and $2^{x'} = 2^x \cdot (2^m)^a$. The image does not change for every $a$ exactly when $2^m \equiv 1$ modulo the target. Now $2^3 = 8 \equiv 1 \pmod 7$ and $2^4 = 16 \equiv 1 \pmod 5$, but $2^3 = 8 \equiv 3 \pmod 5$.

**Marking.** The yes/no verdicts are fixed. For a "no", any two representatives of one class with different images are accepted; the pairs above are one choice among many.

**Techniques.** [[tech.check-well-definedness]].

**Where else.** The same check, for the rule $[x]_m \mapsto [kx]_n$ in general, is Exercise 6. Part (g) is the question of when $g^x$ depends only on $x$ modulo $m$, which is when the order of $g$ divides $m$ ([[grp.foundations.order-of-element]]). In the same way $(-1)^m$ depends only on $m$ modulo $2$, the order of $-1$; that the parity of $m$ is the same for every factorisation of a permutation into $m$ transpositions is a separate check, made in [[grp.permutations.sign]].

</details>

<!-- unit: kind=exercise id=x.grp.order.well-defined-map.02 form=true-false marking=rule level=1 check=attacked -->
**Exercise 2.** Fractions are classes of pairs $(a, b)$ of integers with $b \ne 0$, where $(a, b) \sim (c, d)$ when $ad = bc$, and $a/b$ is the class of $(a, b)$. True or false: each rule defines a map? Give a proof or two names of one fraction with different images.

(a) $a/b \mapsto a$, to the integers.
(b) $a/b \mapsto b/a$, on the non-zero fractions.
(c) $a/b \mapsto (a + b)/b$.
(d) $a/b \mapsto a^2/b$.
(e) $a/b \mapsto a^2/b^2$.

<details>
<summary>Solution</summary>

**Answer.** (a) False. (b) True. (c) True. (d) False. (e) True.

Throughout, suppose $(a, b) \sim (c, d)$, that is $ad = bc$.

(a) $1/2 = 2/4$, but $1 \ne 2$.

(b) A fraction $a/b$ is non-zero exactly when $a \ne 0$, so $b/a$ is a fraction. The equation $ad = bc$ is the equation $bc = ad$ read backwards, and that says $(b, a) \sim (d, c)$.

(c) $(a + b)d = ad + bd = bc + bd = b(c + d)$, so $(a + b, b) \sim (c + d, d)$.

(d) $1/2 = 2/4$, but $1^2/2 = 1/2$ and $2^2/4 = 1$, and $1/2 \ne 1$.

(e) $a^2 d^2 = (ad)^2 = (bc)^2 = b^2 c^2$, so $(a^2, b^2) \sim (c^2, d^2)$.

So the rule in (c), adding $1$, and the rule in (e), squaring, respect the relation, while (a) and (d) read off something from the name that the relation does not see.

**Marking.** The true/false verdicts are fixed. For a "false", any two names of one fraction with different images are accepted.

**Techniques.** [[tech.check-well-definedness]].

**Where else.** Fractions are the quotient set by which the rational numbers are built from the integers; the same check makes addition and multiplication of fractions well defined, as in [[grp.order.well-defined-operation]]. The non-example [[grp.order.eg-fractions-sum]] is part (a) in another form.

</details>

<!-- unit: kind=exercise id=x.grp.order.well-defined-map.03 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 3.** Write $\mathbb{Z}/8$ as the set with elements $0, 1, \dots, 7$, with addition and multiplication modulo $8$.

(a) For $f(x) = x^2$ on $\mathbb{Z}/8$, find the image, the classes of the kernel of $f$, and the bijection $\beta$ of the canonical factorisation.
(b) Do the same for $g(x) = 2x$.
(c) In (b) all the fibres have the same size and in (a) they do not. Explain why.

<details>
<summary>Solution</summary>

**Answer.** (a) Image $\lbrace 0, 1, 4 \rbrace$; classes $\lbrace 0, 4 \rbrace$, $\lbrace 1, 3, 5, 7 \rbrace$, $\lbrace 2, 6 \rbrace$; $\beta$ sends them to $0$, $1$, $4$. (b) Image $\lbrace 0, 2, 4, 6 \rbrace$; classes $\lbrace 0, 4 \rbrace$, $\lbrace 1, 5 \rbrace$, $\lbrace 2, 6 \rbrace$, $\lbrace 3, 7 \rbrace$; $\beta$ sends them to $0$, $2$, $4$, $6$.

(a) The squares modulo $8$ of $0, 1, \dots, 7$ are $0, 1, 4, 1, 0, 1, 4, 1$. The classes of the kernel are the non-empty fibres ([[grp.order.canonical-factorisation]]), read off from this list. The sizes add up: $2 + 4 + 2 = 8$.

(b) The doubles are $0, 2, 4, 6, 0, 2, 4, 6$. The fibres are as stated, and $2 + 2 + 2 + 2 = 8$.

(c) $g$ is a homomorphism of the additive group $\mathbb{Z}/8$, with kernel $K = \lbrace 0, 4 \rbrace$. If $g(a) = y$, then $g(x) = y$ exactly when $g(x - a) = 0$, that is $x - a \in K$, that is $x \in a + K$. So each non-empty fibre is a coset of $K$ and has $|K| = 2$ elements. Squaring is not a homomorphism of the additive group, since $(1 + 1)^2 = 4$ while $1^2 + 1^2 = 2$, and nothing forces its fibres to have one size.

**Techniques.** [[tech.fibres-are-cosets]].

**Where else.** That all non-empty fibres of a homomorphism are cosets of the kernel is the step from the canonical factorisation to [[grp.homs.first-isomorphism]]; for an action it is [[grp.actions.transporter-is-coset]].

</details>

<!-- unit: kind=exercise id=x.grp.order.well-defined-map.04 form=fill-step marking=rule level=1 check=attacked -->
**Exercise 4.** Fill in the two blanks in this proof that compatibility on each side gives compatibility.

> Let $\sim$ be compatible with the operation on the left and on the right, and let $x \sim x'$ and $y \sim y'$. Multiplying $x \sim x'$ on the right by $y$ gives $xy \sim \underline{\qquad}$. Multiplying $y \sim y'$ on the left by $x'$ gives $\underline{\qquad} \sim x'y'$. By transitivity, $xy \sim x'y'$.

<details>
<summary>Solution</summary>

**Answer.** $x'y$, in both blanks.

The first step multiplies the two sides of $x \sim x'$ on the right by the same element $y$, which gives $xy \sim x'y$. The second multiplies the two sides of $y \sim y'$ on the left by $x'$, which gives $x'y \sim x'y'$. The two relations share the middle term $x'y$, which is what transitivity needs. Going through $xy'$ instead also works, multiplying on the left by $x$ first and on the right by $y'$ second, but the steps as written fix the middle term as $x'y$.

**Techniques.** None from the registry. The step changes one factor of a product at a time and joins the two steps by transitivity, a move proposed for the registry in the section on techniques below.

**Where else.** The same middle term appears in [[grp.order.well-defined-operation.proof-change-one-argument-at-a-time]], in the proof that congruence modulo $n$ respects addition, where $a + b \equiv a' + b'$ is reached through $a' + b$, and in the proof that the product of two convergent sequences converges, where $x_n y_n - xy$ is split through $x y_n$.

</details>

<!-- unit: kind=exercise id=x.grp.order.well-defined-map.05 form=true-false marking=rule level=1 check=attacked -->
**Exercise 5.** True or false: each function is constant on the conjugacy classes of the group named, and so defines a map on its set of conjugacy classes? Give a reason or a witness.

(a) The order $|x|$, on any group.
(b) The cycle type, on $S_n$.
(c) The number of fixed points, on $S_n$.
(d) The trace, on $GL_2(\mathbb{R})$.
(e) The determinant, on $GL_2(\mathbb{R})$.
(f) The top-left entry, on $GL_2(\mathbb{R})$.

<details>
<summary>Solution</summary>

**Answer.** (a) to (e) true; (f) false.

(a) For $g \in G$ and $k \ge 1$, $(g x g^{-1})^k = g x^k g^{-1}$, because the inner factors $g^{-1} g$ cancel. So $(g x g^{-1})^k = e$ exactly when $x^k = e$, and the two elements have the same order, finite or infinite.

(b) $\sigma (a_1\, \dots\, a_k) \sigma^{-1} = (\sigma(a_1)\, \dots\, \sigma(a_k))$: both sides send $\sigma(a_i)$ to $\sigma(a_{i+1})$, indices read cyclically, and fix every other point. Conjugating a product of disjoint cycles conjugates each cycle, so the lengths of the cycles do not change.

(c) The number of fixed points is the number of cycles of length $1$ in the cycle type, so this follows from (b). Directly: $\sigma x \sigma^{-1}$ fixes $\sigma(a)$ exactly when $x$ fixes $a$.

(d) $\operatorname{tr}(AB) = \operatorname{tr}(BA)$ for $2 \times 2$ matrices, by writing out both diagonals. So $\operatorname{tr}(P A P^{-1}) = \operatorname{tr}(A P^{-1} P) = \operatorname{tr}(A)$.

(e) $\det(P A P^{-1}) = \det P \det A (\det P)^{-1} = \det A$.

(f) Let $A$ be the diagonal matrix with entries $1, 2$ and $P$ the matrix that swaps the two coordinates, with rows $(0, 1)$ and $(1, 0)$. Then $P^{-1} = P$, and $P A P^{-1}$ is the diagonal matrix with entries $2, 1$. The top-left entries are $1$ and $2$.

**Marking.** The true/false verdicts are fixed. For (f), any conjugate pair with different top-left entries is accepted.

**Techniques.** [[tech.check-well-definedness]].

**Where else.** Part (b) is half of [[grp.permutations.conjugacy-is-cycle-type]]; the other half says the induced map on the classes of $S_n$ is injective. Functions constant on conjugacy classes are the class functions of representation theory, of which the trace of a representation, (d), is the first example. Part (f) is the usual way a coordinate-dependent quantity fails to be an invariant.

</details>

<!-- unit: kind=exercise id=x.grp.order.well-defined-map.06 form=prove marking=judged level=2 check=attacked -->
**Exercise 6.** Let $m, n \ge 1$ and let $k$ be an integer.

(a) Prove that $[x]_m \mapsto [kx]_n$ is a map $\mathbb{Z}/m \to \mathbb{Z}/n$ if and only if $n$ divides $km$.
(b) Show that the rules for $k$ and for $k'$ give the same map exactly when $k \equiv k' \pmod n$, and deduce that there are exactly $\gcd(m, n)$ maps of this form.
(c) Show that every homomorphism of additive groups $\mathbb{Z}/m \to \mathbb{Z}/n$ is one of these maps.

<details>
<summary>Solution</summary>

(a) If the rule is a map, apply it to the two names $0$ and $m$ of $[0]_m$: then $[0]_n = [km]_n$, so $n$ divides $km$. Conversely, if $n$ divides $km$ and $x' = x + am$ is another name of $[x]_m$, then $kx' = kx + a(km)$ and $[kx']_n = [kx]_n$.

(b) Two maps are equal when they agree on $[1]_m$, since then they agree on every $[x]_m$ ($[kx]_n$ is determined by $[k]_n$ and $x$); and they agree on $[1]_m$ exactly when $[k]_n = [k']_n$. So the maps of this form correspond to the residues $k$ modulo $n$ with $n \mid km$. Let $d = \gcd(m, n)$ and write $m = d m_1$, $n = d n_1$ with $\gcd(m_1, n_1) = 1$. Then $n \mid km$ means $d n_1 \mid k d m_1$, that is $n_1 \mid k m_1$, that is $n_1 \mid k$, since $n_1$ is coprime to $m_1$. Among $0, 1, \dots, n - 1$ the multiples of $n_1$ are $0, n_1, 2n_1, \dots, (d - 1)n_1$: there are $d$ of them.

(c) Let $h$ be a homomorphism and write $h([1]_m) = [k]_n$. For $x \ge 0$, $[x]_m$ is the sum of $x$ copies of $[1]_m$, so $h([x]_m)$ is the sum of $x$ copies of $[k]_n$, which is $[kx]_n$. A homomorphism sends inverses to inverses, so the same holds for $x < 0$. So $h$ is the map of (a) for this $k$.

Conversely, each map of (a) is a homomorphism, because it is induced by the homomorphism $x \mapsto [kx]_n$ of $\mathbb{Z}$, which is constant on the classes modulo $m$ exactly when its kernel contains $m\mathbb{Z}$, that is when $n \mid km$; the induced map then satisfies $[k(x + y)]_n = [kx]_n + [ky]_n$. So there are exactly $\gcd(m, n)$ homomorphisms $\mathbb{Z}/m \to \mathbb{Z}/n$. $\blacksquare$

**Techniques.** [[tech.check-well-definedness]], [[tech.factor-through-the-quotient]].

**Where else.** The criterion in (a) is the case $N = m\mathbb{Z}$ of [[grp.homs.quotient-universal-property]]: the homomorphism $x \mapsto [kx]_n$ of $\mathbb{Z}$ is trivial on $m\mathbb{Z}$ exactly when $n \mid km$. Determining a homomorphism by the image of a generator is [[grp.foundations.cyclic-group]]; the count reappears in the dual group of a finite abelian group ([[grp.abelian.dual-group]]).

</details>

<!-- unit: kind=exercise id=x.grp.order.well-defined-map.07 form=true-false marking=rule level=2 check=attacked -->
**Exercise 7.** Let $H$ and $K$ be subgroups of a group $G$, and let $x \in G$. Each rule below is given on the left cosets of $H$. True or false: the rule is well defined for every choice of $G$, $H$, $K$ and $x$? Where it is not, give the exact condition under which it is.

(a) $gH \mapsto Hg$, to the right cosets of $H$.
(b) $gH \mapsto Hg^{-1}$, to the right cosets of $H$.
(c) $gH \mapsto gK$, to the left cosets of $K$.
(d) $gH \mapsto g^{-1}H$.
(e) $gH \mapsto xgH$.
(f) $gH \mapsto gxH$.
(g) $gH \mapsto gHg^{-1}$, to the subgroups of $G$. When is this map injective?

<details>
<summary>Solution</summary>

**Answer.** (a) False; well defined exactly when $H$ is normal. (b) True. (c) False; exactly when $H \subseteq K$. (d) False; exactly when $H$ is normal. (e) True. (f) False; exactly when $x^{-1} H x \subseteq H$. (g) True; injective exactly when $N_G(H) = H$.

The names of the coset $gH$ are the elements $gh$ with $h \in H$. So a rule $gH \mapsto R(g)$ is well defined exactly when $R(gh) = R(g)$ for all $g \in G$ and $h \in H$. Each equality of cosets below is turned into a membership by $aH = bH \iff a^{-1} b \in H$, and $Ha = Hb \iff a b^{-1} \in H$ ([[grp.cosets.coset]]).

(a) $Hgh = Hg$ exactly when $(gh)g^{-1} = ghg^{-1} \in H$. This holds for all $g$ and $h$ exactly when $gHg^{-1} \subseteq H$ for all $g$, that is when $H$ is normal. Witness that it can fail: [[grp.order.false-left-coset-to-right-coset]].

(b) $H(gh)^{-1} = Hh^{-1}g^{-1} = Hg^{-1}$, because $Hh^{-1} = H$. In the same way $Hg \mapsto g^{-1}H$ is well defined, and the two rules are inverse to each other, so (b) is a bijection.

(c) $ghK = gK$ exactly when $g^{-1}gh = h \in K$. For all $h \in H$ this is $H \subseteq K$.

(d) $(gh)^{-1}H = h^{-1}g^{-1}H$, and $h^{-1}g^{-1}H = g^{-1}H$ exactly when $(h^{-1}g^{-1})^{-1}g^{-1} = g h g^{-1} \in H$. For all $g$ and $h$ this is normality. In $S_3$ with $H = \lbrace e, (1\,2) \rbrace$: $(1\,3)H = (1\,2\,3)H$, but $(1\,3)^{-1}H = (1\,3)H$ and $(1\,2\,3)^{-1}H = (1\,3\,2)H = (2\,3)H$.

(e) $xghH = xgH$ because $hH = H$. This is the action of $G$ on the left cosets of $H$ ([[grp.actions.coset-action]]).

(f) $ghxH = gxH$ exactly when $(gx)^{-1}ghx = x^{-1}hx \in H$. For all $h \in H$ this is $x^{-1}Hx \subseteq H$. When $H$ is finite this is the same as $x^{-1}Hx = H$, that is $x \in N_G(H)$ ([[grp.cosets.normaliser]]), because conjugation is injective and so $x^{-1}Hx$ has $|H|$ elements. For infinite $H$ the inclusion can be strict. Let $G$ be the group of maps $t \mapsto 2^a t + b$ of the rational numbers, with $a$ an integer and $b$ a rational number whose denominator is a power of $2$; let $H$ be the translations $t \mapsto t + b$ with $b$ an integer; and let $x$ be $t \mapsto t/2$. Then $x^{-1}$ is $t \mapsto 2t$, and $x^{-1}(t \mapsto t + b)x$ is $t \mapsto t + 2b$; so $x^{-1}Hx$ is the translations by even integers, a proper subgroup of $H$. The rule is well defined for this $x$, although $x \notin N_G(H)$.

(g) $(gh)H(gh)^{-1} = g(hHh^{-1})g^{-1} = gHg^{-1}$, because $hHh^{-1} = H$ for $h \in H$. For injectivity: $gHg^{-1} = g'Hg'^{-1}$ exactly when $g^{-1}g'$ normalises $H$, that is $g^{-1}g' \in N_G(H)$. The induced map is injective exactly when this implies $gH = g'H$, that is $g^{-1}g' \in H$; so exactly when $N_G(H) \subseteq H$. Since $H \subseteq N_G(H)$ always, the condition is $N_G(H) = H$. In general the rule factors through the left cosets of $N_G(H)$, and that induced map is a bijection onto the set of conjugates of $H$.

**Techniques.** [[tech.check-well-definedness]], [[tech.turn-coset-equality-into-membership]].

**Where else.** Part (g) gives the number of conjugates of $H$ as $[G : N_G(H)]$, which is [[grp.actions.orbit-stabiliser]] for the action by conjugation on subgroups. Part (b) is [[grp.cosets.left-right-bijection]]. Part (e) is the action of $G$ on $G/H$ that turns every subgroup into a permutation representation ([[grp.actions.transitive-is-coset-action]]).

</details>

<!-- unit: kind=exercise id=x.grp.order.well-defined-map.08 form=find-flaw marking=rule level=2 check=attacked -->
**Exercise 8.** The following argument claims that $[x]_3 \mapsto [x]_6$ is a homomorphism of additive groups $\mathbb{Z}/3 \to \mathbb{Z}/6$. Exactly one step is wrong. Which, and why?

> Let $f([x]_3) = [x]_6$ for every integer $x$.
> (1) Every element of $\mathbb{Z}/3$ is $[x]_3$ for some integer $x$, so $f$ assigns a value to every element of $\mathbb{Z}/3$. Hence $f$ is a map.
> (2) For integers $x$ and $y$, $[x]_3 + [y]_3 = [x + y]_3$, by the definition of addition in $\mathbb{Z}/3$.
> (3) So $f([x]_3 + [y]_3) = f([x + y]_3) = [x + y]_6$.
> (4) $[x + y]_6 = [x]_6 + [y]_6$, by the definition of addition in $\mathbb{Z}/6$.
> (5) $[x]_6 + [y]_6 = f([x]_3) + f([y]_3)$. So $f$ is a homomorphism.

<details>
<summary>Solution</summary>

**Answer.** Step (1).

Step (1) shows that the rule is total: it gives at least one value at every class. It does not show that it gives only one. A map must also be single-valued, and this rule is not: $[0]_3 = [3]_3$, while $[0]_6 \ne [3]_6$. Steps (2) to (5) are each correct computations from the definitions, and they would prove the claim if $f$ were a map. By [[grp.order.false-residues-any-moduli]], $[x]_m \mapsto [x]_n$ is a map only when $n$ divides $m$. The homomorphisms $\mathbb{Z}/3 \to \mathbb{Z}/6$ are $[x]_3 \mapsto [kx]_6$ with $k = 0, 2, 4$ (Exercise 6).

**Techniques.** [[tech.check-well-definedness]].

**Where else.** The same omission, checking that a rule gives a value but not that it gives only one, is the flaw in [[grp.order.false-coset-product-any-subgroup]] and in [[grp.order.false-left-coset-to-right-coset]].

</details>

<!-- unit: kind=exercise id=x.grp.order.well-defined-map.09 form=find-flaw marking=rule level=3 check=attacked -->
**Exercise 9.** Let $N \trianglelefteq G$ and let $\varphi : G \to K$ be a homomorphism. The following argument claims that there is always a homomorphism $\psi : G/N \to K$ with $\psi(gN) = \varphi(c)$ for some $c \in gN$. Exactly one step is wrong. Which, and why? Give an example in which the conclusion fails.

> (1) For each coset $C$ of $N$ choose an element $c_C \in C$.
> (2) Put $\psi(C) = \varphi(c_C)$.
> (3) Each coset has exactly one chosen element, so $\psi$ is a map from $G/N$ to $K$.
> (4) Let $C$ and $D$ be cosets. Then $c_C c_D \in CD$, because $CD$ is the coset $c_C c_D N$.
> (5) Hence $\psi(CD) = \varphi(c_C c_D)$.
> (6) $\varphi(c_C c_D) = \varphi(c_C)\varphi(c_D) = \psi(C)\psi(D)$, since $\varphi$ is a homomorphism. So $\psi$ is a homomorphism.

<details>
<summary>Solution</summary>

**Answer.** Step (5).

By (2), $\psi(CD)$ is $\varphi$ of the element chosen in $CD$, which is $c_{CD}$. Step (4) shows that $c_C c_D$ lies in $CD$, but it need not be the chosen element. For particular cosets the equation $\varphi(c_{CD}) = \varphi(c_C c_D)$ may hold by chance, but it holds for every choice of the elements $c_C$ only if $\varphi$ is constant on every coset of $N$, that is only if $N \subseteq \ker \varphi$: take $C = D = N$, so that $CD = N$ and the equation reads $\varphi(c_N) = \varphi(c_N)^2$, that is $\varphi(c_N) = e$, where $c_N$ may be any element of $N$. That condition was never assumed. Steps (1) to (3) are correct: a choice of one element in each coset does make $\psi$ a map; the trouble is that the argument then never returns to the choice.

*Example.* $G = K = \mathbb{Z}$, $N = 2\mathbb{Z}$, $\varphi$ the identity, and the chosen elements $0 \in 2\mathbb{Z}$ and $1 \in 1 + 2\mathbb{Z}$. Then $\psi((1 + 2\mathbb{Z}) + (1 + 2\mathbb{Z})) = \psi(2\mathbb{Z}) = 0$, while $\psi(1 + 2\mathbb{Z}) + \psi(1 + 2\mathbb{Z}) = 2$. This shows that the constructed $\psi$ fails; no other $\psi$ does better. A homomorphism $\mathbb{Z}/2 \to \mathbb{Z}$ sends $1 + 2\mathbb{Z}$ to an element $u$ with $u + u = 0$, so $u = 0$, because $\mathbb{Z}$ has no element of order $2$; the zero map is the only one. It sends $1 + 2\mathbb{Z}$ to $0$, which is not $\varphi(c) = c$ for any odd $c$. So no $\psi$ as claimed exists.

When $N \subseteq \ker \varphi$ the map $\psi$ does not depend on the choice, and the argument becomes correct: step (5) then holds because $\varphi$ is constant on $CD$.

**Techniques.** [[tech.check-well-definedness]], [[tech.factor-through-the-quotient]].

**Where else.** The hypothesis that was missing is the hypothesis of [[grp.homs.quotient-universal-property]]. A choice of coset representatives that is not a homomorphism, and the measure of how far it fails to be one, is the start of [[grp.extensions.factor-set]].

</details>

<!-- unit: kind=exercise id=x.grp.order.well-defined-map.10 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 10.** Let $N \trianglelefteq G$. The lines below, put in the right order, prove that $(xN)(yN) = xyN$ defines a product of left cosets of $N$. Two lines do not belong: one assumes what is to be proved, and one is false. Give the order and name the two lines.

- **A.** Suppose $xN = x'N$ and $yN = y'N$.
- **B.** Since the product of the cosets $xN$ and $yN$ is $xyN$, and that of $x'N$ and $y'N$ is $x'y'N$, the two products are equal.
- **C.** So $x'y' = xnym = xy(y^{-1}ny)m$.
- **D.** The factor $y^{-1}ny$ in this product lies in $N$, because $N$ is normal, and so $(y^{-1}ny)m \in N$.
- **E.** Then $x' = xn$ and $y' = ym$ for some $n, m \in N$.
- **F.** Since $N$ is normal, $ny = yn$.
- **G.** Hence $x'y' \in xyN$, and so $x'y'N = xyN$.

<details>
<summary>Solution</summary>

**Answer.** A, E, C, D, G. Line B assumes the conclusion; line F is false.

A states the hypothesis. E rewrites it as memberships ([[grp.cosets.coset]]), and introduces $n$ and $m$, which C uses. C inserts $yy^{-1}$ to move $n$ past $y$; D refers to "this product", the product that C wrote down, so it must come directly after C, and it says why the new factor lies in $N$. G concludes, using the product of C and the membership of D, and that two left cosets sharing an element are equal. A must come first, E needs A, C needs $n$ and $m$ from E, D needs C, and G needs C and D; so the order is forced.

Line B uses the product of cosets as though it were already defined, which is what is being proved: it is circular. Line F is false in general: normality says $yN = Ny$ as sets, not that each element of $N$ commutes with $y$. In $S_3$ with $N = A_3$, $n = (1\,2\,3)$ and $y = (1\,2)$: $ny = (1\,3)$ and $yn = (2\,3)$.

**Techniques.** [[tech.check-well-definedness]], [[tech.turn-coset-equality-into-membership]].

**Where else.** The same computation, with the step "insert $yy^{-1}$", proves [[grp.cosets.coset-multiplication-well-defined]]; Proof B of [[grp.order.congruence-on-group]] reaches the same product with no representatives at all.

</details>

<!-- unit: kind=exercise id=x.grp.order.well-defined-map.11 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 11.** In $D_4$, the symmetries of a square with corners $1, 2, 3, 4$ in order round it, let $r = (1\,2\,3\,4)$ and $s = (2\,4)$, and let $H = \lbrace e, s \rbrace$.

(a) List the left cosets and the right cosets of $H$.
(b) How many left transversals does $H$ have?
(c) Which left transversals are subgroups?
(d) Find a left transversal of $H$ that is not a right transversal.

<details>
<summary>Solution</summary>

**Answer.** (a) Left: $\lbrace e, s \rbrace$, $\lbrace r, rs \rbrace$, $\lbrace r^2, r^2 s \rbrace$, $\lbrace r^3, r^3 s \rbrace$. Right: $\lbrace e, s \rbrace$, $\lbrace r, r^3 s \rbrace$, $\lbrace r^2, r^2 s \rbrace$, $\lbrace r^3, rs \rbrace$. (b) $16$. (c) Two: $\langle r \rangle = \lbrace e, r, r^2, r^3 \rbrace$ and $\lbrace e, r^2, rs, r^3 s \rbrace$. (d) For example $\lbrace e, rs, r^2, r^3 \rbrace$.

(a) The elements of $D_4$ are $r^i$ and $r^i s$ for $i = 0, 1, 2, 3$, and $s r = r^{-1} s = r^3 s$ (check on corners: both send $1 \mapsto 4$, $2 \mapsto 3$, $3 \mapsto 2$, $4 \mapsto 1$). The left coset of $r^i$ is $\lbrace r^i, r^i s \rbrace$. The right coset of $r^i$ is $\lbrace r^i, s r^i \rbrace = \lbrace r^i, r^{-i} s \rbrace$, which gives the list.

(b) A left transversal takes one of the $2$ elements of each of the $4$ left cosets, so there are $2^4 = 16$.

(c) A transversal has $4$ elements, so a transversal that is a subgroup has order $4$. The subgroups of order $4$ of $D_4$ are $\langle r \rangle$, $\lbrace e, r^2, s, r^2 s \rbrace$ and $\lbrace e, r^2, rs, r^3 s \rbrace$ ([[grp.zoo.d4]]). The second contains both elements of $H$, so it is not a transversal. The first and third each contain one element of each left coset, as the list in (a) shows.

(d) $\lbrace e, rs, r^2, r^3 \rbrace$ takes one element from each left coset, but it contains both elements $r^3$ and $rs$ of the right coset $\lbrace r^3, rs \rbrace$.

A subgroup $T$ that is a left transversal is also a right transversal, whatever the index. Every element of $G$ lies in some $tH$ with $t \in T$, so $G = TH$; taking inverses, $G = G^{-1} = H^{-1}T^{-1} = HT$, so every right coset is $Ht$ for some $t \in T$. And $T$ meets $H$ only in $e$, so $Ht = Ht'$, that is $t' t^{-1} \in H \cap T$, forces $t = t'$. So $T$ meets every right coset in exactly one element. Both answers to (c) are therefore right transversals too.

**Techniques.** [[tech.count-by-successive-choices]].

**Where else.** In general a subgroup $H$ of finite index has $|H|^{[G : H]}$ left transversals when $H$ is finite. A transversal that is a subgroup is a complement ([[grp.products.complement]]); here $D_4$ is the semidirect product of $\langle r \rangle$ by $H$. Transversals are used to compute the transfer ([[grp.extensions.transfer]]).

</details>

<!-- unit: kind=exercise id=x.grp.order.well-defined-map.12 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 12.** (a) Find a group $G$, a normal subgroup $N$ and a well-defined map $G/N \to G/N$, given by a rule on representatives, that is not a homomorphism.
(b) Find a group $G$ and subgroups $H$, $K$ for which $gH \mapsto gK$ is well defined and not injective. Then show that, whenever it is well defined, it is injective exactly when $H = K$.

<details>
<summary>Solution</summary>

**Answer.** (a) For example $G = \mathbb{Z}$, $N = 4\mathbb{Z}$ and $[x]_4 \mapsto [x^2]_4$. (b) For example $G = S_3$, $H = \lbrace e \rbrace$ and $K = A_3$.

(a) If $x' = x + 4a$ then $x'^2 = x^2 + 8ax + 16a^2$, so the rule is well defined. It is not a homomorphism of additive groups: $[1]_4 + [1]_4 = [2]_4$ goes to $[4]_4 = [0]_4$, while $[1^2]_4 + [1^2]_4 = [2]_4$.

(b) With $H = \lbrace e \rbrace$ every rule on the cosets of $H$ is well defined, since each coset has one element. The rule $g \mapsto gA_3$ sends the six elements of $S_3$ to the two cosets of $A_3$, so it is not injective.

In general (Exercise 7(c)) the rule is well defined exactly when $H \subseteq K$. It is injective exactly when $gK = g'K$ implies $gH = g'H$, that is when $g^{-1}g' \in K$ implies $g^{-1}g' \in H$; taking $g = e$, exactly when $K \subseteq H$. With $H \subseteq K$, that is $H = K$.

**Techniques.** [[tech.check-well-definedness]], [[tech.turn-coset-equality-into-membership]].

**Where else.** The map $G/H \to G/K$ for $H \subseteq K$ has fibres of size $[K : H]$, which is [[grp.cosets.index-multiplicative]] seen as a canonical factorisation. Part (a) is a well-defined map that fails to be a homomorphism, a companion to [[grp.order.false-well-defined-so-injective]], where well-definedness was mistaken for injectivity.

</details>

<!-- unit: kind=exercise id=x.grp.order.well-defined-map.13 form=prove marking=judged level=2 check=attacked -->
**Exercise 13.** Let $G$ be a group. Call an equivalence relation $\sim$ on $G$ *left compatible* if $x \sim y$ implies $zx \sim zy$ for every $z \in G$.

(a) Show that for every subgroup $H$ of $G$, the relation "$x^{-1}y \in H$" is left compatible.
(b) Show that every left compatible equivalence relation is of this form, for exactly one subgroup $H$.
(c) Deduce that a left compatible relation is also compatible on the right exactly when that subgroup is normal.

<details>
<summary>Solution</summary>

(a) "$x^{-1}y \in H$" is an equivalence relation because $H$ is a subgroup. It is left compatible because $(zx)^{-1}(zy) = x^{-1} z^{-1} z y = x^{-1} y$.

(b) Let $\sim$ be left compatible and $H = [e]$. If $x \sim y$, multiply on the left by $x^{-1}$: $e \sim x^{-1}y$, so $x^{-1}y \in H$. If $x^{-1}y \in H$, that is $e \sim x^{-1}y$, multiply on the left by $x$: $x \sim y$. So $\sim$ is the relation "$x^{-1}y \in H$". That relation is an equivalence relation, and the relation "$x^{-1}y \in S$" for a subset $S$ is an equivalence relation only when $S$ is a subgroup; so $H$ is a subgroup. It is the only subgroup that works: the relation "$x^{-1}y \in H'$" has class of $e$ equal to $H'$, so $H' = [e] = H$.

(c) A relation compatible on both sides is a congruence ([[grp.order.well-defined-operation]], (c) implies (b)), and by [[grp.order.congruence-on-group]] its class of $e$ is normal. Conversely, if $H$ is normal then "$x^{-1}y \in H$" is a congruence by the same theorem, so it is compatible on the right. $\blacksquare$

So the left compatible equivalence relations on $G$ are in bijection with the subgroups of $G$, their classes are the left cosets, and the normal subgroups pick out those compatible on both sides.

**Techniques.** [[tech.turn-coset-equality-into-membership]].

**Where else.** Part (b) is the step "translate to the identity" of [[grp.order.congruence-on-group.proof-class-of-the-identity]] with only one side available. The relations of (a) are the equivalence relations whose classes are permuted by left multiplication; that is the action of $G$ on $G/H$ ([[grp.actions.coset-action]]). The witness [[grp.order.false-one-sided-compatibility]] is the case $G = S_3$, $H = \lbrace e, (1\,2) \rbrace$.

</details>

<!-- unit: kind=exercise id=x.grp.order.well-defined-map.14 form=prove marking=judged level=3 check=attacked -->
**Exercise 14.** Let $H$ and $K$ be subgroups of a group $G$.

(a) Show that if $[G : H]$ and $[G : K]$ are finite then $[G : H \cap K]$ is finite and $[G : H \cap K] \le [G : H][G : K]$.
(b) Show that if moreover $[G : H]$ and $[G : K]$ are coprime, then $[G : H \cap K] = [G : H][G : K]$.
(c) Let $N \le M$ be normal subgroups of $G$. Show that $gN \mapsto gM$ is a surjective homomorphism $G/N \to G/M$, and find its kernel.

<details>
<summary>Solution</summary>

(a) Send the left coset $g(H \cap K)$ to the pair $(gH, gK)$, an element of the product of the set of left cosets of $H$ and the set of left cosets of $K$. We show that this rule is a well-defined injective map.

*Well defined.* By [[grp.order.map-between-quotients]], applied twice to the identity map of $G$: $g(H \cap K) \mapsto gH$ is well defined because $H \cap K \subseteq H$, and $g(H \cap K) \mapsto gK$ because $H \cap K \subseteq K$. So the pair is well defined.

*Injective.* If $gH = g'H$ and $gK = g'K$ then $g^{-1}g' \in H$ and $g^{-1}g' \in K$, so $g^{-1}g' \in H \cap K$ and $g(H \cap K) = g'(H \cap K)$.

An injective map into a finite set of $[G : H][G : K]$ pairs gives $[G : H \cap K] \le [G : H][G : K]$; in particular $[G : H \cap K]$ is finite.

(b) Since $H \cap K \le H \le G$ and $[G : H \cap K]$ is finite by (a), the index is multiplicative ([[grp.cosets.index-multiplicative]]): $[G : H \cap K] = [G : H][H : H \cap K]$, all three numbers being finite. So $[G : H]$ divides $[G : H \cap K]$, and likewise $[G : K]$ does. Two coprime numbers that both divide an integer have a product that divides it, so $[G : H][G : K]$ divides $[G : H \cap K]$. With (a), equality.

(c) The identity map of $G$ is a homomorphism carrying $N$ into $M$, so by [[grp.order.map-between-quotients]] the rule $gN \mapsto gM$ is a well-defined homomorphism $G/N \to G/M$. Every coset $gM$ is the image of $gN$, so it is surjective. Its kernel is the set of $gN$ with $gM = M$, that is with $g \in M$: the set $M/N$ of cosets of $N$ contained in $M$. $\blacksquare$

By the first isomorphism theorem, (c) gives $(G/N)/(M/N) \cong G/M$.

**Techniques.** [[tech.bound-the-index-of-an-intersection]], [[tech.factor-through-the-quotient]].

**Where else.** Part (a) and (b) are [[grp.cosets.poincare]] and [[grp.cosets.index-of-intersection]]; when $H$ and $K$ are normal the map of (a) is a homomorphism $G/(H \cap K) \to G/H \times G/K$, the map of [[grp.products.crt]]. Part (c) is [[grp.homs.third-isomorphism]].

</details>

<!-- unit: kind=exercise id=x.grp.order.well-defined-map.15 form=prove marking=judged level=3 check=attacked -->
**Exercise 15.** Let $\sim$ be an equivalence relation on $X$ with projection $\pi$. Say that a map $q : X \to Q$ that is constant on classes has the *universal property* if for every set $Y$ and every map $f : X \to Y$ constant on classes there is exactly one map $g : Q \to Y$ with $g \circ q = f$.

(a) Show that a surjection $q : X \to Q$ whose kernel is exactly $\sim$ has the universal property, and that there is exactly one bijection $\varphi : X/{\sim} \to Q$ with $\varphi \circ \pi = q$.
(b) Conversely, show that if $q$ has the universal property then $q$ is surjective and its kernel is exactly $\sim$.

<details>
<summary>Solution</summary>

(a) By [[grp.order.well-defined-map]], $q$ induces $\varphi : X/{\sim} \to Q$ with $\varphi \circ \pi = q$; it is unique, surjective because $q$ is, and injective because $\sim$ is the kernel of $q$. So $\varphi$ is the one bijection with $\varphi \circ \pi = q$. Now let $f : X \to Y$ be constant on classes. The theorem gives a unique $\bar f$ with $\bar f \circ \pi = f$. Put $g = \bar f \circ \varphi^{-1}$; then $g \circ q = \bar f \circ \varphi^{-1} \circ \varphi \circ \pi = f$. If also $g' \circ q = g \circ q$, then $g' = g$ because $q$ is surjective: every element of $Q$ is $q(x)$ for some $x$.

(b) *Surjective.* Let $Y = \lbrace 0, 1 \rbrace$ and $f$ the constant map $0$, which is constant on classes. Both the constant map $g_1 = 0$ on $Q$ and the map $g_2$ that is $0$ on $q(X)$ and $1$ elsewhere satisfy $g \circ q = f$. By uniqueness $g_1 = g_2$, so nothing lies outside $q(X)$.

*Kernel.* $q$ is constant on classes, so $x \sim y$ implies $q(x) = q(y)$. For the converse take $f = \pi$, which is constant on classes. The universal property gives $g : Q \to X/{\sim}$ with $g \circ q = \pi$. If $q(x) = q(y)$ then $\pi(x) = g(q(x)) = g(q(y)) = \pi(y)$, so $x \sim y$. $\blacksquare$

So the quotient set is determined, up to one bijection compatible with the projections, by the universal property; a reader may use any surjection with kernel $\sim$ in its place, such as the residues $0, \dots, n - 1$ with "remainder on division by $n$" for $\mathbb{Z}/n$.

**Techniques.** [[tech.factor-through-the-quotient]].

**Where else.** The same argument identifies a quotient group with any group onto which a surjective homomorphism with the right kernel is given ([[grp.homs.first-isomorphism]]), and the same pattern of proof characterises a direct product by its universal property ([[grp.products.direct-product]]).

</details>

<!-- unit: kind=exercise id=x.grp.order.well-defined-map.16 form=true-false marking=rule level=2 check=attacked -->
**Exercise 16.** True or false? Give a proof or a witness.

(a) Let $\sim$, $\approx$, $\equiv$ be equivalence relations on $X$, $Y$, $Z$, and let $f : X \to Y$ and $g : Y \to Z$ be maps that induce maps $\tilde f : X/{\sim} \to Y/{\approx}$ and $\tilde g : Y/{\approx} \to Z/{\equiv}$. Then $g \circ f$ induces a map $X/{\sim} \to Z/{\equiv}$, and it equals $\tilde g \circ \tilde f$.
(b) If $f : X \to Y$ is injective and constant on the classes of $\sim$, then every class has exactly one element.
(c) If $f : X \to Y$ is constant on classes and the induced map $\bar f : X/{\sim} \to Y$ is injective, then $f$ is injective.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) True. (c) False.

(a) If $x \sim x'$ then $f(x) \approx f(x')$, because $f$ induces $\tilde f$ ([[grp.order.map-between-quotients]]), and then $g(f(x)) \equiv g(f(x'))$, because $g$ induces $\tilde g$. So $g \circ f$ induces a map, and it is the only map $h$ with $h([x]) = [g(f(x))]$. Since $\tilde g(\tilde f([x])) = \tilde g([f(x)]) = [g(f(x))]$, that map is $\tilde g \circ \tilde f$.

(b) If $x \sim y$ then $f(x) = f(y)$, so $x = y$ by injectivity.

(c) Let $f = \pi : \mathbb{Z} \to \mathbb{Z}/2$ and $\sim$ congruence modulo $2$. The induced map is the identity of $\mathbb{Z}/2$, which is injective, but $\pi(0) = \pi(2)$. What is true is that $\bar f$ is injective exactly when $\sim$ equals the kernel of $f$ ([[grp.order.well-defined-map]], statement 3); $f$ itself is injective only when, in addition, every class has one element.

**Techniques.** None from the registry. Each part applies the definition of an induced map: (a) and (b) directly, and (c) to the projection, the simplest map constant on classes.

**Where else.** Part (a) is what makes "taking the quotient" compatible with composition, which is used whenever a chain of homomorphisms is passed to quotients, as in [[grp.homs.correspondence]]. Part (c) is [[grp.order.false-well-defined-so-injective]] from the other side.

</details>

<!-- unit: kind=exercise id=x.grp.order.well-defined-map.17 form=explore marking=judged level=3 check=attacked,script -->
**Exercise 17.** Let $k$ be an integer.

(a) Let $N \trianglelefteq G$. Is $gN \mapsto g^k N$ always a well-defined map on $G/N$?
(b) Let $G = S_3$ and $H = \lbrace e, (1\,2) \rbrace$, which is not normal. For which $k$ is $gH \mapsto g^k H$ a well-defined map on the left cosets of $H$?
(c) Guess a general rule for (b), and test it on $G = S_3 \times C_5$ with the subgroup $H \times \lbrace 0 \rbrace$, writing $C_5$ additively.
(d) For which $k$ is the map of (a) a homomorphism of $G/N$?

<details>
<summary>Solution</summary>

(a) Yes, for every $k$. By [[grp.order.congruence-on-group]], "same coset of $N$" is a congruence. From $x \sim x'$ one gets $x^2 \sim x'^2$ by compatibility, and $x^k \sim x'^k$ for every $k \ge 1$ by induction on $k$; also $x^{-1} \sim x'^{-1}$, because the inverse of the class $[x]$ in the group $G/N$ is $[x^{-1}]$; and $x^0 = e = x'^0$. In the group $G/N$ the map is just $gN \mapsto (gN)^k$.

(b) Exactly when $k \equiv 0$ or $1 \pmod 6$. Every element of $S_3$ has order $1$, $2$ or $3$, so $g^6 = e$ for every $g$ and $g^k$ depends only on $k$ modulo $6$. For $k \equiv 0$ the rule is constant, with value $H$; for $k \equiv 1$ it is the identity. For the other residues, use the two names $(1\,3)$ and $(1\,2\,3)$ of one coset:

| $k$ modulo $6$ | $(1\,3)^k$ | $(1\,2\,3)^k$ | the cosets |
|---|---|---|---|
| $2$ | $e$ | $(1\,3\,2)$ | $H$ and $(2\,3)H$ |
| $3$ | $(1\,3)$ | $e$ | $(1\,3)H$ and $H$ |
| $4$ | $e$ | $(1\,2\,3)$ | $H$ and $(1\,3)H$ |
| $5$ | $(1\,3)$ | $(1\,3\,2)$ | $(1\,3)H$ and $(2\,3)H$ |

In each row the two cosets differ.

(c) *A first guess:* the rule is well defined exactly when $k \equiv 0$ or $1$ modulo the exponent of $G$, the least $n \ge 1$ with $g^n = e$ for all $g$. The "if" half is true for every finite group, for the reason given in (b). The "only if" half is false. In $S_3 \times C_5$ the exponent is $30$, and $k = 6$ works: $(g, c)^6 = (g^6, 6c) = (e, c)$, and $((g, c)(h, 0))^6 = ((gh)^6, 6c) = (e, c)$ for $h \in H$. In fact $(g, c)^k (H \times \lbrace 0 \rbrace) = (g^k H) \times \lbrace kc \rbrace$, so the question there depends only on the first coordinate, and the answer for $S_3 \times C_5$ is again $k \equiv 0$ or $1 \pmod 6$. *A better rule:* $gH \mapsto g^k H$ is well defined exactly when $(gh)^k \in g^k H$ for all $g \in G$ and $h \in H$; this is only a restatement, and no simpler general criterion is offered here. A reader may find more by testing $D_4$ with $H = \lbrace e, s \rbrace$.

(d) The map $gN \mapsto g^k N$ is a homomorphism exactly when $x \mapsto x^k$ is a homomorphism of the group $Q = G/N$, that is when $(xy)^k = x^k y^k$ for all $x, y \in Q$. If $Q$ is abelian this holds for every $k$. For $k = -1$ it says $y^{-1}x^{-1} = x^{-1}y^{-1}$, and for $k = 2$ it says $xyxy = xxyy$, that is $yx = xy$ after cancelling; so for $k = -1$ and $k = 2$ it holds exactly when $Q$ is abelian. For $Q = S_3$ (take $G = S_3$, $N = \lbrace e \rbrace$) it holds exactly for $k \equiv 0$ or $1 \pmod 6$: for $k \equiv 3$, the product $(1\,2)(1\,3)$ is a $3$-cycle and its cube is $e$, while $(1\,2)^3(1\,3)^3 = (1\,2)(1\,3) \ne e$; for $k \equiv 4$, the fourth power of that $3$-cycle is the $3$-cycle itself, while $(1\,2)^4 (1\,3)^4 = e$; and $k \equiv 5$ and $k \equiv 2$ are $k = -1$ and $k = 2$ modulo $6$.

**Techniques.** [[tech.check-well-definedness]].

**Where else.** In an abelian group every power map is a homomorphism, and its kernel and image are the subgroups used in [[grp.abelian.primary-decomposition]]. That inversion is a homomorphism exactly when the group is abelian gives [[grp.foundations.exponent-two-abelian]] at once, since there inversion is the identity map.

</details>

<!-- unit: kind=exercise id=x.grp.order.well-defined-map.18 form=true-false marking=rule level=1 check=attacked -->
**Exercise 18.** Let $\mathbb{N} = \lbrace 0, 1, 2, \dots \rbrace$, and give $\mathbb{N}/4$ the classes of congruence modulo $4$. True or false: each operation on $\mathbb{N}$ defines an operation on $\mathbb{N}/4$ by the rule on representatives?

(a) $(x, y) \mapsto xy$.
(b) $(x, y) \mapsto \max(x, y)$.
(c) $(x, y) \mapsto \gcd(x, y)$.
(d) $x \mapsto x^y$ for a fixed $y \in \mathbb{N}$ (a map, not an operation).
(e) $(x, y) \mapsto x^y$.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False. (c) False. (d) True. (e) False.

(a) If $x \equiv x' \pmod 4$ then $4$ divides $(x - x')z$, so $xz \equiv x'z$, and likewise $zx \equiv zx'$. By [[grp.order.well-defined-operation]], (c) implies (a).

(b) $0 \equiv 4$, but $\max(0, 1) = 1$ and $\max(4, 1) = 4 \equiv 0$.

(c) $2 \equiv 6$, but $\gcd(3, 2) = 1$ and $\gcd(3, 6) = 3$.

(d) By (a) and induction on $y$: $x^{y} \equiv x'^{y}$ when $x \equiv x'$.

(e) The exponent cannot be changed: $0 \equiv 4$, but $2^0 = 1$ and $2^4 = 16 \equiv 0$. So the rule is compatible in the first argument and not in the second.

**Marking.** Only the true/false verdicts are asked for and marked; the witnesses above are one choice among many.

**Techniques.** [[tech.check-well-definedness]].

**Where else.** The same checks make $\mathbb{Z}/n$ a ring ([[grp.foundations.integers-mod-n]]); part (e) is [[grp.order.eg-powers-of-two-mod-3]] with another modulus, and Exercise 1(g) finds when the exponent can be reduced.

</details>

<!-- unit: kind=exercise id=x.grp.order.well-defined-map.19 form=explore marking=judged level=4 check=attacked -->
**Exercise 19.** Let $\mathbb{N} = \lbrace 0, 1, 2, \dots \rbrace$ under addition, a monoid that is not a group. A *congruence* on it is an equivalence relation $\sim$ with $x \sim y$ implying $x + a \sim y + a$ for every $a \in \mathbb{N}$.

(a) For $i \ge 0$ and $p \ge 1$ let $x \sim_{i,p} y$ when $x = y$, or when $x \ge i$, $y \ge i$ and $x \equiv y \pmod p$. Show that $\sim_{i,p}$ is a congruence with $i + p$ classes.
(b) Show that every congruence on $\mathbb{N}$ other than equality is some $\sim_{i,p}$.
(c) List the congruences with two classes and those with three.
(d) Compare with congruences on a group.

<details>
<summary>Solution</summary>

(a) *Equivalence relation.* Reflexive and symmetric from the definition. Transitive: if $x \sim y$ and $y \sim z$ and neither is an equality, then $x, y, z \ge i$ and $x \equiv y \equiv z \pmod p$; if one is an equality the conclusion is the other. *Compatible.* If $x = y$ then $x + a = y + a$; otherwise $x + a, y + a \ge i$ and their difference is still $x - y$. Since addition is commutative, compatibility on one side is compatibility on both, and by [[grp.order.well-defined-operation]] addition passes to the classes. *Classes.* The classes are the singletons $\lbrace 0 \rbrace, \dots, \lbrace i - 1 \rbrace$ and, for each residue $t$ modulo $p$, the set of $x \ge i$ with $x \equiv t$; that is $i + p$ classes.

(b) Let $\sim$ be a congruence other than equality. Let $i$ be the least number related to some other number. If $i \sim j$ with $j \ne i$ then $j > i$, since otherwise $j$ would be a smaller such number. Let $p \ge 1$ be the least number with $i \sim i + p$.

*Step 1: $x \sim x + mp$ for $x \ge i$ and $m \ge 0$.* Add $x - i$ to $i \sim i + p$ to get $x \sim x + p$, and repeat $m$ times, using transitivity.

*Step 2: each $x < i$ is related only to itself.* If $x \sim y$ with $y \ne x$, then $x$ is related to some other number, and $x < i$ contradicts the choice of $i$.

*Step 3: for $x, y \ge i$, $x \sim y$ exactly when $p \mid x - y$.* If $p \mid x - y$ this is Step 1. Conversely let $x \sim y$ with $i \le x < y$ and $d = y - x$. Choose $a \ge 0$ with $x + a \equiv i \pmod p$. Then $x + a = i + mp$ for some $m \ge 0$, so $i \sim x + a$ by Step 1. Adding $a$ to $x \sim y$ gives $x + a \sim y + a = (i + d) + mp$, and $(i + d) + mp \sim i + d$ by Step 1. So $i \sim i + d$. Divide: $d = qp + t$ with $0 \le t < p$. By Step 1, $i + t \sim i + t + qp = i + d$, so $i \sim i + t$. If $t \ge 1$ this contradicts the choice of $p$; so $t = 0$ and $p \mid d$.

Steps 2 and 3 say that $\sim$ is $\sim_{i,p}$.

*Different pairs give different congruences.* The pair $(i, p)$ can be read off from the relation $\sim_{i,p}$: in it each number below $i$ is related only to itself and $i \sim_{i,p} i + p$, so $i$ is the least number related to another; and $i \sim_{i,p} i + q$ exactly when $p \mid q$, so $p$ is the least $q \ge 1$ with $i \sim_{i,p} i + q$. So $(i, p) \ne (i', p')$ gives $\sim_{i,p} \ne \sim_{i',p'}$. Equality is none of them, since in each $\sim_{i,p}$ the number $i$ is related to $i + p$; and equality has infinitely many classes.

(c) By (a) and (b), and since different pairs give different congruences, the congruences with finitely many classes are the $\sim_{i,p}$, one for each pair, with $i + p$ classes. Two classes: $i + p = 2$, so $(i, p) = (0, 2)$, giving the even and the odd numbers, or $(1, 1)$, giving $\lbrace 0 \rbrace$ and the positive numbers. Three classes: $(0, 3)$, the residues modulo $3$; $(1, 2)$, giving $\lbrace 0 \rbrace$, the positive odd numbers and the positive even numbers; and $(2, 1)$, giving $\lbrace 0 \rbrace$, $\lbrace 1 \rbrace$ and the numbers from $2$ on.

(d) On a group a congruence is determined by the class of the identity ([[grp.order.congruence-on-group]]), and its classes all have the same size. On $\mathbb{N}$ neither holds: $\sim_{1,1}$, $\sim_{1,2}$ and equality all have class of $0$ equal to $\lbrace 0 \rbrace$, and $\sim_{1,1}$ has one class of size $1$ and one infinite class. The proof for groups multiplies by $x^{-1}$; here Step 3 has to reach $i$ from $x$ by adding, which is why it goes round by $x + a$.

*What else a reader might find.* The quotient monoids $\mathbb{N}/{\sim_{i,p}}$, together with $\mathbb{N}$ itself, are up to isomorphism the monoids generated by one element; $i$ and $p$ are the index and the period of the generator, the "tail" and the "cycle" of the sequence of its powers. When $i = 0$ the quotient is the cyclic group of order $p$.

**Techniques.** [[tech.take-least-exponent-and-divide]].

**Where else.** The least $p$ with $i \sim i + p$, and division by it, is the argument that the subgroups of $\mathbb{Z}$ are the $n\mathbb{Z}$ ([[grp.foundations.subgroups-of-z]]); the powers of an element of a finite semigroup run through a tail and then a cycle, which is how [[grp.foundations.idempotent-in-finite-semigroup]] finds an idempotent.

</details>

<!-- unit: kind=exercise id=x.grp.order.well-defined-map.20 form=explore marking=judged level=2 check=attacked -->
**Exercise 20.** Each of the following definitions makes a choice. For each, say what is chosen, say what must be shown to be independent of the choice, and say whether the quantity can be defined without making the choice at all.

(a) The dimension of a finite-dimensional vector space, as the number of vectors in a basis.
(b) The rank of a finitely generated free abelian group, as the number of elements of a basis.
(c) The sign of a permutation, as $(-1)^m$ where the permutation is written as a product of $m$ transpositions.
(d) The index of a subgroup, as the number of right cosets.

<details>
<summary>Solution</summary>

In each case the definition is a function $q$ on a set $C$ of admissible choices, and to be a definition it must be constant on $C$. In the language of this lesson, $C$ carries the relation that relates every two of its elements, which has one class, and $q$ must induce a map on that one-element quotient.

(a) A basis is chosen. What must be shown is that any two bases have the same number of elements; this is the exchange lemma of linear algebra. A definition without a choice: the dimension is the greatest number of linearly independent vectors, or the least number of vectors that span. Each of these is defined without picking anything, but showing that either equals the size of a basis is the same work.

(b) A basis is chosen. What must be shown is that any two bases of a free abelian group have the same size ([[grp.abelian.rank-well-defined]]). A definition without a choice: if $A$ has a basis of $n$ elements then $A/2A$ has $2^n$ elements, and $A/2A$ is defined from $A$ alone; so the rank is $\log_2 |A/2A|$. That $|A/2A| = 2^n$ is shown with a basis, once, and then the number no longer depends on it.

(c) A factorisation into transpositions is chosen. What must be shown is that the parity of $m$ is the same for every factorisation ([[grp.permutations.sign]]). A definition without a choice: $\sigma \mapsto (-1)^{\text{number of inversions}}$, where an inversion is a pair $i < j$ with $\sigma(i) > \sigma(j)$, or the action of $\sigma$ on the product of $x_i - x_j$ over $i < j$. These are defined from $\sigma$ alone; what must then be shown is that they are multiplicative and send a transposition to $-1$.

(d) Nothing is chosen in counting the right cosets. But if the index has been defined as the number of left cosets, calling the number of right cosets "the index" assumes that the two counts agree. The comparison is made by a well-defined bijection: $gH \mapsto Hg^{-1}$ works for every $H$, while $gH \mapsto Hg$ works only for normal $H$ (Exercise 7).

*What else a reader might find.* The order of a coset $gN$ in $G/N$ (the example on orders in quotients) and the degree of a field extension are two more definitions of this kind. In each case there are two ways to proceed: prove independence of the choice, or find a description that makes no choice and then prove that it computes the same thing. The second is often shorter when it exists.

**Techniques.** [[tech.check-well-definedness]].

**Where else.** [[grp.order.well-defined-map.proof-graph-is-single-valued]] defines the induced map without choosing representatives, and [[grp.order.congruence-on-group.proof-set-product-of-cosets]] multiplies cosets without choosing; both avoid the choice, where [[grp.order.well-defined-map.proof-compose-with-a-section]] makes it and checks it.

</details>

## Techniques in this lesson

**[[tech.check-well-definedness]]: take two representatives of one class and show the outputs agree.** The move of the whole lesson. Used in Proof B of [[grp.order.well-defined-map]], in the examples on residues, cosets and conjugacy classes, and in Exercises 1, 2, 5, 6, 7, 8, 9, 10, 12, 17, 18 and 20. In Exercises 8 and 9 the move is the one that the flawed argument leaves out. Where else: the sign of a permutation ([[grp.permutations.sign]]); the transfer ([[grp.extensions.transfer]]); the rank of a free abelian group ([[grp.abelian.rank-well-defined]]).

**[[tech.factor-through-the-quotient]]: define the map on $G$ and check that it is constant on the classes.** Used in Proof A of [[grp.order.canonical-factorisation]], in the proof of [[grp.order.map-between-quotients]], and in Exercises 6, 9, 14 and 15. Exercise 15 shows why the move is always available: the quotient set is characterised by it. Where else: [[grp.homs.quotient-universal-property]], [[grp.homs.first-isomorphism]], [[grp.homs.third-isomorphism]].

**[[tech.fibres-are-cosets]]: for a homomorphism, each non-empty fibre is a coset of the kernel.** Used in the example on squares modulo $7$ and in Exercise 3, where it explains why the fibres of $x \mapsto 2x$ have one size and those of $x \mapsto x^2$ do not. Where else: [[grp.actions.orbit-stabiliser]], [[grp.cosets.product-formula]].

**[[tech.turn-coset-equality-into-membership]]: rewrite $aH = bH$ as $a^{-1}b \in H$.** Used in the proof of [[grp.order.map-between-quotients]], in Proof A of [[grp.order.congruence-on-group]], and in Exercises 7, 10, 12 and 13. Where else: [[grp.cosets.coset]], [[grp.cosets.quotient-group]], [[grp.actions.coset-action]].

**[[tech.bound-the-index-of-an-intersection]]: send a coset of $H \cap K$ to the pair of cosets containing it.** Used in Exercise 14. Where else: [[grp.cosets.poincare]], [[grp.cosets.index-of-intersection]].

**[[tech.count-by-successive-choices]]: choose one piece at a time and multiply.** Used to count transversals, one element from each coset, in the example on $S_3$ and in Exercise 11. Where else: [[grp.linear.order-of-gl]].

**[[tech.take-least-exponent-and-divide]]: take the least positive number with a property and divide by it.** Used in Exercise 19 for the period $p$ of a congruence on $\mathbb{N}$. Where else: [[grp.foundations.subgroups-of-z]], [[grp.foundations.order-of-element]].

**Two moves not in the registry**, both planned for this lesson and proposed for the registry (they are named here in plain text, since they have no registered id yet).

- *Change one argument at a time* (proposed id `tech.change-one-argument-at-a-time`): to show that a function of several arguments respects a relation, change one argument and keep the others fixed, then join the steps by transitivity. Used in [[grp.order.well-defined-operation.proof-change-one-argument-at-a-time]] and in Exercise 4, and implicitly in Exercise 17(a), where $x^k \sim x'^k$ is reached one factor at a time. Where else: the proof that congruence modulo $n$ respects addition, through $a' + b$; the proof that the limit of a product is the product of the limits, through $x y_n$.
- *Define without choosing* (proposed id `tech.define-without-choosing`): define an object from the class itself, or define the map in the direction in which its input is a single element, so that no representative is chosen and nothing has to be checked. Used in [[grp.order.well-defined-map.proof-graph-is-single-valued]], in [[grp.order.canonical-factorisation.proof-send-each-value-to-its-fibre]], in [[grp.order.congruence-on-group.proof-set-product-of-cosets]], in the corrected rule $gH \mapsto Hg^{-1}$ of [[grp.order.false-left-coset-to-right-coset]], and in Exercise 20. Where else: the sign of a permutation through inversions ([[grp.permutations.sign]]); the rank of a free abelian group through $A/2A$ ([[grp.abelian.rank-well-defined]]).

Exercises 4 and 16 use no registered technique; each says so in its solution, with what it uses in its place.

## Connections

- **What this lesson uses.** Equivalence relations, their classes and the partition they give ([[grp.order.equivalence-and-partition]]), the kernel of a map ([[grp.order.kernel-of-a-map]]), and right inverses of surjections ([[grp.order.one-sided-inverses]]). The group-theoretic statements use cosets and normal subgroups ([[grp.cosets.coset]], [[grp.cosets.normal-subgroup]]). Proof B of the theorem on maps on classes uses a transversal, and for an arbitrary set that is the axiom of choice ([[grp.order.choice-formulations]]); Proof A does not.
- **What specialises it.** The theorem on maps on classes, read for a normal subgroup and a homomorphism trivial on it, is the universal property of a quotient group ([[grp.homs.quotient-universal-property]]). The canonical factorisation, read for a homomorphism, is the first isomorphism theorem ([[grp.homs.first-isomorphism]]): the classes of the kernel relation are the cosets of the kernel subgroup. Multiplication of the cosets of a normal subgroup ([[grp.cosets.coset-multiplication-well-defined]]) is the theorem on operations for the relation of [[grp.order.congruence-on-group]], and the map $G/N \to G/M$ of Exercise 14 is the theorem on maps between quotients applied to the identity, which leads to [[grp.homs.third-isomorphism]].
- **What uses it.** The orbit–stabiliser theorem ([[grp.actions.orbit-stabiliser]]) is the canonical factorisation of $g \mapsto g \cdot x$, whose kernel relation is "same left coset of the stabiliser". The partial order induced on the classes of a preorder ([[grp.order.preorder-quotient]]) is a relation that descends to a quotient set, checked in the same way. That every equivalence relation has a transversal is one of the forms of choice in [[grp.order.choice-formulations]].
- **What it is easily confused with.** Well defined against injective ([[grp.order.false-well-defined-so-injective]]); compatible on one side against compatible on both ([[grp.order.false-one-sided-compatibility]]); the order of a coset against the order of a representative ([[grp.order.false-order-of-a-coset]]). The class of the identity of an arbitrary equivalence relation on a group need not be a subgroup ([[grp.order.false-class-of-identity-is-subgroup]]); compatibility is what makes it a normal subgroup.
- **The same false statements elsewhere.** [[grp.order.false-left-coset-to-right-coset]] is [[grp.cosets.false-gh-to-hg-well-defined]] and [[grp.order.false-coset-product-any-subgroup]] is [[grp.cosets.false-quotient-by-any-subgroup]], stated in the cluster on cosets; this lesson gives them as instances of a single criterion.
- **Outside group theory.** Fractions (Exercise 2), residues as roots of unity and the circle as $\mathbb{R}/\mathbb{Z}$ (the example on roots of unity), and dimension and rank (Exercise 20) are the same construction. No further connection was looked for.

## Check record

**Attack, round 1.** The first attack, on 4 December 2026, by a second agent given only the text. It re-derived the proofs and solutions, recomputed the concrete claims with its own script, and raised 17 objections: 1 error, 3 gaps, 7 unclear, 6 nits. Every unit of the lesson was examined: the units named below, and all the others, which the attacker listed as examined and found sound. So every unit is marked `attacked`. The writer checked each objection's mathematics before acting on it, and accepted all 17. None is open and no unit is disputed.

1. **[[grp.order.false-order-of-a-coset]]** (error). "Where the argument fails" said that the least $k \ge 1$ with $g^k \in H$ is defined for every $H$. It is not a function of the coset when $H$ is not normal: in $S_3$ with $H = \lbrace e, (1\,2) \rbrace$, $(1\,3)$ gives $2$ and $(1\,2\,3)$ gives $3$, and the two lie in one coset. Checked and confirmed. *Fixed:* the sentence now says the number is defined for normal $H$, and gives this witness for $H$ not normal. The script asserts the witness.
2. **[[x.grp.order.well-defined-map.09]]** (gap). The example showed that the constructed $\psi$ fails, not that no $\psi$ exists. *Fixed:* the solution now shows that the zero map is the only homomorphism $\mathbb{Z}/2 \to \mathbb{Z}$ and that it sends $1 + 2\mathbb{Z}$ to $0$, which is $\varphi(c)$ for no odd $c$.
3. **[[grp.order.congruence-on-group.proof-set-product-of-cosets]]** (gap). Part 2 did not show that the class of $e$ is $N$, and the proof did not prove the bijection or the identification with $G/N$. *Fixed:* part 2 now ends with the class of $e$, and a closing paragraph proves the bijection and identifies the operation with the set product of cosets, the product of $G/N$.
4. **[[x.grp.order.well-defined-map.19]]** (gap). Counting congruences by pairs $(i, p)$ in (c) needs different pairs to give different relations. *Fixed:* (b) now shows how $(i, p)$ is read off from $\sim_{i,p}$, and that equality is none of them; (c) cites this. The script now asserts, on its truncation, that the sixteen relations with $i \le 3$, $p \le 4$ are distinct.
5. **[[x.grp.order.well-defined-map.10]]** (unclear). The order A, E, D, C, G was also valid, because line D did not depend on line C. Checked and confirmed: D introduced $y^{-1}ny$ for itself. *Fixed:* D now begins "The factor $y^{-1}ny$ in this product", which refers to the product of C, so D must follow C and the order A, E, C, D, G is forced. The solution now gives the dependencies that force it.
6. **[[grp.order.well-defined-map.proof-compose-with-a-section]]**, comparison paragraph (unclear). It said that Proof A generalises where Proof B does not, because a section need not be a homomorphism. That is misleading: $f \circ s$ is $\bar f$ for every section, and the one-line check that $\bar f$ is a homomorphism is the same for both proofs. *Fixed:* the sentence is replaced by that check, with the remark that the section need not be a homomorphism and $\bar f$ does not need it to be.
7. **[[x.grp.order.well-defined-map.04]]**, Where else, and the proposed technique "change one argument at a time" in the section on techniques (unclear). The proof that a product of two normal subgroups is normal distributes conjugation and has no middle term. *Fixed:* in both places that instance is replaced by congruence modulo $n$ respecting addition, through $a' + b$. The instance in `proposals.yaml` is not affected (it does not list that proof).
8. **[[x.grp.order.well-defined-map.01]]**, Where else (unclear). Reducing an exponent modulo an order is not the check that makes the sign well defined. *Fixed:* the clause now says that $(-1)^m$ depends only on $m$ modulo $2$, and that the independence of the parity from the factorisation is a separate check, in [[grp.permutations.sign]].
9. **[[grp.order.eg-powers-of-two-mod-3]]** (unclear). $2^x$ for negative $x$ was not explained, and "Exercise 1 asks when such a rule is a map" overstated. *Fixed:* a parenthesis says that $2$ is a unit modulo $3$, so $2^x$ is read modulo $3$; the last sentence now says that Exercise 1(g) tests three more rules of this kind. The script asserts $2 \cdot 2 \equiv 1 \pmod 3$.
10. **[[x.grp.order.well-defined-map.14]]** and **[[x.grp.order.well-defined-map.13]]** (unclear). The statements cued the method: 14(a) gave the map $g(H \cap K) \mapsto (gH, gK)$, and 13(b) gave the answer "namely the class of $e$". *Fixed:* 14(a) now asks only for the bound on the index, and the map is introduced in the solution; 13(b) no longer names the subgroup.
11. **Check record** (unclear). It said the script asserts the answers to Exercises 8, 9 and 10, whose rule-marked answers are a step and an order, which no script asserts; objection 5 shows the order was in fact not unique. *Fixed:* the script paragraph below now says that for Exercises 8, 9 and 10 the script checks the witnesses only. Those three exercises no longer carry the mark `script`, and the script prints "witnesses only" for them.
12. **[[x.grp.order.well-defined-map.11]]** (nit). The closing argument that a subgroup left transversal is a right transversal counted cosets, which works only for finite index. *Fixed:* the argument now shows $G = TH = HT$ and that $T$ meets each right coset once, for any index.
13. **[[x.grp.order.well-defined-map.12]]**, Where else (nit). Part (a) is a parallel confusion to [[grp.order.false-well-defined-so-injective]], not its opposite. *Fixed:* "a companion to".
14. **[[x.grp.order.well-defined-map.04]]** (nit). "Supply the missing expression" for two blanks. *Fixed:* "Fill in the two blanks".
15. **[[grp.order.eg-class-functions]]** (nit). The check of the conjugation formula left out the points not of the form $\sigma(a_i)$. *Fixed:* the sentence now says both sides fix every other point.
16. **[[grp.order.well-defined-operation]]** (nit). "has inverses" was listed as though it did not presuppose an identity. *Fixed:* the sentence now treats associativity and commutativity, then the identity, then inverses given that identity.
17. **[[x.grp.order.well-defined-map.01]]**, **[[x.grp.order.well-defined-map.02]]**, **[[x.grp.order.well-defined-map.05]]**, **[[x.grp.order.well-defined-map.18]]** (nit). The witnesses asked for are not unique, so a rule cannot mark them as given. *Fixed:* each solution now has a line **Marking.** saying that the verdicts are fixed and any valid witness is accepted; Exercise 18 asks only for the verdicts, and its line says so.

**Units whose text changed after round 1:** [[grp.order.well-defined-operation]], [[grp.order.well-defined-map.proof-compose-with-a-section]] (comparison paragraph), [[grp.order.congruence-on-group.proof-set-product-of-cosets]], [[grp.order.eg-class-functions]], [[grp.order.eg-powers-of-two-mod-3]], [[grp.order.false-order-of-a-coset]], [[x.grp.order.well-defined-map.01]], [[x.grp.order.well-defined-map.02]], [[x.grp.order.well-defined-map.04]], [[x.grp.order.well-defined-map.05]], [[x.grp.order.well-defined-map.09]], [[x.grp.order.well-defined-map.10]], [[x.grp.order.well-defined-map.11]], [[x.grp.order.well-defined-map.12]], [[x.grp.order.well-defined-map.13]], [[x.grp.order.well-defined-map.14]], [[x.grp.order.well-defined-map.18]], [[x.grp.order.well-defined-map.19]]; also the section on techniques and this record. This changed text was attacked in round 2.

**Attack, round 2.** A second attack, on 5 December 2026, by an agent given only the text. It examined the 18 units changed after round 1, which include every unit that had an error or gap, and the section on techniques, relying on [[grp.order.map-between-quotients]] and [[grp.order.congruence-on-group.proof-class-of-the-identity]]. It re-derived the proofs and solutions and recomputed the concrete claims by brute force: the verdicts and witnesses of Exercises 1, 5 and 18; the coset lists in $D_4$ and its 16 transversals, of which 2 are subgroups; $|GL_2(\mathbb{F}_3)| = 48$ and $|SL_2(\mathbb{F}_3)| = 24$; the five conjugacy classes of $S_4$; and the products in $S_3$. It confirmed each fix of round 1 and found no error or gap. It raised 5 objections: 1 unclear, 4 nits. The writer checked each one and accepted all 5. None is open and no unit is disputed. Every unit it examined was already marked `attacked`.

18. **[[x.grp.order.well-defined-map.09]]** (unclear). The solution said that $\varphi(c_{CD}) = \varphi(c_C c_D)$ "holds only if $\varphi$ takes the same value at any two elements of $CD$". As written that is false: for particular cosets it can hold by chance ($C = D = 2\mathbb{Z}$ gives $c_{CD} = 0 = c_C c_D$ with $\varphi$ the identity). Checked and confirmed. *Fixed:* the solution now says that the equation may hold by chance for particular cosets, but holds for every choice of the elements $c_C$ only if $\varphi$ is constant on every coset of $N$, that is $N \subseteq \ker \varphi$, and proves this by taking $C = D = N$, where the equation reads $\varphi(c_N) = \varphi(c_N)^2$ with $c_N$ any element of $N$.
19. **[[grp.order.congruence-on-group.proof-set-product-of-cosets]]** (nit). Part 2 began "The classes of $\sim_N$ are the left cosets of $N$" without saying that $\sim_N$ is an equivalence relation, and *Uses* omitted [[grp.order.well-defined-operation]], which the closing paragraph invokes. *Fixed:* part 2 now first says that $\sim_N$ is an equivalence relation because $N$ is a subgroup ([[grp.order.equivalence-from-subset]]); both units are added to *Uses*.
20. **[[grp.order.well-defined-map.proof-compose-with-a-section]]**, comparison paragraph (nit). "For groups the two proofs give the same thing" holds for any sets, and the hypotheses for the one-line homomorphism check left out $N \subseteq \ker f$, without which $\bar f$ does not exist. Checked and confirmed. *Fixed:* the paragraph now says that $f \circ s = \bar f$ for any sets, by the uniqueness paragraph of Proof B, and that the one line applies when $f$ is a homomorphism constant on the cosets of $N$, that is $N \subseteq \ker f$.
21. **[[x.grp.order.well-defined-map.14]]**, part (b) (nit). The solution used multiplicativity of the index without citing it or listing it among the assumptions. *Fixed:* (b) now cites [[grp.cosets.index-multiplicative]] and notes that $[G : H \cap K]$ is finite by (a); that unit is added to `assumes` with a reason.
22. **[[grp.order.eg-class-functions]]** (nit). The step from "conjugating one cycle relabels its points" to "the cycle type is constant on each conjugacy class" needed that conjugating a product of disjoint cycles gives the product of the conjugated cycles, still disjoint; Exercise 5(b) says so, the example did not. *Fixed:* the example now says it, with the reason: conjugation by $\sigma$ respects products, and $\sigma$, being injective, carries disjoint sets of points to disjoint sets.

**Units whose text changed after round 2:** [[x.grp.order.well-defined-map.09]], [[grp.order.congruence-on-group.proof-set-product-of-cosets]], [[grp.order.well-defined-map.proof-compose-with-a-section]] (comparison paragraph), [[x.grp.order.well-defined-map.14]], [[grp.order.eg-class-functions]]; also the front matter (`assumes`) and this record. These changes have not been attacked again. None of them changes a concrete claim, so the script is unchanged.

**Script.** `checks/well_defined_map.py` (plain Python, about six seconds) asserts every concrete claim of the units marked `script`: the pair (adding residues modulo $6$ for all representatives in a range, and the cosets and products in $S_3$); the examples on residues between moduli, on fractions, on the determinant on $GL_2(\mathbb{F}_3)/SL_2(\mathbb{F}_3)$ and cycle types on $S_4$, on orders in quotients, on squares modulo $7$ and the sign on $S_3$, on the transversals of $\lbrace e, (1\,2) \rbrace$ in $S_3$, and on powers of $2$ modulo $3$; the witnesses of all six false statements, including a search of all group tables of orders $1$ to $5$, which are all commutative, the bijection $gH \mapsto Hg^{-1}$ for every subgroup of $S_3$, $D_4$ and $S_4$, and the least exponents $2$ and $3$ in one coset of $\lbrace e, (1\,2) \rbrace$; and the answers to Exercises 1, 3, 11, 12 and 17 (for 17, every $k$ from $-6$ to $12$ in $S_3$, the table, the homomorphism witnesses, and $S_3 \times C_5$ for $k$ from $0$ to $30$).

For Exercises 8, 9 and 10 the script checks the witnesses and computations only: $[0]_3 = [3]_3$ with $[0]_6 \ne [3]_6$; the choice $\lbrace 0, 1 \rbrace$ in $\mathbb{Z}/2$ and its failure, and that $0$ is the only $u$ in a range with $u + u = 0$; and the products in $S_3$ that show line F false, with $y^{-1}ny \in A_3$. Which step is flawed, and the order of the lines, are not script-checked; the attacker re-derived them.

It also asserts instances only, which do not earn the mark `script`: the theorem on congruences on a group for $S_3$ and $D_4$ (the script lists all $203$ and all $4140$ equivalence relations, and finds that the left compatible ones are exactly the six and ten relations "same left coset of $H$", and those compatible on both sides exactly the ones with $H$ normal; this is also Exercise 13 for those groups); the example on roots of unity for $n = 6$; Exercise 2 on fractions with small numerators and denominators; Exercise 5 on $S_4$ and the one matrix witness; Exercise 6 for $m, n \le 15$, and the count of homomorphisms for $m, n \le 6$ by brute force; Exercise 7 for every subgroup and every element of $S_3$, $D_4$ and $S_4$; Exercise 14 for every pair of subgroups of $S_4$; Exercise 18 on representatives up to $23$; and Exercise 19 for $i \le 3$ and $p \le 4$ on the numbers below $40$, which confirms the listed congruences and that the sixteen relations are distinct, but not that the list is complete.

No unit has been read by a mathematician.
