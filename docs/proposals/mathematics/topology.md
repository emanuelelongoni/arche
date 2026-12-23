# A trellis for topology

**Status: 22 December 2026. A proposal, drafted by an Opus 5.6 subagent. The mathematics is from memory, and the owner has ruled on none of it.** GPT-6.3 Astra gave every bridge and turn a first read on 22 December, and its corrections are made. That read was briefed by the writer, so it is not the independent review, which is still owed. What it says about the library was found by searching the atoms.

## The shape

A topologist spends the day deciding whether two spaces, or two maps, are the same up to some kind of deformation. Sameness is shown by building the deformation. Difference is shown by an invariant, a number or a group that no deformation can change, computed by cutting the space into pieces.

The arrangement follows: **turn a continuous question into a discrete one, and compute the answer by gluing.** The trunk says what spaces, maps and gluing are. Six branches follow. The first stays with general spaces, three build the invariants (loops, holes, spheres), and two use them (smooth manifolds, knots and dimension three).

A tree is natural for the first four branches. After that it misleads, because the last two use all the invariants at once, and because the dimension of a space matters as much as the method. I would draw a trellis: methods grow upwards, dimensions run across, and an inquiry sits where they cross.

## The tree

Italics mark bubbles (level 3); the questions are inquiries (level 2), made of readings (level 1). The marks are those of [the group theory tree](group-theory.md): **Enough** means that a first spine could be written on what the library proves, **Some** that the central theorem is missing or only stated, **Nothing** at most a passing mention. No inquiry in topology is marked **Exists** yet.

### Trunk: spaces, maps, gluing

*Nearness*
- What is left of distance when only the open sets are kept? **Enough**
- What replaces sequences when sequences are not enough? **Enough**

*Making and holding*
- What is a glued space, and what are the continuous maps out of it? **Enough**
- What does compactness let one do? **Enough**
- When is a space in one piece, and when can one walk across it? **Enough**

### Branch 1. Spaces at large

It teaches one to find which hypothesis a theorem really uses.

*Functions on a space*
- When are there enough continuous functions to tell points apart? **Enough**
- When does a topology come from a distance? **Some**: only separability against countable bases
- When do the maps between two spaces form a space? **Enough**

*Size and infinity*
- What can be added to a space to make it compact? **Enough** for one point; nothing on Stone–Čech
- What does completeness force to exist? **Enough**
- What does a space know when all its connected pieces are points? **Some**: clopen sets of a prime spectrum, held in ring theory

### Branch 2. Loops and coverings

It teaches one to unwind a space until a question about it becomes a question about a group.

- What does a loop remember after it is deformed? **Some**: winding is stated, not proved
- Which spaces lie evenly over a given one? **Some**: one threefold covering of the circle, in detail
- How do the loops of the pieces determine the loops of the whole? **Some**: van Kampen's theorem is stated and used, not proved
- Which closed surfaces are there? **Nothing**

### Branch 3. Counting holes

It teaches one to replace a space by linear algebra without losing the question.

*Homology*
- How can algebra count holes? **Some**: chain complexes, held in module theory, with no space attached
- What follows from the bare fact that a sphere cannot be shrunk to a point? (Brouwer's fixed points, invariance of dimension.) **Nothing**
- What does an alternating sum know about a space? (Euler characteristic, Lefschetz.) **Nothing** beyond finite graphs

*Cohomology*
- What is gained by measuring cycles instead of counting them? (The cup product.) **Nothing**
- Why does a closed manifold look the same from both ends of its dimensions? (Poincaré duality.) **Nothing**
- What stops local choices from agreeing everywhere? **Nothing** as cohomology; partitions of unity are there

### Branch 4. Homotopy

It teaches one to treat maps up to deformation as the primary objects.

*Maps up to deformation*
- When are two spaces the same up to deformation? **Some**: the homotopy category, but no cell complexes
- Why do higher loops commute? **Enough**
- What do maps between spheres count? (Degree, the Hopf map, suspension.) **Nothing**

*Fibres and universal spaces*
- How does a map come apart into a base and a fibre? **Nothing**
- When is a question about a space answered by maps into one fixed space? **Some**: only for open sets
- What remains after suspending for ever? (Stable homotopy.) **Nothing**

### Branch 5. Smooth manifolds

It teaches one to put things in general position and then let calculus count.

*General position*
- How often must two things meet? (Transversality, intersection numbers.) **Nothing**
- Can every manifold be placed in a Euclidean space? **Nothing**: the definition of a manifold is held in category theory
- What do the critical points of a function say about its domain? (Morse theory.) **Nothing**

*Calculus and shape*
- What can integrals of differential forms detect? **Nothing**
- How twisted can a family of vector spaces be? (Bundles, characteristic classes.) **Nothing**
- When are two manifolds the same, and does smoothness matter? **Nothing**

### Branch 6. Knots and dimension three

It teaches one to study a space by what can be cut out of it.

- How does one prove that a knot cannot be undone? **Nothing**
- What does the space around a knot know about the knot? **Some**: the trefoil group, held in group theory
- What does a polynomial attached to a knot detect? **Nothing**
- Along which surfaces does a three-dimensional space come apart? **Nothing**
- What are the symmetries of a surface, up to deformation? (Mapping classes, braids.) **Nothing**

## Turning it

**By dimension.** Turn the trellis on its side. Surfaces, coverings, curvature and mapping classes come together in dimension two; knots and surgery in dimension three. Dimension four stands alone. The turn is real, though Archē could only quote the theorem: $\mathbb{R}^n$ has exactly one smooth structure up to diffeomorphism when $n \neq 4$, and uncountably many when $n = 4$.

**By maps in against maps out.** Probe a space by mapping spheres into it, or by mapping it into a fixed target. The Sierpiński space, now in the trunk, moves next to cohomology. Open subsets of $X$ correspond to maps from $X$ to the Sierpiński space. For a CW complex $X$, an abelian group $G$ and $n \geq 1$, elements of $H^n(X; G)$ correspond to homotopy classes of maps from $X$ to the Eilenberg–MacLane space $K(G, n)$.

**By inside against outside.** Knots move next to duality. If $K$ is a compact, locally contractible, nonempty, proper subset of $S^n$, then $\tilde H_i(S^n \setminus K) \cong \tilde H^{n-i-1}(K)$ (Alexander duality). So every tame knot has a complement with the homology of a circle. Ordinary homology of the complement cannot distinguish knots, and the knot group often can.

**By local against global.** Partitions of unity, van Kampen's theorem and cohomology meet. De Rham's theorem shows the turn: closed forms modulo exact forms, on a smooth manifold, compute its real cohomology. In positive degrees every closed form is locally exact, so cohomology measures the obstruction to a global primitive.

## Bridges

| Inquiry here | Field there | What is there | Kind | The mathematics that carries it |
|---| --- |---| --- |---|
| Which spaces lie evenly over a given one? | group-theory | What does a group look like through its action on the cosets of a subgroup? | dictionary | For $X$ connected, locally path connected and semilocally simply connected, coverings of $X$ are equivalent to sets with an action of $\pi_1(X)$, and connected coverings to transitive actions. |
| Which spaces lie evenly over a given one? | fields-and-galois | Why is every finite group the group of an extension of $\mathbb{C}(t)$? | dual | For a compact connected Riemann surface $X$, connected finite branched coverings of $X$ correspond, with arrows reversed, to finite extensions of its field of meromorphic functions. |
| Which spaces lie evenly over a given one? | group-theory | Why is every subgroup of a free group free? | same proof | A covering of a graph is a graph, and the fundamental group of a connected graph is free; the library's proof by a free action on a tree is this one seen from the universal covering. |
| How do the loops of the pieces determine the loops of the whole? | category-theory | How are objects glued along a common part? | uses | For two open sets covering $X$, the fundamental groupoid of $X$ is the pushout of those of the pieces over that of the overlap. |
| What does the space around a knot know about the knot? | group-theory | Homomorphisms onto $S_3$ | same theorem | Nontrivial colourings of a knot diagram in three colours correspond to homomorphisms of the knot group onto $S_3$ that send meridians to transpositions. |
| What is left of distance when only the open sets are kept? | category-theory | Is an object anything more than the arrows into it? | is a case of | The functor sending a space to its set of open subsets is represented by the Sierpiński space. |
| What does compactness let one do? | logic-and-set-theory | What does the finiteness of proofs force on infinite structures? | is a case of | Truth assignments form the compact space $\{0,1\}^P$, and each formula defines a closed subset, so finite satisfiability gives satisfiability. |
| What does a space know when all its connected pieces are points? | ring-theory | When does a ring come apart as a product, and how can one tell from inside? | dual | Stone duality: Boolean rings are dual to totally disconnected compact Hausdorff spaces, and a ring is recovered as the clopen sets of its spectrum. |
| How can algebra count holes? | linear-algebra | What is left of a map when both bases may be chosen? | uses | Over a field, the dimension of $H_n$ is $\dim C_n - \operatorname{rank} \partial_n - \operatorname{rank} \partial_{n+1}$ when the chain spaces are finite-dimensional. |
| When is a question about a space answered by maps into one fixed space? | group-theory | What does a choice of representatives leave behind when it is not a homomorphism? | same theorem | For trivial coefficients $A$, $H^n(G; A) \cong H^n(K(G,1); A)$, so central extensions of $G$ by $A$ are classified by $H^2$ of a space. |
| What does an alternating sum know about a space? | geometry | What does the total curvature know? | same theorem | Gauss–Bonnet: on a closed Riemannian surface the integral of the curvature is $2\pi\chi$. |
| What does an alternating sum know about a space? | combinatorics | How can a sum over an order be undone? | same theorem | Philip Hall: for $x < y$ in a finite poset, $\mu(x, y)$ is the reduced Euler characteristic of the order complex of the open interval. |
| How twisted can a family of vector spaces be? | ring-theory | When is a projective module free, and what does $K_0$ see of the difference? | dictionary | Serre–Swan: over a compact Hausdorff $X$, real vector bundles are equivalent to finitely generated projective modules over $C(X, \mathbb{R})$. |

**False friends.** "Eckmann–Hilton duality" between homotopy and cohomology is a guide to guessing, not a theorem that turns one proof into the other. The Eckmann–Hilton *argument*, which the library has, is something else. Prime knots and prime numbers both give unique factorisation, but the proofs share nothing.

## What is there now

There are 581 atoms with the prefix `top.`, in 20 clusters, among them 230 statements, 52 definitions and 173 proofs, and 66 exercises with solutions. The strengths are product and quotient topologies, compactness, separation, Urysohn's lemma, nets and filters, one-point compactification, the compact-open topology, local connectedness and Baire's theorem. The frozen graph adds twelve nodes on metric spaces and norms.

No topology atom has a title or a summary, and many speak in images the vision has since ruled out (lamps, dials), so statements need rewriting before a page can open from them. Of the 230 statements, 58 have no proof atom. Many are background, but they include path lifting, $\pi_1(S^1) \cong \mathbb{Z}$ and van Kampen's theorem. No topology atom mentions homology, manifolds, knots, Brouwer or Tychonoff. "Tietze" occurs in the library only for moves on group presentations.

My marks rest on the openings of all definitions and statements under `top.`, on word searches through all 23,451 atoms, and on about thirty atoms opened. I did not check proofs.

## An order of growth

1. **What does a loop remember after it is deformed?** The circle is there, and its loops act on fibres as a group acts on cosets, which existing readings teach. Missing: proofs of path and homotopy lifting and of winding; change of base point; Brouwer's theorem for the disc.
2. **Which spaces lie evenly over a given one?** It turns the inquiry on coset actions into geometry. Missing: a definition of coverings in general; the lifting criterion; the universal covering; the classification; deck transformations.
3. **How do the loops of the pieces determine the loops of the whole?** Free products and pushouts of groups are ready. Missing: a proof of the theorem; the effect of attaching a disc; every group is a fundamental group.
4. **What does compactness let one do?** The most complete part of the trunk, and it feeds logic and analysis. Missing: ultrafilters and Tychonoff's theorem; the Lebesgue number, which item 1 also needs.
5. **How can algebra count holes?** It opens branch 3 and gives the module atoms a subject. Missing: simplicial and singular chains; homotopy invariance for spaces; excision; Mayer–Vietoris; the homology of spheres.
6. **What follows from the bare fact that a sphere cannot be shrunk to a point?** The reward for item 5. Missing: Brouwer in all dimensions; invariance of dimension; the Jordan curve theorem; Borsuk–Ulam.
7. **Which closed surfaces are there?** First crossing of the trellis. Missing: triangulated surfaces, polygon words, the classification. That every surface can be triangulated would be quoted.
8. **How does one prove that a knot cannot be undone?** It opens branch 6 cheaply through colourings and $S_3$. Missing: diagrams; Reidemeister's theorem, quoted at first; the knot group from a diagram.
9. **How often must two things meet?** It opens branch 5, once there is calculus in several variables. Missing: Sard's theorem, transversality, degree.

## What I am unsure of

1. **Whether general topology is a branch or only trunk.** Most topologists use it and few study it. I kept a branch because the library is strongest there, and analysis and logic lean on it.
2. **Where smooth manifolds live.** I placed manifolds, forms and bundles here, and everything that needs a metric in geometry. The line is a convention.
3. **How much may be quoted.** Classification in dimensions three and four, stable homotopy and exotic spheres are far beyond proof here.
4. **Whether to repair or rewrite the old atoms.** Their mathematics looks usable, but the voice contradicts the vision.
