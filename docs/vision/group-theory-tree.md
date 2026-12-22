# A tree for group theory

**Status: 22 December 2026. A proposal, drafted by an Opus 5.6 subagent and edited by Opus 5.6. Nobody has reviewed the mathematics independently, and the owner has ruled on none of it.** It answers the owner's request to think about how group theory should grow "to form an actual tree, which contains what a group theorist knows about group theory". What it says about the library was found by searching the atoms; what it says about group theory at large is from memory.

## The shape

A group theorist rarely looks at a group directly. They let it act on something and read the group off the action. What they choose (a finite set, the group itself, a vector space, a tree, a metric space) decides what they can see. I propose to build the tree on that fact.

The **trunk** holds what every branch uses: a group acts, a group can be divided by a normal subgroup, and what was divided may or may not go back together. The five inquiries that exist are all trunk. This is why the present picture looks like a bush.

Eight **branches** leave the trunk. Seven are ways of looking at a group: as permutations, one prime at a time, as matrices with a geometry, through linear representations, through words and relations, as a space seen from far off, and through its finite and continuous shadows. The eighth, the finite simple groups, is a place where the first four meet. Below ground are the **roots**, the places groups come from: equations, loops in a space, patterns and solids. These belong half to other trees.

A lesson (level 1) is the smallest thing one can open. A leaf of the tree is an inquiry (level 2), a bubble is a group of inquiries on one matter (level 3), and a branch carries two or three bubbles. The headings in italics below are bubbles, and the questions under them are inquiries. Every leaf has one home, and its other connections are drawn as threads.

## The tree

The marks come from reading the identifiers of all 2,283 definitions and statements about groups, searching the full text for what seemed absent, and opening about fifty atoms where a mark was in doubt. I did not read whole proofs.

- **Exists**: lessons are written, though not all that were planned.
- **Enough**: a first spine of lessons could be written on mathematics that the library states and proves.
- **Some**: useful statements exist, but the central theorem or idea is missing or only quoted.
- **Nothing**: at most a passing mention or an isolated example.

### Trunk: acting, dividing, reassembling

*What an action counts*
- Why is something counted the same number of times over every point? **Exists**
- When, and why, does a number prove that a thing is there? **Exists**
- What does a group look like through its action on the cosets of a subgroup? **Exists**

*Taking apart and putting back*
- When can the fibres themselves be multiplied, so that they form a group? **Exists**
- When is there a subgroup that is a copy of the quotient? **Exists**
- What does a choice of representatives leave behind when it is not a homomorphism? **Enough**
- What is left when a group has been taken apart as far as it will go? **Enough**

*When everything commutes*
- What is an abelian group made of, and where does the description stop? **Enough**
- What do its maps to the circle know about an abelian group? **Enough**, for finite groups

### Branch 1. Groups as permutations

It teaches one to ask how tightly the points are held together, and to treat a subgroup and an action as one thing.

*Holding together*
- When can the points be divided into blocks that the group respects? **Enough**
- What are the actions without blocks made of? (The O'Nan–Scott theorem.) **Some**

*Moving many points at once*
- How many points can a group send wherever it likes? **Some**
- Which configurations are so symmetrical that they produce a group? (Steiner systems, the Golay code, the Mathieu groups.) **Some**: only the Fano plane and the Hamming code

*All permutations*
- What does the shape of a permutation decide? **Enough**
- How can a machine know a huge group from two permutations? **Some**

### Branch 2. One prime at a time

It teaches that a finite group has a local life at each prime, and that the difficulty lies in how the primes fit together.

*Nearly commuting*
- How far is a group from commuting, and how is the distance measured? **Enough**
- What does linear algebra see of a group of prime power order? **Enough**
- Can the groups of prime power order be sorted at all? **Some**

*Soluble groups*
- For which sets of primes does a group have a subgroup of exactly that part of its order? **Enough**
- What controls a soluble group from within? (The Fitting subgroup, Carter subgroups, formations.) **Some**

*From the prime to the whole*
- How much of a finite group can be read off at one prime? **Enough**
- Can the pattern of conjugacy at a prime be studied without the group? (Fusion systems.) **Nothing**

### Branch 3. Matrices, mirrors and geometries

It teaches that a group of matrices is best understood through the lines, flags and mirrors it moves. It leans on linear algebra and fields, and later on algebraic geometry and calculus.

*Lines and flags*
- What does a group of matrices do to projective space? **Enough**
- How do flags organise all invertible matrices? **Enough**

*Mirrors*
- What does a group generated by mirrors remember of its mirrors? **Some**
- What is the geometry of which a group with a Bruhat decomposition is the shadow? (Buildings.) **Nothing** beyond the general linear group

*Smooth and algebraic groups*
- How much of a smooth group is visible at the identity? **Nothing**
- What do polynomial equations force on a group they define? **Nothing**
- How can one recipe give a group over every field? (Groups of Lie type.) **Nothing** beyond matrices

### Branch 4. The finite simple groups

It teaches how a classification is approached and how it is used. It draws on branches 1, 2, 3 and 5.

*Seeing simplicity*
- How does one show that no normal subgroup is hidden? **Enough**
- How does an order betray that a group is not simple? **Enough**

*The list*
- What are the finite simple groups, and why those? **Nothing**: the library never states the classification
- What do the centralisers of involutions know about a simple group? **Nothing**
- What can be proved once the list is known? **Nothing**

### Branch 5. Groups made linear

It teaches that numbers obtained from a group's actions on vector spaces prove theorems about its subgroups. It leans on linear algebra, on semisimple rings, and on algebraic integers.

*Pieces and traces*
- When does a linear action fall into pieces? **Enough**
- Why does the trace remember the whole representation? **Some**

*Up and down*
- How do the representations of a subgroup produce those of the group? **Nothing**
- What do characters prove about groups that counting does not? **Some**: Burnside's theorem on orders $p^aq^b$ is stated, not proved

*Beyond the easy case*
- What goes wrong when the characteristic divides the order? **Some**
- What do the representations of the symmetric groups count? **Nothing**

### Branch 6. Groups given by words

It teaches that generators and relations may tell one almost nothing about a group, and that a graph or a tree makes words manageable.

*Freedom*
- Why is every subgroup of a free group free? **Enough**
- What can a finite graph say about a subgroup of a free group? **Enough**

*Relations*
- What does a list of relations know about its group? **Enough**
- What can no procedure decide about a presentation? **Some**: the problems are defined, no theorem is proved
- When do bounds on the orders of elements make a group finite? **Some**: the great theorems are quoted
- What if the relations barely overlap? (Small cancellation.) **Nothing**

*Trees*
- What does a group look like from the tree it acts on? (Amalgams, HNN extensions, Bass–Serre theory.) **Some**

### Branch 7. Groups as spaces

It teaches one to stand so far away that finite differences vanish, and to ask what remains. It leans on metric geometry, topology and some analysis.

*The view from far off*
- What does a group look like from far away? **Some**: only word length on a Cayley graph
- How fast can a group grow? **Nothing**
- What can be seen at infinity? (Ends and boundaries.) **Nothing**

*Curvature*
- What does negative curvature force on a group? **Nothing**
- What survives when the curvature is only not positive? **Nothing**

*Averaging and rigidity*
- Which infinite groups can be averaged over? (Amenability.) **Some**: free groups of rotations and ping-pong, but not the idea itself
- Which groups cannot almost fix a vector without fixing one? (Property (T).) **Nothing**

### Branch 8. Finite and continuous shadows

It teaches one to study an infinite group by approximation, or by placing it inside a group with a topology. It leans on topology and number theory.

*Finite shadows*
- How much of an infinite group can its finite quotients see? **Some**
- What do all the finite quotients make when taken together? (Profinite groups.) **Nothing** among the group atoms; field theory has examples
- When is a limit of $p$-groups a smooth object over the $p$-adic numbers? **Nothing**

*Integer points*
- What does a group of integer matrices inherit from the real matrices around it? **Some**: only $2 \times 2$ matrices

*Continuity*
- What does a topology add to a group? **Some**: the definition and two examples, held in topology

### Roots: where groups come from

- What does an equation's group know about its roots? **Some**, held in field theory
- What do the loops in a space know about it? **Some**, mostly held in topology
- Which groups can be the symmetries of a pattern or a solid? **Some**: the plane case and the regular solids, but not the list of finite rotation groups of space, nor any crystallographic group

Physics enters here and at smooth groups, combinatorics at branches 1 and 5. Neither needs its own branch.

### Techniques: the grain of the wood

A technique is worth having because it crosses branches, so it should not be one. I would show it as grain in the wood: choose one, and every lesson that uses it lights up. Five run furthest.

- **Average over the group.** Counting orbits, splitting a coprime extension and splitting a representation are one move. Amenability asks which infinite groups still allow it.
- **Find a fixed point.** Cauchy and Sylow, the centre of a $p$-group, finite groups acting on trees, property (T).
- **Measure the failure.** A section that is not a homomorphism, a cocycle, a commutator.
- **Reduce to a smallest counterexample.** Much of branches 2 and 4.
- **Separate by regions.** Ping-pong, in branches 6, 7 and 8.

Each could later have an inquiry of its own, whose lessons sit on different branches and whose subject is the sameness of the argument. The library has 279 techniques, but only 201 of its 8,938 group atoms name the techniques they use. The threads would look thin today.

## What is there now

The library has 8,938 atoms on groups and 3,931 exercises on them, with solutions. All of it is in draft. "Statements" counts definitions and statements; some facts are filed more than once, so the numbers flatter slightly.

| Region | Statements | Examples | Honest state |
|---|---:|---:|---|
| First notions, cosets, homomorphisms, order | 561 | 287 | Very deep, with much repetition. |
| Actions, counting, Sylow | 234 | 83 | Deep, with several proofs of the main theorems. |
| Products, extensions, second cohomology | 206 | 100 | Deep. Extensions are proved as far as $H^2$ of cyclic groups. No $H^3$ and no Schur multiplier. |
| Series and decomposition | 125 | 67 | Deep: Jordan–Hölder and Krull–Remak–Schmidt, also with operators. |
| Abelian groups | 109 | 36 | Deep, including divisible groups and finite duality. |
| Permutations | 117 | 58 | Strong on symmetric and alternating groups. Primitivity is filed with matrices. No O'Nan–Scott, no Mathieu groups. |
| $p$-groups and nilpotent groups | 224 | 103 | Deep through extraspecial groups. Little on classification at large. |
| Soluble groups | 79 | 31 | Hall's theorems and Schur–Zassenhaus are proved. No theorem that the Fitting subgroup contains its centraliser. |
| Transfer and fusion | 24 | 4 | Small and good: the focal subgroup and Burnside's normal complement theorem are proved. |
| Matrix groups | 153 | 63 | Deep for general linear and projective groups. Other classical families hardly appear; no reflection, algebraic or Lie groups. |
| Named groups and small orders | 239 | 79 | Very full, and the main cause of the bushy look. |
| Free groups, graphs, free products | 125 | 73 | Deep, and ready for use. |
| Presentations and word problems | 59 | 11 | Good on examples. The Burnside results are quoted. |
| Representations and characters | 28 | 4 | A beginning: Maschke, Schur and row orthogonality are proved. Column orthogonality, the count of irreducibles and the degree theorems are only stated. |
| Classification of finite simple groups | 0 | 0 | Absent. The simple orders up to 200 are treated. |
| Geometric group theory | 0 | 0 | Absent, apart from Cayley graphs and ping-pong. |
| Profinite, $p$-adic and arithmetic groups | 0 | 0 | Absent, apart from residual finiteness of free groups and $SL_2(\mathbb{Z})$. |

A search of every group atom finds no occurrence of "quasi-isometry", "amenable", "profinite", "Coxeter" or "Lie group". Fewer than a thousand atoms on groups carry a title and a one-line summary, and most of these belong to the trunk. A lesson may tell a statement in its own words, but the page that opens from it still needs both, so even an "enough" leaf needs editing. The five existing maps plan 54 lessons, of which 32 are written. Several unwritten tangents (blocks, simple groups, free quotients, the defect of a section) are buds of the branches above.

## An order of growth

The rule is to open a new branch whenever possible, to prefer leaves that need few new atoms at first, and to write nothing more on groups of small order. "Missing" means that I found no such statement by searching. After three inquiries there is a trunk with two branches. After ten every branch has a leaf.

1. **Why is every subgroup of a free group free?** (Branch 6.) Nothing essential is missing: the proof by a free action on a tree is there, as are coset graphs and the index formula.
2. **How does one show that no normal subgroup is hidden?** (Branch 4, resting on 1 and 3.) Alternating groups by shrinking the support, projective groups by primitivity. Missing: a primitive group containing a 3-cycle contains the alternating group; the classification, stated carefully as a quoted theorem.
3. **What does a choice of representatives leave behind?** (Trunk.) It starts the cohomological thread. Missing for a full account: the obstruction in $H^3$ when the kernel is not abelian; the Schur multiplier and the largest central extension of a perfect group.
4. **How much of a finite group can be read off at one prime?** (Branch 2.) Missing: Alperin's fusion theorem; Frobenius's criterion for a normal $p$-complement; Grün's first theorem.
5. **What does a group look like from the tree it acts on?** (Branch 6.) The branch now has two leaves in two bubbles, so it begins to look like a branch. Missing: amalgams and their normal form; HNN extensions and Britton's lemma; an action with one edge as quotient is an amalgam; a finite group acting on a tree fixes a vertex or inverts an edge; the structure theorem; Kurosh's subgroup theorem; $SL_2(\mathbb{Z})$ as an amalgam of $C_4$ and $C_6$ over $C_2$.
6. **Why does the trace remember the whole representation?** (Branch 5, opening with Maschke.) Missing: the decomposition of the regular representation; proofs that irreducibles are as many as classes and that the squares of the degrees sum to the order; column orthogonality; degrees divide the order. Induction, Frobenius reciprocity and the $p^aq^b$ theorem should follow at once, since the library already leans on that theorem.
7. **What does a group look like from far away?** (Branch 7.) Missing: changing a finite generating set changes word length by a bounded factor; quasi-isometry; a finite-index subgroup of a finitely generated group is quasi-isometric to the whole; the Švarc–Milnor lemma; growth type and its invariance; growth of $\mathbb{Z}^n$, the Heisenberg group and free groups; Gromov's theorem on polynomial growth, quoted.
8. **What does a group generated by mirrors remember of its mirrors?** (Branch 3.) Missing: finite reflection groups and roots; simple reflections generate; length counts the mirrors crossed; the exchange condition; Coxeter groups and their faithful linear action; the list of finite ones. The symmetric groups already supply the first example.
9. **How much of an infinite group can its finite quotients see?** (Branch 8.) Missing: $SL_n(\mathbb{Z})$ is residually finite; so is every finitely generated linear group (Mal'cev); a finitely presented residually finite group has solvable word problem; a finitely generated group that is not residually finite; the profinite completion.
10. **When can the points be divided into blocks that the group respects?** (Branch 1.) It comes last because the second inquiry already half opens this branch. Missing: an action with blocks embeds in a wreath product; a primitive soluble group acts on an affine space, so its degree is a prime power (at present only in exercises).

## What I am unsure of

1. **Whether a branch is a level of its own.** With leaves at level 2 and bubbles at level 3, a small tree is level 4. A tree with real branches could make the branch level 4 and the tree level 5, with a page of its own for each branch. Or a branch may be only an arrangement of bubbles that nobody writes. I lean towards the first.
2. **Whether the simple groups are a branch or a crown.** They depend on four others. I made them a branch so that they are seen early.
3. **How far to go on quoted theorems.** The classification, Gromov's theorem and the Burnside results cannot soon be proved here. I would allow an inquiry to rest on a quoted theorem if it is labelled as such and the inquiry is about its use. The present proof rules may not permit this.
4. **Where shared leaves live.** Smooth groups, algebraic groups, Galois groups and loops could each belong to another tree. I placed the first two here and the last two at the roots.
5. **Whether to open branches or finish the trunk.** Twenty-two planned trunk lessons are unwritten, and most branch atoms lack titles and summaries. I put the first branches ahead of the remaining trunk lessons, because the shape cannot be judged until something has left the trunk.
