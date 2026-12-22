# A tree for group theory

**Status: 22 December 2026. A proposal, drafted by an Opus 5.6 subagent and edited by Opus 5.6. Nobody has reviewed the mathematics independently, and the owner has ruled on none of it.** GPT-6.3 Astra gave every bridge and turn a first read on 22 December, and its corrections are made. That read was briefed by the writer, so it is not the independent review, which is still owed. It answers the owner's request to think about how group theory should grow "to form an actual tree, which contains what a group theorist knows about group theory". What it says about the library was found by searching the atoms; what it says about group theory at large is from memory. The sections "Turning it" and "Bridges" were added by Opus 5.6 the same day.

## The shape

A group theorist rarely looks at a group directly. They let it act on something and read the group off the action. What they choose (a finite set, the group itself, a vector space, a tree, a metric space) decides what they can see. I propose to build the tree on that fact.

The **trunk** holds what every branch uses: a group acts, a group can be divided by a normal subgroup, and what was divided may or may not go back together. The five inquiries that exist are all trunk. This is why the present picture looks like a bush.

Eight **branches** leave the trunk. Seven are ways of looking at a group: as permutations, one prime at a time, as matrices with a geometry, through linear representations, through words and relations, as a space seen from far off, and through its finite and continuous shadows. The eighth, the finite simple groups, is a place where the first four meet. Below ground are the **roots**, the places groups come from: equations, loops in a space, patterns and solids. These belong half to other trees.

A reading (level 1) is the smallest thing one can open. A leaf of the tree is an inquiry (level 2), a bubble is a group of inquiries on one matter (level 3), and a branch carries two or three bubbles. The headings in italics below are bubbles, and the questions under them are inquiries. Every leaf has one home, and its other connections are drawn as threads.

## The tree

The marks come from reading the identifiers of all 2,283 definitions and statements about groups, searching the full text for what seemed absent, and opening about fifty atoms where a mark was in doubt. I did not read whole proofs.

- **Exists**: readings are written, though not all that were planned.
- **Enough**: a first spine of readings could be written on mathematics that the library states and proves.
- **Some**: useful statements exist, but the central theorem or idea is missing or only quoted.
- **Nothing**: at most a passing mention or an isolated example.

### Trunk: acting, dividing, reassembling

*What an action counts*
- Why is something counted the same number of times over every point? **Exists**
- When, and why, does a number prove that a thing is there? **Exists**
- What does a group look like through its action on the cosets of a subgroup? **Exists**

*Taking apart and putting back*
- When can the fibres themselves be multiplied, so that they form a group? **Exists**
- When does a subgroup map isomorphically onto the quotient? **Exists**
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

A technique is worth having because it crosses branches, so it should not be one. I would show it as grain in the wood: choose one, and every reading that uses it lights up. Five run furthest.

- **Average over the group.** Counting orbits, splitting a coprime extension and splitting a representation are one move. Amenability asks which infinite groups still allow it.
- **Find a fixed point.** Cauchy and Sylow, the centre of a $p$-group, finite groups acting on trees, property (T).
- **Measure the failure.** A section that is not a homomorphism, a cocycle, a commutator.
- **Reduce to a smallest counterexample.** Much of branches 2 and 4.
- **Separate by regions.** Ping-pong, in branches 6, 7 and 8.

Each could later have an inquiry of its own, whose readings sit on different branches and whose subject is the sameness of the argument. The library has 279 techniques, but only 201 of its 8,938 group atoms name the techniques they use. The threads would look thin today.

## Turning it

The same mathematics, seen from another side. Each turn brings together things that stand far apart on the tree.

**From subgroups to actions.** A subgroup $H$ is a transitive action with a chosen point, and conjugate subgroups are the same action with another point chosen. Maximal subgroups become primitive actions, a normal subgroup becomes an action in which all points have the same stabiliser, and a chain of subgroups becomes blocks within blocks. The turn is real because it carries maps as well: the equivariant maps from $G/H$ to $G/K$ correspond to the cosets $gK$ with $g^{-1}Hg \le K$, so the symmetries of the action on $G/H$ form the group $N_G(H)/H$.

**From groups to spaces.** Every group is the fundamental group of a space whose universal covering is contractible, and that space is determined up to homotopy. Subgroups become coverings, a presentation becomes a complex of dimension two, to which cells of higher dimension may have to be added, and free groups become graphs. The gain is dimension: a group with an element of finite order greater than one has no such space of finite dimension.

**From elements to characters.** For a finite abelian group the turn is a perfect symmetry. The dual of the dual is the group, and subgroups change places with quotients. For a finite group in general it becomes the character table, whose rows are the irreducible characters and whose columns are the conjugacy classes. There are equally many of both, though in general no natural matching between them. The table knows all the normal subgroups. It does not know the group: the dihedral and the quaternion group of order 8 have the same one.

**From the whole to one prime.** Fix a prime, and arrange everything by the $p$-subgroups and their normalisers. The soluble groups, the simple groups and the transfer, which stand on different branches, come side by side. Frobenius's theorem shows what can be seen from here: a finite group has a normal $p$-complement exactly when $N_G(P)/C_G(P)$ is a $p$-group for every non-trivial $p$-subgroup $P$.

## Bridges

| Inquiry here | Field there | What is there | Kind | The mathematics that carries it |
|---| --- |---| --- |---|
| Why is something counted the same number of times over every point? | linear-algebra | What does elimination decide? | same proof | The non-empty fibres of a homomorphism are translates of its kernel, whether the map is of groups or of vector spaces. |
| When can the fibres themselves be multiplied? | ring-theory | When an equation is imposed on a ring, which universal solution does it have, and what survives of the old ring? | same proof | Multiplication of cosets of an additive subgroup of a ring is well defined exactly when the subgroup is a two-sided ideal. |
| When can the fibres themselves be multiplied? | category-theory | When is a map a quotient followed by an inclusion? | is a case of | $G/N$ is the coequaliser of the inclusion of $N$ and the trivial map. |
| What is an abelian group made of? | ring-theory | What does linear algebra become when division is not allowed? | is a case of | Abelian groups are the modules over $\mathbb{Z}$, and the structure theorem for finitely generated modules holds over every principal ideal domain. |
| What is an abelian group made of? | linear-algebra | When are two operators the same up to a change of basis? | same theorem | A linear operator on a finite-dimensional space over $k$ is a finitely generated torsion module over $k[x]$; the structure theorem gives its rational canonical form. |
| What do its maps to the circle know about an abelian group? | analysis | Of which pure waves is a function made? | same theorem | The characters of a compact abelian group form an orthonormal basis of its square-integrable functions; finite groups and the circle are two cases. |
| When does a subgroup map isomorphically onto the quotient? | other-algebra | In how many ways can two modules be stuck together? | dictionary | For an abelian kernel $A$ with a given action of $Q$, extensions of $Q$ by $A$ are classified by $H^2(Q,A)$, and the complements in the split one, up to conjugacy, by $H^1(Q,A)$. Here $H^2(Q,A)=\operatorname{Ext}^2_{\mathbb{Z}[Q]}(\mathbb{Z},A)$. |
| When does a linear action fall into pieces? | ring-theory | When does every module fall into simple ones? | is a case of | For a finite group $G$ and a field $k$, the ring $kG$ is semisimple exactly when the characteristic of $k$ does not divide the order of $G$. |
| What does an equation's group know about its roots? | fields-and-galois | Which equations can be solved by radicals? | uses | Over a field of characteristic zero, a polynomial is solvable by radicals exactly when its Galois group is soluble. |
| When can the points be divided into blocks that the group respects? | fields-and-galois | How do the fields in between match the subgroups? | dictionary | For an irreducible separable polynomial over $K$ with a root $a$, the fields between $K$ and $K(a)$ correspond to the block systems of the Galois group on the roots. |
| Why is every subgroup of a free group free? | topology | Which spaces lie evenly over a given one? | dictionary | The connected coverings with a base point of a connected graph with a base point correspond to the subgroups of its fundamental group, and a covering of a graph is a graph. |
| What can no procedure decide about a presentation? | logic-and-set-theory | Which ordinary mathematical questions admit no procedure? | uses | A finitely generated group embeds in a finitely presented one exactly when it can be presented by a computably enumerable set of relations (Higman). |
| How do flags organise all invertible matrices? | geometry | What space do all the lines form? | same theorem | The decomposition of $GL_n(\mathbb{C})$ into double cosets of the upper triangular matrices is the decomposition of the flag variety into Schubert cells. |
| What does a group generated by mirrors remember of its mirrors? | geometry | Which triangles tile which surface? | uses | A triangle with angles $\pi/p$, $\pi/q$, $\pi/r$, for integers $p,q,r \ge 2$, tiles its geometry by reflections in its sides. |
| How much of a smooth group is visible at the identity? | other-algebra | What does the bracket remember of a product? | dictionary | Simply connected real Lie groups and finite-dimensional real Lie algebras form equivalent categories. |
| Which infinite groups can be averaged over? | probability | How fast does the chance of return decay? | dictionary | A finitely generated group is amenable exactly when, on its Cayley graph for a finite symmetric generating set, the probability that the simple random walk is back after $2n$ steps does not decay exponentially in $n$ (Kesten). |
| What do the representations of the symmetric groups count? | combinatorics | Why do pairs of standard tableaux count permutations? | same theorem | The degree of the representation of a partition is its number of standard tableaux; the Robinson–Schensted correspondence proves that the squares add up to $n!$. |
| What does a group of integer matrices inherit from the real matrices around it? | number-theory | Which numbers does a binary quadratic form represent? | uses | $SL_2(\mathbb{Z})$ acts on the primitive positive definite forms of a given negative discriminant with finitely many orbits, and these correspond to classes of ideals in a quadratic order. |

A false friend: composition factors look like prime factors, and the Jordan–Hölder theorem does say that they are determined. But they do not determine the group, and nothing in arithmetic corresponds to the extensions that have to be known as well.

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
| Representations and characters | 28 | 4 | A beginning: Maschke, Schur and row orthogonality are proved. So is the sum of the squares of the degrees. That irreducibles are as many as classes, and that columns are orthogonal, is proved only in exercises, and that degrees divide the order is quoted. |
| Classification of finite simple groups | 0 | 0 | Absent. The simple orders up to 200 are treated. |
| Geometric group theory | 0 | 0 | Absent, apart from Cayley graphs and ping-pong. |
| Profinite, $p$-adic and arithmetic groups | 0 | 0 | Absent, apart from residual finiteness of free groups and $SL_2(\mathbb{Z})$. |

A search of every group atom finds no occurrence of "quasi-isometry", "amenable", "profinite", "Coxeter" or "Lie group". Fewer than a thousand atoms on groups carry a title and a one-line summary, and most of these belong to the trunk. A reading may tell a statement in its own words, but the page that opens from it still needs both, so even an "enough" leaf needs editing. The five existing maps plan 54 readings, of which 32 are written. Several unwritten tangents (blocks, simple groups, free quotients, the defect of a section) are buds of the branches above.

## An order of growth

The rule is to open a new branch whenever possible, to prefer leaves that need few new atoms at first, and to write nothing more on groups of small order. "Missing" means that I found no such statement by searching. After three inquiries there is a trunk with two branches. After ten every branch has a leaf.

1. **Why is every subgroup of a free group free?** (Branch 6.) Nothing essential is missing: the proof by a free action on a tree is there, as are coset graphs and the index formula.
2. **How does one show that no normal subgroup is hidden?** (Branch 4, resting on 1 and 3.) Alternating groups by shrinking the support, projective groups by primitivity. Missing: a primitive group containing a 3-cycle contains the alternating group; the classification, stated carefully as a quoted theorem.
3. **What does a choice of representatives leave behind?** (Trunk.) It starts the cohomological thread. Missing for a full account: the obstruction in $H^3$ when the kernel is not abelian; the Schur multiplier and the universal central extension of a perfect group.
4. **How much of a finite group can be read off at one prime?** (Branch 2.) Missing: Alperin's fusion theorem; Frobenius's criterion for a normal $p$-complement; Grün's first theorem.
5. **What does a group look like from the tree it acts on?** (Branch 6.) The branch now has two leaves in two bubbles, so it begins to look like a branch. Missing: amalgams and their normal form; HNN extensions and Britton's lemma; an action without inversions whose quotient is a segment gives an amalgam, and one whose quotient is a loop gives an HNN extension; a finite group acting on a tree fixes a vertex or inverts an edge; the structure theorem; Kurosh's subgroup theorem; $SL_2(\mathbb{Z})$ as an amalgam of $C_4$ and $C_6$ over $C_2$.
6. **Why does the trace remember the whole representation?** (Branch 5, opening with Maschke.) Missing as statements with proofs of their own: irreducibles are as many as classes; column orthogonality; degrees divide the order. Induction, Frobenius reciprocity and the $p^aq^b$ theorem should follow at once, since the library already leans on that theorem.
7. **What does a group look like from far away?** (Branch 7.) Missing: changing a finite generating set changes word length by a bounded factor; quasi-isometry; a finite-index subgroup of a finitely generated group is quasi-isometric to the whole; the Švarc–Milnor lemma; growth type and its invariance; growth of $\mathbb{Z}^n$, the Heisenberg group and free groups; Gromov's theorem on polynomial growth, quoted.
8. **What does a group generated by mirrors remember of its mirrors?** (Branch 3.) Missing: finite reflection groups and roots; simple reflections generate; length counts the mirrors crossed; the exchange condition; Coxeter groups and their faithful linear action; the list of finite ones. The symmetric groups already supply the first example.
9. **How much of an infinite group can its finite quotients see?** (Branch 8.) Missing: $SL_n(\mathbb{Z})$ is residually finite; so is every finitely generated linear group (Mal'cev); a finitely presented residually finite group has solvable word problem; a finitely generated group that is not residually finite; the profinite completion.
10. **When can the points be divided into blocks that the group respects?** (Branch 1.) It comes last because the second inquiry already half opens this branch. Missing: the permutation group of a transitive action with blocks embeds in a wreath product; a primitive soluble group acts on an affine space, so its degree is a prime power (at present only in exercises).

## What I am unsure of

1. **Whether a branch is a level of its own.** With leaves at level 2 and bubbles at level 3, a small tree is level 4. A tree with real branches could make the branch level 4 and the tree level 5, with a page of its own for each branch. Or a branch may be only an arrangement of bubbles that nobody writes. I lean towards the first.
2. **Whether the simple groups are a branch or a crown.** They depend on four others. I made them a branch so that they are seen early.
3. **How far to go on quoted theorems.** The classification, Gromov's theorem and the Burnside results cannot soon be proved here. I would allow an inquiry to rest on a quoted theorem if it is labelled as such and the inquiry is about its use. The present proof rules may not permit this.
4. **Where shared leaves live.** Smooth groups, algebraic groups, Galois groups and loops could each belong to another tree. I placed the first two here and the last two at the roots.
5. **Whether to open branches or finish the trunk.** Twenty-two planned trunk readings are unwritten, and most branch atoms lack titles and summaries. I put the first branches ahead of the remaining trunk readings, because the shape cannot be judged until something has left the trunk.
