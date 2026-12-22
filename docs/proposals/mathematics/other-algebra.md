# Other parts of algebra

**Status: 22 December 2026. A proposal, drafted by an Opus 5.6 subagent. The mathematics is from memory. The owner has ruled on none of it.** GPT-6.3 Astra gave every bridge and turn a first read on 22 December, and its corrections are made. That read was briefed by the writer, so it is not the independent review, which is still owed. What it says about the library was found by searching the atoms. Levels and marks are those of [the group theory proposal](group-theory.md). Representations of finite groups are [branch 5 there](group-theory.md#branch-5-groups-made-linear) and are not repeated here.

## The shape

A specialist in any of these subjects takes an algebra of some kind and studies it through the things it acts on. They look for the simplest modules, ask how these are stuck together, and use complexes to measure what does not come apart. That is the one idea: simple pieces, and the glue between them.

One tree would be false here, because these subjects did not grow from one another. I propose a **wheel**. Its hub is the theory of modules and exact sequences. Four spokes leave it: Lie algebras, algebras and quivers, Hopf algebras and quantum groups, and algebraic $K$-theory. The rim is real, since the same diagrams, deformations and dualities appear on several spokes. Universal algebra stands outside as a **small tree of its own**. It asks what can be said about every kind of algebra at once, and it needs no modules.

## The wheel

### Hub: pieces and glue

It teaches one to measure failure exactly, by a group that is zero when nothing has gone wrong.

*Exactness*
- What is lost when an exact sequence passes through a construction? (Derived functors, Tor and Ext.) **Some**: Tor of two finite cyclic groups
- What does chasing a diagram really prove? (The snake lemma and the long exact sequence.) **Some**: the connecting map in small cases
- In how many ways can two modules be stuck together? **Some**: only for groups with an abelian kernel
- Why work with complexes when only their homology is wanted? (Quasi-isomorphisms, derived categories.) **Some**: two-term complexes
- What can be computed one page at a time? (Spectral sequences.) **Some**: one worked double complex

*Pieces*
- When does every module fall apart into simple ones? (The Artin–Wedderburn theorem.) **Some**: Maschke's theorem and Schur's lemma for groups
- Is the decomposition into indecomposable pieces unique? **Some**: proved for groups, not for modules
- What does a ring's category of modules remember of the ring? (Morita theory.) **Nothing**
- How long must a resolution be? (Syzygies and global dimension.) **Nothing**

### Spoke 1. Lie algebras

It teaches one to replace a curved group by a linear object, and to read that object from a finite diagram.

*Linearising*
- What does the bracket remember of a product? (Enveloping algebras, the Poincaré–Birkhoff–Witt theorem.) **Nothing**
- When must a family of operators share an eigenvector? (The theorems of Engel and Lie.) **Nothing**

*Roots and weights*
- Why does $\mathfrak{sl}_2$ control so much? **Nothing**
- Why are there so few simple Lie algebras? (Root systems and Dynkin diagrams.) **Nothing**
- What labels the representations of a simple Lie algebra? (Highest weights, the characters of Weyl, category $\mathcal{O}$.) **Nothing**
- How do matrices and permutations determine each other on tensors? (Schur–Weyl duality.) **Nothing**
- What survives when the diagram is no longer of finite type? (Kac–Moody algebras.) **Nothing**

*Beyond finite groups*
- What replaces averaging when the group is infinite? (Compact groups, Weyl's unitary trick, reductive groups.) **Nothing**

### Spoke 2. Associative algebras and quivers

It teaches one to draw an algebra, and to say when its modules can be listed and when they cannot.

*Drawing modules*
- When do finitely many pictures describe every module? (Gabriel's theorem.) **Nothing**
- Which classification problems are hopeless? (Tame and wild algebras.) **Nothing**
- How are neighbouring modules linked? (Almost split sequences.) **Nothing**

*Special algebras*
- What algebra does a quadratic form generate? (Clifford and exterior algebras.) **Nothing**
- What happens when position and differentiation do not commute? (The Weyl algebra, $D$-modules.) **Nothing**
- In how many directions can a multiplication be deformed? (Hochschild cohomology.) **Nothing**

### Spoke 3. Hopf algebras and quantum groups

It teaches one to ask what extra structure on an algebra lets its modules be multiplied.

- What must an algebra have for its modules to have a tensor product? **Nothing**
- Can a group be recovered from its representations? (Tannaka duality.) **Nothing**
- What does a symmetry become when its functions stop commuting? (Quantum groups.) **Nothing**
- How does a solution of the Yang–Baxter equation tie a knot? **Nothing**

### Spoke 4. Algebraic $K$-theory, an outlook

It teaches one to turn direct sums into numbers. Beyond the first three groups, the foundations would be quoted for a long time.

- What can be counted when modules can be added but not subtracted? ($K_0$, projective modules, vector bundles.) **Nothing**
- What does the determinant miss? ($K_1$ and elementary matrices.) **Some**: only that transvections generate over a field
- Which relations between elementary matrices are not obvious? ($K_2$, Steinberg symbols, Matsumoto's theorem.) **Nothing**

### The small tree: structures in general

It teaches one to prove a theorem once for groups, rings, modules and lattices, and to see which hypotheses belong to none of them.

- Why do the isomorphism theorems hold everywhere? (Congruences.) **Some**: proved separately for groups, groups with operators and rings
- Which classes of structures can be defined by equations? (Free algebras and Birkhoff's theorem.) **Some**: free groups and presentations
- What can be proved from the lattice of substructures alone? (Modular and distributive lattices.) **Enough**
- When is a lattice a lattice of sets? (Birkhoff's representation, Stone duality.) **Some**: complete atomic Boolean algebras
- What does it mean that congruences commute? (Maltsev terms.) **Nothing**
- Can the operations that preserve a problem decide how hard it is? (Constraint satisfaction.) **Nothing**

## Turning it

**Follow the diagram.** Take the Dynkin diagrams $A_n$, $D_n$, $E_6$, $E_7$, $E_8$ as the centre and turn the wheel around them. Simple Lie algebras, quivers with finitely many indecomposables, reflection groups and the finite subgroups of $SU(2)$ come together. Gabriel's theorem shows that this is more than a resemblance. Over an algebraically closed field, a connected quiver has finitely many indecomposable representations up to isomorphism exactly when its underlying graph is one of these. Their dimension vectors are then the positive roots of the matching Lie algebra.

**Exchange symmetric and exterior.** Koszul duality dualises the generators and takes the orthogonal complement of the quadratic relations, so commuting variables turn into anticommuting ones. For a finite-dimensional space $V$ over a field $k$, the algebra $\mathrm{Ext}^*_{S(V)}(k,k)$ is the exterior algebra on $V^*$. For the exterior algebra $\Lambda(V)$, the same construction gives the symmetric algebra on $V^*$. An algebra with resolutions of length at most $\dim V$ is exchanged with one where a resolution may never end. Derived Koszul duality relates the categories of graded modules on the two sides, and the correspondence of Bernstein, Gelfand and Gelfand relates graded exterior modules, modulo projectives, to complexes of coherent sheaves on projective space.

**Forget the algebra and keep its modules.** Two rings that look different then become the same ring. Morita's theorem says when: $R$ and $S$ have equivalent categories of modules exactly when one is, up to taking the opposite ring, the endomorphism ring of a finitely generated projective generator over the other. So $R$ and $M_n(R)$ coincide. If one keeps only the derived category, algebra meets geometry: Beilinson's theorem identifies the bounded derived category of coherent sheaves on $\mathbb{P}^1$ with that of finite-dimensional representations of the quiver with two vertices and two parallel arrows.

**Let $q$ vary.** The enveloping algebra of a simple complex Lie algebra belongs to a family with a parameter $q$. When $q$ is not a root of unity, the finite-dimensional representations (of type 1) are semisimple and have the same characters as at $q=1$. At suitable roots of unity other than $1$, semisimplicity fails, and the theory comes to stand beside representations in characteristic $p$.

## Bridges

| Inquiry here | Field there | What is there | Kind | The mathematics that carries it |
|---| --- |---| --- |---|
| In how many ways can two modules be stuck together? | group-theory | What does a choice of representatives leave behind when it is not a homomorphism? | dictionary | $H^n(G,A)=\mathrm{Ext}^n_{\mathbb{Z}[G]}(\mathbb{Z},A)$, and for $n=2$ it classifies extensions of $G$ by $A$ with the given action. |
| When does every module fall apart into simple ones? | group-theory | When does a linear action fall into pieces? | dictionary | For a finite group $G$, the algebra $F[G]$ is semisimple if and only if the characteristic of $F$ does not divide the order of $G$. |
| When does every module fall apart into simple ones? | fields-and-galois | Which division rings have a given centre? | uses | A finite-dimensional central simple algebra is $M_n(D)$, with the division algebra $D$ unique up to isomorphism. |
| Is the decomposition into indecomposable pieces unique? | group-theory | What is left when a group has been taken apart as far as it will go? | same proof | Fitting's lemma makes a non-invertible endomorphism of an indecomposable piece nilpotent, for modules of finite length and for normal endomorphisms of groups with both chain conditions. |
| What is lost when an exact sequence passes through a construction? | topology | How can algebra count holes? | uses | The universal coefficient theorem expresses homology with coefficients through integral homology and one Tor. |
| What does a ring's category of modules remember of the ring? | category-theory | When does a functor have an adjoint? | uses | By the Eilenberg–Watts theorem, a right exact functor between module categories that preserves direct sums is tensoring with a bimodule. |
| How long must a resolution be? | geometry | What does a curve look like at a bad point? | dictionary | A commutative Noetherian local ring is regular if and only if its global dimension is finite (Auslander–Buchsbaum–Serre), and over a perfect field the regular points of a variety are the smooth ones. |
| Why are there so few simple Lie algebras? | group-theory | What does a group generated by mirrors remember of its mirrors? | uses | The Weyl group of a root system is a finite reflection group that preserves a lattice. |
| Why does $\mathfrak{sl}_2$ control so much? | geometry | What happens when length, area and complex numbers agree? | uses | By the hard Lefschetz theorem, $\mathfrak{sl}_2$ acts on the complex cohomology of a smooth complex projective variety. |
| How do matrices and permutations determine each other on tensors? | group-theory | What do the representations of the symmetric groups count? | dual | On $(\mathbb{C}^n)^{\otimes d}$ the algebras generated by $GL_n(\mathbb{C})$ and by $S_d$ are each other's commutants. |
| When do finitely many pictures describe every module? | linear-algebra | When are two operators the same up to a change of basis? | dictionary | Representations of the quiver with one vertex and one loop are single operators up to change of basis, and over an algebraically closed field Jordan's theorem lists them. |
| What happens when position and differentiation do not commute? | physics | Why can position and momentum not both be sharp? | uses | The relation $[Q,P]=i\hbar$ gives $\Delta Q\,\Delta P\ge\hbar/2$ by the Cauchy–Schwarz inequality, on a common domain. |
| What algebra does a quadratic form generate? | geometry | Why does a rotation have two lifts to the spin group? | uses | Inside the Clifford algebra of a positive definite form lies the spin group, a double cover of $SO(n)$. |
| How does a solution of the Yang–Baxter equation tie a knot? | topology | What does a polynomial attached to a knot detect? | uses | The solution from the two-dimensional representation of quantum $\mathfrak{sl}_2$ represents the braid groups, and a suitable trace gives the Jones polynomial. |
| What does the determinant miss? | topology | When are two manifolds the same, and does smoothness matter? | uses | The obstruction in the s-cobordism theorem lies in a quotient of $K_1(\mathbb{Z}[\pi])$, the Whitehead group. |
| What can be proved from the lattice of substructures alone? | group-theory | What is left when a group has been taken apart as far as it will go? | same theorem | In a modular lattice of finite length all maximal chains have the same length; for the lattice of normal subgroups this says that chief series have equal length. |
| When is a lattice a lattice of sets? | topology | What does a space know when all its connected pieces are points? | dual | Stone duality is an anti-equivalence between Boolean algebras and compact, totally disconnected Hausdorff spaces. |
| Can the operations that preserve a problem decide how hard it is? | computation | What separates easy problems from hard ones? | uses | For a finite template, constraint satisfaction is polynomial if its core admits a weak near-unanimity polymorphism and NP-complete otherwise (Bulatov, Zhuk; quoted). |

**A false friend.** A quantum group is not a group. It is a Hopf algebra that behaves like the functions on a group, or like its enveloping algebra.

## What is there now

Very little, and it is scattered. The 150 atoms under `mod.` hold modules, free modules, quotient modules, tensor and Hom, small complexes, mapping cones, Tor of cyclic groups and one worked spectral sequence. All are drafts and none has both a title and a summary. They were written around single examples: projective modules are defined and used for one lift in degree zero, and Ext and injective modules do not appear.

The material on groups is more useful. $H^1$ and $H^2$ of finite cyclic groups, Fitting's lemma, the Krull–Remak–Schmidt theorem and the Jordan–Hölder theorem with operators are proved. Lattices are strong: the subgroup lattice, modular and distributive lattices, the pentagon and diamond criteria, Galois connections and closure operators are all there, filed under groups.

A search of all atoms finds no occurrence of "semisimple", "Morita", "root system", "Hopf algebra", "exterior algebra", "derived functor", "snake" or "universal algebra". "Lie algebra" occurs once. My marks rest on the first lines of every module statement, word searches, and about twenty opened atoms.

## An order of growth

1. **What can be proved from the lattice of substructures alone?** It can start now, and it looks back at the quotients, products and series that readers already know. Missing: little beyond titles; the case of submodules; the free modular lattice on three generators, quoted.
2. **In how many ways can two modules be stuck together?** It retells a proved piece of group theory in its natural generality. Missing: Ext$^1$ and the sum of extensions; projective resolutions and their comparison; $H^2$ as an Ext group.
3. **What does chasing a diagram really prove?** Needed by all later homology. Missing: the snake lemma, the five lemma for modules, the long exact sequence.
4. **When does every module fall apart into simple ones?** It serves group representations and the Brauer group at once. Missing: semisimple modules; the Artin–Wedderburn theorem; the density theorem; the radical of a noncommutative ring.
5. **When do finitely many pictures describe every module?** It opens a spoke with little more than linear algebra. Missing: quivers and path algebras; Krull–Schmidt for modules; Gabriel's theorem, first for type $A_n$.
6. **Why does $\mathfrak{sl}_2$ control so much?** It opens another spoke with one small example. Missing: Lie algebras and their modules; the finite-dimensional representations of $\mathfrak{sl}_2(\mathbb{C})$; complete reducibility.
7. **Why are there so few simple Lie algebras?** It should follow the inquiry on mirrors in group theory. Missing: Engel's and Lie's theorems; the Killing form; root systems and their classification.

## What I am unsure of

1. **Whether this is one page or five.** Lie algebras could be a tree of their own, shared with groups and geometry. I kept them here until something exists.
2. **Where the hub lives.** Modules are claimed by ring theory and linear algebra, and derived categories by category theory. Someone must decide on one home for each.
3. **How early to be general.** Homological algebra can be told for modules or for abelian categories. The library has some lemmas in both forms. I would write for modules and state the general form at the end.
4. **How much to quote.** The classification of tame and wild algebras, higher $K$-theory and the theorem on constraint satisfaction are out of reach for proofs here.
5. **The mark "Enough" for lattices.** It rests on atoms written for subgroups. A general account may find gaps that I did not see.
