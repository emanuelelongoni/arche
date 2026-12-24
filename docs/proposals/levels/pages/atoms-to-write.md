<!-- made by tools/levels.py from the files in units/ and arcs.yaml; change those -->

# Atoms still to be written

190 atoms that the proposed readings need and the library does not hold: 137 statement, 18 definition, 12 example, 12 proof, 4 construction, 4 refuted-claim, 2 comparison, 1 explanation.

They are grouped by the iteration that needs them first. Nobody has checked the wording but its author: check each statement before an atom is written from it.

## Iteration 2: The inquiries that already hold readings, complete

3 atoms.

### Groups in iteration 2

| Kind | What | For | Why |
|---|---|---|---|
| statement | Brauer and Fowler: the order of a non-abelian finite simple group is bounded by a function of the order of the centraliser of any of its involutions. Hence only finitely many such groups have an involution with a given centraliser. An explicit function is not asked for | What does one involution know about a simple group? | The first step from counting to the classification. The atlas asks for it. |

### Linear algebra in iteration 2

| Kind | What | For | Why |
|---|---|---|---|
| statement | An invertible square matrix over a field has a factorisation $A = LU$, with ones on the diagonal of $L$, exactly when all its leading principal minors are nonzero | When is elimination a factorisation? | The library defines the factorisation, shows one matrix without it, and proves uniqueness. It has no test for existence. |
| statement | For every invertible square matrix $A$ over a field there is a permutation matrix $P$ with $PA = LU$. The permutation need not be unique | When is elimination a factorisation? | It says what elimination with exchanges gives. The rows $(1,0)$ and $(1,1)$ in either order show that $P$ is not unique. |

## Iteration 3: The first arc from end to end, with pieces and averages

6 atoms.

### Groups in iteration 3

| Kind | What | For | Why |
|---|---|---|---|
| statement | Universal central extensions exist exactly for perfect groups, and the kernel is the Schur multiplier | Which groups cover a given group centrally? | The last reading stops at examples without it. |
| statement | The formula of Hopf for the second homology of a group given by a presentation | Which groups cover a given group centrally? | Joins extensions to presentations; the bridge is drawn in the atlas and nothing carries it. |
| definition | The Hall polynomial: the number of subgroups of type $\mu$ with quotient of type $\nu$ in a finite abelian $p$-group of type $\lambda$ | How many subgroups does it have? | The bridge to symmetric functions; the library counts subgroups case by case. |
| statement | Hall's algebra: the products of types under Hall polynomials are associative and commutative | How many subgroups does it have? | Carries the bridge from abelian groups to partitions and tableaux. |

### Fields in iteration 3

| Kind | What | For | Why |
|---|---|---|---|
| proof | The Galois correspondence from the equivalence between $k$-algebras split by $E$ and finite sets on which the group acts (Grothendieck's form) | What is common to all such reversals? | The atlas asks what a field looks like as a set on which a group acts. A second, conceptual proof. |

### Topology in iteration 3

| Kind | What | For | Why |
|---|---|---|---|
| statement | The category of coverings of a connected, locally simply connected space is equivalent to the category of sets with an action of its fundamental group | What do coverings, field extensions and actions have in common? | The bridge's exact content, stated as an equivalence of categories. |

## Iteration 4: The first treatises

20 atoms.

### Groups in iteration 4

| Kind | What | For | Why |
|---|---|---|---|
| statement | The universal embedding theorem of Krasner and Kaloujnine: every extension of $N$ by $Q$ embeds in the wreath product of $N$ by $Q$ | Which group holds every extension of one group by another? | It is what makes the wreath product the home of all extensions; nothing in the library states it. |
| statement | A wreath product $A \wr Q$ with $A \ne 1$ is finitely presented only if $A$ is finitely presented and $Q$ is finite (Baumslag), with the lamplighter group as the first case | Which group holds every extension of one group by another? | The centre is held as a witness; the lamplighter group, which two readings on groups from afar need, is not. |

### Linear algebra in iteration 4

| Kind | What | For | Why |
|---|---|---|---|
| proof | Two bases of an infinite-dimensional space have the same cardinality, by counting finite supports | What does equal dimension buy? | coordinates and s/47 cover the finite case. |
| statement | Annihilators: $U \mapsto U^0$ reverses inclusion, $\dim U^0 = \dim V - \dim U$, $(U \cap W)^0 = U^0 + W^0$, $U^{00} = U$ in finite dimension | What does a subspace become among the measurements? | The reading's main theorem. The library has the kernel of the dual map only. |
| refuted-claim | Every infinite-dimensional space is isomorphic to its double dual by evaluation | What does a subspace become among the measurements? | The witness (cardinality of the dual) closes the reading. |
| statement | Schur's bound: a commutative algebra of $n \times n$ matrices has dimension at most $\lfloor n^2/4 \rfloor + 1$ | How large can a commuting family be? | The tangent asks for this number. |
| statement | The Jordan–Chevalley parts of an operator and of its exponential correspond | How is a linear law of change solved? | Joins the exponential to normal forms. |

### Fields in iteration 4

| Kind | What | For | Why |
|---|---|---|---|
| statement | Jacobson's correspondence for purely inseparable extensions of exponent one, between subfields and restricted Lie subalgebras of derivations | What replaces symmetry when there are no automorphisms? | The tangent's question. The library has derivations of fields and no correspondence. |
| refuted-claim | There is a formula for the roots of a quintic using radicals and also continuous single-valued functions | What do the roots do when the coefficients go round a loop? | Arnold's topological argument gives a second proof of Abel's theorem through loops of coefficients. New and independent of fields. |
| proof | Abel–Ruffini by the monodromy of the coefficients (Arnold) | What do the roots do when the coefficients go round a loop? | See the line before; joins fields to coverings. |
| proof | The theorem of Kronecker and Weber in general (local proof through Lubin–Tate, then globalised) | Which fields are made of roots of unity? | nt.frobenius.quadratic states it without proof. The quadratic case and the Lubin–Tate extensions are proved; the last steps are missing. |
| statement | Hilbert's irreducibility theorem over $\mathbb{Q}$ | Which groups come easily? | The atlas's question "how can a parameter be given a value without losing the group?" has no atom. |
| statement | Riemann's existence theorem (quoted) and the consequence that every finite group is a Galois group over $\mathbb{C}(t)$ | Which groups come easily? | Uses the coverings of the topology tree. |

### Homological algebra, Lie algebras and their relatives in iteration 4

| Kind | What | For | Why |
|---|---|---|---|
| comparison | The Baer sum of module extensions and the sum of cocycles for group extensions: the same diagonal and codiagonal, with the place where commutativity of the kernel is used | What is common to extensions of modules and of groups? | The bridge's whole content. |
| definition | The derived category of an abelian category, with triangles from cones | What remains of complexes when only their homology counts? | The question's answer. The library has cones of two-term complexes and localisation at a Serre subcategory. |
| statement | Derived functors by acyclic resolutions agree | What remains of complexes when only their homology counts? | Lets sheaf cohomology and Ext be computed by whatever is at hand. |
| definition | The spectral sequence of a filtered complex, with its pages and convergence for bounded filtrations | What does a filtered complex converge to? | The atlas inquiry has one worked example and no general atom. |
| statement | The two spectral sequences of a double complex, and the balance of Tor from them | What does a filtered complex converge to? | First use, and a second proof of a theorem already held. |
| statement | The Lyndon–Hochschild–Serre spectral sequence in low degrees (inflation–restriction with five terms) | What does a filtered complex converge to? | Joins it to group extensions. |

### Category theory in iteration 4

| Kind | What | For | Why |
|---|---|---|---|
| statement | The embedding theorem of Freyd and Mitchell for small abelian categories (quoted, with what it allows) | What is needed to do linear algebra without vectors? | The question "what does chasing a diagram really prove?" ends here. |

## Later

161 atoms.

### Groups

| Kind | What | For | Why |
|---|---|---|---|
| comparison | Jordan–Hölder for groups with operators, for modules and for subspaces: the same refinement, with what each instance adds | How is the same argument used for modules and for groups? | The bridge reading would otherwise invent the comparison in prose. |
| proof | Huppert: a finite group whose maximal subgroups all have prime index is supersolvable | What does it mean that every chief factor is cyclic? | `grp.solvable.huppert-converse` proves two steps and leaves the last case. |
| statement | Ulm's theorem for countable abelian $p$-groups (statement, Ulm invariants, and the case of finite length) | When does a group fail to be a sum? | Says how far the description does reach; without it the inquiry has no end. |
| statement | Frobenius's criterion for a normal $p$-complement | When does a normal complement at a prime exist? | The library has Burnside's; the reading compares them. |
| statement | Alperin's fusion theorem: conjugation of subsets of a Sylow subgroup is a chain of conjugations in normalisers of its subgroups | Where is the conjugacy of $p$-elements decided? | The atlas asks whether the pattern can be studied without the group. This is the first theorem of that study. |
| definition | A fusion system on a finite $p$-group, with the fusion system of a group | Where is the conjugacy of $p$-elements decided? | Needed to state the question of the inquiry at all. |
| statement | The Lie ring attached to a central series: the commutator induces a bracket on the sum of the factors | What bracket do commutators leave on the layers? | Carries "linear algebra sees" beyond elementary abelian groups; also the bridge to Lie algebras. |
| statement | A $p$-group of maximal class of order $p^n$ is generated by two elements and has exactly one normal subgroup of each index $p^k$ with $2 \le k \le n$ | How slowly can a central series descend? | A place to see that the sorting never becomes a list. |
| proof | Gaschütz: a finite $p$-group of order at least $p^2$ has an outer automorphism of order a power of $p$ | How large can the automorphism group be? | `grp.pgroups.outer-automorphism-of-p-power-order` proves the abelian case only. |
| statement | The theorem of O'Nan and Scott: the types of finite primitive groups by their socle | What do the orbits on pairs draw? | The answer to the inquiry's question. The library has the affine case and the product action only. |
| statement | Zassenhaus's theorem on sharply 2-transitive finite groups: they come from near-fields (statement and the reduction to an elementary abelian normal subgroup) | What is a group in which only the identity fixes two points? | The library has the examples and Frobenius groups, not the reason the examples are all. |
| statement | Schreier's lemma turned into the algorithm of Schreier and Sims, with its invariant and its proof of termination | What does a base with stabilisers say about the order? | The reading is about this algorithm and it is not in the library (only fr/135 and the base bound). |
| example | The Schreier–Sims run for the group of the $2\times2\times2$ cube | What does a base with stabilisers say about the order? | One worked case the reader can follow by hand. |
| definition | A building as a set of chambers with a distance in a Coxeter group | Which axioms does this pattern satisfy? | The question of the atlas "of which geometry is it the shadow" cannot be stated without it. |
| statement | A group with a BN-pair acts strongly transitively on a building, and a strongly transitive action on a thick building gives a BN-pair | Which axioms does this pattern satisfy? | The answer. |
| statement | The seventeen plane crystallographic groups up to isomorphism (with the point groups and the lattice types; classification proved for one point group in full) | How many patterns can fill the plane? | The library stops at the possible rotations. |
| statement | Bieberbach's first theorem: a crystallographic group contains a lattice of translations of finite index | How many patterns can fill the plane? | Turns a pattern into an extension; joins this inquiry to cocycles. |
| statement | A Coxeter group acts faithfully on its Tits cone, so every Coxeter group is linear | What does the element that turns everything over do? | The library proves the relations for finite groups; the infinite ones need this. |
| statement | Congruence subgroups: reduction $\mathrm{SL}_n(\mathbb{Z}) \to \mathrm{SL}_n(\mathbb{Z}/m)$ is onto | Does some congruence see every subgroup of finite index? | Needed for every statement about finite quotients of integer matrices. |
| statement | The congruence subgroup property fails for $\mathrm{SL}_2(\mathbb{Z})$ (a subgroup of finite index that is not a congruence subgroup) | Does some congruence see every subgroup of finite index? | The surprise on which the inquiry turns; holds from free quotients already in the library. |
| proof | $\mathrm{GL}_4(\mathbb{F}_2) \cong A_8$ | When are two simple groups the same? | `grp.linear.exceptional-isomorphisms` lists it and leaves this row unproved. |
| proof | Groups of exponent 3 and of exponent 4 with finitely many generators are finite | Why are groups of matrices no counterexamples? | grp.free.burnside-small-exponents quotes both; exponent 3 has a short proof. |
| statement | A finitely presented group with unsolvable word problem exists (Novikov–Boone), with the embedding steps from a machine to HNN extensions | When do finite quotients decide equality of words? | The library has HNN extensions and halting, and nothing that joins them. |
| statement | The theorem of Adian and Rabin: no procedure decides a Markov property | When do finite quotients decide equality of words? | The inquiry's strongest answer. |
| statement | The structure theorem of Bass and Serre: a group acting on a tree is the fundamental group of a graph of groups | How is a group read off from any tree it acts on? | The library has the two one-edge cases only. |
| statement | Kurosh's theorem on subgroups of free products | How is a group read off from any tree it acts on? | The natural first use of the structure theorem. |
| statement | Gromov's theorem on polynomial growth (quoted), with the theorem of Milnor and Wolf for solvable groups proved | How fast can a group grow? | Two readings already speak of growth types and cannot say which groups grow polynomially. |
| definition | The number of ends of a finitely generated group, with $0, 1, 2$ or infinitely many | How many ways lead to infinity? | The atlas asks what can be seen at infinity. |
| statement | A group with two ends is virtually infinite cyclic | How many ways lead to infinity? | First theorem about ends. |
| definition | Kazhdan's property (T) | Which groups refuse to be averaged over? | The atlas's opposite of amenability; nothing in the library. |
| statement | A discrete amenable group with property (T) is finite; $\mathrm{SL}_3(\mathbb{Z})$ has property (T) (the second part quoted) | Which groups refuse to be averaged over? | Gives the opposite its content and a bridge to expanders. |
| proof | Markov's theorem: braids with isotopic closures are joined by conjugations and stabilisations | Which braids close to the same knot? | `grp.braids.markov` quotes the hard direction, and two readings rest on it. |
| statement | The principal series and cuspidal pattern for $\mathrm{GL}_n(\mathbb{F}_q)$: every irreducible lies in the induction of a cuspidal of a Levi subgroup | Which do not? | Says what of the $2\times2$ case is general. |
| definition | Blocks of a group algebra and the defect group | How do the modules fall into blocks? | The last step of the inquiry: how the modules are linked. |
| statement | Brauer's first main theorem | How do the modules fall into blocks? | What the defect groups are for. |

### Linear algebra

| Kind | What | For | Why |
|---|---|---|---|
| definition | The Witt ring of a field | When may a part be cancelled? | What is left becomes a ring, and the inquiry on fields needs it. |
| statement | Witt decomposition in characteristic other than $2$: every nondegenerate quadratic form is a sum of hyperbolic planes and an anisotropic form, unique up to isometry | When may a part be cancelled? | Cancellation is in the library; the decomposition itself is not stated. |
| statement | A basis of $V \otimes W$ from bases of the factors, and $\operatorname{Hom}(V, W) \cong V^* \otimes W$ in finite dimension | What is a tensor? | tensor/1,2 span and separate; the basis is not stated. |
| example | A tensor that is not simple, shown by rank, and the rank of the matrix multiplication tensor of $2\times2$ matrices is at most $7$ | What is a tensor? | Joins tensors to Strassen's algorithm. |
| construction | Schur functors in characteristic $0$: from a partition and a vector space to a vector space, with dimensions by semistandard tableaux | What do permutations of the factors see? | The bridge uses them without a name. |
| statement | The unshifted QR iteration for an invertible complex matrix whose eigenvalues have distinct absolute values, under the usual condition on the leading minors of the inverse eigenvector matrix: the entries below the diagonal tend to $0$ and the diagonal tends to the eigenvalues, while the entries above it may keep changing phase | How can eigenvalues be found at all? | The library has the power method only. |

### Rings

| Kind | What | For | Why |
|---|---|---|---|
| statement | The spectrum of a ring is quasi-compact and sober, and idempotents are its open and closed subsets | What do open sets mean? | The atlas's turn from ring to space. The library gives axioms and functions but not these three facts. |
| example | The spectrum of $\mathbb{Z}[x]$, with its primes over each prime number | What do open sets mean? | The picture a reader needs and cannot find. |
| proof | The theorem of Hopkins and Levitzki: a ring with the descending chain condition on left ideals has the ascending one | What if ideals cannot descend either? | `ring.chains.hopkins` states it and quotes the proof. |
| statement | Primary decomposition in a Noetherian ring: existence, and the uniqueness of the associated primes and isolated components | What replaces prime factorisation for an ideal that is not a product of primes? | The reading's theorem. Only associated primes are in the library. |
| example | An ideal with two different minimal primary decompositions, $(x^2, xy)$ | What replaces prime factorisation for an ideal that is not a product of primes? | Shows what is not unique. |
| statement | Matlis duality over a complete local ring | When does a ring have a duality with itself? | The duality of dimension zero in general form; the reading has one theorem and needs the reason. |
| definition | The Grothendieck group $K_0$ of a ring | What measures the failure to be free? | Named in the question and absent. |
| statement | $K_0$ of a Dedekind domain is $\mathbb{Z} \oplus \mathrm{Cl}(R)$ | What measures the failure to be free? | Joins this inquiry to class groups. |
| statement | The theorem of Quillen and Suslin (statement; proof in two variables or over a principal ideal domain by patching) | What measures the failure to be free? | Says which projective modules must be free. |
| statement | Over a field of characteristic $0$ the Weyl algebra has the basis $x^i \partial^j$, is Noetherian and is not Artinian | Why can position and momentum not be matrices? | ring.noncomm.weyl proves that it is simple; its size and its chain conditions are absent. |
| statement | Bernstein's inequality in characteristic $0$: a nonzero finitely generated module over the $n$th Weyl algebra has dimension at least $n$ | Why can position and momentum not be matrices? | First theorem about its modules. |
| statement | The condition of Ore: a domain has a division ring of left fractions exactly when any two nonzero left ideals meet | When can fractions be formed without commutativity? | Nothing in the library touches this inquiry. |
| example | The free algebra on two letters fails Ore's condition and the Weyl algebra satisfies it | When can fractions be formed without commutativity? | The two cases that make the condition visible. |
| statement | Goldie's theorem (statement, and the proof for prime rings) | When can fractions be formed without commutativity? | What the condition becomes with zero divisors. |

### Fields

| Kind | What | For | Why |
|---|---|---|---|
| statement | Liouville's theorem on elementary antiderivatives | Which integrals have no formula? | The question of an atlas inquiry; no atom. |
| example | $e^{-x^2}$ has no elementary antiderivative | Which integrals have no formula? | The first use. |
| statement | The Brauer group is $H^2$ of the absolute Galois group with values in the units of a separable closure | How do they form a group? | The library has crossed products and cocycles in different trees; this statement joins them. |
| statement | The Brauer group of a local field is $\mathbb{Q}/\mathbb{Z}$ | How do they form a group? | Uses unramified extensions, now in the library. |
| statement | Galois descent for vector spaces: semilinear actions and forms correspond | What does a form of an object look like? | The first theorem of the subject; the library has faithfully flat descent and Hilbert 90 on either side of it. |
| statement | Forms of an object are classified by $H^1$ of the Galois group with values in its automorphisms | What does a form of an object look like? | The general statement behind quaternions, conics and quadratic forms. |

### Homological algebra, Lie algebras and their relatives

| Kind | What | For | Why |
|---|---|---|---|
| example | The Kronecker quiver: a one-parameter family of indecomposable modules, listed | What does the first infinite list of pictures look like? | What survives when the diagram is no longer of finite type. |
| refuted-claim | Decompositions into indecomposable modules are unique over every ring (witness over $\mathbb{Z}[\sqrt{-5}]$) | Why are local endomorphism rings enough? | Shows what fails without finite length. ring-valuations/7 (Steinitz) contains the computation. |
| statement | Morita's theorem: rings with equivalent module categories are exactly endomorphism rings of progenerators | Why do matrices have the modules of their entries? | An inquiry of two trees with no atom. |
| statement | The centre is a Morita invariant, and commutative Morita equivalent rings are isomorphic | Why do matrices have the modules of their entries? | First thing one asks. |
| statement | The theorem of Jacobson and Morozov: every nilpotent element of a semisimple Lie algebra lies in a copy of $\mathfrak{sl}_2$ | Where does it appear without being invited? | The question "why so much?" is answered by this. |
| example | The hard Lefschetz pattern: $\mathfrak{sl}_2$ acting on the subsets of a finite set, and a proof of Sperner's theorem from it | Where does it appear without being invited? | Bridge to combinatorics with a new proof of a theorem already held. |
| statement | The root space decomposition of a semisimple Lie algebra over $\mathbb{C}$, and that its roots form a root system | How does a Lie algebra become a set of roots, and come back? | The library has both ends (Cartan's criterion, root systems) and not the passage. |
| statement | Serre's relations: a semisimple Lie algebra from its Cartan matrix | How does a Lie algebra become a set of roots, and come back? | The passage back. |
| statement | The theorem of the highest weight for semisimple Lie algebras | What happens for three by three matrices? | The library proves it for $\mathfrak{sl}_3$. |
| statement | Weyl's character formula, with the case of $\mathfrak{sl}_n$ from Schur polynomials | What happens for three by three matrices? | Joins weights to tableaux. |
| statement | The theorem of Tannaka for finite groups: a group is the group of tensor automorphisms of the forgetful functor on its representations | Is every Hopf algebra a group in disguise? | The atlas question "can a group be recovered from its representations?" sits in two trees with no atom. |
| example | The quantum group $U_q(\mathfrak{sl}_2)$, its two-dimensional module and its $R$-matrix | How does a knot get a polynomial? | The link between Hopf algebras and the bracket polynomial; both ends are held. |
| statement | Birkhoff's theorem: varieties are the classes closed under homomorphic images, subalgebras and products | Why do the isomorphism theorems hold everywhere? | The inquiry has no theorem. |
| statement | Mal'cev's condition for permuting congruences | Why do the isomorphism theorems hold everywhere? | The atlas asks what commuting congruences mean; groups are the example held. |

### Category theory

| Kind | What | For | Why |
|---|---|---|---|
| definition | A Grothendieck universe, and what each convention on size allows | Which collections are too large to be sets? | cat.size proves the obstructions; the choice of convention is explained nowhere. |
| statement | Kan extensions as adjoints, and induction, coinduction and geometric realisation as three examples | What is the best way to extend a functor beyond where it was defined? | The library has the pointwise formula only, and three trees need the examples. |
| definition | An elementary topos, with sets, $G$-sets, graphs and sheaves on a space as examples | What logic lives inside a category? | cat.power-objects.give-exponentials names it in passing and no atom shows a second example. |
| statement | The slice of a topos is a topos; the fundamental theorem | What logic lives inside a category? | First theorem about them. |
| definition | A model category, and the homotopy category of simplicial sets | When do two worlds have the same homotopy theory? | The atlas's "what survives when some arrows are declared invertible?". |
| statement | Quillen's equivalence between spaces and simplicial sets (statement and the two adjoint functors with their unit) | When do two worlds have the same homotopy theory? | cat-simplicial/5 has the adjunction. |
| definition | A two-category, with categories, functors and natural transformations as the example, and the interchange law | What lies between two functors? | Several atoms use the law; none states the structure. |

### Logic and sets

| Kind | What | For | Why |
|---|---|---|---|
| statement | Morley's theorem on categoricity in one uncountable cardinal (statement, and the proof for strongly minimal theories) | When does one uncountable size decide all the others? | The question continues past the countable case and the library stops. |
| statement | Cell decomposition for semialgebraic sets, and finiteness of the number of components | What can finitely many inequalities draw? | The inquiry "wild sets" needs the tame picture in more than one dimension. |
| statement | Dependent types: the rules for $\Pi$, $\Sigma$ and identity types, with $\mathbb{N}$ as an inductive type | What does a proof checker check? | The question "when are two things equal?" and "what must one trust when a machine accepts a proof?" need them; every certificate of the library rests on them. |
| explanation | What the Lean kernel checks, and what a certificate of an atom does and does not establish | What does a proof checker check? | Joins the subject to the way this library is verified. |
| statement | Gentzen's proof of the consistency of arithmetic by induction up to $\varepsilon_0$ | Which processes end for a reason that arithmetic cannot give? | The library measures functions by ordinals; the theory itself is not measured. |
| proof | Goodstein's theorem is not provable in Peano arithmetic (from the growth of its function) | Which processes end for a reason that arithmetic cannot give? | logic.termination.unprovable quotes it. Both halves of the comparison are held and the conclusion is not. |
| statement | Gödel's second incompleteness theorem, with the derivability conditions | What can a theory of arithmetic not prove about itself? | Löb's theorem is held in modal form; the arithmetic is missing. |
| statement | Diophantine sets are exactly the listable sets (Davis, Putnam, Robinson, Matiyasevich) | Which ordinary mathematical questions admit no procedure? | The library has all solutions of Pell's equation, which is the main tool; the theorem is absent. |
| statement | Post's correspondence problem is undecidable, with two reductions from it (matrices, grammars) | Which ordinary mathematical questions admit no procedure? | The common source of undecidability in other trees. |
| statement | The forcing theorem over a countable transitive model, and the consistency of the failure of the continuum hypothesis | How does a condition decide a formula? | The library has forcing without models; the result everyone comes for is absent. |
| statement | Gödel's constructible universe satisfies choice and the continuum hypothesis | Which universe holds nothing that it need not hold? | The atlas's "smallest universe". |

### Topology

| Kind | What | For | Why |
|---|---|---|---|
| statement | Homology is a homotopy invariant (chain homotopy from the prism), and simplicial and singular homology agree | Why does the count not depend on the triangles? | The library works with simplicial complexes and quotes invariance; every later use depends on it. |
| statement | Singular homology of a pair, excision, and the long exact sequence | Why does the count not depend on the triangles? | The standard tools are held only in simplicial form. |
| statement | Poincaré duality for closed triangulated manifolds of every dimension: with integer coefficients when the manifold is oriented, and with coefficients modulo 2 always | Why does a closed manifold look the same from both ends of its dimensions? | The library proves it for surfaces only. |
| statement | De Rham's theorem | What can integrals of differential forms detect? | The joint between forms and cohomology; both sides are held. |
| statement | For a Morse function on a compact manifold, passing a critical point of index $k$ attaches a cell of dimension $k$, up to homotopy equivalence, so the manifold has the homotopy type of a complex with one cell for each critical point | What happens to the shape when a critical height is passed? | The library has the discrete theorem and the inequalities; the smooth theorem is the picture. |
| statement | The tangent bundle and cotangent bundle as manifolds, and the exterior derivative on a manifold | What can be integrated over a smooth space? | ana-forms works on cubes in space; geometry and mechanics need the global form. |
| statement | Stokes's theorem on a compact oriented manifold with boundary | What can be integrated over a smooth space? | Same reason. |
| construction | Stiefel–Whitney classes and the first Chern class, constructed (from the projective bundle or from the clutching map), with their axioms proved | How is a twist measured? | top.bundles.stiefel-whitney quotes the axioms and uses them once. |
| statement | Bott periodicity for complex $K$-theory (statement, and the computation for spheres) | How is a twist measured? | Joins bundles, Clifford algebras and Fredholm operators, all held. |
| statement | Whitehead's theorem: a map of connected CW complexes inducing isomorphisms on all homotopy groups is a homotopy equivalence (without connectedness, a bijection on components and isomorphisms at every base point) | What do all the homotopy groups together know about a space? | The atlas's "when are two spaces the same up to deformation?". |
| definition | A CW complex, with cellular homology | What do all the homotopy groups together know about a space? | Used silently by half of this treatise. |
| statement | Hurewicz's theorem | What do all the homotopy groups together know about a space? | Joins loops to holes. |
| definition | The Alexander polynomial, from colourings or from the infinite cyclic covering | How many crossings must be changed? | What does the space around a knot know? |
| statement | Seifert surfaces exist, and genus is additive | How many crossings must be changed? | Gives unique factorisation of knots. |

### Geometry

| Kind | What | For | Why |
|---|---|---|---|
| statement | A combination of points is the same point for every origin exactly when the weights have the sum 1 | What can one do with points when none of them is zero? | The first theorem of the subject. It is proved on the page and certified there, and should be an atom. |
| statement | A map between affine spaces respects all averages exactly when it is linear up to a shift | What can one do with points when none of them is zero? | It says what the maps of the subject are. It is proved on the page and certified there, and should be an atom. |
| construction | Coordinates from Desargues: an affine plane, given only by points and lines, in which Desargues's theorem holds is the plane over a division ring | When does a plane made only of points and lines have coordinates? | geo.plane.pappus starts from coordinates; the question asks where they come from. |
| statement | Weyl's law for the number of eigenvalues of the Laplacian of a plane domain | What can be heard of a shape? | The tangent has a rectangle only. |
| refuted-claim | Two plane domains with the same tones are congruent (the witness of Gordon, Webb and Wolpert, by transplantation) | What can be heard of a shape? | comb.spectra.false-isospectral answers the question for graphs; for drums nothing is held. |
| statement | Poincaré's polygon theorem for triangles: the reflections in a triangle with angles $\pi/p, \pi/q, \pi/r$ tile the plane, sphere or hyperbolic plane | Which triangles tile which surface? | The tangent's theorem; the library has the groups and not the tilings. |
| construction | The reduced basis of Lenstra, Lenstra and Lovász, with its bounds and running time | Can a set without lattice points be thick? | Ticket 1004 (X46, lattices and reduction) was set aside. This and the next two lines stand for it. |
| statement | Minkowski's second theorem on successive minima | Can a set without lattice points be thick? | Part of ticket 1004. |
| statement | Babai's nearest plane algorithm and its error; an integer relation or a small root found by reduction | Can a set without lattice points be thick? | Part of ticket 1004. |
| statement | Cauchy's rigidity theorem for convex polyhedra | Can a closed surface move? | The library has the arm lemma in the plane, Dehn's infinitesimal theorem and the flexible octahedron, but not the theorem between them. |
| statement | Resolution of a plane curve singularity by finitely many blow-ups | What does a curve look like at a bad point? | The question's natural end. |
| statement | The theorem of Riemann and Roch for compact Riemann surfaces | What corrects the first count of functions with given poles? | The question itself. The library has degrees, residues and sheaves and not the theorem. |
| statement | Serre duality on a compact Riemann surface | What corrects the first count of functions with given poles? | Its other half. |
| statement | Abel's theorem and the Jacobian | Which points can be the zeros and poles of one function? | What the cubic becomes in higher genus. |

### Analysis

| Kind | What | For | Why |
|---|---|---|---|
| example | Four integrals by residues: a rational function, a Fourier integral, a keyhole, a sum over integers | Which definite integrals fall to residues? | The reading exists to teach a method and has no worked cases. |
| statement | The monodromy theorem for analytic continuation along paths | When do two paths continue a function to the same value? | The word "continued" in the question has no theorem. |
| statement | Hadamard's factorisation of entire functions of finite order | How much of an entire function do its zeros and its growth decide? | Needed for the zeta function and for the sine; the library has Weierstrass products only. |
| statement | Carleson's theorem (quoted), and the theorem of M. Riesz on convergence in $L^p$ (proved) | Does the series converge at almost every point? | The question's answer in the mean; the Hilbert transform is held. |
| statement | The multiplier theorem of Mikhlin and Hörmander | How rough may a multiplier be? | The title question. The library has the Hilbert transform and Calderón–Zygmund's decomposition. |
| statement | The restriction theorem of Stein and Tomas for the circle or sphere | Can a Fourier transform be restricted to a sphere? | The atlas's question about curvature; oscillating integrals prepare it. |
| statement | Weak solutions of a scalar conservation law: the jump condition, and why an entropy condition is needed | When does a smooth solution stop being smooth? | The last reading ends at the breaking and cannot go on. |
| statement | Interior regularity for weak solutions of the Laplace equation with a source in $H^k$ | Why are some solutions smoother than anyone asked? | The last reading has the harmonic case only. |

### Numbers

| Kind | What | For | Why |
|---|---|---|---|
| statement | Gauss's composition and genus theory: which classes a congruence can separate | How do forms and ideals correspond? | The question for a general discriminant, and the reason congruences fail for $x^2 + 23y^2$. |
| statement | Apéry's theorem: $\zeta(3)$ is irrational | Why is $\zeta(3)$ irrational? | The library has the recurrence and the growth of the numbers and not the conclusion. |
| statement | The explicit formula of von Mangoldt, and the equivalence of the Riemann hypothesis with the error $O(\sqrt{x}\log^2 x)$ | What does the best known remainder say? | The zeros are named in the reading and nothing links them to the count. |
| proof | Chebotarev's density theorem for every Galois extension, by reduction to cyclic and cyclotomic ones | How often does each symmetry occur as a Frobenius element? | nt.frobenius.density states it without proof; the cyclotomic case is proved. |
| statement | Tate's functional equation for the zeta function of a number field | What are the characters of the adeles? | The family's natural summit; self-duality is held. |
| statement | Local class field theory: the reciprocity map and the existence theorem (through Lubin–Tate extensions) | What does a formal group generate? | The question itself. |
| example | The rank of three curves computed by descent: $0$, $1$ and $2$ | Why do finitely many points generate all? | The second and third reading prove finiteness and never compute a group. |
| statement | Hasse's bound $\|\#E(\mathbb{F}_p) - p - 1\|\le 2\sqrt p$ for every elliptic curve | How many points are there modulo a prime? | The library counts points for special curves; the general bound is what cryptography and modularity use. |
| statement | On cusp forms for $\mathrm{SL}_2(\mathbb{Z})$ the Hecke operators commute and are self-adjoint, so there is a basis of eigenforms, and the series $\sum a_n n^{-s}$ of a normalised eigenform is a product over the primes | Which forms have multiplicative coefficients? | nt.modforms.hecke defines $T_p$ and proves the case of $\Delta$; the general theorem is absent. |

### Combinatorics

| Kind | What | For | Why |
|---|---|---|---|
| statement | The theorem of Robertson and Seymour (quoted) with the case of trees by Kruskal | How much is a graph like a tree? | logic-termination/3 proves the case of trees; the two trees of the library do not know each other. |
| example | An explicit family of expanders (Margulis or a zig-zag product) with a bound for the gap | What does electricity know about spanning trees? | Expanders are used and none is shown. |

### Probability

| Kind | What | For | Why |
|---|---|---|---|
| statement | Donsker's theorem: rescaled random walks converge to Brownian motion | Why do all walks have the same limit? | The question of the inquiry is this theorem. |

### Dynamics

| Kind | What | For | Why |
|---|---|---|---|
| statement | Period doubling in a one-parameter family of interval maps (the bifurcation theorem) | What does period three imply? | The library has the start and the end of the passage. |
| statement | The kneading sequence decides the order of the quadratic family (statement, first cases) | What does period three imply? | Links intervals to symbols. |
| statement | Furstenberg's correspondence principle | What does Furstenberg's idea say about numbers? | The bridge between dense sets of integers and measure-preserving systems. |
| statement | The variational principle: topological entropy is the supremum of the measure entropies | How fast do orbits separate? | Both entropies are held and never compared. |
| statement | The Mandelbrot set is connected (Douady and Hubbard) | What does the map of all the parameters look like? | The family has the dichotomy and the definition; this is the theorem of the picture. |
| statement | Mahler's compactness criterion | What is the space of lattices? | The first theorem on the space of lattices. |
| statement | Dani's correspondence: a number is badly approximable exactly when an orbit is bounded | What is the space of lattices? | The answer to the question; nt-continued-fractions/2 is the other side. |
| statement | Siegel's theorem on linearisation near an irrationally indifferent fixed point, for Diophantine rotation numbers | What survives when a regular motion is disturbed? | No atom on small divisors. This is the simplest complete case. |
| statement | The theorem of Kolmogorov, Arnold and Moser (statement for the standard map, quoted) | What survives when a regular motion is disturbed? | Where the road leads. |

### Computation

| Kind | What | For | Why |
|---|---|---|---|
| statement | The class BPP has polynomial circuits (Adleman) and lies in the second level of the polynomial hierarchy (Sipser, Gács, Lautemann) | Can the coins be replaced? | The question of the title. |
| statement | A two-approximation for vertex cover, a logarithmic one for set cover, and the $0.878$ approximation of Goemans and Williamson for the largest cut | When does a simple rule come close? | The inquiry has no approximation algorithm at all. |
| statement | If the travelling salesman problem without the triangle inequality has a polynomial-time approximation within a constant factor then P = NP | When does a simple rule come close? | The other half. |
| statement | The group of an elliptic curve in key exchange, and why the generic square-root methods are the best generic ones (Shoup) | How hard is it to undo a power? | The library has the methods and the curve; the bound that gives trust is missing. |
| definition | An interactive proof and a zero-knowledge proof, with the protocols for graph non-isomorphism and three-colouring | What does an interactive proof add? | No atom on the inquiry. |
| statement | The sum-check protocol | What does an interactive proof add? | The one algebraic idea behind the strong theorems. |
| statement | Shor's algorithm: period finding by the Fourier transform on $\mathbb{Z}/N$ and the reduction from factoring | What does one question instead of many mean? | The finite Fourier transform and continued fractions are held; the algorithm everyone asks for is absent. |

### Mathematics of nature

| Kind | What | For | Why |
|---|---|---|---|
| statement | The Legendre transform carries the Lagrangian equations to Hamilton's | What is phase space? | Both sides are held and the passage is not. |
| statement | The Lorentz group as the isometries of the form $t^2 - x^2 - y^2 - z^2$, its components, and its double cover by $\mathrm{SL}_2(\mathbb{C})$ | What follows if light has the same speed for everyone? | Forms, spinors and Möbius maps are held; the example that joins them is absent. |
| statement | Addition of velocities, time dilation and the reversed triangle inequality | What follows if light has the same speed for everyone? | The physical content. |
| definition | A connection on a vector bundle, its curvature, and Maxwell's equations as $dF = 0$, $d{\star}F = J$ | What does parallel transport measure? | The question of the inquiry. |
