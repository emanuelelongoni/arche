# Second selection

Selected by Opus 5.6 on 23 December 2026, after the first 57 families were written. The owner's request: "If you finish work, open new level-0 tickets and work on them." The rules are those of the [README](README.md). Corrections found by GPT-6.3 Astra stand under each family and replace the text above them.

# T58 | Matroids | comb-matroids | comb.matroids
Needs: T01, T37.
- **matroid** Finite matroids by independent sets. **bases** Equal size of bases, and the exchange property characterises them. **rank** Submodular rank functions characterise matroids. **graphic** **linear** Forests of a graph and independent columns are matroids. **dual** Complements of bases are the bases of a matroid. **false-representable** The non-Pappus or Fano matroid is not linear over every field: Fano is linear exactly in characteristic 2.
- **greedy** The greedy algorithm finds a heaviest independent set for all weights exactly for matroids. **strong-exchange** Symmetric exchange of bases. **union** Rank of a union of matroids. **intersection** Edmonds' min-max theorem. **rado** Rado's theorem on independent transversals, with Hall as the free case. **tree-packing** Nash-Williams–Tutte from matroid union.

# T59 | Graphs and their matrices | comb-spectra | comb.spectra
Needs: T07, T37.
- **walks** Powers of the adjacency matrix count walks. **bipartite** The spectrum is symmetric exactly for bipartite graphs. **largest** Average and maximal degree bound the largest eigenvalue. **colouring** Wilf's bound. **hoffman** Hoffman's bound for independent sets in regular graphs. **moore** Hoffman–Singleton: a Moore graph of diameter 2 has degree 2, 3, 7 or 57.
- **laplacian** Kernel and components. **matrix-tree** *Proofs:* (a) Cauchy–Binet; (b) deletion and contraction. **cayley** Cayley's formula as a case, linked to the held proofs. **mixing** The expander mixing lemma. **cheeger-easy** The easy half of Cheeger's inequality; the hard half by a sweep. **resistance** Effective resistance as a quotient of spanning tree numbers.

# T60 | Colourings and planar graphs | comb-chromatic | comb.chromatic
Needs: T37.
- **polynomial** The number of proper colourings is a polynomial. *Proofs:* (a) deletion and contraction; (b) partitions into independent sets; (c) inclusion–exclusion over edges. **acyclic** Stanley: the value at −1 counts acyclic orientations. **gallai-roy** Longest directed paths and colours. **brooks** Brooks' theorem. **mycielski** Graphs without triangles and with large chromatic number. **line** Vizing's theorem. **interval** Interval graphs are perfect. **stable** Galvin or Gale–Shapley: stable matchings exist, *proofs:* (a) proposals; (b) Tarski's fixed point theorem.
- **maps** Combinatorial maps: a pair of permutations, faces, Euler's formula for genus zero defined by them. **five** Six colours by degree five for graphs with at most 3n−6 edges in every subgraph; five colours only for combinatorial maps and with a complete proof.

# T61 | Markov chains | prob-chains | prob.chains
Needs: T12, T39.
- **chain** Finite chains and powers of the matrix. **stationary** Existence. *Proofs:* (a) averages and compactness; (b) return times; (c) the Markov chain tree formula. **convergence** Irreducible aperiodic chains converge. *Proofs:* (a) coupling; (b) contraction in total variation. **false-periodic** **reversible** Detailed balance and real eigenvalues. **hitting** Hitting times as the least nonnegative solution. **kac** The mean return time is the inverse stationary weight. **harmonic** The maximum principle and electric networks. **shuffle** The top-to-random shuffle mixes after about n log n steps. **metropolis** **ehrenfest**

# T62 | Codes and information | prob-codes | prob.codes
Needs: T38, T39.
- **kraft** Kraft's inequality and its converse. **mcmillan** The same for uniquely decodable codes. **huffman** Optimality. **entropy-chain** Chain rule, data processing, Fano's inequality. **relative** Relative entropy is nonnegative. *Proofs:* (a) Jensen; (b) the log-sum inequality. **pinsker** **singleton** **hamming-perfect** Hamming codes are perfect. **gilbert-varshamov** **plotkin** **noisy-channel** Shannon's theorem for the binary symmetric channel by a random linear code. **secrecy** Perfect secrecy needs as many keys as messages.

# T63 | Games and votes | comb-choices | comb.choices
Needs: T11, T30, T31.
- **sperner** Sperner's lemma. **brouwer-sperner** Brouwer's theorem for simplices by Sperner. **nash** Nash equilibria from Brouwer. **potential** Congestion games have pure equilibria. **zermelo** Finite games of perfect information are determined. **chomp** Strategy stealing. **arrow** *Proofs:* (a) decisive sets and ultrafilters; (b) a pivotal voter. **gibbard-satterthwaite** **may** May's theorem. **condorcet** Cycles of majorities. **ballot-median** Single-peaked preferences and the median voter. **shapley** The Shapley value is characterised by its axioms. **fair-division** An envy-free division by Sperner.

# T64 | Finite automata and languages | logic-automata | logic.automata
Needs: nothing.
- **automaton** Deterministic and nondeterministic automata accept the same languages. **kleene** Regular expressions. **myhill-nerode** The minimal automaton. *Proofs of minimality:* (a) quotients of the language; (b) Brzozowski's double reversal. **pumping** and **false-pumping** A nonregular language that satisfies the pumping lemma. **syntactic** Recognition by finite monoids. **rational-series** A rational generating function counts the words of a regular language. **higman** Higman's lemma, and languages closed under subwords are regular. **two-way** Two-way automata accept only regular languages. **context-free** Grammars, pumping, and a language that is not context-free. **palindromes**

# T65 | Roots of polynomials | ring-roots | ring.roots
Needs: T10, T20.
- **resultant** The Sylvester determinant and common factors; the product formula. *Proofs:* (a) roots; (b) the determinant of multiplication. **discriminant** **bezout-curves** Two plane curves without a common component meet in at most mn points. **descartes** The rule of signs. **sturm** Sturm's theorem. **newton-real** Newton's inequalities for real-rooted polynomials. **gauss-lucas** **lagrange-interpolation** **mason-stothers** With Fermat's equation for polynomials. **false-mason-p** **sum-squares** A nonnegative real polynomial in one variable is a sum of two squares. **motzkin** This fails in two variables. **cyclotomic** Irreducibility of cyclotomic polynomials. *Proofs:* (a) Dedekind by reduction; (b) prime powers by Eisenstein and the comparison. **hilbert-90-quadratic** Rational points on conics by lines.

# T66 | Tableaux and symmetric functions | comb-tableaux | comb.tableaux
Needs: T34.
- **rsk** The Robinson–Schensted correspondence is a bijection. **square-sum** The squares of the numbers of tableaux add up to n!. *Proofs:* (a) insertion; (b) up and down operators on Young's lattice. **greene-first** Longest increasing sequences. **symmetry** Inverse permutations exchange the tableaux; involutions. **hook** The hook length formula. *Proof:* the hook walk. **lgv** Nonintersecting paths. **schur** Schur polynomials are symmetric. *Proof:* Bender–Knuth involutions. **jacobi-trudi** By nonintersecting paths. **cauchy-identity**

# T67 | Gröbner bases and Hilbert functions | ring-groebner | ring.groebner
Needs: T51.
- **dickson** *Proofs:* (a) induction; (b) Hilbert's basis theorem. **monomial-orders** **division** **basis** Existence and unique remainders. **buchberger** The criterion. **termination** **reduced** **elimination** **hilbert-function** The Hilbert function agrees with a polynomial from some point on. **macaulay** An ideal and its initial ideal have the same Hilbert function. **membership** **false-order** A remainder that depends on the order of division. **automatic-proof** A theorem of plane geometry by ideal membership.

# T68 | Ideals in quadratic number rings | nt-ideals | nt.ideals
Needs: T16, T51, T55.
- **integers** The ring of integers of a quadratic field. **norm-ideal** **factorisation** Unique factorisation of ideals, by the product with the conjugate ideal. **split** How primes split. **class-finite** *Proofs:* (a) Minkowski; (b) a pigeonhole argument by Hurwitz. **class-five** ℤ[√−5] has two classes. **heegner-small** The fields with discriminants −3, −4, −7, −8, −11, −19 have one class. **euclid** Euclidean ones among them, and −19 is a principal ideal domain that is not Euclidean. **rabinowitsch** n²+n+41. **mordell** Equations y²=x³+k by ideals. **forms-classes** Classes of forms and ideals. **units-real** Units of real quadratic rings.

# T69 | Quaternions and rotations | geo-quaternions | geo.quaternions
Needs: T07.
- **quaternions** Norm and inverse. **rotation** Unit quaternions map two to one onto rotations of space. **false-section** No continuous choice of the unit quaternion. **four** Rotations of four-dimensional space by two quaternions. **frobenius** Real division algebras are ℝ, ℂ, ℍ. **hurwitz** Composition algebras have dimension 1, 2, 4, 8. **hopf** The Hopf map and its fibres. **euler-angles** **general-quaternion** Quaternion algebras split exactly if the norm form has a zero. **hurwitz-integers** The four squares theorem by Hurwitz quaternions, as a new proof of the statement held in T16.

# T70 | Lie algebras | ring-lie | ring.lie
Needs: T09, T49.
- **lie** Definition, derivations, matrices. **engel** *Proof:* a normaliser. **lie-theorem** Over algebraically closed fields of characteristic zero. **false-lie-p** Failure in characteristic p. **sl2** The irreducible representations of sl₂. **sl2-reducible** Complete reducibility. *Proof:* the Casimir element. **killing** Cartan's criterion. **semisimple** Sum of simple ideals. **heisenberg** No finite-dimensional representation of the relation [p,q]=1 in characteristic zero. *Proofs:* (a) trace; (b) norms, for bounded operators. **free-dimension** Witt's formula for free Lie algebras, only with a complete proof.

# T71 | Linear differential equations | ana-ode | ana.ode
Needs: T26.
- **exponential** The matrix exponential solves x'=Ax. **commuting** exp(A+B) for commuting matrices and failure otherwise. **trace** det exp A = exp tr A. *Proofs:* (a) triangular form; (b) Liouville's formula. **variation** Variation of constants. **stability** Eigenvalues with negative real part. **lyapunov** Lyapunov's function. **sturm-separation** **sturm-comparison** **constant-coefficients** Solutions of linear recurrences and equations by the same algebra. **floquet** Periodic coefficients. **boundary** Green's function for −u''=f. **false-blow-up** A solution that ends in finite time. **kepler** Kepler's laws from Newton's law. **planar-energy** Conserved quantities and the pendulum.

# T72 | Hilbert spaces and compact operators | ana-hilbert | ana.hilbert
Needs: T57.
- **orthonormal** Bessel, Parseval and bases. **separable** All separable infinite-dimensional spaces are isomorphic. **compact-operator** Limits of finite rank operators. **spectral-compact** The spectral theorem for compact self-adjoint operators. **fredholm** The Fredholm alternative. **hilbert-schmidt** Integral operators. **lax-milgram** **weak** Bounded sequences have weakly convergent subsequences. **spectrum** The spectrum of a bounded operator is compact and not empty. **spectral-radius** **false-eigenvalue** An operator without eigenvalues. **uncertainty** Heisenberg's inequality. **von-neumann-inequality** Only with a complete proof. **reproducing** Reproducing kernels.

# T73 | The Gamma function and special values | ana-gamma | ana.gamma
Needs: T23, T28, T29.
- **gamma** Integral, functional equation. **bohr-mollerup** **beta** *Proofs:* (a) a double integral; (b) the characterisation. **gauss-integral** *Proofs:* (a) polar coordinates; (b) Wallis; (c) Gamma at one half. **reflection** *Proofs:* (a) the product of the sine; (b) an integral. **duplication** **stirling** *Proofs:* (a) Laplace's method; (b) sums. **ball-volume** **bernoulli** Bernoulli numbers and sums of powers. **zeta-even** **euler-maclaurin** **zeta-functional** The functional equation by theta series, only with a complete proof. **wallis**

# T74 | Dynamical systems | top-dynamics | top.dynamics
Needs: T17, T30.
- **minimal** Minimal sets exist. **recurrent** Birkhoff's recurrence theorem. **multiple** Van der Waerden's theorem by topological dynamics. **rotation-number** For homeomorphisms of the circle. **doubling** Periodic points are dense, a dense orbit. **shift** Symbolic dynamics and a conjugacy. **conjugacy-tent** The tent and the logistic map. **sharkovsky-three** Period three gives all periods. **sharkovsky** Sharkovsky's theorem, only with a complete proof. **entropy** Topological entropy of the shift. **golden-shift** The golden mean shift and its periodic points. **hutchinson** Attractors of finitely many contractions. **false-minimal**

# T75 | Simplicial complexes | top-simplicial | top.simplicial
Needs: T50, T63.
- **complex** Chains and the boundary; the boundary of a boundary is zero. **homology** **components** **cone** Cones have no homology. **sphere** The boundary of a simplex. **euler-poincare** **mayer-vietoris** **collapse** Elementary collapses preserve homology. **nerve** The nerve of a cover by subcomplexes, for homology. **surfaces** Torus, projective plane and Klein bottle by triangulations. **euler-poset** The Euler characteristic and the Möbius function. **lefschetz** Lefschetz' fixed point theorem for simplicial maps. **evasive** Collapsible complexes and a game. **false-homology** Two complexes with equal homology that are not homotopy equivalent.

# T76 | Cooperation between counting and geometry | comb-incidence | comb.incidence
Needs: T38, T56.
- **incidence-field** The Cauchy–Schwarz bound for points and lines in a plane over any field. **sharp-field** It is sharp in finite planes. **kakeya** Dvir's theorem. **nikodym** **joints** The joints theorem. **distinct** Two-distance sets. **unit-distances** The bound of order n^{3/2}. **sum-product-real** Elekes' argument, only from a stated Szemerédi–Trotter theorem. **plunnecke** Petridis' proof. **ruzsa** The triangle and covering inequalities. **freiman-torsion** Sets with small doubling in groups of bounded exponent. **bsg** Only with a complete proof. **capset** The polynomial bound for cap sets. **sunflower** *Proofs:* (a) Erdős–Rado; (b) slice rank for three sets.

# T77 | Moments and limit theorems | prob-limits | prob.limits
Needs: T28, T57.
- **weak-convergence** On the real line, equivalent forms. **helly** **characteristic** Characteristic functions determine laws. **levy** Lévy's continuity theorem. **clt** The central limit theorem. *Proofs:* (a) characteristic functions; (b) Lindeberg's replacement. **poisson** The law of small numbers. *Proofs:* (a) generating functions; (b) coupling, with an error bound. **zero-one** Kolmogorov's law. **martingale-convergence** Doob, by upcrossings. **three-series** Only the direction needed for random signs. **false-moments** Two laws with the same moments. **chernoff** Large deviations for coin tosses. **normal-numbers** Almost all numbers are normal.
