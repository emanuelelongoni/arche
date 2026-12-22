# T33 | Counting twice | comb-counting | comb.count
Needs: nothing.
- **binomial-theorem** *Proofs:* (a) choose a factor's term; (b) induction; (c) Taylor. **pascal**, **symmetry**, **hockey-stick**, **vandermonde** Σ(m choose i)(n choose k-i)=(m+n choose k), *each with* (a) counting and (b) polynomials. **sum-of-squares** Σ(n choose k)²=(2n choose n). *Also* (c) lattice paths.
- **even-odd** A nonempty finite set has as many subsets of even as of odd size. *Proofs:* (a) toggle one element; (b) (1-1)^n. **stars-bars**. **inclusion-exclusion** *Proofs:* (a) a point is counted once; (b) product of indicators; (c) Möbius inversion. **derangements** The number is n!Σ(-1)^k/k!. *Proofs:* (a) inclusion and exclusion; (b) recursion; (c) generating function. **surjections**, **stirling-numbers** x^n=ΣS(n,k)x(x-1)…(x-k+1).
- **catalan** (2n choose n)/(n+1) counts balanced words. *Proofs:* (a) reflection; (b) cyclic shifts (one in n+1); (c) generating function. **ballot** The ballot theorem. **catalan-bijections** Binary trees, triangulations, noncrossing partitions.
- **fibonacci** Tilings by 1 and 2; gcd(F_m,F_n)=F_gcd(m,n); Cassini's identity. *Proofs of Cassini:* (a) determinants; (b) tilings. **zeckendorf**. **sums-of-powers** Σk³=(Σk)², *with* (a) induction (b) counting (c) a picture made exact.
- **orbit-necklaces** The number of necklaces with n beads in k colours. **handshake** A finite graph has an even number of vertices of odd degree.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *catalan*: Equal numbers of opening and closing symbols alone give binom(2n,n) words. Instead: Require every prefix to have at least as many opening as closing symbols.
- *catalan (b)*, the proof: Balanced words can have periodic rotations and several good starting positions. Instead: Apply the cycle lemma to n+1 opening and n closing symbols, then remove the initial opening symbol.
- *binomial-theorem (c)*, the proof: Ordinary Taylor coefficients require factorial division, which fails in positive characteristic. Instead: Prove the polynomial identity over Q and descend through Z, or use Hasse derivatives.
- *sum-of-squares (c)*, the proof: Splitting a lattice path halfway gives precisely the subset split in the counting proof of Vandermonde. Instead: Use a genuinely different path argument or record this as an interpretation of the counting proof.

**Already in the library.** Open these first. Cite them, and write only what is missing.

- *orbit-necklaces*: `grp.actions.necklace-count`, exact for n≥1, with rotation-cycle and least-period proofs.

**Hard to certify with the pinned Mathlib.** Do these last, and leave them open if the route cannot be formalised.

- *catalan-bijections*: Explicit mutually inverse constructions for triangulations, trees and noncrossing partitions require substantial additional combinatorial infrastructure.
- *derangements*: The exponential generating function route needs a formal labelled-enumeration development.

**Begin with:** pascal, vandermonde, even-odd.

# T34 | Generating functions and partitions | comb-partitions | comb.partitions
Needs: nothing. Identities are in formal power series over a commutative ring or a field of characteristic 0.
- **ring** Units and composition of formal power series. **exp-log**. **linear-recurrence** A sequence satisfies a linear recurrence with constant coefficients iff its series is rational. **lagrange-inversion** *Proofs:* (a) residues; (b) cycle lemma. **exponential-formula** Connected structures.
- **odd-distinct** As many partitions of n into odd parts as into distinct parts. *Proofs:* (a) generating functions; (b) Glaisher's bijection. **conjugate** Partitions with largest part k and with k parts. **self-conjugate** and distinct odd parts. **durfee**.
- **pentagonal** Euler's pentagonal number theorem. *Proofs:* (a) Franklin's involution; (b) algebraic. **recursion** For p(n). **jacobi-triple** *Proofs:* (a) functional equation; (b) electrons and holes.
- **gaussian-binomial** q-binomials count subspaces, partitions in a rectangle and words by inversions; the q-binomial theorem. **inversions-major** Inversions and major index are equidistributed on S_n (Foata or generating functions).
- **coins** The number of ways to write n with coprime parts a,b; the largest number not representable by coprime a,b≥2 is ab-a-b. **money-asymptotic** The number of partitions of n into parts from a finite set with gcd 1 is asymptotic to n^(k-1)/((k-1)!Πa_i).

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *ring*: Arbitrary formal series cannot always be composed, as substituting 1 into Σxⁿ shows. Instead: Require the inner series to have zero constant coefficient, or give a more general sufficient condition such as nilpotence.
- *exp-log*: Characteristic zero alone does not supply factorial inverses, even over Z. Instead: Use a commutative Q-algebra, with exp on series of constant term zero and log on series of constant term one.
- *linear-recurrence*: Rationality over a fraction field need not yield a monic recurrence over the coefficient ring. Instead: Work over a field, or define rationality by QF=P with Q(0) a unit and require an eventual monic recurrence.
- *lagrange-inversion*: The usual divided coefficient formula is unavailable over arbitrary commutative rings. Instead: Use a Q-algebra and require an invertible linear coefficient for compositional inversion, or state the integral coefficient identity.
- *exponential-formula*: Ordinary exponential generating functions involve factorial denominators. Instead: Use a Q-algebra and labelled structures with no empty connected component.
- *conjugate*: The empty partition has zero parts and no largest part. Instead: Take k≥1 or assign largest part zero to the empty partition.
- *gaussian-binomial*: Rectangle partitions and words are counted by coefficients, whereas subspaces are counted by evaluation. Instead: State the area and inversion generating polynomials and evaluate at prime powers for subspaces.
- *coins*: Coprimality alone permits zero or negative denominations and infinitely many representations. Instead: Require positive integers a,b and nonnegative integer multiplicities.
- *money-asymptotic*: A finite set of gcd 1 can contain zero or negative integers. Instead: Require a nonempty finite set of positive integers, with k its cardinality.
- *jacobi-triple (a)*, the proof: The functional equation determines the Laurent coefficients only up to a common factor. Instead: Supply an independent constant-term evaluation or normalization.

**Already in the library.** Open these first. Cite them, and write only what is missing.

- *ring*: `ring.seq.series.unit`, partly: the unit criterion already has recursive and geometric proofs, composition remains.
- *gaussian-binomial*: `grp.linear.counting-subspaces`, partly: the subspace formula already has ordered-basis and orbit-stabiliser proofs, the polynomial enumerations and q-binomial theorem remain.

**Hard to certify with the pinned Mathlib.** Do these last, and leave them open if the route cannot be formalised.

- *lagrange-inversion*: Formal residue substitution and the weighted cycle-lemma route need separate developments.
- *jacobi-triple*: The electrons-and-holes bijection requires formal infinite configurations, charge and energy bookkeeping.
- *money-asymptotic*: General restricted-partition asymptotics require a substantial coefficient or quasipolynomial argument.

**Begin with:** odd-distinct, conjugate, recursion.

# T35 | Order in disorder | comb-ramsey | comb.ramsey
Needs: nothing.
- **pigeonhole** Finite and infinite forms. **divides** Among n+1 of the numbers 1..2n one divides another. **coprime-pair** and two are coprime. **subset-sum** Among n integers a nonempty subset has sum divisible by n. **erdos-szekeres** A sequence of ab+1 distinct reals has an increasing subsequence of length a+1 or a decreasing one of length b+1. *Proofs:* (a) labels; (b) Dilworth or Mirsky.
- **ramsey** Finite Ramsey theorem for graphs with bound (s+t-2 choose s-1). **r33** R(3,3)=6. *Proofs of the upper bound:* (a) a vertex with three equal edges; (b) counting two-coloured angles (Goodman). **lower** R(k,k)>2^(k/2) for k≥3, by counting. **infinite-ramsey** *Proofs:* (a) successive choices; (b) an ultrafilter. **finite-from-infinite** By compactness. **hypergraph** For r-subsets.
- **schur** For every finite colouring of ℕ_{>0}, x+y=z has a solution in one colour. **fermat-mod-p** x^n+y^n=z^n has nonzero solutions mod p for all large p. **van-der-waerden** *Proofs:* (a) colour focusing; (b) from Hales–Jewett. **hales-jewett**. **hindman** By an idempotent ultrafilter.
- **happy-ending** Among 5 points in general position 4 are in convex position; for every n some N works. *Proofs:* (a) Ramsey for 4-sets; (b) cups and caps.
- **konig-lemma** An infinite finitely branching tree has an infinite path.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *subset-sum*: For n=0 there is no nonempty subset. Instead: Require n≥1 and select a nonempty subset of indices, allowing repeated integer values.
- *fermat-mod-p*: Exponent zero gives 1+1=1, and the threshold cannot be uniform in n since n=p−1 fails. Instead: For each fixed positive integer n, all sufficiently large primes p admit a solution with xyz nonzero modulo p.
- *happy-ending*: General position does not imply the assertion in arbitrary dimension or for arbitrary point configurations outside the plane. Instead: Specify points in the real plane with no three collinear.
- *happy-ending (a)*, the proof: Ramsey on four-subsets gives an eventual bound and does not establish the five-point base case. Instead: Prove the five-point lemma independently, then exclude a homogeneous nonconvex five-set.
- *happy-ending (b)*, the proof: The standard cups-and-caps bound for four points is seven, not five. Instead: Give a separate sharp five-point proof and use cups and caps for the general existence statement.
- *erdos-szekeres (b)*, the proof: Mirsky proved by longest-chain levels reproduces the increasing-subsequence labels argument. Instead: Use independently established Dilworth and a chain partition for the second route.

**Already in the library.** Open these first. Cite them, and write only what is missing.

- *erdos-szekeres*: `grp.order.height-and-levels`, partly: the general poset size bound and height-label argument are present, the sequence-order specialization remains.

**Hard to certify with the pinned Mathlib.** Do these last, and leave them open if the route cannot be formalised.

- *happy-ending*: The planar orientation, convex-position and cups-and-caps arguments need extensive geometric combinatorics.
- *lower*: A complete counting certificate needs the finite colouring space, monochromatic clique counts and strict exponential estimates together.

**Begin with:** pigeonhole, divides, subset-sum.

# T36 | Chains, antichains and matchings | comb-order | comb.order
Needs: nothing. Posets and graphs are finite unless said.
- **mirsky** The longest chain has as many elements as the least number of antichains covering P. **dilworth** The largest antichain and chain covers. *Proofs:* (a) induction (Galvin); (b) from König; (c) Hall. **dilworth-infinite** For finite width, by compactness.
- **sperner** The largest antichain of subsets of an n-set has (n choose ⌊n/2⌋) elements. *Proofs:* (a) counting maximal chains (LYM); (b) symmetric chains; (c) matchings between levels. **littlewood-offord** For reals of absolute value ≥1. **erdos-ko-rado** For n≥2k. *Proofs:* (a) cyclic orders (Katona); (b) eigenvalues or shifting.
- **hall** *Proofs:* (a) induction by critical sets (Halmos–Vaughan); (b) augmenting paths; (c) removing edges (Rado); (d) from maximum flow. **hall-infinite** By compactness; **false-infinite-hall** when degrees are infinite. **konig** Matching and cover in bipartite graphs. *Proofs:* (a) Hall; (b) alternating paths; (c) duality. **menger** For vertices. **max-flow** For integer capacities.
- **regular-bipartite** A k-regular bipartite graph, k≥1, has a perfect matching. **latin** Every latin rectangle extends to a latin square. **coset-representatives** One set of common representatives for left and right cosets of a finite-index subgroup. **stable** Stable matchings exist. *Proof:* Gale–Shapley; and the proposing side does best.
- **mobius-poset** Möbius inversion on locally finite posets; **hall-chains** Philip Hall's formula by chains; **weisner**. **birkhoff-lattice** A finite distributive lattice is the lattice of lower sets of its join-irreducibles. **knaster-tarski**; **schroder-from-tarski**.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *littlewood-offord*: The sharp central-binomial bound fails for closed intervals of length two, already for one coefficient equal to 1. Instead: Use an open interval of length two or a half-open interval of length two for signed sums.
- *erdos-ko-rado*: The usual binom(n−1,k−1) formulation and cyclic proof require positive k. Instead: Require 1≤k and 2k≤n, or treat k=0 separately with an explicit intersection convention.
- *hall-infinite*: Finite-subfamily Hall inequalities alone do not ensure a matching for arbitrary infinite neighbourhoods. Instead: Require finite neighbourhoods on the side to be saturated and Hall's inequality for every finite subset of that side.
- *false-infinite-hall*: Infinite degrees alone do not imply failure, and no witness is specified. Instead: Refute sufficiency using A₀=ℕ and Aᵢ₊₁={i} for i∈ℕ, which satisfy even the cardinal Hall inequalities but have no transversal.
- *stable*: Proposer optimality in the usual form requires a preference model, and arbitrary ties invalidate that conclusion. Instead: State finite bipartite matching with strict preferences, specify acceptability, and compare each proposer across stable matchings.
- *dilworth (c)*, the proof: Passing through the usual Hall deficiency formula and the bipartite minimum-cover theorem can duplicate route (b). Instead: Derive the chain partition directly from Hall with dummy vertices, without invoking König.
- *konig (c)*, the proof: Linear programming duality alone gives fractional optima. Instead: Prove integrality for the bipartite incidence matrix or give an integral flow construction.

**Already in the library.** Open these first. Cite them, and write only what is missing.

- *mirsky*: `grp.order.finite-poset-antichain-cover`, partly: exact for nonempty finite posets, the empty case remains.
- *mirsky*: `grp.order.height-and-levels`, partly: both the height partition and maximal-element peeling proofs are present for nonempty posets.
- *coset-representatives*: `x.grp.cosets.cosets.19.solution`, partly: finite groups by double-coset pairing, extend to finite index by passing to the quotient by the core.
- *knaster-tarski*: `grp.order.knaster-tarski`, exact, including the complete lattice of fixed points and the meet-of-prefixed-points proof.
- *schroder-from-tarski*: `x.grp.order.lattice.13.solution`, exact, including the monotone powerset map and fixed-point proof.

**Hard to certify with the pinned Mathlib.** Do these last, and leave them open if the route cannot be formalised.

- *konig*: The linear programming route needs bipartite integrality and a compatible duality theory.
- *stable*: Deferred acceptance, its termination and the rejection invariant for proposer optimality need a dedicated matching formalization.
- *menger*: The vertex-splitting route needs integral flow decomposition and disjoint-path reconstruction.

**Begin with:** hall, regular-bipartite, sperner.

# T37 | Graphs | comb-graphs | comb.graphs
Needs: nothing. Graphs are finite and simple.
- **tree** Equivalent descriptions of trees. **spanning**. **cayley-formula** n^(n-2) labelled trees on n≥1 vertices (n=1 gives 1). *Proofs:* (a) Prüfer words; (b) Joyal's functions with two marked vertices; (c) Pitman's double count; (d) the matrix-tree theorem. **comparison** **matrix-tree** *Proofs:* (a) Cauchy–Binet; (b) deletion and contraction.
- **eulerian** A connected graph has a closed walk using each edge once iff all degrees are even. **bipartite** iff no odd cycle. **dirac** For n≥3 with minimum degree ≥n/2 there is a Hamiltonian cycle. **ore**.
- **mantel** A triangle-free graph has at most n²/4 edges. *Proofs:* (a) induction; (b) Cauchy–Schwarz; (c) largest independent set; (d) moving weights (Motzkin–Straus). **turan** *Proofs:* (a) induction; (b) Zykov symmetrisation; (c) random order (Caro–Wei). **comparison**.
- **euler-formula** V-E+F=2 for connected plane graphs, *in the combinatorial form of maps given by permutations or of planar maps defined by faces; say which definition is formalised.* **k5** and **k33** From the edge bound.
- **colouring** χ≤Δ+1; **brooks** *if a full proof can be certified*; **five-colours** *only with the planar definition above.* **chromatic-polynomial** By deletion and contraction. **erdos-girth** Graphs of large girth and chromatic number, by the probabilistic method. **mycielski** Triangle-free graphs of any chromatic number.
- **friendship** If any two distinct people have exactly one common friend, somebody is everybody's friend. *Proof:* eigenvalues. **moore** A regular graph of degree d, girth 5 with d²+1 vertices has d∈{2,3,7,57} (d≥2).

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *cayley-formula*: At n=1 the integer exponent n−2 is negative, and the Prüfer word length is undefined. Instead: State the singleton case separately and use n≥2 for the usual formula and coding.
- *euler-formula*: Arbitrary connected permutation maps can have positive genus, and a one-vertex edgeless map has no face cycles on darts. Instead: Require a spherical embedding or independently defined planar map, with one face for the isolated vertex.
- *friendship*: The empty graph satisfies the pair hypothesis vacuously but has no universal vertex. Instead: Require at least one vertex.
- *matrix-tree (b)*, the proof: Contracting an edge of a simple graph can create parallel edges, whose multiplicities affect both determinants and tree counts. Instead: Prove the recurrence for multigraphs or weighted graphs, discarding loops and retaining multiplicities.
- *turan (c)*, the proof: The ordinary averaged Caro–Wei estimate gives only the continuous bound, which can exceed the exact Turán number. Instead: Retain the degree sum of reciprocals and minimize it by discrete balancing in the complement.
- *euler-formula*, the proof: Defining planarity by the Euler characteristic would make the requested proof circular. Instead: Choose an independent planar construction or embedding criterion and prove the face-count identity.
- *k33*, the proof: The general simple planar bound E≤3V−6 permits K₃,₃. Instead: Derive the triangle-free planar bound E≤2V−4 using face lengths.

**Already in the library.** Open these first. Cite them, and write only what is missing.

- *spanning*: `grp.free.spanning-tree`, partly: existence and a shortest-path construction are present for connected based labelled graphs, the simple-graph formulation remains.

**Hard to certify with the pinned Mathlib.** Do these last, and leave them open if the route cannot be formalised.

- *five-colours*: Planar embeddings, cyclic neighbour order and the separation argument for Kempe chains are substantial missing infrastructure.
- *euler-formula*: A noncircular combinatorial planarity theory with face surgery and degeneracies is needed.
- *matrix-tree*: The deletion-contraction route needs multiplicity-preserving contraction and a compatible Laplacian determinant recurrence.

**Begin with:** tree, bipartite, mantel.

# T38 | Algebra that counts | comb-algebraic | comb.algebraic
Needs: nothing.
- **oddtown** At most n clubs of odd size with pairwise even intersections among n people. *Proofs:* (a) independence over 𝔽_2; (b) determinant of A^TA. **eventown** At most 2^⌊n/2⌋ with all sizes and intersections even. **fisher** Distinct sets with pairwise intersections of the same size λ≥1 number at most n. *Proof:* positive definite Gram matrix. **de-bruijn-erdos** n points not all on a line span at least n lines, combinatorial form. *Proofs:* (a) Fisher; (b) Conway's count.
- **graham-pollak** K_n is not a disjoint union of fewer than n-1 complete bipartite graphs. *Proofs:* (a) quadratic forms; (b) polynomial space (Vishwanathan or Tverberg). **two-distances** Upper bound (n+1)(n+4)/2 for point sets in ℝ^n with two distances. **equiangular** At most n(n+1)/2 lines in ℝ^n.
- **nullstellensatz-combinatorial** Alon's theorem. *Then* **cauchy-davenport**, **chevalley-warning** and **cube-hyperplanes** (covering all vertices of {0,1}^n but one needs n hyperplanes) from it. **cap-set** The bound by slice rank for 𝔽_3^n. **kakeya-finite** A set in 𝔽_q^n with a line in every direction has at least (q+n-1 choose n) points. **schwartz-zippel**.
- **hadamard-order** The order of a Hadamard matrix is 1, 2 or a multiple of 4. **paley** Construction for q≡3 mod 4. **codes** Singleton, Hamming and Plotkin bounds; **hamming-code** is perfect; **reed-solomon** meets the Singleton bound; **macwilliams** by finite Fourier analysis. **lights** The all-ones vector lies in the column space of A+I for a symmetric matrix A over 𝔽_2 with zero diagonal.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *eventown*: Repeated clubs would permit arbitrarily many copies of the empty set. Instead: Require a family of distinct subsets.
- *fisher*: For n=0 the singleton family containing the empty set satisfies the pairwise condition vacuously and exceeds n. Instead: Require n≥1 or at least two distinct sets.
- *equiangular*: Unrestricted affine lines include arbitrarily many parallel lines of common angle zero. Instead: Specify distinct one-dimensional linear subspaces of ℝⁿ.
- *kakeya-finite*: In dimension zero there are no directions, so the empty set satisfies the hypothesis and violates the bound. Instead: Require n≥1 and q a prime power.
- *paley*: Congruence modulo four alone does not supply a field of order q. Instead: Require q a prime power congruent to 3 modulo 4.
- *oddtown (b)*, the proof: Computing AᵀA=I over F₂ and taking determinants is the same independence argument as (a), and A itself need not be square. Instead: Use an integral Gram determinant with a genuinely separate rank argument or retain a single proof.
- *fisher*, the proof: The usual positive-diagonal-plus-rank-one argument needs care when a set has size exactly λ. Instead: Show at most one diagonal difference vanishes and the rank-one term controls that coordinate, treating singleton families separately.
- *de-bruijn-erdos (a)*, the proof: Applying Fisher to the original lines assumes that every two lines intersect, which need not hold. Instead: Apply Fisher to the distinct pencils of lines through points, whose pairwise intersections have size one.
- *chevalley-warning*, the proof: Merely deriving existence of a second zero from the combinatorial Nullstellensatz does not prove divisibility by the characteristic. Instead: Use its coefficient-sum form on the finite-field indicator polynomial and prove the full congruence.

**Already in the library.** Open these first. Cite them, and write only what is missing.

- *hamming-code*: `x.grp.pgroups.elementary-abelian.17.solution`, exact for binary Hamming codes with r≥2, including the disjoint-ball count.
- *hamming-code*: `grp.pgroups.hamming-code.proof-syndrome-homomorphism`, partly: binary syndrome decoding already proves unique nearest codewords, a general q-ary treatment remains.

**Hard to certify with the pinned Mathlib.** Do these last, and leave them open if the route cannot be formalised.

- *cap-set*: Slice rank, the diagonal tensor lower bound and the monomial-count estimate require substantial new theory.
- *macwilliams*: Finite-field character orthogonality must be connected to dual codes and complete weight-enumerator calculations.
- *two-distances*: The polynomial-space dimension argument requires a carefully formalized spanning family and evaluation independence.

**Begin with:** oddtown, eventown, lights.

# T39 | Chance on finite sets | prob-finite | prob.finite
Needs: nothing.
- **linearity** Of expectation without independence. **fixed-points** A random permutation has 1 fixed point on average. *Proofs:* (a) linearity; (b) orbit counting. **markov**, **chebyshev**, **weak-law**. **chernoff** For sums of independent ±1. **hoeffding** *For bounded variables.*
- **coupon**, **birthday** With exact formulas and bounds. **bayes**. **monty-hall** *as a problem with the hypotheses made explicit.* **false-pairwise** Pairwise independent and not independent. **simpson**.
- **ruin** Probability and duration in gambler's ruin. *Proofs:* (a) linear equations; (b) martingale. **ballot-again** By reflection. **arcsine-return** The probability of no return in 2n steps is (2n choose n)/4^n. **polya-one-two** Recurrence in dimensions 1 and 2, transience in 3.
- **max-cut** A graph with m edges has a cut of at least m/2. **tournament** Tournaments in which any k are beaten by one. **independent-set** Σ1/(d(v)+1). **crossing** *if planarity is available.* **local-lemma** Symmetric form. **second-moment**.
- **entropy** Entropy is at most the logarithm of the number of values; subadditivity; **shearer** and **loomis-whitney**. **kraft** and **source-coding** for prefix codes. **galton-watson** Extinction is certain iff mean ≤1 (excluding exactly one child always).
- **optional-stopping** For bounded stopping times of finite martingales. **azuma**.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *fixed-points*: The empty permutation has zero fixed points, and an arbitrary distribution need not have mean one. Instead: Use the uniform distribution on Sₙ for n≥1.
- *hoeffding*: Boundedness alone does not give the independent-sum concentration bound. Instead: Require independent variables with specified almost-sure bounds.
- *arcsine-return*: The formula fails for a biased walk or a walk with holding. Instead: Specify a simple symmetric nearest-neighbour walk on ℤ starting at zero, excluding time zero from returns.
- *tournament*: A tournament on fewer than k vertices satisfies the assertion vacuously. Instead: Require more than k vertices and a common dominator outside each k-set.
- *galton-watson*: Starting with no ancestors gives extinction even for supercritical offspring. Instead: Start with a positive finite number of ancestors and independent identically distributed offspring, excluding deterministic one-child reproduction.
- *false-pairwise*: No witness is specified. Instead: Use independent fair bits X,Y and X xor Y, whose pairs are independent while the triple satisfies a deterministic parity constraint.
- *ruin (b)*, the proof: The absorption time is generally unbounded, so bounded optional stopping alone cannot be applied directly. Instead: Stop at τ∧N, establish absorption and the necessary limiting estimates, and handle deterministic and fair cases separately.

**Already in the library.** Open these first. Cite them, and write only what is missing.

- *fixed-points*: `grp.actions.eg-symmetric-group-moments`, partly: the orbit-counting argument is present for n≥2, the singleton case and indicator-linearity route remain.

**Hard to certify with the pinned Mathlib.** Do these last, and leave them open if the route cannot be formalised.

- *polya-one-two*: The three-dimensional transience estimate and the bridge from return probabilities to recurrence require substantial random-walk theory.
- *galton-watson*: The branching process construction and extinction generating-function fixed-point argument need dedicated infrastructure.
- *crossing*: The probabilistic proof depends on a drawing and crossing-number theory beyond abstract graph planarity.

**Begin with:** linearity, fixed-points, max-cut.

# T40 | Infinite sets | set-size | set.size
Needs: nothing.
- **schroeder-bernstein** *Proofs:* (a) chains of ancestors; (b) a fixed point of a monotone map; (c) iterated images. **cantor** No surjection X→P(X). **countable-union** With its use of countable choice named. **rationals** *Proofs:* (a) pairs; (b) the Calkin–Wilf tree, each positive rational once. **algebraic-countable**.
- **continuum** ℝ, P(ℕ), ℕ^ℕ, ℝ^n and C(ℝ) have one size; there are more functions ℝ→ℝ. **square** |X×X|=|X| for infinite X, by Zorn. **sum** |X⊔Y|=max. **finite-subsets**. **infinite-dedekind** An infinite set has a countable subset, with its choice.
- **zorn-equivalents** Choice, Zorn, well-ordering, comparability. *A cycle.* **hartogs**. **zorn-without-ordinals** A direct proof. **basis-choice** *Quoted:* bases for all spaces give choice. **choice-surjection** Every surjection has a section iff choice.
- **konig-cardinal** Σκ_i<Πλ_i. **cofinality** The continuum is not ℵ_ω. **delta-system** Uncountably many finite sets contain an uncountable delta-system. **almost-disjoint** Continuum many infinite subsets of ℕ with finite pairwise intersections. *Proofs:* (a) approximations of reals; (b) branches of a tree. **uncountable-chain** An uncountable chain in P(ℕ).
- **plane-two-point** A set in the plane meeting each line in exactly two points. **hat-game** The prisoners and the axiom of choice. **vitali** A set that is not measurable. **banach-tarski-free** A free group of rank 2 in the rotations of space.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *continuum*: ℝ⁰ is a singleton. Instead: Require a positive finite n and specify continuous real-valued functions on ℝ.
- *sum*: Two singleton sets have disjoint union of size two and maximum cardinality one. Instead: Require at least one infinite summand and the relevant cardinal comparability under choice.
- *infinite-dedekind*: A countable subset can be empty, so the literal assertion needs no choice and does not express Dedekind infinitude. Instead: Require a countably infinite subset.
- *konig-cardinal*: The strict inequality fails without hypotheses, for example κ₁=λ₁=1. Instead: Require κᵢ<λᵢ for every index, with cardinal sums and products in the stated choice setting.
- *almost-disjoint (a)*, the proof: Encoding successive binary prefixes of reals reproduces the branch proof (b). Instead: Use ranges of rational sequences converging to distinct real limits and prove finite intersection by uniqueness of limits.

**Already in the library.** Open these first. Cite them, and write only what is missing.

- *schroeder-bernstein*: `x.grp.order.lattice.13.solution`, partly: route (b) is complete, the ancestor-chain and iterated-image proofs remain.
- *cantor*: `cat.transpose.cantor`, exact, including the fixed-point proof.
- *cantor*: `x.grp.order.sets-families-multisets.17`, exact in part (c), with the direct diagonal exercise.
- *rationals*: `x.grp.order.zorn-equivalents.05.solution`, partly: reduced numerator-denominator pairs ordered by height already give the enumeration, Calkin–Wilf remains.
- *square*: `grp.order.every-set-a-group.proof-finite-subsets-under-symmetric-difference`, partly: the statement is quoted as C1, its Zorn proof remains.
- *finite-subsets*: `grp.order.every-set-a-group.proof-finite-subsets-under-symmetric-difference`, partly: the finite-tuple injection argument is present conditional on cardinal squaring and Schröder–Bernstein.
- *infinite-dedekind*: `x.grp.order.zorn-equivalents.15.solution`, partly: part (b) gives the injection from ℕ for well-ordered infinite sets, applying the well-ordering theorem remains.
- *zorn-equivalents*: `grp.order.zorn-equivalents`, partly: choice, Zorn and well-ordering already occur in a cycle, comparability and its converse remain.
- *zorn-equivalents*: `x.grp.order.zorn-equivalents.15.solution`, partly: part (a) proves comparability via maximal partial injections, the converse remains.
- *zorn-without-ordinals*: `grp.order.zorn.proof-bound-of-a-maximal-chain`, partly: an ordinal-free route through Hausdorff maximality and Bourbaki–Witt exists, a direct proof remains.
- *basis-choice*: `x.grp.order.zorn-equivalents.20.solution`, exact as a quoted implication over ZF.
- *choice-surjection*: `grp.order.choice-formulations`, exact in clauses (a) and (c).
- *vitali*: `grp.order.eg-transversals-of-q-in-r`, partly: the bounded rational-coset transversal is constructed, nonmeasurability remains.
- *banach-tarski-free*: `grp.free.free-subgroup-of-so3`, exact, including explicit rotations and reduction modulo three.

**Hard to certify with the pinned Mathlib.** Do these last, and leave them open if the route cannot be formalised.

- *zorn-equivalents*: Genuine equivalences over ZF require controlling ambient choice throughout, beyond ordinary choice-enabled Mathlib proofs.
- *basis-choice*: Blass's converse over ZF needs foundational machinery beyond ordinary vector-space basis results.
- *plane-two-point*: The transfinite construction requires cardinal bounds on forbidden incidences and a compatible planar geometry development.

**Begin with:** schroeder-bernstein, algebraic-countable, almost-disjoint.

# T41 | The diagonal and what cannot be decided | logic-diagonal | logic.diagonal
Needs: nothing.
- **lawvere** If A→Y^A is point-surjective every endomap of Y has a fixed point. *Then* **cantor**, **russell**, **halting**, **tarski-style** as instances, each stated on its own. **comparison**.
- **computable** Partial recursive functions with Mathlib's model. **universal**, **s-m-n**, **recursion-theorem** *Two proofs of the last.* **rice** *Proofs:* (a) recursion theorem; (b) reduction. **listable** A set is decidable iff it and its complement are listable. **halting-listable**. **inseparable** Two listable sets with no decidable separation. **post-simple** *A simple set exists.*
- **primitive** Ackermann's function is computable and not primitive recursive. **busy-beaver** grows faster than any computable function. **quine**. **kolmogorov** Most strings are incompressible; complexity is not computable; **primes-kolmogorov** the infinitude of primes from incompressibility.
- **incompleteness-abstract** A consistent, sound, listable theory that expresses halting leaves a true sentence unproved. *Say exactly which form is formalised.*
- **pcp-reduction** *Only with a complete proof.*

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *listable*: If listable means the range of a total ℕ-valued enumeration, the empty decidable set is a counterexample. Instead: Use computably enumerable sets allowing the empty set, via partial enumerations or optional outputs.
- *inseparable*: Without disjointness the assertion permits identical nonempty sets and loses the intended content. Instead: Require disjoint computably enumerable sets with no decidable separator.
- *kolmogorov*: Most strings being incompressible is not a uniform majority assertion for plain complexity at threshold n. Instead: Fix a universal description machine and state that fewer than 2^(n−c) length-n strings have complexity below n−c.
- *incompleteness-abstract*: Semantic expressibility without an effective translation does not supply a decision procedure. Instead: Require an effective map from program-input pairs to sentences true exactly on halting, effective negation, soundness and computably enumerable theorems.
- *halting*, the proof: An enumeration of partial computable functions is not point-surjective onto all total Boolean functions. Instead: Assume a total halting decider, construct the computable changed diagonal and use its own program index.
- *tarski-style*, the proof: Ordinary set-theoretic point-surjectivity does not establish the definability of syntactic self-substitution. Instead: Supply an explicit coding and diagonal lemma or state a conditional representability result.
- *recursion-theorem*, the proof: Two proofs are requested but no routes are specified, so distinctness cannot be checked. Instead: Specify an s-m-n diagonal construction and an independently derived alternative, with the dependency direction explicit.

**Already in the library.** Open these first. Cite them, and write only what is missing.

- *lawvere*: `cat.transpose.diagonal-scheme`, exact for sets, including the changed-diagonal proof.
- *lawvere*: `cat.transpose.fixed-point`, exact as a specialization of the categorical theorem.
- *cantor*: `cat.transpose.cantor`, exact, including the Lawvere route.
- *tarski-style*: `cat.transpose.diagonal-uses`, partly: the semantic diagonal scheme is present, formal coding and representability remain.
- *comparison*: `cat.transpose.diagonal-uses`, partly: Cantor, Tarski and Gödel are compared, Russell and halting remain.

**Hard to certify with the pinned Mathlib.** Do these last, and leave them open if the route cannot be formalised.

- *pcp-reduction*: A complete reduction requires an explicit computation encoding and both directions of the correspondence with tile sequences.
- *kolmogorov*: Universal binary description machines, length accounting and complexity invariance need a dedicated formalization.
- *busy-beaver*: A machine-size model with finite enumeration and quantitative simulation overhead must be developed.

**Begin with:** computable, listable, rice.

# T42 | Truth in structures | logic-models | logic.models
Needs: nothing.
- **ultrafilter-exists**, **ultraproduct**, **los**. **compactness** *Proof:* ultraproducts. **lowenheim-skolem** down and up. **false-characterise** No first-order theory with infinite models has models of one size only; finiteness is not first order. **nonstandard** Nonstandard models of arithmetic.
- **compactness-uses** Colouring of infinite graphs (de Bruijn–Erdős); every partial order extends to a total one; orderable groups are detected on finitely generated subgroups. *With a second proof of the first by Tychonoff.*
- **back-and-forth** Countable dense orders without ends are isomorphic. *Proofs:* (a) back and forth; (b) an explicit isomorphism for the dyadic numbers. **random-graph** The countable random graph is unique, homogeneous and universal. **zero-one** *The extension axioms hold in almost all finite graphs.*
- **los-vaught** A satisfiable theory without finite models, categorical in some infinite power at least that of the language, is complete. **acf** Completeness of ACF_p. **ax** An injective polynomial map ℂ^n→ℂ^n is surjective. *Proof:* finite fields.
- **stone** Boolean algebras and their spaces. *Relate to Tychonoff and compactness.* **propositional-completeness** *Proofs:* (a) maximal consistent sets; (b) a constructive proof from truth tables (Kalmár).
- **prime-ideal** The Boolean prime ideal theorem from Zorn. **ef-games** Ehrenfeucht–Fraïssé games; parity of linear orders is not definable.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *ultrafilter-exists*: There is no proper ultrafilter on the empty set. Instead: Require a nonempty underlying set, or state extension of a proper filter.
- *false-characterise*: The two displayed assertions are true, so neither is itself a refuted claim. Instead: Refute the claims that an infinite model's cardinality can be characterized absolutely and that finiteness is first-order axiomatizable.
- *compactness-uses*: The colouring compactness assertion fails for an arbitrary infinite palette cardinal, as an uncountable clique with countably many colours shows. Instead: Fix a finite number of colours and require every finite subgraph to admit that colouring bound.
- *back-and-forth*: The empty order is vacuously dense and endpoint-free under the usual relational definitions. Instead: Require nonempty countable dense linear orders without endpoints.
- *random-graph*: Countability alone does not characterize the random graph, and universality cannot extend to uncountable graphs. Instead: Require the finite extension property and state induced universality for countable graphs.
- *zero-one*: No finite graph satisfies the entire extension scheme, since one can request a vertex outside its entire vertex set. Instead: For every fixed finite extension axiom its probability tends to one in G(n,1/2).
- *prime-ideal*: The trivial Boolean algebra has no proper prime ideal. Instead: Require a nontrivial Boolean algebra or extend a specified proper ideal.
- *back-and-forth (b)*, the proof: An explicit isomorphism between dyadics and rationals proves only a special case. Instead: Give an independent construction sending an arbitrary countable dense endpoint-free order onto the dyadics, or make this an example.
- *ax*, the proof: Finite-field bijectivity alone does not transfer an arbitrary polynomial map with complex coefficients. Instead: Fix dimension and degree, quantify coefficients, pass to algebraic closures of finite fields via finite subfields, then transfer to characteristic zero.
- *propositional-completeness (b)*, the proof: A finite truth-table construction does not by itself prove strong completeness for arbitrary infinite premises. Instead: State finite-premise completeness or supply the compactness step and distinguish its choice requirements.

**Already in the library.** Open these first. Cite them, and write only what is missing.

- *compactness-uses*: `x.grp.order.zorn-equivalents.14.solution`, partly: order extension is already proved by Zorn, the compactness route remains.

**Hard to certify with the pinned Mathlib.** Do these last, and leave them open if the route cannot be formalised.

- *ef-games*: The game-to-quantifier-rank equivalence and the interval strategy for parity require a dedicated finite-model-theory development.
- *propositional-completeness*: Both routes need an explicit propositional proof calculus and formal derivation transformations.
- *zero-one*: The extension-axiom probability estimate needs finite random graph independence and asymptotic counting integrated with first-order semantics.

**Begin with:** ultraproduct, los, compactness.

# T43 | Games | comb-games | comb.games
Needs: nothing.
- **zermelo** In a finite game without draws and with perfect information one player has a winning strategy. **strategy-stealing** In Chomp and in Hex the first player wins. **nim** The xor criterion. **sprague-grundy** Every impartial game equals a Nim heap. **grundy-examples** Subtraction games; Kayles as a computation. **wythoff** With the golden ratio. 
- **open-games** Open games are determined (Gale–Stewart). **false-determined** With choice, some game is not. **mex-field** Nim addition and multiplication make the numbers below 2^(2^n) a field. **fifteen** Which positions of the fifteen puzzle can be reached. *Relate to the sign.* **solitaire-invariant** Peg solitaire by the group V_4; **conway-soldiers** no soldier reaches the fifth row.
- **tiling-chessboard** Without two opposite corners no tiling by dominoes; **golomb** two squares of opposite colours can always be removed. **tiling-rectangle** An m×n rectangle is tiled by k×1 and 1×k tiles iff k divides m or n. *Proofs:* (a) colouring; (b) roots of unity. **integer-side** A rectangle cut into rectangles each with an integer side has one. *Proofs:* (a) a double integral; (b) a checkerboard; (c) a graph.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *zermelo*: Perfect information and absence of draws do not exclude chance moves or more than two players. Instead: Require a finite deterministic two-player win-loss game of perfect information with alternating decisions and no draws.
- *strategy-stealing*: On the one-square Chomp board the first player must eat the poisoned square and loses. Instead: Require a nonempty rectangular Chomp board with at least two squares and a positive-size Hex board.
- *sprague-grundy*: Impartial games can have cycles, infinite play or misère rules, and infinite branching can require transfinite nimbers. Instead: Use finite impartial normal-play games, or well-founded games with ordinal Nim heaps.
- *false-determined*: Choice does not yield an undetermined game within the preceding class of open games. Instead: Refute determinacy for arbitrary payoff sets in infinite perfect-information games, explicitly leaving the open class.
- *tiling-rectangle*: Zero-length tiles make the divisibility criterion invalid for degenerate dimensions. Instead: Require positive integer m,n,k and grid-aligned tiles.
- *integer-side*: Infinite dissections are not covered by the finite graph argument, and arbitrary orientations invalidate the stated coordinate-based routes. Instead: Require a finite dissection into axis-parallel rectangles.
- *strategy-stealing*, the proof: In Hex, strategy stealing rules out a second-player win but does not by itself rule out draws. Instead: Prove the Hex no-draw theorem independently and invoke finite determinacy.
- *conway-soldiers*, the proof: The standard infinite-board weight bound at the fifth row is equality, so a weak weight inequality alone gives no contradiction. Instead: Use strictly smaller weight for finite starting configurations or account for untouched positive weight after finitely many moves.
- *tiling-rectangle (b)*, the proof: The nontrivial kth-root argument has no such root when k=1. Instead: Dispose of k=1 separately before evaluating the tile polynomial.

**Hard to certify with the pinned Mathlib.** Do these last, and leave them open if the route cannot be formalised.

- *mex-field*: Recursive nim multiplication and the finite-field tower theorem require substantial impartial-game algebra.
- *strategy-stealing*: Hex requires a formal board connectivity and no-draw argument in addition to strategy stealing.
- *open-games*: Infinite strategy semantics and the well-founded winning-region construction require an extensive game-theoretic development.

**Begin with:** tiling-chessboard, tiling-rectangle, oddtown.
