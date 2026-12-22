# T33 | Counting twice | comb-counting | comb.count
Needs: nothing.
- **binomial-theorem** *Proofs:* (a) choose a factor's term; (b) induction; (c) Taylor. **pascal**, **symmetry**, **hockey-stick**, **vandermonde** Σ(m choose i)(n choose k-i)=(m+n choose k), *each with* (a) counting and (b) polynomials. **sum-of-squares** Σ(n choose k)²=(2n choose n). *Also* (c) lattice paths.
- **even-odd** A nonempty finite set has as many subsets of even as of odd size. *Proofs:* (a) toggle one element; (b) (1-1)^n. **stars-bars**. **inclusion-exclusion** *Proofs:* (a) a point is counted once; (b) product of indicators; (c) Möbius inversion. **derangements** The number is n!Σ(-1)^k/k!. *Proofs:* (a) inclusion and exclusion; (b) recursion; (c) generating function. **surjections**, **stirling-numbers** x^n=ΣS(n,k)x(x-1)…(x-k+1).
- **catalan** (2n choose n)/(n+1) counts balanced words. *Proofs:* (a) reflection; (b) cyclic shifts (one in n+1); (c) generating function. **ballot** The ballot theorem. **catalan-bijections** Binary trees, triangulations, noncrossing partitions.
- **fibonacci** Tilings by 1 and 2; gcd(F_m,F_n)=F_gcd(m,n); Cassini's identity. *Proofs of Cassini:* (a) determinants; (b) tilings. **zeckendorf**. **sums-of-powers** Σk³=(Σk)², *with* (a) induction (b) counting (c) a picture made exact.
- **orbit-necklaces** The number of necklaces with n beads in k colours. **handshake** A finite graph has an even number of vertices of odd degree.

# T34 | Generating functions and partitions | comb-partitions | comb.partitions
Needs: nothing. Identities are in formal power series over a commutative ring or a field of characteristic 0.
- **ring** Units and composition of formal power series. **exp-log**. **linear-recurrence** A sequence satisfies a linear recurrence with constant coefficients iff its series is rational. **lagrange-inversion** *Proofs:* (a) residues; (b) cycle lemma. **exponential-formula** Connected structures.
- **odd-distinct** As many partitions of n into odd parts as into distinct parts. *Proofs:* (a) generating functions; (b) Glaisher's bijection. **conjugate** Partitions with largest part k and with k parts. **self-conjugate** and distinct odd parts. **durfee**.
- **pentagonal** Euler's pentagonal number theorem. *Proofs:* (a) Franklin's involution; (b) algebraic. **recursion** For p(n). **jacobi-triple** *Proofs:* (a) functional equation; (b) electrons and holes.
- **gaussian-binomial** q-binomials count subspaces, partitions in a rectangle and words by inversions; the q-binomial theorem. **inversions-major** Inversions and major index are equidistributed on S_n (Foata or generating functions).
- **coins** The number of ways to write n with coprime parts a,b; the largest number not representable by coprime a,b≥2 is ab-a-b. **money-asymptotic** The number of partitions of n into parts from a finite set with gcd 1 is asymptotic to n^(k-1)/((k-1)!Πa_i).

# T35 | Order in disorder | comb-ramsey | comb.ramsey
Needs: nothing.
- **pigeonhole** Finite and infinite forms. **divides** Among n+1 of the numbers 1..2n one divides another. **coprime-pair** and two are coprime. **subset-sum** Among n integers a nonempty subset has sum divisible by n. **erdos-szekeres** A sequence of ab+1 distinct reals has an increasing subsequence of length a+1 or a decreasing one of length b+1. *Proofs:* (a) labels; (b) Dilworth or Mirsky.
- **ramsey** Finite Ramsey theorem for graphs with bound (s+t-2 choose s-1). **r33** R(3,3)=6. *Proofs of the upper bound:* (a) a vertex with three equal edges; (b) counting two-coloured angles (Goodman). **lower** R(k,k)>2^(k/2) for k≥3, by counting. **infinite-ramsey** *Proofs:* (a) successive choices; (b) an ultrafilter. **finite-from-infinite** By compactness. **hypergraph** For r-subsets.
- **schur** For every finite colouring of ℕ_{>0}, x+y=z has a solution in one colour. **fermat-mod-p** x^n+y^n=z^n has nonzero solutions mod p for all large p. **van-der-waerden** *Proofs:* (a) colour focusing; (b) from Hales–Jewett. **hales-jewett**. **hindman** By an idempotent ultrafilter.
- **happy-ending** Among 5 points in general position 4 are in convex position; for every n some N works. *Proofs:* (a) Ramsey for 4-sets; (b) cups and caps.
- **konig-lemma** An infinite finitely branching tree has an infinite path.

# T36 | Chains, antichains and matchings | comb-order | comb.order
Needs: nothing. Posets and graphs are finite unless said.
- **mirsky** The longest chain has as many elements as the least number of antichains covering P. **dilworth** The largest antichain and chain covers. *Proofs:* (a) induction (Galvin); (b) from König; (c) Hall. **dilworth-infinite** For finite width, by compactness.
- **sperner** The largest antichain of subsets of an n-set has (n choose ⌊n/2⌋) elements. *Proofs:* (a) counting maximal chains (LYM); (b) symmetric chains; (c) matchings between levels. **littlewood-offord** For reals of absolute value ≥1. **erdos-ko-rado** For n≥2k. *Proofs:* (a) cyclic orders (Katona); (b) eigenvalues or shifting.
- **hall** *Proofs:* (a) induction by critical sets (Halmos–Vaughan); (b) augmenting paths; (c) removing edges (Rado); (d) from maximum flow. **hall-infinite** By compactness; **false-infinite-hall** when degrees are infinite. **konig** Matching and cover in bipartite graphs. *Proofs:* (a) Hall; (b) alternating paths; (c) duality. **menger** For vertices. **max-flow** For integer capacities.
- **regular-bipartite** A k-regular bipartite graph, k≥1, has a perfect matching. **latin** Every latin rectangle extends to a latin square. **coset-representatives** One set of common representatives for left and right cosets of a finite-index subgroup. **stable** Stable matchings exist. *Proof:* Gale–Shapley; and the proposing side does best.
- **mobius-poset** Möbius inversion on locally finite posets; **hall-chains** Philip Hall's formula by chains; **weisner**. **birkhoff-lattice** A finite distributive lattice is the lattice of lower sets of its join-irreducibles. **knaster-tarski**; **schroder-from-tarski**.

# T37 | Graphs | comb-graphs | comb.graphs
Needs: nothing. Graphs are finite and simple.
- **tree** Equivalent descriptions of trees. **spanning**. **cayley-formula** n^(n-2) labelled trees on n≥1 vertices (n=1 gives 1). *Proofs:* (a) Prüfer words; (b) Joyal's functions with two marked vertices; (c) Pitman's double count; (d) the matrix-tree theorem. **comparison** **matrix-tree** *Proofs:* (a) Cauchy–Binet; (b) deletion and contraction.
- **eulerian** A connected graph has a closed walk using each edge once iff all degrees are even. **bipartite** iff no odd cycle. **dirac** For n≥3 with minimum degree ≥n/2 there is a Hamiltonian cycle. **ore**.
- **mantel** A triangle-free graph has at most n²/4 edges. *Proofs:* (a) induction; (b) Cauchy–Schwarz; (c) largest independent set; (d) moving weights (Motzkin–Straus). **turan** *Proofs:* (a) induction; (b) Zykov symmetrisation; (c) random order (Caro–Wei). **comparison**.
- **euler-formula** V-E+F=2 for connected plane graphs, *in the combinatorial form of maps given by permutations or of planar maps defined by faces; say which definition is formalised.* **k5** and **k33** From the edge bound.
- **colouring** χ≤Δ+1; **brooks** *if a full proof can be certified*; **five-colours** *only with the planar definition above.* **chromatic-polynomial** By deletion and contraction. **erdos-girth** Graphs of large girth and chromatic number, by the probabilistic method. **mycielski** Triangle-free graphs of any chromatic number.
- **friendship** If any two distinct people have exactly one common friend, somebody is everybody's friend. *Proof:* eigenvalues. **moore** A regular graph of degree d, girth 5 with d²+1 vertices has d∈{2,3,7,57} (d≥2).

# T38 | Algebra that counts | comb-algebraic | comb.algebraic
Needs: nothing.
- **oddtown** At most n clubs of odd size with pairwise even intersections among n people. *Proofs:* (a) independence over 𝔽_2; (b) determinant of A^TA. **eventown** At most 2^⌊n/2⌋ with all sizes and intersections even. **fisher** Distinct sets with pairwise intersections of the same size λ≥1 number at most n. *Proof:* positive definite Gram matrix. **de-bruijn-erdos** n points not all on a line span at least n lines, combinatorial form. *Proofs:* (a) Fisher; (b) Conway's count.
- **graham-pollak** K_n is not a disjoint union of fewer than n-1 complete bipartite graphs. *Proofs:* (a) quadratic forms; (b) polynomial space (Vishwanathan or Tverberg). **two-distances** Upper bound (n+1)(n+4)/2 for point sets in ℝ^n with two distances. **equiangular** At most n(n+1)/2 lines in ℝ^n.
- **nullstellensatz-combinatorial** Alon's theorem. *Then* **cauchy-davenport**, **chevalley-warning** and **cube-hyperplanes** (covering all vertices of {0,1}^n but one needs n hyperplanes) from it. **cap-set** The bound by slice rank for 𝔽_3^n. **kakeya-finite** A set in 𝔽_q^n with a line in every direction has at least (q+n-1 choose n) points. **schwartz-zippel**.
- **hadamard-order** The order of a Hadamard matrix is 1, 2 or a multiple of 4. **paley** Construction for q≡3 mod 4. **codes** Singleton, Hamming and Plotkin bounds; **hamming-code** is perfect; **reed-solomon** meets the Singleton bound; **macwilliams** by finite Fourier analysis. **lights** The all-ones vector lies in the column space of A+I for a symmetric matrix A over 𝔽_2 with zero diagonal.

# T39 | Chance on finite sets | prob-finite | prob.finite
Needs: nothing.
- **linearity** Of expectation without independence. **fixed-points** A random permutation has 1 fixed point on average. *Proofs:* (a) linearity; (b) orbit counting. **markov**, **chebyshev**, **weak-law**. **chernoff** For sums of independent ±1. **hoeffding** *For bounded variables.*
- **coupon**, **birthday** With exact formulas and bounds. **bayes**. **monty-hall** *as a problem with the hypotheses made explicit.* **false-pairwise** Pairwise independent and not independent. **simpson**.
- **ruin** Probability and duration in gambler's ruin. *Proofs:* (a) linear equations; (b) martingale. **ballot-again** By reflection. **arcsine-return** The probability of no return in 2n steps is (2n choose n)/4^n. **polya-one-two** Recurrence in dimensions 1 and 2, transience in 3.
- **max-cut** A graph with m edges has a cut of at least m/2. **tournament** Tournaments in which any k are beaten by one. **independent-set** Σ1/(d(v)+1). **crossing** *if planarity is available.* **local-lemma** Symmetric form. **second-moment**.
- **entropy** Entropy is at most the logarithm of the number of values; subadditivity; **shearer** and **loomis-whitney**. **kraft** and **source-coding** for prefix codes. **galton-watson** Extinction is certain iff mean ≤1 (excluding exactly one child always).
- **optional-stopping** For bounded stopping times of finite martingales. **azuma**.

# T40 | Infinite sets | set-size | set.size
Needs: nothing.
- **schroeder-bernstein** *Proofs:* (a) chains of ancestors; (b) a fixed point of a monotone map; (c) iterated images. **cantor** No surjection X→P(X). **countable-union** With its use of countable choice named. **rationals** *Proofs:* (a) pairs; (b) the Calkin–Wilf tree, each positive rational once. **algebraic-countable**.
- **continuum** ℝ, P(ℕ), ℕ^ℕ, ℝ^n and C(ℝ) have one size; there are more functions ℝ→ℝ. **square** |X×X|=|X| for infinite X, by Zorn. **sum** |X⊔Y|=max. **finite-subsets**. **infinite-dedekind** An infinite set has a countable subset, with its choice.
- **zorn-equivalents** Choice, Zorn, well-ordering, comparability. *A cycle.* **hartogs**. **zorn-without-ordinals** A direct proof. **basis-choice** *Quoted:* bases for all spaces give choice. **choice-surjection** Every surjection has a section iff choice.
- **konig-cardinal** Σκ_i<Πλ_i. **cofinality** The continuum is not ℵ_ω. **delta-system** Uncountably many finite sets contain an uncountable delta-system. **almost-disjoint** Continuum many infinite subsets of ℕ with finite pairwise intersections. *Proofs:* (a) approximations of reals; (b) branches of a tree. **uncountable-chain** An uncountable chain in P(ℕ).
- **plane-two-point** A set in the plane meeting each line in exactly two points. **hat-game** The prisoners and the axiom of choice. **vitali** A set that is not measurable. **banach-tarski-free** A free group of rank 2 in the rotations of space.

# T41 | The diagonal and what cannot be decided | logic-diagonal | logic.diagonal
Needs: nothing.
- **lawvere** If A→Y^A is point-surjective every endomap of Y has a fixed point. *Then* **cantor**, **russell**, **halting**, **tarski-style** as instances, each stated on its own. **comparison**.
- **computable** Partial recursive functions with Mathlib's model. **universal**, **s-m-n**, **recursion-theorem** *Two proofs of the last.* **rice** *Proofs:* (a) recursion theorem; (b) reduction. **listable** A set is decidable iff it and its complement are listable. **halting-listable**. **inseparable** Two listable sets with no decidable separation. **post-simple** *A simple set exists.*
- **primitive** Ackermann's function is computable and not primitive recursive. **busy-beaver** grows faster than any computable function. **quine**. **kolmogorov** Most strings are incompressible; complexity is not computable; **primes-kolmogorov** the infinitude of primes from incompressibility.
- **incompleteness-abstract** A consistent, sound, listable theory that expresses halting leaves a true sentence unproved. *Say exactly which form is formalised.*
- **pcp-reduction** *Only with a complete proof.*

# T42 | Truth in structures | logic-models | logic.models
Needs: nothing.
- **ultrafilter-exists**, **ultraproduct**, **los**. **compactness** *Proof:* ultraproducts. **lowenheim-skolem** down and up. **false-characterise** No first-order theory with infinite models has models of one size only; finiteness is not first order. **nonstandard** Nonstandard models of arithmetic.
- **compactness-uses** Colouring of infinite graphs (de Bruijn–Erdős); every partial order extends to a total one; orderable groups are detected on finitely generated subgroups. *With a second proof of the first by Tychonoff.*
- **back-and-forth** Countable dense orders without ends are isomorphic. *Proofs:* (a) back and forth; (b) an explicit isomorphism for the dyadic numbers. **random-graph** The countable random graph is unique, homogeneous and universal. **zero-one** *The extension axioms hold in almost all finite graphs.*
- **los-vaught** A satisfiable theory without finite models, categorical in some infinite power at least that of the language, is complete. **acf** Completeness of ACF_p. **ax** An injective polynomial map ℂ^n→ℂ^n is surjective. *Proof:* finite fields.
- **stone** Boolean algebras and their spaces. *Relate to Tychonoff and compactness.* **propositional-completeness** *Proofs:* (a) maximal consistent sets; (b) a constructive proof from truth tables (Kalmár).
- **prime-ideal** The Boolean prime ideal theorem from Zorn. **ef-games** Ehrenfeucht–Fraïssé games; parity of linear orders is not definable.

# T43 | Games | comb-games | comb.games
Needs: nothing.
- **zermelo** In a finite game without draws and with perfect information one player has a winning strategy. **strategy-stealing** In Chomp and in Hex the first player wins. **nim** The xor criterion. **sprague-grundy** Every impartial game equals a Nim heap. **grundy-examples** Subtraction games; Kayles as a computation. **wythoff** With the golden ratio. 
- **open-games** Open games are determined (Gale–Stewart). **false-determined** With choice, some game is not. **mex-field** Nim addition and multiplication make the numbers below 2^(2^n) a field. **fifteen** Which positions of the fifteen puzzle can be reached. *Relate to the sign.* **solitaire-invariant** Peg solitaire by the group V_4; **conway-soldiers** no soldier reaches the fifth row.
- **tiling-chessboard** Without two opposite corners no tiling by dominoes; **golomb** two squares of opposite colours can always be removed. **tiling-rectangle** An m×n rectangle is tiled by k×1 and 1×k tiles iff k divides m or n. *Proofs:* (a) colouring; (b) roots of unity. **integer-side** A rectangle cut into rectangles each with an integer side has one. *Proofs:* (a) a double integral; (b) a checkerboard; (c) a graph.
