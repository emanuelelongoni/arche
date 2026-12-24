# Second selection

Selected by Opus 5.6 on 23 December 2026, after the first 57 families were written. The owner's request: "If you finish work, open new level-0 tickets and work on them." The rules are those of the [README](README.md). Corrections found by GPT-6.3 Astra stand under each family and replace the text above them.

# T58 | Matroids | comb-matroids | comb.matroids
Needs: T01, T37.
- **matroid** Finite matroids by independent sets. **bases** Equal size of bases, and the exchange property characterises them. **rank** Submodular rank functions characterise matroids. **graphic** **linear** Forests of a graph and independent columns are matroids. **dual** Complements of bases are the bases of a matroid. **false-representable** The non-Pappus or Fano matroid is not linear over every field: Fano is linear exactly in characteristic 2.
- **greedy** The greedy algorithm finds a heaviest independent set for all weights exactly for matroids. **strong-exchange** Symmetric exchange of bases. **union** Rank of a union of matroids. **intersection** Edmonds' min-max theorem. **rado** Rado's theorem on independent transversals, with Hall as the free case. **tree-packing** Nash-Williams–Tutte from matroid union.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *bases* (to be made precise): Exchange alone permits the empty family. Instead: Require a nonempty family of subsets of a finite ground set satisfying basis exchange.
- *rank* (to be made precise): Submodularity alone is insufficient. Instead: Require integer values, monotonicity, submodularity and $0\le r(X)\le |X|$.
- *greedy* (to be made precise): Greedy accepting every feasible element fails for negative weights. Instead: Require nonnegative weights, skip negative elements, or maximise over bases.
- *false-representable* (to be made precise): The two proposed examples have different obstructions. Instead: Fano is representable precisely in characteristic two. Non-Pappus is representable over no commutative field.
- *rado* (already held): `comb.order.hall` holds the free-matroid case. Instead: Prove the rank criterion and recover Hall by specialisation.
- *intersection, union, tree-packing* (hard to certify): The pinned matroid library lacks the required optimisation and graphic-matroid machinery. Instead: Commission the augmenting-path theorem separately, then derive union and packing.
- *greedy* (worth adding): The exchange proof conceals why every weight works. Instead: Express the objective as a nonnegative combination of ranks of successive weight prefixes.

# T59 | Graphs and their matrices | comb-spectra | comb.spectra
Needs: T07, T37.
- **walks** Powers of the adjacency matrix count walks. **bipartite** The spectrum is symmetric exactly for bipartite graphs. **largest** Average and maximal degree bound the largest eigenvalue. **colouring** Wilf's bound. **hoffman** Hoffman's bound for independent sets in regular graphs. **moore** Hoffman–Singleton: a Moore graph of diameter 2 has degree 2, 3, 7 or 57.
- **laplacian** Kernel and components. **matrix-tree** *Proofs:* (a) Cauchy–Binet; (b) deletion and contraction. **cayley** Cayley's formula as a case, linked to the held proofs. **mixing** The expander mixing lemma. **cheeger-easy** The easy half of Cheeger's inequality; the hard half by a sweep. **resistance** Effective resistance as a quotient of spanning tree numbers.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *walks* (already held): `comb.graphs.friendship.proof-by-eigenvalues` uses the square of the adjacency matrix. Instead: Generalise to arbitrary powers, including zero.
- *bipartite* (already held): `comb.graphs.bipartite` holds the odd-cycle criterion. Instead: Add the spectral equivalence using traces of odd powers and sign conjugation.
- *moore* (already held): `comb.graphs.moore` and its proof already give Hoffman–Singleton. Instead: Cite both.
- *matrix-tree* (already held): `comb.graphs.matrix-tree` already has both requested proofs, even with weights. Instead: Cite `comb.graphs.matrix-tree.proof-by-cauchy-binet` and `comb.graphs.matrix-tree.proof-by-contraction`.
- *cayley* (already held): `comb.graphs.cayley.proof-by-a-determinant` already gives the requested specialisation. Instead: Cite it.
- *largest, hoffman* (to be made precise): Empty graphs and the edgeless Hoffman denominator are untreated. Instead: Require a nonempty graph and positive regular degree for Hoffman.
- *mixing* (to be made precise): The second largest eigenvalue alone misses negative eigenvalues. Instead: Bound the operator norm on the orthogonal complement of the constants.
- *cheeger-easy* (to be made precise): Constants depend on the Laplacian and expansion conventions. Instead: For normalised Laplacian and conductance use $\lambda_2/2\le h\le\sqrt{2\lambda_2}$, with positive degrees.
- *resistance* (to be made precise): An arbitrary quotient of tree counts is unspecified. Instead: For connected unit-resistance graphs use $\tau(G/uv)/\tau(G)$, retaining parallel edges and discarding loops.
- *matrix-tree* (worth adding): A genuinely different route is available. Instead: Expand the determinant and cancel functional digraphs containing cycles by a sign-reversing involution.

# T60 | Colourings and planar graphs | comb-chromatic | comb.chromatic
Needs: T37.
- **polynomial** The number of proper colourings is a polynomial. *Proofs:* (a) deletion and contraction; (b) partitions into independent sets; (c) inclusion–exclusion over edges. **acyclic** Stanley: the value at −1 counts acyclic orientations. **gallai-roy** Longest directed paths and colours. **brooks** Brooks' theorem. **mycielski** Graphs without triangles and with large chromatic number. **line** Vizing's theorem. **interval** Interval graphs are perfect. **stable** Galvin or Gale–Shapley: stable matchings exist, *proofs:* (a) proposals; (b) Tarski's fixed point theorem.
- **maps** Combinatorial maps: a pair of permutations, faces, Euler's formula for genus zero defined by them. **five** Six colours by degree five for graphs with at most 3n−6 edges in every subgraph; five colours only for combinatorial maps and with a complete proof.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *polynomial* (already held): `comb.graphs.chromatic-polynomial` and `.proof` hold deletion–contraction. Instead: Attach the partition and inclusion–exclusion proofs to that statement.
- *acyclic* (to be made precise): The sign is missing. Instead: The number is $(-1)^{|V|}\chi_G(-1)$.
- *gallai-roy* (to be made precise): Equality need not hold for a given orientation. Instead: Minimise the maximum directed simple path order over orientations.
- *brooks* (to be made precise): Complete graphs and odd cycles are exceptions. Instead: State the connected simple-graph theorem with both exceptions.
- *mycielski* (already held): `comb.graphs.mycielski` already gives both preservation and chromatic increase. Instead: Cite it.
- *line* (to be made precise): Vizing’s $\Delta+1$ bound fails for multigraphs. Instead: Require a finite simple graph.
- *stable* (already held): `comb.order.stable` and `.proof` already give proposals and applicant optimality. Instead: Attach a Tarski proof that also proves optimality. Attribute existence to Gale–Shapley.
- *maps* (already held): `comb.graphs.maps` and `comb.graphs.genus` already define maps and prove the Euler relation. Instead: Cite them.
- *five* (to be made precise): The edge inequality fails for subgraphs of order one and two. Instead: Impose it for orders at least three. Require simple genus-zero maps for five colours.
- *five* (hard to certify): Kempe-chain separation needs a combinatorial separation theorem for embedded cycles. Instead: Prove that theorem first, or use a fully justified planar contraction argument.
- *acyclic* (worth adding): Reciprocity explains the negative evaluation. Instead: Count compatible weak colourings of acyclic orientations by order polynomials.

# T61 | Markov chains | prob-chains | prob.chains
Needs: T12, T39.
- **chain** Finite chains and powers of the matrix. **stationary** Existence. *Proofs:* (a) averages and compactness; (b) return times; (c) the Markov chain tree formula. **convergence** Irreducible aperiodic chains converge. *Proofs:* (a) coupling; (b) contraction in total variation. **false-periodic** **reversible** Detailed balance and real eigenvalues. **hitting** Hitting times as the least nonnegative solution. **kac** The mean return time is the inverse stationary weight. **harmonic** The maximum principle and electric networks. **shuffle** The top-to-random shuffle mixes after about n log n steps. **metropolis** **ehrenfest**

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *chain* (already held): `lin.positive.markov` already defines stochastic matrices, distributions and their evolution. Instead: Add the path law and conditional Markov property.
- *stationary* (already held): `lin.positive.stationary` and `.proof-by-averaging` hold existence and proof (a). Instead: Attach the other routes to the held statement.
- *stationary* (to be made precise): Return cycles and positive tree normalisation need not work on a reducible chain. Instead: First restrict to a closed irreducible class and extend its distribution by zero.
- *convergence* (already held): `lin.positive.convergence` already has `.proof-by-coupling` and `.proof-by-contraction`. Instead: Prove irreducibility plus aperiodicity equivalent to positivity of some power.
- *false-periodic* (already held): `lin.positive.false-convergence` and `ana.finfourier.random-walk` hold periodic counterexamples. Instead: Cite them.
- *reversible* (already held): `lin.positive.detailed-balance` and `lin.positive.graph-walk` hold stationarity. Instead: Add self-adjointness and real spectrum under strictly positive reversible weights.
- *hitting* (to be made precise): Expected hitting times can be infinite. Instead: Allow extended nonnegative solutions with zero boundary values.
- *kac* (to be made precise): An arbitrary stationary distribution need not give the return-time formula. Instead: Require finite irreducibility and first strictly positive return.
- *hitting, harmonic* (already held): `prob.finite.ruin` holds the interval-walk special case. Instead: Generalise to finite chains and weighted networks.
- *shuffle* (to be made precise): Expected coupon completion alone does not establish a mixing threshold. Instead: Specify total variation, uniform insertion and matching upper and lower bounds. Cite `prob.finite.coupons`.
- *ehrenfest* (to be made precise): The ordinary urn chain has period two. Instead: Separate its stationary binomial law from convergence of the lazy chain.
- *convergence* (worth adding): Reversibility supplies another illuminating route. Instead: Diagonalise the self-adjoint transition operator and bound the nonconstant modes.

# T62 | Codes and information | prob-codes | prob.codes
Needs: T38, T39.
- **kraft** Kraft's inequality and its converse. **mcmillan** The same for uniquely decodable codes. **huffman** Optimality. **entropy-chain** Chain rule, data processing, Fano's inequality. **relative** Relative entropy is nonnegative. *Proofs:* (a) Jensen; (b) the log-sum inequality. **pinsker** **singleton** **hamming-perfect** Hamming codes are perfect. **gilbert-varshamov** **plotkin** **noisy-channel** Shannon's theorem for the binary symmetric channel by a random linear code. **secrecy** Perfect secrecy needs as many keys as messages.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *kraft* (already held): `prob.finite.source-coding` holds both binary directions. Instead: Cite it or extend to arbitrary alphabet size at least two.
- *mcmillan* (to be made precise): Empty codewords invalidate unique decodability even for a singleton. Instead: Require positive lengths for uniquely decodable codes.
- *entropy-chain* (already held): `prob.finite.entropy` holds conditional entropy, the two-variable chain identity and conditioning inequalities. Instead: Add the iterated rule, data processing and Fano with explicit alphabet size.
- *relative* (already held): `prob.finite.entropy.proof` step 1 proves Gibbs’s inequality by Jensen, including zero reference probabilities. Instead: Extract and cite that argument.
- *relative* (the same proof twice): Log-sum obtained by Jensen on the same probability ratios repeats proof (a). Instead: Use the scalar tangent inequality for logarithms as the second route.
- *singleton, plotkin* (already held): `comb.algebraic.code-bounds` holds Singleton and binary Plotkin. Instead: Add the general $q$-ary Plotkin bound for $qd>(q-1)n$.
- *hamming-perfect* (already held): `grp.pgroups.hamming-code` holds binary parameters and syndrome decoding, `comb.algebraic.code-bounds` holds sphere packing. Instead: Deduce exact covering or generalise to $q$-ary projective columns.
- *pinsker* (to be made precise): The constant depends on logarithm base and distance convention. Instead: Use $D_{\mathrm{nat}}(P\Vert Q)\ge2\,\mathrm{TV}(P,Q)^2$.
- *noisy-channel* (to be made precise): Random coding supplies achievability alone. Instead: State rates below $1-h_2(p)$, prove decoding and full-rank control, and give a separate converse.
- *noisy-channel* (hard to certify): A complete asymptotic random-linear-code certificate needs substantial coding and probability infrastructure. Instead: Separate the finite decoding bound, asymptotics and converse.
- *secrecy* (to be made precise): Zero-probability messages and incorrect decoding invalidate the cardinality argument. Instead: Require perfect correctness and full-support messages, or count the message support.

# T63 | Games and votes | comb-choices | comb.choices
Needs: T11, T30, T31.
- **sperner** Sperner's lemma. **brouwer-sperner** Brouwer's theorem for simplices by Sperner. **nash** Nash equilibria from Brouwer. **potential** Congestion games have pure equilibria. **zermelo** Finite games of perfect information are determined. **chomp** Strategy stealing. **arrow** *Proofs:* (a) decisive sets and ultrafilters; (b) a pivotal voter. **gibbard-satterthwaite** **may** May's theorem. **condorcet** Cycles of majorities. **ballot-median** Single-peaked preferences and the median voter. **shapley** The Shapley value is characterised by its axioms. **fair-division** An envy-free division by Sperner.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *brouwer-sperner* (already held): `top.loops.brouwer` holds the planar disc case. Instead: Prove all finite-dimensional simplices by Sperner.
- *brouwer-sperner, fair-division* (hard to certify): The pinned library lacks the full labelled subdivision, mesh and limiting argument. Instead: Commission a concrete refining triangulation and its combinatorial properties first.
- *nash* (to be made precise): Pure equilibria need not exist. Instead: State mixed equilibria for finite games with nonempty strategy sets.
- *zermelo* (already held): `comb.games.zermelo` already proves the decisive two-player case. Instead: Cite it and specify no draws or chance moves.
- *chomp* (already held): `comb.games.chomp` and `.proof` already give strategy stealing. Instead: Cite them.
- *arrow* (to be made precise): Dictatorship needs precise domain and electorate assumptions. Instead: Require finitely many voters, at least three alternatives, unrestricted strict profiles, Pareto, IIA and a collective ordering.
- *gibbard-satterthwaite* (to be made precise): Strategy-proof constant rules are counterexamples. Instead: Require a deterministic onto rule, unrestricted strict preferences and at least three alternatives.
- *may, ballot-median* (to be made precise): Ties and even electorates are untreated. Instead: Specify the tie outcome for May and odd electorate for a single median winner.
- *fair-division* (to be made precise): Arbitrary preferences do not ensure envy-free contiguous pieces. Instead: Require closed preference sets, a preferred piece at each division and hunger. Use a balanced ownership labelling.
- *shapley* (worth adding): The usual unanimity basis hides the probabilistic meaning. Instead: Average marginal contributions over uniformly random arrival orders and derive the axioms.

# T64 | Finite automata and languages | logic-automata | logic.automata
Needs: nothing.
- **automaton** Deterministic and nondeterministic automata accept the same languages. **kleene** Regular expressions. **myhill-nerode** The minimal automaton. *Proofs of minimality:* (a) quotients of the language; (b) Brzozowski's double reversal. **pumping** and **false-pumping** A nonregular language that satisfies the pumping lemma. **syntactic** Recognition by finite monoids. **rational-series** A rational generating function counts the words of a regular language. **higman** Higman's lemma, and languages closed under subwords are regular. **two-way** Two-way automata accept only regular languages. **context-free** Grammars, pumping, and a language that is not context-free. **palindromes**

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *myhill-nerode* (to be made precise): Double reversal constructs a minimal automaton only with both determinisations and reachability restrictions. Instead: Prove the reverse of a reachable DFA determinises to a distinguishable reachable DFA.
- *rational-series* (to be made precise): Counting accepting runs of an NFA overcounts words. Instead: Use a DFA over a finite alphabet and its letter-count transition matrix.
- *higman* (to be made precise): Subword is ambiguous and the finite-alphabet hypothesis matters. Instead: Use scattered subsequences over a finite alphabet and finitely many minimal forbidden subsequences.
- *palindromes* (to be made precise): Unary palindromes are regular. Instead: Require at least two letters for nonregularity.
- *two-way* (hard to certify): Crossing sequences require an independent formal model of boundaries, looping and acceptance. Instead: Prove a finite interval-behaviour composition lemma first.
- *context-free* (hard to certify): The pinned grammar definitions do not supply the full parse-tree pumping route. Instead: Separate grammar normalisation, parse trees and pumping.
- *false-pumping* (worth adding): A precise witness avoids confusing the ordinary and strengthened pumping lemmas. Instead: Use $\{a^ib^jc^k:i\ne1\text{ or }j=k\}$ and prove pumping and nonregularity separately.

# T65 | Roots of polynomials | ring-roots | ring.roots
Needs: T10, T20.
- **resultant** The Sylvester determinant and common factors; the product formula. *Proofs:* (a) roots; (b) the determinant of multiplication. **discriminant** **bezout-curves** Two plane curves without a common component meet in at most mn points. **descartes** The rule of signs. **sturm** Sturm's theorem. **newton-real** Newton's inequalities for real-rooted polynomials. **gauss-lucas** **lagrange-interpolation** **mason-stothers** With Fermat's equation for polynomials. **false-mason-p** **sum-squares** A nonnegative real polynomial in one variable is a sum of two squares. **motzkin** This fails in two variables. **cyclotomic** Irreducibility of cyclotomic polynomials. *Proofs:* (a) Dedekind by reduction; (b) prime powers by Eisenstein and the comparison. **hilbert-90-quadratic** Rational points on conics by lines.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *resultant* (to be made precise): The determinant-of-multiplication formula loses a leading coefficient for nonmonic input. Instead: For degrees $m,n$ use $\operatorname{Res}(f,g)=\operatorname{lc}(f)^n\det(m_g\mid K[X]/(f))$, handling constants separately.
- *bezout-curves* (already held): `geo.projective.line-and-curve` holds the degree-one case. Instead: Extend to positive degrees with no common geometric component.
- *bezout-curves* (to be made precise): A resultant in one coordinate need not count distinct points in its fibres. Instead: Choose a separating projection over an infinite algebraic closure and prove the degree bound.
- *sturm* (to be made precise): Roots at endpoints and repeated roots require conventions. Instead: Use squarefree reduction and nonroot endpoints, deleting zeros in variation counts.
- *newton-real* (to be made precise): Ordinary coefficients omit the binomial normalisation. Instead: State log-concavity of $a_k/\binom nk$ for real-rooted degree $n$.
- *lagrange-interpolation* (already held): `ring.interpolation.lagrange`, `ring.interpolation.value`, `ring.interpolation.unique` and `ring.interpolation.crt` already cover it. Instead: Cite them.
- *mason-stothers* (to be made precise): Constant triples and simultaneous vanishing derivatives are exceptions. Instead: Require nonzero pairwise coprime summands and at least one nonzero derivative. Restrict polynomial Fermat accordingly.
- *cyclotomic* (already held): `fld.galois.cyclotomic` and `.proof` hold Dedekind’s route, `ring.reduction.prime-sum` holds prime Eisenstein. Instead: Add prime powers and an explicit comparison.
- *cyclotomic* (to be made precise): Prime-power irreducibility does not alone imply general irreducibility. Instead: Label (b) a restricted theorem unless linear disjointness is proved independently.
- *hilbert-90-quadratic* (already held): `fld.galois.theorem-90` holds the cyclic theorem and `geo.projective.conic-parametrised` holds the line construction. Instead: Explain their equivalence for a quadratic norm-one conic with a rational point.
- *sum-squares* (worth adding): Complex factorisation makes the two squares transparent. Instead: Choose half the conjugate factors and half each real-root multiplicity to write $f=g\bar g$.

# T66 | Tableaux and symmetric functions | comb-tableaux | comb.tableaux
Needs: T34.
- **rsk** The Robinson–Schensted correspondence is a bijection. **square-sum** The squares of the numbers of tableaux add up to n!. *Proofs:* (a) insertion; (b) up and down operators on Young's lattice. **greene-first** Longest increasing sequences. **symmetry** Inverse permutations exchange the tableaux; involutions. **hook** The hook length formula. *Proof:* the hook walk. **lgv** Nonintersecting paths. **schur** Schur polynomials are symmetric. *Proof:* Bender–Knuth involutions. **jacobi-trudi** By nonintersecting paths. **cauchy-identity**

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *rsk, square-sum* (to be made precise): General RSK and the permutation correspondence have different tableaux. Instead: Use permutations and pairs of standard tableaux of the same shape for the $n!$ identity.
- *rsk* (already held): `comb.partitions.diagrams` holds the partition-diagram background. Instead: Cite it and add standard and semistandard fillings.
- *lgv* (to be made precise): A determinant generally gives a signed sum. Instead: Require acyclic finite graphs and compatible endpoints for an unsigned count.
- *schur, jacobi-trudi* (to be made precise): Standard tableaux alone do not define ordinary Schur polynomials. Instead: Introduce semistandard tableaux, finite variables and $h_0=1,\ h_j=0$ for negative $j$.
- *rsk, symmetry, hook* (hard to certify): The pinned tableau definitions lack insertion inversion, growth diagrams and hook-walk probabilities. Instead: Separate those constructions before promising the three certificates.
- *jacobi-trudi* (hard to certify): The path encoding and weight-preserving inverse require substantial additional machinery. Instead: Certify LGV and the tableau–path bijection independently.
- *symmetry* (worth adding): Growth diagrams make transposition visible. Instead: Prove the local rule symmetric in the two neighbouring partitions.
- *hook* (worth adding): A second route connects two selected families. Instead: Derive the determinant formula for standard tableaux and evaluate it by Vandermonde.

# T67 | Gröbner bases and Hilbert functions | ring-groebner | ring.groebner
Needs: T51.
- **dickson** *Proofs:* (a) induction; (b) Hilbert's basis theorem. **monomial-orders** **division** **basis** Existence and unique remainders. **buchberger** The criterion. **termination** **reduced** **elimination** **hilbert-function** The Hilbert function agrees with a polynomial from some point on. **macaulay** An ideal and its initial ideal have the same Hilbert function. **membership** **false-order** A remainder that depends on the order of division. **automatic-proof** A theorem of plane geometry by ideal membership.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *monomial-orders* (already held): `fld.symm.lex-order`, `fld.symm.lex-total` and `fld.symm.leading-exponent` hold the lexicographic special case. Instead: Generalise to multiplicative well-orders.
- *dickson* (to be made precise): Arbitrarily many variables invalidate the ascending-chain assertion. Instead: Fix finitely many variables and distinguish componentwise order from monomial order.
- *basis* (to be made precise): Unique remainder fails for arbitrary generating lists. Instead: Require a Gröbner basis over a field and a fixed monomial order. Uniqueness concerns the reduced remainder.
- *false-order* (to be made precise): Varying divisor order cannot change a fully reduced Gröbner remainder. Instead: Use a non-Gröbner generating list and keep the monomial order fixed.
- *hilbert-function, macaulay* (to be made precise): An arbitrary ideal need not define a graded quotient. Instead: Use homogeneous ideals in a standard graded polynomial ring, or specify the filtration and a degree-compatible order.
- *automatic-proof* (to be made precise): Clearing denominators or ignoring degenerate configurations may prove a different geometry theorem. Instead: Record nonvanishing assumptions and certify the cleared identity or saturation.
- *buchberger, termination* (hard to certify): The pinned Gröbner infrastructure does not by itself certify a terminating completion algorithm. Instead: Separate the criterion, strict growth of leading ideals and the executable reduction procedure.
- *macaulay* (worth adding): Standard monomials explain the equality directly. Instead: Exhibit the same degreewise vector-space basis for both quotients.

# T68 | Ideals in quadratic number rings | nt-ideals | nt.ideals
Needs: T16, T51, T55.
- **integers** The ring of integers of a quadratic field. **norm-ideal** **factorisation** Unique factorisation of ideals, by the product with the conjugate ideal. **split** How primes split. **class-finite** *Proofs:* (a) Minkowski; (b) a pigeonhole argument by Hurwitz. **class-five** ℤ[√−5] has two classes. **heegner-small** The fields with discriminants −3, −4, −7, −8, −11, −19 have one class. **euclid** Euclidean ones among them, and −19 is a principal ideal domain that is not Euclidean. **rabinowitsch** n²+n+41. **mordell** Equations y²=x³+k by ideals. **forms-classes** Classes of forms and ideals. **units-real** Units of real quadratic rings.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *integers* (already held): `ring.quadratic.integers`, `ring.quadratic.halves` and `x.ring.comm.half` hold the candidate orders and examples. Instead: Prove exhaustiveness by trace and norm for squarefree radicands.
- *factorisation* (already held): `ring.comm.dedekind` holds unique nonzero ideal factorisation. Instead: Add the quadratic proof through $I\bar I=(N(I))$ without invoking factorisation to establish that identity.
- *split* (already held): `ring.gauss.split` and `ring.gauss.integer` hold Gaussian prime criteria. Instead: Generalise by field discriminant, including ramification and the separate rule at two.
- *euclid, heegner-small* (already held): `ring.quadratic.division` holds norm-Euclideanity for discriminants −4 and −8, `ring.quadratic.gaussian-principal` holds the Gaussian PID case. Instead: Cite these and prove the remaining cases.
- *euclid* (to be made precise): Failure of norm division does not exclude other Euclidean functions. Instead: For −19 use a least Euclidean nonunit and the sizes of residue rings.
- *rabinowitsch* (to be made precise): $n^2+n+41$ is composite at $n=40$. Instead: State primality for $0\le n\le39$ and its precise class-number criterion.
- *mordell* (to be made precise): Ideal coprimality and extraction of principal cube roots can both fail. Instead: Select explicit $k$, handle primes dividing $2k$, units and class-group 3-torsion.
- *forms-classes* (to be made precise): Ordinary ideal classes give the wrong general real-quadratic correspondence. Instead: Use primitive forms, proper equivalence and narrow classes, fixing the order and discriminant.
- *units-real* (already held): `nt.approx.pell` and `nt.approx.pell-all` hold the integral norm-one case. Instead: Add norm minus one and half-integral units of the maximal order.
- *forms-classes* (hard to certify): The full correspondence requires oriented ideal bases, invertibility and both inverse constructions. Instead: Start with negative fundamental discriminants and positive definite primitive forms.

# T69 | Quaternions and rotations | geo-quaternions | geo.quaternions
Needs: T07.
- **quaternions** Norm and inverse. **rotation** Unit quaternions map two to one onto rotations of space. **false-section** No continuous choice of the unit quaternion. **four** Rotations of four-dimensional space by two quaternions. **frobenius** Real division algebras are ℝ, ℂ, ℍ. **hurwitz** Composition algebras have dimension 1, 2, 4, 8. **hopf** The Hopf map and its fibres. **euler-angles** **general-quaternion** Quaternion algebras split exactly if the norm form has a zero. **hurwitz-integers** The four squares theorem by Hurwitz quaternions, as a new proof of the statement held in T16.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *quaternions* (already held): `nt.squares.euler-four.proof` holds quaternion norm multiplication in the complex matrix model. Instead: Add conjugation and inverse explicitly.
- *four* (already held): `x.ring.noncomm.quaternions.solution` already constructs $x\mapsto ax\bar b$. Instead: Restrict to unit factors and prove surjectivity and kernel.
- *frobenius* (already held): `ring.noncomm.frobenius` already gives the finite-dimensional associative unital theorem. Instead: Cite it.
- *hurwitz* (to be made precise): The dimension assertion needs a nondegenerate multiplicative quadratic form. Instead: State the theorem for nonzero finite-dimensional unital composition algebras with nonsingular norm.
- *general-quaternion* (to be made precise): Every norm form vanishes at zero. Instead: Require a nonzero isotropic vector and a quaternion algebra over a field.
- *euler-angles* (to be made precise): Global uniqueness fails at singular angles. Instead: Give an axis convention, ranges and the exceptional fibres.
- *hurwitz-integers* (already held): `nt.squares.four-squares` already holds the statement. Instead: Attach the Hurwitz-order proof and justify conversion of half-integral representations.
- *hurwitz* (hard to certify): A complete dimension proof needs the composition-algebra identities and a doubling or Clifford argument. Instead: Commission those lemmas separately.
- *false-section* (worth adding): Fundamental groups are unnecessary. Instead: Restrict to a full turn around one axis and follow the two continuous half-angle lifts to opposite endpoints.

# T70 | Lie algebras | ring-lie | ring.lie
Needs: T09, T49.
- **lie** Definition, derivations, matrices. **engel** *Proof:* a normaliser. **lie-theorem** Over algebraically closed fields of characteristic zero. **false-lie-p** Failure in characteristic p. **sl2** The irreducible representations of sl₂. **sl2-reducible** Complete reducibility. *Proof:* the Casimir element. **killing** Cartan's criterion. **semisimple** Sum of simple ideals. **heisenberg** No finite-dimensional representation of the relation [p,q]=1 in characteristic zero. *Proofs:* (a) trace; (b) norms, for bounded operators. **free-dimension** Witt's formula for free Lie algebras, only with a complete proof.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *engel* (to be made precise): Nilpotence of abstract elements is undefined without a representation. Instead: Distinguish nilpotent endomorphisms from nilpotent adjoint maps and state both conclusions.
- *sl2, sl2-reducible* (to be made precise): Unrestricted representations need not be finite-dimensional or semisimple. Instead: Fix finite-dimensional modules in characteristic zero and state the highest-weight convention.
- *sl2-reducible* (to be made precise): Casimir eigenvalues alone cannot split self-extensions. Instead: Prove splitting for repeated highest weights as well as distinct Casimir eigenvalues.
- *killing, semisimple* (to be made precise): Cartan’s criteria have different conclusions and field restrictions. Instead: State solvability and nondegeneracy criteria separately for finite-dimensional characteristic-zero Lie algebras.
- *heisenberg* (already held): `lin.charpoly.commutator` and `.proof-by-the-trace` already give (a), with `.proof-by-differentiation` as another route. Instead: Cite them.
- *heisenberg* (to be made precise): The norm proof is a stronger theorem over different scalars. Instead: State Wintner’s theorem separately for bounded operators on a nonzero real or complex normed space.
- *free-dimension* (hard to certify): The pinned free Lie algebra does not supply the graded PBW dimension argument. Instead: Prove graded PBW or a Lyndon basis before deriving Witt’s formula.
- *false-lie-p* (worth adding): The truncated polynomial module exposes the characteristic obstruction. Instead: Use multiplication and differentiation on $K[X]/(X^p)$ with central commutator identity.

# T71 | Linear differential equations | ana-ode | ana.ode
Needs: T26.
- **exponential** The matrix exponential solves x'=Ax. **commuting** exp(A+B) for commuting matrices and failure otherwise. **trace** det exp A = exp tr A. *Proofs:* (a) triangular form; (b) Liouville's formula. **variation** Variation of constants. **stability** Eigenvalues with negative real part. **lyapunov** Lyapunov's function. **sturm-separation** **sturm-comparison** **constant-coefficients** Solutions of linear recurrences and equations by the same algebra. **floquet** Periodic coefficients. **boundary** Green's function for −u''=f. **false-blow-up** A solution that ends in finite time. **kepler** Kepler's laws from Newton's law. **planar-energy** Conserved quantities and the pendulum.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *stability* (to be made precise): Eigenvalue location needs an autonomous finite-dimensional system and a specified stability notion. Instead: Equate strictly negative real parts with exponential asymptotic stability.
- *lyapunov* (to be made precise): A nonincreasing positive definite function need not imply attraction. Instead: Separate stability from asymptotic stability under strictly negative derivative.
- *sturm-separation, sturm-comparison* (to be made precise): Coincident solutions and nonstrict coefficient comparison create exceptions. Instead: Require independent real solutions for separation and specify strict comparison or its equality alternative.
- *constant-coefficients* (already held): `comb.partitions.recurrence` holds rational generating functions and exponential-polynomial solutions. Instead: Add the shift–differentiation comparison and treat zero characteristic roots separately.
- *floquet* (to be made precise): A real monodromy matrix need not have a real logarithm. Instead: Work over $\mathbb C$, or allow a doubled real period.
- *boundary* (to be made precise): The differential expression alone has no unique inverse. Instead: Specify an interval and invertible boundary conditions, for example homogeneous Dirichlet data.
- *false-blow-up* (to be made precise): Continuous linear systems cannot blow up inside their coefficient interval. Instead: Make the refuted claim nonlinear, using $x'=x^2,\ x(0)=1$.
- *kepler* (to be made precise): Newtonian trajectories include radial collisions and unbounded conics. Instead: Require nonzero angular momentum and negative energy for the three elliptic laws.
- *kepler* (already held): `x.ana.contract.kepler` already treats inversion of Kepler’s equation. Instead: Cite it after deriving the equation.
- *floquet, kepler* (hard to certify): Full routes require matrix logarithms and global orbital parametrisation beyond local ODE existence. Instead: Separate the logarithm and orbit-classification certificates.
- *trace* (worth adding): A direct proof avoids triangularisation and time-dependent ODE theory. Instead: Differentiate the determinant at the identity and use the exponential group law.

# T72 | Hilbert spaces and compact operators | ana-hilbert | ana.hilbert
Needs: T57.
- **orthonormal** Bessel, Parseval and bases. **separable** All separable infinite-dimensional spaces are isomorphic. **compact-operator** Limits of finite rank operators. **spectral-compact** The spectral theorem for compact self-adjoint operators. **fredholm** The Fredholm alternative. **hilbert-schmidt** Integral operators. **lax-milgram** **weak** Bounded sequences have weakly convergent subsequences. **spectrum** The spectrum of a bounded operator is compact and not empty. **spectral-radius** **false-eigenvalue** An operator without eigenvalues. **uncertainty** Heisenberg's inequality. **von-neumann-inequality** Only with a complete proof. **reproducing** Reproducing kernels.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *orthonormal* (already held): `lin.spectral.orthonormal-basis`, `ana.fourier.bessel` and `ana.fourier.parseval` hold finite-dimensional and Fourier cases. Instead: Give the general Hilbert-space results with sums over arbitrary orthonormal families.
- *separable* (to be made precise): The scalar field and completeness matter. Instead: State surjective linear isometry of infinite-dimensional separable Hilbert spaces over the same field.
- *compact-operator* (to be made precise): The converse approximation assertion fails for general Banach spaces. Instead: Specify operator-norm closure of finite-rank operators between Hilbert spaces.
- *spectral-compact* (to be made precise): The nonzero eigenspaces alone need not span the space. Instead: Include the kernel and distinguish zero as an eigenvalue from a spectral limit.
- *spectrum* (to be made precise): Real operators and the zero space give exceptions. Instead: Require a nonzero complex Hilbert space.
- *hilbert-schmidt* (to be made precise): Arbitrary integral kernels need not define Hilbert–Schmidt operators. Instead: Require a square-integrable kernel and suitable product measures.
- *uncertainty* (to be made precise): Variance and commutator formulas require domain assumptions. Instead: Specify the position and momentum domains, Fourier convention and sharp constant.
- *von-neumann-inequality* (to be made precise): Arbitrary bounded operators do not satisfy the unit-disc bound. Instead: Require a contraction and a complex polynomial.
- *von-neumann-inequality* (hard to certify): A full infinite unitary dilation is unnecessary and expensive. Instead: Construct a finite power dilation through the polynomial degree and apply the unitary spectral bound.
- *weak* (worth adding): Weak compactness need not be metrised globally. Instead: Diagonalise on a countable orthonormal basis of the closed span of the sequence.

# T73 | The Gamma function and special values | ana-gamma | ana.gamma
Needs: T23, T28, T29.
- **gamma** Integral, functional equation. **bohr-mollerup** **beta** *Proofs:* (a) a double integral; (b) the characterisation. **gauss-integral** *Proofs:* (a) polar coordinates; (b) Wallis; (c) Gamma at one half. **reflection** *Proofs:* (a) the product of the sine; (b) an integral. **duplication** **stirling** *Proofs:* (a) Laplace's method; (b) sums. **ball-volume** **bernoulli** Bernoulli numbers and sums of powers. **zeta-even** **euler-maclaurin** **zeta-functional** The functional equation by theta series, only with a complete proof. **wallis**

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *gauss-integral* (already held): `ana.integral.gaussian` already has `.proof-by-polar-coordinates`, `.proof-by-wallis` and `.proof-by-a-parameter`. Instead: Attach only an independent Gamma proof.
- *gauss-integral* (the same proof twice): Evaluating $\Gamma(1/2)$ by the Gaussian integral is circular. Instead: Derive it independently from reflection and positivity before substituting $t=x^2$.
- *stirling* (already held): `ana.series.stirling` and `.proof` already use logarithmic differences and Wallis. Instead: Add Laplace’s method and only a genuinely different summation argument.
- *wallis* (already held): `ana.series.wallis` and `.proof` already hold it. Instead: Cite them.
- *zeta-even* (already held): `ana.series.basel` and `x.ana.fourier.zeta.solution` hold the cases two and four. Instead: Prove the general Bernoulli formula.
- *gamma, beta, reflection* (to be made precise): Integral domains and continuation domains differ. Instead: Start with positive real arguments, use $0<x<1$ for integral reflection and state continuation separately.
- *beta* (to be made precise): The characterisation route needs more than the beta recurrence. Instead: Prove the required log-convexity and normalisation before invoking Bohr–Mollerup.
- *zeta-functional* (hard to certify): A theta proof needs Poisson summation, Mellin interchange, continuation and pole subtraction on the same route. Instead: Commission the completed-zeta integral representation first.

# T74 | Dynamical systems | top-dynamics | top.dynamics
Needs: T17, T30.
- **minimal** Minimal sets exist. **recurrent** Birkhoff's recurrence theorem. **multiple** Van der Waerden's theorem by topological dynamics. **rotation-number** For homeomorphisms of the circle. **doubling** Periodic points are dense, a dense orbit. **shift** Symbolic dynamics and a conjugacy. **conjugacy-tent** The tent and the logistic map. **sharkovsky-three** Period three gives all periods. **sharkovsky** Sharkovsky's theorem, only with a complete proof. **entropy** Topological entropy of the shift. **golden-shift** The golden mean shift and its periodic points. **hutchinson** Attractors of finitely many contractions. **false-minimal**

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *minimal, recurrent* (to be made precise): Noncompact spaces need not have minimal sets or recurrent points. Instead: Require a nonempty compact Hausdorff system with continuous self-map, using compact metric hypotheses for sequential recurrence.
- *multiple* (already held): `comb.ramsey.van-der-waerden` already holds the finite statement by Hales–Jewett. Instead: Attach the dynamical proof and include the compactness passage back to a finite bound.
- *rotation-number* (to be made precise): Orientation-reversing homeomorphisms do not have the stated lift-independent translation theory. Instead: Require orientation preservation and take the result modulo one.
- *shift* (to be made precise): Binary expansion is not a conjugacy from the full shift to circle doubling. Instead: Give a semiconjugacy with the dyadic identifications, or conjugate the shift to a Cantor invariant set.
- *conjugacy-tent* (to be made precise): The parameter and interval matter. Instead: Use the full tent map and $4x(1-x)$ on $[0,1]$, conjugated by $\sin^2(\pi x/2)$.
- *sharkovsky-three, sharkovsky* (to be made precise): Arbitrary dynamical systems and nonleast periods invalidate the implication. Instead: Require continuous interval maps and least positive periods.
- *golden-shift* (to be made precise): Fixed points of the $n$th iterate include smaller periods. Instead: Give the adjacency trace first, then Möbius inversion for exact periods and divide by $n$ for orbits.
- *hutchinson* (to be made precise): The empty family and incomplete ambient spaces are exceptions. Instead: Require a nonempty finite family of strict contractions on a nonempty complete metric space.
- *sharkovsky* (hard to certify): The full ordering needs a substantial interval-covering and least-period argument. Instead: Certify period three separately before the general forcing theorem.
- *entropy* (worth adding): Symbolic cylinders make the entropy calculation exact. Instead: Compare length-$n$ words with separated sets and spanning sets on both shifts.

# T75 | Simplicial complexes | top-simplicial | top.simplicial
Needs: T50, T63.
- **complex** Chains and the boundary; the boundary of a boundary is zero. **homology** **components** **cone** Cones have no homology. **sphere** The boundary of a simplex. **euler-poincare** **mayer-vietoris** **collapse** Elementary collapses preserve homology. **nerve** The nerve of a cover by subcomplexes, for homology. **surfaces** Torus, projective plane and Klein bottle by triangulations. **euler-poset** The Euler characteristic and the Möbius function. **lefschetz** Lefschetz' fixed point theorem for simplicial maps. **evasive** Collapsible complexes and a game. **false-homology** Two complexes with equal homology that are not homotopy equivalent.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *cone* (to be made precise): Ordinary zeroth homology of a nonempty cone is nonzero. Instead: State vanishing reduced homology and exhibit the chain contraction.
- *sphere* (to be made precise): The empty boundary of a zero-simplex needs an augmented convention. Instead: Use the boundary of an $n$-simplex for $n\ge1$ and reduced homology in degree $n-1$.
- *nerve* (to be made precise): Arbitrary subcomplex covers do not preserve homology. Instead: Require every nonempty finite intersection to be acyclic over the chosen coefficients.
- *surfaces* (to be made precise): Field coefficients can hide torsion. Instead: Compute integral homology and justify the triangulations, including edge identifications.
- *euler-poset* (to be made precise): The ordinary Euler characteristic is off by one. Instead: Use reduced Euler characteristic of the open-interval order complex for the Möbius value.
- *lefschetz* (to be made precise): A simplicial map may fix a simplex setwise without fixing a vertex. Instead: Conclude a fixed point of the geometric realisation, using the barycentre.
- *evasive* (to be made precise): Collapsibility does not imply nonevasiveness. Instead: Prove nonevasive implies collapsible with the precise deletion–link recursion.
- *nerve, surfaces, lefschetz* (hard to certify): The pinned simplicial-complex definitions lack the complete finite chain-to-realisation development. Instead: Build oriented chains, induced maps and homotopy invariance before these applications.
- *false-homology* (worth adding): A fundamental-group computation is avoidable. Instead: Compare two disjoint circles with a bouquet of two circles plus an isolated point. Their componentwise homology obstructs equivalence.

# T76 | Cooperation between counting and geometry | comb-incidence | comb.incidence
Needs: T38, T56.
- **incidence-field** The Cauchy–Schwarz bound for points and lines in a plane over any field. **sharp-field** It is sharp in finite planes. **kakeya** Dvir's theorem. **nikodym** **joints** The joints theorem. **distinct** Two-distance sets. **unit-distances** The bound of order n^{3/2}. **sum-product-real** Elekes' argument, only from a stated Szemerédi–Trotter theorem. **plunnecke** Petridis' proof. **ruzsa** The triangle and covering inequalities. **freiman-torsion** Sets with small doubling in groups of bounded exponent. **bsg** Only with a complete proof. **capset** The polynomial bound for cap sets. **sunflower** *Proofs:* (a) Erdős–Rado; (b) slice rank for three sets.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *incidence-field, sharp-field* (to be made precise): Cauchy–Schwarz gives several inequivalent bounds. Instead: State $I\le |P|+|L|\sqrt{|P|}$ and its dual, with sharp order from all affine points and lines over $\mathbb F_q$.
- *kakeya* (already held): `comb.algebraic.kakeya` already proves Dvir’s binomial lower bound. Instead: Cite it or add the multiplicity improvement.
- *nikodym* (to be made precise): The punctured-line condition needs precise quantifiers. Instead: Require a line through each ambient point whose other points belong to the set.
- *joints* (to be made precise): Pairwise distinct directions need not span three dimensions. Instead: Require three incident lines with linearly independent directions and specify the ambient dimension.
- *distinct* (already held): `comb.algebraic.two-distances` already holds the Euclidean two-distance bound. Instead: Cite it.
- *unit-distances* (to be made precise): The stated order fails in unrestricted Euclidean dimension. Instead: Restrict to the plane and count unordered pairs.
- *sum-product-real* (to be made precise): Elekes’ incidence construction degenerates at zero. Instead: Remove zero and state the $5/4$ exponent with the cited Szemerédi–Trotter input.
- *freiman-torsion* (to be made precise): Small doubling alone does not bound the generated subgroup in unrestricted groups. Instead: Require a finite nonempty subset of an abelian group of bounded exponent and specify the containment bound.
- *capset* (already held): `comb.algebraic.cap-set` already proves $3(2.76)^n$ by the polynomial method. Instead: Cite it and call the bound exponential.
- *sunflower* (to be made precise): Three-set slice rank does not prove the general Erdős–Rado bound. Instead: Separate the $r$-sunflower theorem for uniform families from the three-petal bound with its own parameters.
- *sum-product-real, bsg* (hard to certify): The incidence input and quantitative graph extraction require independent evidence. Instead: State the incidence implication conditionally and commission the BSG graph lemma separately.
- *joints* (worth adding): Polynomial differentiation in positive characteristic needs care. Instead: Use a minimal-degree vanishing polynomial, prune low-incidence lines and handle vanishing derivatives via Frobenius.

# T77 | Moments and limit theorems | prob-limits | prob.limits
Needs: T28, T57.
- **weak-convergence** On the real line, equivalent forms. **helly** **characteristic** Characteristic functions determine laws. **levy** Lévy's continuity theorem. **clt** The central limit theorem. *Proofs:* (a) characteristic functions; (b) Lindeberg's replacement. **poisson** The law of small numbers. *Proofs:* (a) generating functions; (b) coupling, with an error bound. **zero-one** Kolmogorov's law. **martingale-convergence** Doob, by upcrossings. **three-series** Only the direction needed for random signs. **false-moments** Two laws with the same moments. **chernoff** Large deviations for coin tosses. **normal-numbers** Almost all numbers are normal.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *weak-convergence, helly* (to be made precise): Distribution functions need only converge at continuity points, and mass may escape. Instead: Distinguish Helly subsequence selection from convergence to a probability law under tightness.
- *levy* (to be made precise): Pointwise convergence alone does not suffice. Instead: Require continuity of the limiting characteristic function at zero.
- *clt* (to be made precise): Independence alone does not give the stated normal limit. Instead: Start with iid variables of finite positive variance. For replacement, justify truncation or state the stronger moment assumption.
- *poisson* (to be made precise): Rare dependent events need not give a Poisson limit. Instead: Require independent Bernoulli arrays, maximal probability tending to zero and sums tending to $\lambda$. State the total-variation convention.
- *zero-one* (to be made precise): Arbitrary events of independent variables need not have probability zero or one. Instead: Require membership in the tail sigma-algebra.
- *martingale-convergence* (to be made precise): An arbitrary martingale need not converge, and bounded first moments do not guarantee $L^1$ convergence. Instead: Give almost-sure convergence under $L^1$ boundedness and $L^1$ convergence under uniform integrability.
- *three-series* (to be made precise): The intended direction for random signs is unspecified. Instead: State almost-sure convergence of independent symmetric sign series when $\sum a_n^2<\infty$.
- *chernoff* (already held): `prob.finite.hoeffding` already gives exponential coin-toss bounds. Instead: Prove the optimised binary relative-entropy exponent and a matching logarithmic lower bound.
- *normal-numbers* (already held): `x.ana.measure.digits` and `.solution` hold simple decimal normality. Instead: Extend to every finite block and every integer base by residue-class subsequences and countable intersection.
- *clt* (hard to certify): A Taylor replacement proof under merely finite variance needs a separate remainder or truncation argument. Instead: Certify the smooth-test comparison first, then the approximation to distribution functions.
- *false-moments* (worth adding): A concrete density perturbation exposes the failure of moment determination. Instead: Multiply the standard lognormal density by $1+\varepsilon\sin(2\pi\log x)$ for $0<|\varepsilon|\le1$ and compute every integer moment.

