# T01 | Systems of linear equations | lin-systems | lin.systems
Needs: nothing. This is the commission of docs/vision/maps/iteration-1.md, section 6, "To be written" (21 atoms). Follow that table. Certificates include the bridge ring.crt.as-one-equation.
- **alternative** C6, for a field with q elements: the average over all b in K^m of the number of solutions of Av=b is q^(n-m). *Proofs:* (a) count the pairs (v, Av) by either coordinate; (b) from C6 by rank.
- **obstruction, second proof** C7 by duality: a functional that vanishes on the image of A but not at b exists when b is outside the image. *Proof:* extend a basis of the image and read off a coordinate.

**Already in the library.** Open these first. Cite them, and write only what is missing.

- *rank*: `grp.series.finite-bases-have-the-same-cardinality`, partly: independence of basis size is held, the dimension and matrix-rank definitions remain.
- *line*: `grp.actions.eg-linear-equation-as-a-torsor`, partly: the affine translate is proved, the parametrised line and cardinality conclusions remain.
- *pivots-count-rank*: `grp.linear.rank-nullity`, partly: rank-nullity is held, the identification with pivot count remains.
- *pivots-count-rank*: `grp.free.positive-deficiency-infinite.proof-solve-linear-equations-over-q`, partly: C8 over ℚ is held, arbitrary fields remain.
- *count*: `grp.order.uniform-fibres`, partly: the general counting argument is held, the dimensions and finite-field cardinalities remain.
- *obstruction*: `lin.maps.dual-kernel`, partly: the annihilator identity is held, separation of b outside the image remains.
- *ring.crt.as-one-equation*: `grp.products.crt-general-gcd`, partly: the solvability criterion is held, the explicit bijection with integer pairs remains.

**Begin with:** system, rank, same-solutions.

# T02 | Titles and summaries for iteration 1 | (existing) | (existing)
Needs: nothing. Not new atoms: the 21 atoms listed under "To be finished" in docs/vision/maps/iteration-1.md get title and gist by the contract, their proofs a certificate on the same route where there is none, and the items of issues 731 and 734 that concern form are settled.

**Begin with:** grp.linear.rank-nullity, ring.split.coordinates, grp.products.crt.proof-kernel-and-counting.

# T03 | The dimension formula | lin-dimension | lin.dimension
Needs: T01 for the definition of dimension. V is a vector space over a field K; U, W are finite-dimensional subspaces.
- **quotient** If V is finite-dimensional, dim(V/W) = dim V - dim W. *Proofs:* (a) extend a basis of W and show that the classes of the added vectors are a basis; (b) rank and nullity of the projection.
- **grassmann** dim(U+W) + dim(U∩W) = dim U + dim W. *Proofs:* (a) rank and nullity of (u,w) ↦ u+w; (b) extend a basis of U∩W to bases of U and of W; (c) the isomorphism (U+W)/W ≅ U/(U∩W); (d) over a finite field only, stated separately, the logarithm of the formula for |HK|.
- **comparison** The proofs of the dimension formula beside those of |HK||H∩K| = |H||K|: what carries over and what does not.
- **false-three-subspaces** False: dim(U+V+W) is given by inclusion and exclusion. Witness: three distinct lines through 0 in a plane.
- **complement** Every subspace has a complement. *Proof:* extend a basis. **complement-count** Over a field with q elements a k-dimensional subspace of an n-dimensional space has q^(k(n-k)) complements. *Proofs:* (a) complements of W are the graphs of the linear maps V/W → W after one is chosen; (b) count bases.
- **injective-iff-surjective** For a linear map between spaces of the same finite dimension, injective, surjective and bijective are equivalent. **false-infinite** The shift on sequences refutes it in infinite dimension.
- **union** A vector space over an infinite field is not a finite union of proper subspaces. *Proofs:* (a) a line meets each subspace not containing it in at most one point; (b) induction on the number of subspaces. **false-finite-field** Over a field with q elements the plane is the union of q+1 lines.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *union (a)*, the proof: The intersection bound alone does not produce a line contained in none of the subspaces, and choosing its direction outside their union assumes the conclusion. Instead: Take a minimal hypothetical cover, choose points exclusive to two different members and join them by an affine line.
- *union (b)*, the proof: Induction that chooses a point outside the first subspaces and joins it to another point repeats the affine-line argument. Instead: Use induction by restricting a minimal cover to one of its members, then use a separate polynomial nonvanishing proof for the other route.

**Already in the library.** Open these first. Cite them, and write only what is missing.

- *quotient*: `grp.linear.range-basis-from-kernel`, partly: route (a) is proved for arbitrary linear maps, apply it to the quotient projection and count.
- *complement*: `grp.abelian.false-every-subgroup-is-a-summand`, partly: the unrestricted statement is already asserted, its basis-extension proof remains.
- *false-infinite*: `ring.units.false-product.witness`, exact.
- *false-finite-field*: `grp.linear.projective-space-action`, exact.

**Begin with:** quotient, grassmann, injective-iff-surjective.

# T04 | Rank | lin-rank | lin.rank
Needs: T01. A is an m×n matrix over a field K.
- **normal-form** There are invertible P and Q with PAQ the matrix having an identity block of size r in the upper left corner and zeros elsewhere, and r is the rank of A. *Proofs:* (a) row and then column operations; (b) choose a basis of the kernel, extend it, and extend the basis of the image.
- **equivalence** Two m×n matrices B, C satisfy C = PBQ with P, Q invertible exactly when they have the same rank.
- **row-is-column** Row rank equals column rank. *Proofs:* (a) by the reduced form; (b) by a factorisation A = BC with C having r rows; (c) by the dual map and annihilators; (d) over the real numbers only, by orthogonality: if x is in the row space and Ax=0 then x·x=0.
- **factorisation** The rank of A is the least r for which A = BC with B of size m×r and C of size r×n.
- **minors** The rank is the largest size of a square submatrix with nonzero determinant (0 if A=0).
- **product** rank(AB) ≤ min(rank A, rank B). **sylvester** rank A + rank B - n ≤ rank AB for A of size m×n, B of size n×p. **sum** rank(A+B) ≤ rank A + rank B. **frobenius** rank AB + rank BC ≤ rank B + rank ABC when the products are defined.
- **count** Over a field with q elements the number of m×n matrices of rank r is the product over i=0..r-1 of (q^m - q^i)(q^n - q^i)/(q^r - q^i). *Proofs:* (a) choose the image and then a map onto it; (b) orbit and stabiliser for GL_m × GL_n.
- **extension-field** The rank of a matrix does not change when the field is enlarged.
- **false-ab-ba** False: rank AB = rank BA for square A and B. Witness with E_11 and E_12.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *row-is-column (a)*, the proof: Row reduction alone does not justify equality unless both ranks are shown invariant under the operations. Instead: Prove invariance independently and read both ranks from the reduced matrix.

**Already in the library.** Open these first. Cite them, and write only what is missing.

- *normal-form*: `grp.linear.range-basis-from-kernel`, partly: the domain basis and image basis in (b) are held, extend the image basis and identify the matrix.
- *row-is-column*: `grp.linear.points-and-hyperplanes.proof-eigenlines-of-a-matrix-and-of-its-transpose`, partly: the annihilator argument (c) is given for square matrices, rectangular dimensions remain.
- *count*: `grp.linear.counting-subspaces`, partly: the image count in (a) is held, the surjection count remains.

**Hard to certify with the pinned Mathlib.** Do these last, and leave them open if the route cannot be formalised.

- *count (b)*: Explicit rectangular matrix orbit, block stabiliser and its cardinality require substantial new infrastructure.

**Begin with:** product, sum, factorisation.

# T05 | Characteristic polynomial and Cayley–Hamilton | lin-charpoly | lin.charpoly
Needs: nothing. A is an n×n matrix over a field K unless a commutative ring is named.
- **similar** Similar matrices have the same characteristic polynomial. **ab-ba** For square A, B over a commutative ring, AB and BA have the same characteristic polynomial. *Proofs:* (a) when A is invertible, then for a matrix of indeterminates and specialise; (b) block matrices.
- **triangular** If the characteristic polynomial splits over K, then A is similar to an upper triangular matrix. *Proofs:* (a) an eigenvector and a quotient; (b) an invariant hyperplane from the transpose.
- **cayley-hamilton** χ_A(A) = 0 over any commutative ring. *Proofs:* (a) by the adjugate of tI-A and comparison of coefficients; (b) over a field, by cyclic subspaces and companion matrices; (c) over a field, by the triangular form over a field where χ_A splits; (d) over the complex numbers, by density of the diagonalisable matrices.
- **false-substitution** False argument: "put A for t in det(tI-A)". Witness: a map of the same shape with trace in place of determinant for which the conclusion fails.
- **companion** The companion matrix of a monic f has characteristic and minimal polynomial f. **minimal-divides** The minimal polynomial divides χ_A and has the same irreducible factors.
- **trace-sum** If χ_A splits, the trace is the sum and the determinant the product of its roots with multiplicity.
- **nilpotent** For n≥1, A is nilpotent iff χ_A = t^n. **nilpotent-traces** In characteristic 0, A is nilpotent iff tr(A^k)=0 for k=1..n. **false-char-p** The identity matrix of size p in characteristic p refutes this there.
- **commutator** In characteristic 0 the identity matrix of size n≥1 is not AB-BA. *Proofs:* (a) trace; (b) the identity [A,B^k] = kB^(k-1) and the minimal polynomial.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *ab-ba (a)*, the proof: A generic determinant need not be a unit in the polynomial ring, and the coefficient ring may have zero divisors. Instead: Work first over the fraction field of the universal integer polynomial ring, descend the polynomial identity and specialise both matrices.

**Already in the library.** Open these first. Cite them, and write only what is missing.

- *similar*: `grp.linear.projective-groups-centreless.proof-a-scalar-multiple-of-a-unipotent-matrix`, exact.
- *nilpotent*: `grp.linear.unipotent-matrix`, partly: both arguments occur after translating by the identity, the standalone nilpotent statement remains.

**Hard to certify with the pinned Mathlib.** Do these last, and leave them open if the route cannot be formalised.

- *cayley-hamilton (d)*: Density of diagonalisable complex matrices and the required continuity argument need a separate development.

**Begin with:** similar, triangular, nilpotent.

# T06 | Decomposing one operator | lin-operator | lin.operator
Needs: T05. T is an operator on a finite-dimensional space V over K.
- **coprime-kernels** If f, g are coprime polynomials then ker (fg)(T) = ker f(T) ⊕ ker g(T). *Proof:* the equation af+bg=1. **primary** V is the direct sum of the kernels of p_i(T)^(e_i), where the minimal polynomial is the product of the p_i^(e_i). Relate to the Chinese remainder theorem.
- **diagonalisable** T is diagonalisable iff its minimal polynomial is a product of distinct linear factors. *Proofs:* (a) coprime kernels; (b) Lagrange interpolation polynomials as projections.
- **simultaneous** A commuting family of diagonalisable operators is simultaneously diagonalisable. *Proofs:* (a) induction on dimension; (b) for finitely many operators, products of the interpolation projections.
- **finite-order** Over the complex numbers an operator with T^m = 1, m≥1, is diagonalisable. *Proofs:* (a) minimal polynomial; (b) averaging over the powers of T. **false-char-p** A unipotent 2×2 matrix refutes it in characteristic p.
- **jordan-chevalley** If the minimal polynomial splits, T = D+N with D diagonalisable, N nilpotent, DN=ND, and the pair is unique.
- **nilpotent-form** A nilpotent operator has a basis consisting of chains v, Nv, N^2v, …, and the numbers of chains of each length are determined by the ranks of the powers. *Proofs of existence:* (a) induction through the image of N; (b) a vector of maximal order and an invariant complement by duality.
- **jordan** If χ_T splits, T has a Jordan form, unique up to the order of the blocks. **square-root** An invertible operator over the complex numbers has a square root; the nilpotent 2×2 block has none.
- **transpose** Every matrix over a field is similar to its transpose.
- **commutant** If T has a cyclic vector, every operator commuting with T is a polynomial in T.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *primary*: An arbitrary factorisation need not give a direct sum, for example repeating the factor X for a nonzero square-zero operator. Instead: Take distinct monic irreducible p_i with positive exponents, or pairwise coprime primary factors.
- *false-char-p*: The identity is also unipotent and does not refute diagonalisability. Instead: Use the nonidentity block I+E₁₂ of order p.

**Already in the library.** Open these first. Cite them, and write only what is missing.

- *finite-order*: `x.grp.extensions.representations-and-maschke.10.solution`, partly: the complex theorem and complete-reducibility proof are held, the minimal-polynomial and explicit averaging routes remain.
- *false-char-p*: `x.grp.extensions.representations-and-maschke.10.solution`, exact.
- *nilpotent-form*: `lin.channels.count`, partly: the kernel-dimension formula for given chains is held, existence remains.
- *nilpotent-form*: `lin.channels.drops`, partly: recovery of exact chain multiplicities is held, translate nullities to ranks.
- *primary*: `grp.series.fitting-decomposition-of-a-linear-map`, partly: the zero-primary summand and invertible remainder are held, the general primary decomposition remains.

**Hard to certify with the pinned Mathlib.** Do these last, and leave them open if the route cannot be formalised.

- *nilpotent-form*: A full chain-basis construction along either prescribed route requires substantial new theory.
- *jordan*: Explicit Jordan blocks, conjugating bases and block uniqueness lack a complete ready-made development.
- *transpose*: General similarity to the transpose needs rational canonical form or an equivalent cyclic decomposition with explicit similarity.

**Begin with:** coprime-kernels, diagonalisable, commutant.

# T07 | Adjoints and the spectral theorem | lin-spectral | lin.spectral
Needs: nothing. V is a finite-dimensional inner product space over ℝ or ℂ.
- **riesz** Every functional is v ↦ ⟨v,w⟩ (linear in v) for one w. **adjoint** Every operator has a unique adjoint. **kernel-image** ker T* is the orthogonal complement of im T.
- **self-adjoint-real** Eigenvalues of a self-adjoint operator are real and eigenvectors for different eigenvalues are orthogonal.
- **real-spectral** A self-adjoint operator on a real space has an orthonormal basis of eigenvectors. *Proofs:* (a) maximise ⟨Tv,v⟩ on the unit sphere; (b) pass to ℂ for an eigenvalue; (c) minimise the sum of the squares of the entries off the diagonal by plane rotations.
- **commuting** A commuting family of self-adjoint operators has a common orthonormal eigenbasis. **normal-commuting** The same for commuting normal operators over ℂ.
- **normal-criterion** Over ℂ, T is normal iff |Tv|=|T*v| for all v. **schur** Every complex operator is upper triangular in some orthonormal basis.
- **positive** For self-adjoint T: ⟨Tv,v⟩≥0 for all v iff all eigenvalues are ≥0 iff T=S*S for some S. **square-root** A positive operator has exactly one positive square root. *Proofs of uniqueness:* (a) eigenspaces; (b) interpolation: the root is a polynomial in T.
- **courant-fischer** The k-th largest eigenvalue is the maximum over k-dimensional subspaces of the minimum of ⟨Tv,v⟩ on unit vectors. **interlacing** The eigenvalues of a principal submatrix of size n-1 interlace.
- **orthogonal-form** An orthogonal operator on a real space is, in some orthonormal basis, made of blocks 1, -1 and plane rotations.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *courant-fischer*: An arbitrary operator need not have ordered real eigenvalues or real Rayleigh quotients, and the extremum is undefined outside the index range. Instead: Require self-adjoint T and 1≤k≤dim V.
- *interlacing*: An arbitrary principal submatrix need not interlace the original spectrum. Instead: Require a real symmetric or complex Hermitian matrix of size n≥1.

**Already in the library.** Open these first. Cite them, and write only what is missing.

- *riesz*: `lin.rail.represent`, partly: uniqueness and linearity are held, finite-dimensional existence remains.
- *self-adjoint-real*: `lin.channels.conjugate`, partly: the eigenvalue conjugation identity implies reality for self-adjoint operators.
- *self-adjoint-real*: `lin.channels.separate`, partly: orthogonality is held over ℂ for normal operators, the real case remains.
- *normal-criterion*: `lin.channels.equal-norms`, partly: the forward implication is held over both fields, the converse remains.
- *normal-commuting*: `lin.channels.spectral`, partly: the single-operator complex theorem is held, simultaneous diagonalisation remains.

**Hard to certify with the pinned Mathlib.** Do these last, and leave them open if the route cannot be formalised.

- *real-spectral (c)*: Compact optimisation over orthogonal matrices and the Jacobi plane-rotation decrease require a new proof development.
- *courant-fischer*: The ordered eigenvalue variational characterisation and extremising subspaces require substantial additional machinery.
- *orthogonal-form*: Real invariant rotation-plane decomposition and assembly into an orthonormal block basis require a separate development.

**Begin with:** riesz, adjoint, kernel-image.

# T08 | What a linear map does to the unit sphere | lin-singular-values | lin.svd
Needs: T07. A is a real or complex m×n matrix.
- **existence** There are orthonormal bases in which A is diagonal with entries σ_1≥σ_2≥…≥0. *Proofs:* (a) the spectral theorem for A*A; (b) maximise |Av| on the unit sphere and use the orthogonal complement. **uniqueness** The σ_i are determined.
- **polar** Every square A is UP with P positive and U unitary (orthogonal over ℝ); P is unique, and U is when A is invertible.
- **norm** The largest singular value is the operator norm. **low-rank** Among matrices of rank ≤k the least operator norm of A-B is σ_(k+1) (σ_(k+1)=0 if k≥min(m,n)).
- **least-squares** x minimises |Ax-b| iff A*Ax=A*b. *Proofs:* (a) orthogonal projection; (b) completing the square. **pseudo-inverse** There is exactly one matrix satisfying Penrose's four equations.
- **hadamard** |det A| is at most the product of the lengths of the columns. *Proofs:* (a) Gram–Schmidt; (b) positive matrices and the inequality of means.
- **gram** The Gram determinant of vectors is ≥0, and is 0 iff they are dependent.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *norm*: A matrix with zero rows or columns has no largest entry in the finite singular-value list. Instead: Require min(m,n)≥1 or extend the list by zeros.
- *hadamard*: The family permits rectangular A, for which det A is undefined. Instead: Require m=n.
- *existence (b)*, the proof: Maximising on the unit sphere fails when the domain has dimension zero. Instead: Handle zero-dimensional spaces first and prove that a maximiser gives the required orthogonal-complement mapping.
- *hadamard (b)*, the proof: Applying arithmetic-geometric means directly to the Gram spectrum gives a bound in terms of the average squared column length, which is too weak. Instead: Handle zero columns separately, normalise each remaining column to length one and apply arithmetic-geometric means to the normalised Gram spectrum.

**Already in the library.** Open these first. Cite them, and write only what is missing.

- *least-squares*: `lin.rail.closest`, partly: the one-dimensional projection and residual argument is held, arbitrary ranges and normal equations remain.

**Hard to certify with the pinned Mathlib.** Do these last, and leave them open if the route cannot be formalised.

- *existence (b)*: The maximising-vector argument and recursive construction of two orthonormal bases for different dimensions require substantial new work.
- *pseudo-inverse*: The four-equation characterisation for rectangular matrices needs construction and uniqueness beyond the singular-value sequence.

**Begin with:** least-squares, gram, hadamard.

# T09 | Quadratic forms | lin-forms | lin.forms
Needs: nothing. K is a field with 2≠0, V finite-dimensional.
- **polarisation** Quadratic forms and symmetric bilinear forms determine each other. **diagonal** Every quadratic form is diagonal in some basis. *Proofs:* (a) split off a vector with q(v)≠0; (b) completing the square.
- **sylvester** Over ℝ the numbers of positive, negative and zero entries do not depend on the basis. *Proofs:* (a) a positive and a nonpositive subspace meet in 0; (b) the positive index is the largest dimension of a positive definite subspace.
- **minors** A real symmetric matrix is positive definite iff its leading principal minors are positive. *Proofs:* (a) induction by a Schur complement; (b) interlacing. **false-semidefinite** Leading minors ≥0 do not give semidefiniteness: diag(0,-1).
- **finite-field** Over a finite field of odd order a nondegenerate form in at least 2 variables takes every nonzero value. *Proof:* two sets with (q+1)/2 elements each cannot be disjoint after a translation. **finite-classification** Nondegenerate forms are classified there by dimension and by the class of the discriminant modulo squares.
- **conic-count** Over a field of odd order q, ax²+by²=c with a, b, c nonzero has q-η solutions, η=1 if -ab is a square and -1 if not. *Proofs:* (a) character sums; (b) lines through one point.
- **witt-cancellation** If q⊥q1 ≅ q⊥q2 with q nondegenerate, then q1≅q2. **witt-extension** An isometry between subspaces of a nondegenerate space extends to the space. **reflections** Every isometry of a nondegenerate space of dimension n is a product of reflections. *Give the version with the bound n only as a quotation.*
- **alternating** A nondegenerate alternating form has a symplectic basis, so the dimension is even.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *sylvester*: The signs of diagonal entries in arbitrary bases are not invariant, for example a hyperbolic plane has an isotropic basis with two zero diagonal entries. Instead: Restrict the comparison to bases in which the form is diagonal.
- *diagonal (b)*, the proof: Completing the square at a nonzero diagonal coefficient repeats the orthogonal splitting in (a), and such a coefficient may initially be absent. Instead: Treat the pure-cross-term case by a change of variables and distinguish the algorithm as a coordinate version of (a), or replace it with a genuinely different proof.
- *sylvester (b)*, the proof: The usual maximal-positive-dimension proof uses exactly the intersection bound of (a). Instead: Combine the arguments or use a distinct proof through continuity of inertia under congruence.

**Already in the library.** Open these first. Cite them, and write only what is missing.

- *alternating*: `grp.pgroups.extraspecial-symplectic-form.proof-radical-of-the-commutator-pairing-is-the-centre`, partly: the full plane-splitting induction is held over prime fields for nonzero spaces, arbitrary fields and dimension zero remain.

**Hard to certify with the pinned Mathlib.** Do these last, and leave them open if the route cannot be formalised.

- *witt-extension*: Extension across degenerate subspaces requires a substantial Witt isometry development.
- *finite-classification*: Explicit isometries, orthogonal sums and discriminant square classes over finite fields require substantial new infrastructure.
- *reflections*: The orthogonal-group generation argument by reflections requires a dedicated induction on nondegenerate complements.

**Begin with:** polarisation, diagonal, false-semidefinite.

# T10 | Determinants and exterior powers | lin-exterior | lin.exterior
Needs: nothing. R is a commutative ring, A an n×n matrix.
- **characterised** For every r in R there is exactly one alternating n-linear function of the columns with value r at the identity matrix. **multiplicative** det AB = det A det B. *Proofs:* (a) by that uniqueness; (b) over a field, by elementary matrices; (c) by the block matrix with blocks A, 0, -I, B; (d) by action on the top exterior power.
- **adjugate** A adj(A) = det(A) I. **unit** A is invertible over R iff det A is a unit. **surjective-injective** A surjective endomorphism of R^n is injective. **false-injective** Multiplication by 2 on ℤ is injective and not surjective.
- **cauchy-binet** For A of size m×n and B of size n×m, det AB is the sum over m-subsets S of the columns of det A_S det B_S. *Proofs:* (a) multilinear expansion; (b) exterior powers over a field.
- **vandermonde** The determinant is the product of x_j-x_i for i<j. *Proofs:* (a) column operations; (b) degree and divisibility in a polynomial ring; (c) as a change of basis by monic polynomials.
- **exterior-basis** Λ^k of a space of dimension n has a basis of (n choose k) products of basis vectors. **decomposable** For v_1..v_k in a space over a field, v_1∧…∧v_k≠0 iff they are independent; two such products are proportional iff the spans agree.
- **matrix-determinant-lemma** det(A+uv^T) = det A + v^T adj(A) u. **sylvester-identity** det(I_m+AB)=det(I_n+BA).
- **permanent** The number of perfect matchings of a bipartite graph as a permanent. **pfaffian-parity** An alternating matrix of odd size over a commutative ring has determinant 0 (alternating means zero diagonal too).

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *decomposable*: Two zero products can have different spans, for example e₁∧e₁ and e₂∧e₂. Instead: Require both products nonzero for the proportionality equivalence.
- *permanent*: A bipartite graph need not have equally large parts, so its biadjacency matrix need not be square. Instead: Use a finite balanced bipartite graph and its square biadjacency matrix, with multiplicities if parallel edges are allowed.

**Already in the library.** Open these first. Cite them, and write only what is missing.

- *characterised*: `grp.linear.determinant-laws.proof-expand-the-alternating-sum`, partly: the uniqueness expansion is held over fields for n≥1, general rings and the empty case remain.
- *multiplicative*: `grp.linear.determinant-laws.proof-expand-the-alternating-sum`, partly: route (a) is held over fields for n≥1, extend it to commutative rings.
- *adjugate*: `x.grp.linear.order-of-gl.13.solution`, partly: both adjugate identities are stated over commutative rings, their proofs remain.
- *unit*: `x.grp.linear.order-of-gl.13.solution`, exact.

**Hard to certify with the pinned Mathlib.** Do these last, and leave them open if the route cannot be formalised.

- *cauchy-binet (b)*: Identifying exterior-power matrix coefficients with ordered minors and composing them needs substantial basis infrastructure.

**Begin with:** characterised, multiplicative, adjugate.

# T11 | Convex sets and linear inequalities | geo-convex | geo.convex
Needs: nothing. Sets are in ℝ^n.
- **caratheodory** A point of the convex hull of S is a convex combination of at most n+1 points of S. **radon** Any n+2 points split into two sets whose convex hulls meet. **helly** If any n+1 of finitely many (at least n+1) convex sets have a common point, all have. *Proofs:* (a) by Radon and induction; (b) for compact sets, by separation. **helly-compact** The same for an infinite family of compact convex sets. **false-helly-infinite** The half-lines [k,∞) refute it without compactness.
- **nearest-point** A nonempty closed convex set has a unique point nearest to a given one. **separation** A point outside a closed convex set is strictly separated from it by a hyperplane.
- **cone-closed** A finitely generated cone is closed. **farkas** Ax=b has a solution x≥0 iff no y has A^T y≥0 and y·b<0. *Proofs:* (a) separation; (b) elimination of one variable at a time.
- **duality** If the maximum of c·x subject to Ax≤b, x≥0 is finite, the dual minimum of b·y subject to A^T y≥c, y≥0 equals it. **minimax** Von Neumann's theorem for finite matrix games. *Proofs:* (a) duality; (b) separation; (c) from convergence of repeated play, quoted if not proved.
- **krein-milman-finite** A compact convex set in ℝ^n is the convex hull of its extreme points. *Proof:* induction on dimension through supporting hyperplanes.
- **birkhoff** A doubly stochastic matrix is a convex combination of permutation matrices. *Proofs:* (a) Hall's theorem; (b) extreme points.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *separation*: In ℝ⁰ the empty closed convex set has an outside point but there is no affine hyperplane. Instead: Require nonempty C or positive ambient dimension.
- *minimax (c)*, the proof: Arbitrary repeated play need not converge, and quoting convergence to the game value can assume minimax. Instead: Specify a no-regret procedure and prove an independent vanishing duality-gap estimate, or quote that estimate explicitly.

**Hard to certify with the pinned Mathlib.** Do these last, and leave them open if the route cannot be formalised.

- *minimax (c)*: The repeated-play route needs a regret or fictitious-play convergence theory.
- *duality*: A full finite linear-programming duality development with attainment requires substantial work.

**Begin with:** caratheodory, nearest-point, separation.

# T12 | Matrices with positive entries | lin-positive | lin.positive
Needs: nothing.
- **perron** A square matrix A with positive real entries has an eigenvalue ρ>0 with a positive eigenvector, every other complex eigenvalue has smaller modulus, and ρ is a simple root of the characteristic polynomial. *Proofs of existence:* (a) maximise the least ratio (Ax)_i/x_i; (b) contraction in Hilbert's metric.
- **stationary** A finite Markov chain has a stationary distribution. *Proofs:* (a) averages of the powers and compactness; (b) rank of P-I and absolute values. **convergence** If some power of P is positive, the distribution converges to the only stationary one, at a geometric rate. *Proofs:* (a) contraction in the ℓ¹ norm; (b) coupling. **false-period** The swap of two states has a stationary distribution and no convergence.
- **detailed-balance** A distribution π with π_iP_ij=π_jP_ji is stationary. **graph-walk** On a finite connected graph with an edge the walk to a uniformly chosen neighbour has a stationary distribution proportional to degree.
- **gershgorin** Every eigenvalue lies in a disc centred at a diagonal entry with radius the sum of the moduli of the others in the row. **dominant** A strictly diagonally dominant matrix is invertible.
- **spectral-radius** A^k→0 iff every complex eigenvalue has modulus <1. **neumann** If ‖A‖<1 then I-A is invertible with inverse the sum of the powers.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *perron*: The empty square matrix vacuously has positive entries and has no eigenvalue. Instead: Require n≥1.
- *stationary*: An empty state space supports no probability distribution. Instead: Require a nonempty finite state space.
- *convergence*: An empty transition matrix has vacuously positive powers but no stationary distribution. Instead: Require a nonempty finite state space.
- *false-period*: The swap does converge from its stationary initial distribution. Instead: State failure of convergence from a point mass, or failure of convergence of the powers.
- *neumann*: An arbitrary matrix norm need not make the assertion true, for example half the operator norm gives ‖I‖<1. Instead: Require a submultiplicative norm or the operator norm.
- *perron (a)*, the proof: The positive simplex is not compact and the ratios are undefined on its boundary. Instead: Maximise over the compact normalised image of the closed simplex under A, using the improvement of the minimum ratio under A.

**Hard to certify with the pinned Mathlib.** Do these last, and leave them open if the route cannot be formalised.

- *perron (b)*: Hilbert’s projective metric, completeness after normalisation and the strict contraction estimate require a new development.
- *convergence (b)*: The coupling construction and quantitative coalescence bound require substantial finite Markov-chain machinery.

**Begin with:** detailed-balance, gershgorin, dominant.
