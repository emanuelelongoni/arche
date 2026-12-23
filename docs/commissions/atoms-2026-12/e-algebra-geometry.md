# T44 | Characters of finite groups | grp-characters | grp.chars
Needs: nothing. G is a finite group and representations are finite-dimensional over ℂ. Maschke, Schur's lemma and row orthogonality are held (grp.extensions.maschke, .schur-lemma, .character-orthogonality): cite them.
- **characters-determine** Two representations with the same character are isomorphic. **sum-of-squares** Σ(dim V_i)²=|G|. *Proofs:* (a) the regular character; (b) the group algebra is a product of matrix algebras. **number** The number of irreducible characters is the number of conjugacy classes. *Proofs:* (a) class functions; (b) the centre of the group algebra.
- **column-orthogonality** *Proof:* a square matrix with orthonormal rows has orthonormal columns. **count-by-characters** The number of (x,y) with x in class C, y in class D, xy=z as a sum over irreducible characters. **commutator-count** The number of (x,y) with [x,y]=g is |G|Σχ(g)/χ(1).
- **degree-divides** χ(1) divides |G|. *Proof:* algebraic integers. **degree-abelian-index** If A is an abelian subgroup, χ(1)≤[G:A]. **burnside-paqb** *First check grp.solvable.burnside-paqb: only the missing steps and a certificate.*
- **frobenius-reciprocity** *Proofs:* (a) the formula for the induced character; (b) the adjunction of extension and restriction of scalars. **induced-formula**. **mackey-irreducible** Mackey's criterion.
- **permutation-character** For an action on a finite set X the character is the number of fixed points; the number of orbits is its product with 1; the action is 2-transitive iff the character is 1+χ with χ irreducible (|X|≥2). **frobenius-schur** The indicator is 1, 0 or -1, and Σ over real types counts involutions.
- **false-table-determines** D_4 and Q_8 have the same character table. **false-permutation-isomorphic** Two sets with action, not isomorphic, with isomorphic permutation representations.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *degree-divides*: Reducible characters need not satisfy this, even for the trivial group. Instead: Require χ irreducible.
- *degree-abelian-index*: Two copies of the trivial representation with A=G violate the bound. Instead: Require χ irreducible.
- *permutation-character*: On two fixed points the character is 1+1, with 1 irreducible, but the action is not transitive. Instead: Require χ nontrivial and irreducible, or assume transitivity.
- *frobenius-schur*: Quaternionic representations contribute negatively, degrees are necessary, and the identity is counted. Instead: The number of elements satisfying g²=1 is Σν(χ)χ(1) over irreducible χ. Subtract one for elements of order exactly two.

**Already in the library.** Open these first. Cite them, and write only what is missing.

- *characters-determine*: `grp.extensions.character-determines-representation`, exact.
- *sum-of-squares*: `grp.extensions.permutation-character`, partly: statement and regular-character proof held, matrix-algebra proof remains.
- *number*: `grp.extensions.character-table-facts`, partly: statement held, class-function proof in x.grp.extensions.characters.14.solution, centre proof remains.
- *column-orthogonality*: `x.grp.extensions.characters.15.solution`, exact.
- *degree-divides*: `grp.extensions.character-table-facts`, partly: irreducible statement held, algebraic-integer proof remains.
- *burnside-paqb*: `grp.solvable.burnside-paqb`, partly: conditional proof held, prove grp.extensions.prime-power-class including its four quoted algebraic-integer inputs and supply the certificate.
- *permutation-character*: `grp.extensions.permutation-character`, partly: fixed points and orbit formula proved, transitive irreducibility criterion proved in x.grp.extensions.characters.17.solution.
- *false-table-determines*: `grp.extensions.false-character-table-determines-group.witness`, exact.

**Hard to certify with the pinned Mathlib.** Do these last, and leave them open if the route cannot be formalised.

- *mackey-irreducible*: Double-coset decomposition of restricted induced representations and its intertwining-space consequences.
- *frobenius-schur*: Full real, complex and quaternionic type classification linked to the indicator.
- *burnside-paqb*: Central character integrality and the conjugate-norm argument for averages of roots of unity.

**Begin with:** induced-formula, frobenius-reciprocity, degree-abelian-index.

# T45 | Groups acting on trees and free constructions | grp-trees | grp.trees
Needs: nothing. The cluster free is held: cite reduced words and the free product if present.
- **ping-pong** The ping-pong lemma for two subgroups, one of order at least 3. **sanov** The matrices (1 2;0 1) and (1 0;2 1) generate a free group of rank 2. *Proofs:* (a) ping-pong; (b) direct growth of entries. **psl2z** PSL_2(ℤ) is the free product of cyclic groups of orders 2 and 3. *Proofs:* (a) ping-pong; (b) the Euclidean algorithm for generation with ping-pong for freeness.
- **amalgam-normal-form** For injective A→G, A→H, each element of the amalgam has a unique normal form; G and H embed. *Proof:* van der Waerden's action on normal forms. **false-noninjective** Without injectivity the factors need not embed. **hnn-normal-form** Britton's lemma. **torsion** An element of finite order in an amalgam is conjugate into a factor.
- **tree-free** A group acting freely and without inversion on a tree is free. **nielsen-schreier-tree** Subgroups of free groups are free, by the tree. **kurosh** *Only with a complete proof, through trees.* **finite-fixes** A finite group acting on a tree without inversion fixes a vertex.
- **embedding-countable** Every countable group embeds in a group with two generators. **higman-infinite** Higman's group with four generators has no nontrivial finite quotient and is infinite. **baumslag-solitar** BS(2,3) is not Hopfian.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *sanov (b)*, the proof: Tracking which entry dominates after each alternating block is precisely the existing ping-pong argument in coordinates. Instead: Give a genuinely different argument, for example a congruence-subgroup presentation, or retain one proof.
- *psl2z (a)*, the proof: Ping-pong alone proves injectivity and leaves generation open. Adding Euclidean generation duplicates (b). Instead: Use the existing positive-matrix argument for a different injectivity proof.

**Already in the library.** Open these first. Cite them, and write only what is missing.

- *ping-pong*: `grp.free.ping-pong-for-free-products`, exact.
- *sanov*: `grp.free.sanov-subgroup`, partly: stronger statement and ping-pong proof held for every real parameter of absolute value at least two.
- *psl2z*: `grp.free.psl2z-is-free-product`, exact.
- *torsion*: `grp.free.torsion-in-free-products`, partly: trivial amalgamating subgroup only.
- *tree-free*: `grp.free.free-action-implies-free`, exact.
- *nielsen-schreier-tree*: `grp.free.nielsen-schreier.proof-restrict-the-free-action`, exact.
- *finite-fixes*: `grp.free.free-groups-torsion-free.proof-finite-order-fixes-a-point-of-a-tree`, partly: invariant finite-orbit centre argument held inside a special-case proof, general statement remains.

**Hard to certify with the pinned Mathlib.** Do these last, and leave them open if the route cannot be formalised.

- *hnn-normal-form*: HNN extensions with a developed Britton normal-form theorem.
- *kurosh*: Bass–Serre reconstruction from a tree action with trivial edge stabilisers.
- *higman-infinite*: Iterated amalgams and the embedding arguments needed for infinitude.

**Begin with:** finite-fixes, false-noninjective, amalgam-normal-form.

# T46 | Groups as spaces | grp-geometric | grp.geometric
Needs: nothing. S is a finite generating set of G.
- **word-metric** A change of finite generating set gives a bi-Lipschitz equivalence. **milnor-schwarz** *State with a length space, proper cocompact action by isometries.* **finite-index** A subgroup of finite index is finitely generated and quasi-isometric to G.
- **growth-abelian** ℤ^n has growth of degree n. **growth-free** The free group of rank k≥2 has exponential growth: exact ball sizes. **heisenberg** The integral Heisenberg group has growth of degree 4.
- **amenable** Finite groups and ℤ^n are amenable; subgroups, quotients and extensions of amenable groups are amenable. *Say which definition is used.* **free-not-amenable** *Proofs:* (a) paradoxical decomposition; (b) Følner sets in a tree.
- **burnside-exponent** A group of exponent 2 is abelian; one of exponent 3 with n generators is finite. **residually-finite-permanence** Subgroups and finite products; finitely generated linear groups over ℤ by reduction. **malcev** Finitely generated residually finite groups are Hopfian. *Check grp.free.hopfian first.* **word-problem** A finitely presented residually finite group has solvable word problem.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *growth-free*: Exact ball sizes depend on S, even for a fixed free group. Instead: Give the exact formula for a free basis and its inverses, and exponential growth for every finite generating set.
- *free-not-amenable*: Free groups of ranks zero and one are amenable. Instead: Require rank at least two.

**Already in the library.** Open these first. Cite them, and write only what is missing.

- *finite-index*: `grp.free.schreier-lemma`, partly: finite generation held, quasi-isometry remains.
- *burnside-exponent*: `grp.foundations.exponent-two-abelian`, partly: exponent two proved.
- *burnside-exponent*: `grp.free.burnside-small-exponents`, partly: exponent three stated as a quotation, proof remains.
- *malcev*: `grp.free.hopfian`, exact.

**Hard to certify with the pinned Mathlib.** Do these last, and leave them open if the route cannot be formalised.

- *word-problem*: Effective enumeration of finite quotient maps and formal termination of the two simultaneous searches.
- *heisenberg*: Explicit word-metric bounds and matching lattice-coordinate counts.
- *free-not-amenable*: Formal connection between paradoxical decompositions, invariant means and the Følner criterion.

**Begin with:** word-metric, finite-index, residually-finite-permanence.

# T47 | Reflections | grp-reflections | grp.reflections
Needs: nothing.
- **exchange**, **deletion** For finite reflection groups with simple reflections S: the exchange condition. **length-inversions** Length is the number of positive roots made negative. **symmetric-coxeter** S_n has the Coxeter presentation. *Proofs:* (a) counting; (b) sorting words. **dihedral** Two distinct reflections generate a dihedral group.
- **matsumoto** *For S_n:* two reduced words of one permutation are joined by braid moves. **longest** The longest element of S_n. **length-generating** Σq^{ℓ(w)}=[n]!_q.
- **cartan-dieudonne-real** Every orthogonal operator of ℝ^n is a product of at most n reflections. **finite-rotation-groups** The finite groups of rotations of ℝ³ are cyclic, dihedral, or the rotations of the tetrahedron, cube, icosahedron. *Proof:* counting poles. **platonic** There are at most five types (p,q) with 1/p+1/q>1/2, p,q≥3. **crystallographic** A rotation preserving a lattice in the plane has order 1, 2, 3, 4 or 6. *Proofs:* (a) trace; (b) a shortest vector.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *symmetric-coxeter (b)*, the proof: The existing counting and descending-word proofs use the same absorption of generators into normal forms. Instead: Count them as one idea or use an independent sorting proof via braid connectivity proved without the presentation.
- *finite-rotation-groups*, the proof: Pole counting gives the stabiliser signatures and orders, but those numbers alone do not identify the groups. Instead: Complete the identification of each exceptional group and establish conjugacy if classifying embedded rotation groups.

**Already in the library.** Open these first. Cite them, and write only what is missing.

- *length-inversions*: `grp.permutations.adjacent-length-is-inversions`, partly: type A held, general finite reflection groups remain.
- *symmetric-coxeter*: `grp.free.symmetric-group-presentation`, exact.
- *dihedral*: `x.grp.classification.orders-up-to-7.13.solution`, exact.
- *longest*: `grp.permutations.eg-sign-reversal`, partly: reversal and its inversion number held, give uniqueness and the length conclusion.
- *length-generating*: `grp.linear.bruhat-cell-size`, exact.
- *length-generating*: `x.grp.linear.borel-and-bruhat.09.solution`, exact.

**Hard to certify with the pinned Mathlib.** Do these last, and leave them open if the route cannot be formalised.

- *finite-rotation-groups*: Pole-orbit geometry and identification of the three exceptional rotation groups.
- *length-inversions*: Connecting concrete finite real reflection groups, their positive root systems and abstract Coxeter length.
- *matsumoto*: Reduced-word braid connectivity for adjacent transpositions.

**Begin with:** platonic, longest, crystallographic.

# T48 | Field extensions and Galois theory | fld-galois | fld.galois
Needs: nothing. Tower degrees, splitting fields and finite fields are partly held in tower-basis, root-choices, finite-fields and others: cite them.
- **dedekind-independence** Distinct characters of a monoid into a field are linearly independent. *Proof:* shortest relation. **artin** If G is a finite group of automorphisms of L then [L:L^G]=|G| and Aut(L/L^G)=G. *Proofs:* (a) linear equations; (b) minimal polynomials with a primitive element.
- **equivalent-galois** For finite L/K: splitting field of a separable polynomial; normal and separable; |Aut|=[L:K]; K is the fixed field. **correspondence** *The bijection, the degrees, and normal subgroups, as three statements.* **primitive-element** *Proofs:* (a) finitely many exceptions; (b) finitely many intermediate fields (Steinitz).
- **theorem-90** For cyclic extensions, multiplicative. *Proofs:* (a) independence; (b) cocycles for any finite Galois group. **kummer** Cyclic extensions of degree n when K contains n distinct n-th roots of unity. **artin-schreier**. **normal-basis** *For infinite K.*
- **radicals** In characteristic 0, solvable by radicals iff the group is solvable. **quintic** x^5-4x+2 has group S_5 over ℚ. **prime-transpositions** A transitive subgroup of S_p with a transposition is S_p. **cubic-discriminant**.
- **finite-galois** The group of 𝔽_{q^n}/𝔽_q is cyclic, generated by Frobenius. **cyclotomic-irreducible** Φ_n is irreducible over ℚ. *Proof:* Dedekind, reduction mod p. **constructible** The regular n-gon is constructible iff φ(n) is a power of 2. **abelian-inverse** Every finite abelian group is a Galois group over ℚ. *Uses primes ≡1 mod n.*
- **false-tower** A normal extension of a normal extension need not be normal. **false-inseparable** 𝔽_p(x,y) over 𝔽_p(x^p,y^p) has no primitive element.
- **algebraic-closure** Exists and is unique up to isomorphism. *Proofs of existence:* (a) Artin's polynomial ring; (b) Zorn in a large set. **transcendence-degree** Two transcendence bases have the same size. *Compare with linear algebra: exchange.* **luroth** *Only with a complete proof.*

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *artin (b)*, the proof: Applying the finite primitive-element theorem directly presupposes the finiteness being proved. Instead: First bound degrees of individual elements by orbit polynomials, then apply primitive elements to finitely generated intermediate extensions and deduce the global degree bound.
- *primitive-element (a)*, the proof: Avoiding finitely many exceptional coefficients requires an infinite base field. Instead: Handle finite fields separately by cyclicity of their multiplicative groups.
- *primitive-element (b)*, the proof: Deriving finiteness of intermediate fields from a Galois correspondence whose proof used this primitive-element route would be circular. Instead: Use an independent correspondence proof or establish finiteness via embeddings into a normal closure.
- *theorem-90 (b)*, the proof: The usual cocycle proof uses the same weighted sum and independence of automorphisms as (a). Instead: Present the generalisation as such or give a different proof via descent of one-dimensional semilinear spaces.

**Already in the library.** Open these first. Cite them, and write only what is missing.

- *equivalent-galois*: `fld.cube.galois`, partly: separable splitting field implies Galois and the automorphism count are quoted.
- *correspondence*: `fld.fixing.recovery`, partly: inverse bijections quoted, proofs and normal-subgroup correspondence remain.
- *correspondence*: `fld.fixing.degree-index`, partly: intermediate-field degree and subgroup index stated.
- *kummer*: `fld.radical.step-embeds-in-roots-of-unity`, partly: radical extension to Galois group embedding held, cyclic extension to radical generator and exact degree criterion remain.
- *radicals*: `fld.radical.step-quotient-abelian`, partly: abelian quotient for a single radical step held, full equivalence remains.
- *prime-transpositions*: `grp.permutations.prime-degree-with-a-transposition`, exact.
- *finite-galois*: `fld.frobenius.finite`, partly: exact statement held, proof remains.
- *constructible*: `fld.draw.criterion`, partly: quadratic tower characterisation held, cyclotomic polygon criterion remains.
- *algebraic-closure*: `ring.splitting.closures`, partly: existence quoted, both constructions and uniqueness remain.

**Hard to certify with the pinned Mathlib.** Do these last, and leave them open if the route cannot be formalised.

- *radicals*: The converse from solvable Galois group to a radical tower, including adjoining roots of unity and descending the result.
- *abelian-inverse*: Coordinating cyclotomic subextensions with prescribed cyclic factors and proving their compositum has the required group.
- *constructible*: Connecting geometric regular-polygon construction to cyclotomic degree and a real quadratic tower.

**Begin with:** dedekind-independence, finite-galois, artin.

# T49 | Modules over a principal ideal domain | mod-pid | mod.pid
Needs: nothing. Smith's form over ℤ is held in cluster abelian: cite it and state here what changes.
- **submodule-free** A submodule of a free module of finite rank n over a principal ideal domain is free of rank ≤n. **smith** Over a principal ideal domain. *Proofs:* (a) number of prime factors; (b) maximal ideals of values of functionals. **unique-factors** Determinantal ideals. **structure** *Proofs:* (a) Smith; (b) split off a cyclic submodule of maximal order. 
- **torsion-free** Finitely generated torsion-free is free. **false-q** ℚ over ℤ. **false-domain** (x,y) in k[x,y] is torsion-free and not free. **operator** K[x]-modules and rational form. *Cite polynomial-modules and cyclic-spaces.*
- **solve-integers** Ax=b over ℤ is solvable iff it is solvable modulo every m≥1. *Proofs:* (a) Smith; (b) characters of the cokernel. **index-determinant** *Check grp.abelian.index-is-determinant first.*

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *structure (b)*, the proof: A cyclic submodule of maximal order need not split in the presence of a free part, as 2ℤ inside ℤ shows. Instead: Split off the free quotient first and prove the maximal-order splitting lemma in the finitely generated torsion module.
- *smith (b)*, the proof: A maximal ideal of the ring need not occur among the functional values, and the relevant ideal can be the unit ideal. Instead: Choose a principal ideal maximal under inclusion among the attained value ideals, treating the zero module separately.

**Already in the library.** Open these first. Cite them, and write only what is missing.

- *submodule-free*: `grp.abelian.subgroups-of-free-abelian`, partly: integer case held.
- *smith*: `grp.abelian.smith-normal-form`, partly: integer case held.
- *unique-factors*: `grp.abelian.smith-normal-form-unique`, partly: integer determinantal-divisor proof held.
- *structure*: `grp.abelian.finitely-generated-structure`, partly: integer case held.
- *torsion-free*: `grp.abelian.finitely-generated-torsion-free-is-free`, partly: integer case held.
- *false-q*: `grp.abelian.false-torsion-free-is-free.witness`, exact.
- *operator*: `mod.operator.structure`, partly: operator and polynomial-module correspondence held, rational canonical form remains.
- *operator*: `lin.cyclic.quotient`, partly: cyclic quotient description held.
- *index-determinant*: `grp.abelian.index-is-determinant`, exact.

**Hard to certify with the pinned Mathlib.** Do these last, and leave them open if the route cannot be formalised.

- *unique-factors*: General PID determinantal-ideal invariance and recovery of all invariant factors.
- *operator*: Explicit companion-block rational canonical form and uniqueness from the module decomposition.

**Begin with:** submodule-free, torsion-free, false-domain.

# T50 | Exact sequences | mod-exact | mod.exact
Needs: nothing. Modules over a ring R.
- **five**, **snake**, **nine**. *For the five lemma:* (a) chase; (b) from the snake lemma. **split** Three descriptions of a split sequence. **hom-left-exact**, **tensor-right-exact** *Proofs of the second:* (a) elements; (b) from the adjunction with Hom. **false-exact** Multiplication by 2 refutes exactness on the other side for both.
- **projective** Equivalent descriptions. **baer** Baer's criterion. **divisible-injective** Over ℤ. **enough-injectives**. **flat** Free ⇒ projective ⇒ flat. **false-converses** ℚ is flat and not projective over ℤ. **flat-torsion** Over a principal ideal domain flat iff torsion-free.
- **ext-one** Extensions of C by A up to equivalence form a group (Baer sum), equal to the cokernel description by a projective presentation. **long-exact** For chain complexes. **euler-characteristic** Alternating sums of dimensions. **schanuel**.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *false-converses*: ℚ refutes flat implies projective only. Instead: Also use a projective nonfree module, for example the first factor of k×k over k×k.
- *ext-one*: For an arbitrary projective presentation P₁→P₀→C, the cokernel of Hom(P₀,A)→Hom(P₁,A) need not be Ext¹. Instead: Use K=ker(P₀→C) and coker(Hom(P₀,A)→Hom(K,A)), or take degree-one cohomology of a resolution.
- *false-exact*, the proof: Multiplication by two alone does not specify the functors or the failed maps. Instead: Apply −⊗ℤ ℤ/2 and Homℤ(ℤ/2,−) to the short exact sequence with multiplication by two.

**Already in the library.** Open these first. Cite them, and write only what is missing.

- *projective*: `mod.resolution.projective`, partly: lifting definition held, equivalences remain.
- *divisible-injective*: `grp.abelian.homomorphisms-into-divisible-extend`, exact.
- *enough-injectives*: `grp.abelian.embeds-in-divisible`, partly: integer case held, arbitrary rings remain.
- *false-exact*: `mod.tor.preserve.witness`, partly: tensor failure already exhibited with multiplication by six and residues modulo eight.
- *long-exact*: `mod.cone.connecting`, partly: cochain connecting-map prescription held, well-definedness and exactness remain.

**Hard to certify with the pinned Mathlib.** Do these last, and leave them open if the route cannot be formalised.

- *ext-one*: Concrete Baer addition on extension classes and its compatibility with the projective-presentation cokernel.

**Begin with:** split, hom-left-exact, schanuel.

# T51 | Commutative rings and their modules | ring-commutative | ring.comm
Needs: nothing. R is commutative.
- **cayley-hamilton-module** If M has n generators and φ(M)⊆IM then φ satisfies a monic equation with coefficients in powers of I. **nakayama** *Proofs:* (a) the last statement; (b) a minimal set of generators. **false-nakayama** ℚ over ℤ localised at p. **surjective-endomorphism** A surjective endomorphism of a finitely generated module is injective. *Compare T10.*
- **local-zero** M=0 iff every localisation at a maximal ideal is 0; injective and surjective are local. **localisation-exact**. **prime-avoidance**. **nilradical** The nilpotent elements are the intersection of the primes. *Check ring-spectrum first.* **krull-intersection**. **artin-rees**.
- **integral** Equivalent descriptions; transitivity; **ufd-closed**. **going-up**, **incomparable**. **noether-normalisation** *Proofs:* (a) infinite fields, linear change; (b) any field. **zariski** A field finitely generated as a K-algebra is finite over K. *Proofs:* (a) normalisation; (b) Artin–Tate; (c) for uncountable K, by dimension. **nullstellensatz** Weak and strong. *Rabinowitsch's step.*
- **dimension** Of a polynomial ring over a field. **principal-ideal-theorem** Krull. **discrete-valuation** Equivalent descriptions. **dedekind** Unique factorisation of ideals; *for quadratic orders cite quadratic-rings.*

**Already in the library.** Open these first. Cite them, and write only what is missing.

- *nilradical*: `ring.spec.radical`, exact.
- *nullstellensatz*: `geo.vanish.strong`, partly: strong statement held, weak theorem and Rabinowitsch proof remain.

**Hard to certify with the pinned Mathlib.** Do these last, and leave them open if the route cannot be formalised.

- *noether-normalisation*: Separate constructive coordinate-change arguments for infinite and arbitrary fields.

**Begin with:** cayley-hamilton-module, nakayama, local-zero.

# T52 | Rings that are not commutative | ring-noncommutative | ring.noncomm
Needs: nothing.
- **matrix-ideals** The two-sided ideals of M_n(R). **density** Jacobson's theorem. **burnside-matrix** An irreducible algebra of matrices over an algebraically closed field is all of them. *Proofs:* (a) density; (b) direct, through an operator of rank one. **artin-wedderburn**. **unique-wedderburn**. **group-algebra-example** ℂ[S_3] and ℝ[Q_8].
- **double-centraliser**. **central-simple-tensor**. **skolem-noether**. **frobenius-real** The division algebras of finite dimension over ℝ are ℝ, ℂ, ℍ. **wedderburn-little** *Held as ring.witt.wedderburn: a second proof by Skolem–Noether and unions of conjugates.*
- **jacobson-radical** Equivalent descriptions. **unit-one-minus** 1-ab is a unit iff 1-ba is. *Proof:* the formula, and where it comes from. **jacobson-commutative** If x^n=x with n=n(x)>1 for each x, the ring is commutative. *Only n=2 and n=3 if the general proof is not complete.* **weyl-simple** The Weyl algebra in characteristic 0 is simple; *in characteristic p not.*

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *matrix-ideals*: The ideal correspondence fails at n=0 for a nonzero ring. Instead: Require n≥1 and a unital ring.
- *burnside-matrix*: If subalgebras need not contain the identity, the zero algebra in dimension one acts irreducibly. Instead: Require a unital subalgebra or a nonzero irreducible algebra in positive dimension.
- *frobenius-real*: Without associativity the octonions are another finite-dimensional real division algebra. Instead: Require an associative unital real division algebra.

**Already in the library.** Open these first. Cite them, and write only what is missing.

- *matrix-ideals*: `ring.ideals.matrix-lattice`, exact.
- *wedderburn-little*: `ring.witt.wedderburn`, partly: Witt proof held, Skolem–Noether route remains.
- *jacobson-radical*: `ring.jacobson.units`, partly: commutative unit characterisation held, general ring remains.

**Hard to certify with the pinned Mathlib.** Do these last, and leave them open if the route cannot be formalised.

- *jacobson-commutative*: General periodic-ring commutativity through primitive quotients and division rings.
- *weyl-simple*: Weyl normal forms and degree-lowering commutator arguments in both characteristics.
- *frobenius-real*: Classification of finite-dimensional associative real division algebras.

**Begin with:** unit-one-minus, jacobson-radical, wedderburn-little.

# T53 | Adjoint functors | cat-adjunction | cat.adjunction
Needs: nothing. cat-adjoint, cat-yoneda, cat-limits are held: cite them.
- **four-forms** Bijection on arrows; universal arrows; unit and counit; representability. **unique-adjoint** *Proofs:* (a) Yoneda; (b) units and counits. **preserves-limits** *Proofs:* (a) representables; (b) cones. **false-preserves** A left adjoint that does not preserve products.
- **equivalence** Fully faithful and essentially surjective; every equivalence can be made adjoint. **skeleton**. **reflective** The counit is invertible iff the right adjoint is fully faithful. **galois-connection** Adjunction between posets. **general-adjoint** Freyd's theorem with a solution set; **posets-adjoint** its case for complete lattices.
- **monad-from**, **eilenberg-moore**, **kleisli**. **beck** *Only with a complete proof.* **kan** Pointwise formula. **density-theorem** Every presheaf is a colimit of representables. **cocompletion** The universal property of presheaves. **limits-from** Products and equalisers give limits. *Check cat-build.* **filtered-commute** Filtered colimits commute with finite limits in sets.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *preserves-limits*: An unspecified adjoint need not preserve limits. Instead: Right adjoints preserve existing limits, left adjoints preserve existing colimits.

**Already in the library.** Open these first. Cite them, and write only what is missing.

- *four-forms*: `cat.adjoint.hom`, partly: hom-set definition held.
- *four-forms*: `cat.adjoint.unit-counit`, partly: unit-counit definition held, equivalence of the four formulations remains.
- *galois-connection*: `grp.order.galois-closure`, partly: order-preserving adjunction law and consequences held, categorical identification remains.
- *posets-adjoint*: `grp.order.galois-adjoints-preserve-bounds`, partly: necessity held, construction of the adjoint remains.
- *limits-from*: `cat.complete.small-limits`, exact.
- *limits-from*: `cat.complete.equaliser-of-products`, exact.

**Begin with:** unique-adjoint, reflective, preserves-limits.

# T54 | Plane geometry by transformations | geo-plane | geo.plane
Needs: nothing. The Euclidean plane is ℝ² or ℂ.
- **isometry-affine** An isometry of ℝ^n is x↦Ax+b with A orthogonal. **three-reflections** Every isometry of the plane is a product of at most three reflections. **classify-plane** Identity, rotation, translation, reflection, glide reflection. **finite-plane** Finite groups of isometries are cyclic or dihedral. *Proof:* a fixed centroid.
- **napoleon** *Proofs:* (a) complex numbers; (b) composition of three rotations. **varignon**. **euler-line**. **nine-point** By a homothety. **ptolemy** Inequality and equality. *Proofs:* (a) inversion; (b) an identity of complex numbers. **fermat-point** For triangles with angles below 120°. **morley** *By Connes's affine maps.*
- **ceva**, **menelaus** *Proofs:* (a) areas or ratios; (b) composition of homotheties. **desargues** *Proofs:* (a) through space; (b) coordinates. **pappus** *and the commutativity of the field.* **pascal-conic** *For a circle or conic over a field; state degenerate cases exactly.*
- **pick** Area of a lattice polygon. *For triangles and rectangles first; the general statement only with an exact definition of polygon.* **lattice-triangle** No equilateral triangle has its vertices in ℤ². **heron**. **sylvester-gallai** *Proofs:* (a) Kelly's smallest distance; (b) by Euler's formula only if available. **pythagoras** *Three proofs, each with its picture made exact.*

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *sylvester-gallai (b)*, the proof: Euler's formula for a planar graph alone does not give the requisite incidence bound. Instead: Dualise in the real projective plane and derive the ordinary-intersection bound using the projective Euler characteristic or its spherical double cover.

**Already in the library.** Open these first. Cite them, and write only what is missing.

- *isometry-affine*: `grp.linear.euclidean-group-decomposition`, partly: plane case held, arbitrary dimension remains.
- *three-reflections*: `x.grp.linear.plane-isometries.15.solution`, exact.
- *classify-plane*: `x.grp.linear.plane-isometries.14.solution`, exact.
- *finite-plane*: `x.grp.linear.plane-isometries.16.solution`, partly: fixed-centroid reduction proved, classification of the resulting subgroup held in grp.linear.finite-subgroups-of-o2.
- *pythagoras*: `lin.rail.pythagoras`, partly: orthogonal-vector identity held, three geometric dissections or constructions remain.

**Hard to certify with the pinned Mathlib.** Do these last, and leave them open if the route cannot be formalised.

- *morley*: Connes's affine-map configuration with branch choices for the actual internal trisectors.
- *pick*: Simple lattice polygon triangulation and additive boundary and interior point counts.
- *sylvester-gallai*: Projective line arrangements and Euler counting for route (b).

**Begin with:** isometry-affine, varignon, lattice-triangle.

# T55 | Points of a lattice | geo-lattice | geo.lattice
Needs: nothing.
- **blichfeldt**, **minkowski** For convex, symmetric, bounded measurable sets of volume >2^n; compact with ≥. **linear-forms**. **discrete-lattice** A discrete subgroup of ℝ^n is generated by independent vectors. **basis-change** Two bases differ by an integral matrix of determinant ±1. **sublattice-count** ℤ² has σ(n) subgroups of index n. *Proofs:* (a) triangular matrices; (b) *for primes* lines over 𝔽_p.
- **gauss-circle** The number of integer points in a disc of radius r is πr²+O(r). **visible** The density of visible points of ℤ² is the reciprocal of Σ1/n². **farey** Neighbours satisfy bc-ad=1. *Proofs:* (a) induction; (b) triangles without interior points. **shortest-vector** A plane lattice of covolume D has a nonzero vector with |v|²≤2D/√3. **reduction** Every point of the upper half-plane is moved by SL_2(ℤ) into the fundamental domain.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *minkowski*: In dimension zero the compact threshold is attained by {0}, which contains no nonzero vector. Symmetry must be about the origin. Instead: Require n≥1, origin symmetry and the standard integer lattice, or multiply both thresholds by the lattice covolume.
- *farey (b)*, the proof: Absence of interior lattice points alone does not force determinant one. Instead: Establish absence of other boundary points as well, using primitivity and the Farey denominator bound, then use the empty-triangle theorem.

**Already in the library.** Open these first. Cite them, and write only what is missing.

- *sublattice-count*: `x.grp.abelian.free-abelian.17.solution`, exact.

**Hard to certify with the pinned Mathlib.** Do these last, and leave them open if the route cannot be formalised.

- *visible*: Uniform tail estimates passing from finite divisibility conditions to the full primitive-point density.

**Begin with:** basis-change, gauss-circle, shortest-vector.

# T56 | Projective lines and planes | geo-projective | geo.projective
Needs: nothing. K is a field.
- **three-points** PGL_2(K) acts simply transitively on ordered triples of distinct points of the projective line. **cross-ratio** It classifies ordered quadruples of distinct points. **mobius-circles** Möbius maps send circles and lines to circles and lines. **count-subspaces** Points, lines and flags over 𝔽_q.
- **duality**. **fundamental-frame** PGL_{n+1} on frames. **conic-parametrised** A nonsingular conic with a point is a projective line. **five-points** Through five points of the plane, no four on a line, passes exactly one conic. **bezout-line** A line and a curve of degree d not containing it meet in at most d points. **finite-plane-order** A projective plane of order n has n²+n+1 points. **false-desargues-all** The Moulton plane. **fano** The seven points and its group of order 168.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *mobius-circles*: Circles and lines in this sense are unavailable over an arbitrary field, and a pole may map to infinity. Instead: Work on the complex projective line with generalised circles, adjoining infinity to each Euclidean line.
- *false-desargues-all*: The Moulton plane itself is affine. Instead: Use its projective completion and exhibit a failing Desargues configuration.

**Already in the library.** Open these first. Cite them, and write only what is missing.

- *three-points*: `grp.linear.pgl2-sharply-three-transitive`, exact.
- *cross-ratio*: `grp.linear.cross-ratio`, exact.
- *count-subspaces*: `grp.linear.counting-subspaces`, partly: all individual subspace counts held.
- *count-subspaces*: `grp.linear.flag-action`, partly: complete flag counts held, including plane flags.
- *duality*: `grp.linear.projective-hyperplane-duality`, partly: point-hyperplane duality and contragredient action held, general incidence duality remains.
- *fundamental-frame*: `grp.linear.projective-frames`, exact.
- *fano*: `grp.linear.fano-plane`, exact.

**Hard to certify with the pinned Mathlib.** Do these last, and leave them open if the route cannot be formalised.

- *false-desargues-all*: Construction and verification of the Moulton incidence plane and its projective completion.
- *conic-parametrised*: A scheme-level isomorphism with the projective line, especially uniform treatment of characteristic two.

**Begin with:** finite-plane-order, bezout-line, five-points.

# T57 | Measure and integration | ana-measure | ana.measure
Needs: nothing.
- **caratheodory-extension** *Quoted from Mathlib where not proved; list it as a prerequisite, not as an atom of ours without proof.* **monotone-convergence**, **fatou**, **dominated**, each with a refuted claim when a hypothesis is dropped. **tonelli-fubini** *and* **false-fubini**. **borel-cantelli** *Both halves.* **egorov**, **lusin**.
- **steinhaus** For a measurable set A of positive measure, A-A contains an interval around 0. *Proofs:* (a) density; (b) convolution. *Relate to vitali and additive.* **cantor-measure** The Cantor set is uncountable of measure 0. **lp-complete**. **hahn-banach**, **open-mapping**, **closed-graph**, **hilbert-projection**, **riesz-hilbert** *Proofs of the last:* (a) projection; (b) minimise a quadratic functional.
- **poincare-recurrence**. **mean-ergodic** Von Neumann, by an orthogonal decomposition. **rotation-ergodic** *Proofs:* (a) Fourier; (b) density points. **strong-law** *For fourth moments, stated so.*

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *steinhaus*: Positive measure for an unspecified measure does not suffice, as a point mass shows. Instead: Take Lebesgue measure on ℝ, or Haar measure with the corresponding neighbourhood conclusion.
- *rotation-ergodic*: A rational circle rotation is not ergodic for Lebesgue measure. Instead: Require irrational rotation of the circle with normalised Lebesgue measure.

**Begin with:** monotone-convergence, fatou, dominated.
