# A wheel for linear algebra

**Status: 22 December 2026. A proposal, drafted by an Opus 5.6 subagent. The mathematics is from memory, and the owner has ruled on none of it.** GPT-6.3 Astra gave every bridge and turn a first read on 22 December, and its corrections are made. That read was briefed by the writer, so it is not the independent review, which is still owed. What it says about the library was found by searching the atoms.

## The shape

Someone who works in linear algebra finds the vector space hidden in a problem, and then looks for the basis in which the problem becomes visible. The craft lies in knowing which changes of basis are permitted, what they cannot change, and what survives when the data are only approximate.

The arrangement follows from that. **The same square of numbers is a different object according to which changes of basis are allowed.** With $P$ and $Q$ invertible, it may be a map between two spaces ($A \mapsto QAP$), an operator on one ($P^{-1}AP$), or a form ($P^{T}AP$). If lengths must be kept, it is a map or an operator between spaces with an inner product. Each choice has its own classification.

So I propose a **wheel** and not a tree. The hub is the space, its bases and its dimension. The spokes are the kinds of object that a matrix can be. Neighbouring spokes meet at the **rim**, and the great theorems are often found there. Beyond the rim lies the ground on which the wheel runs: inequalities, and large or noisy matrices.

## The wheel

The marks rest on a keyword search of all atoms, a reading of every linear statement in short form, and opening about twenty atoms. **Exists**, **Enough**, **Some** and **Nothing** mean what they mean in [the proposal for group theory](group-theory.md). Headings in italics are bubbles.

### Hub: spaces and coordinates

It teaches one to move between a vector and its coordinates without mistaking one for the other.

- What does a choice of basis let one say, and what does it hide? **Enough**
- Why do all bases have the same size? **Enough**, in finite dimension
- What do the linear measurements of a space know about it? (Duality.) **Enough**

### Spoke 1. A map between two spaces

It teaches one to simplify from both sides and to recognise what cannot be simplified away.

- What does elimination decide? **Enough**
- What is left of a map when both bases may be chosen? (Rank.) **Some**: kernel and image, but not the normal form
- What does a determinant measure? **Some**: its laws, but no volume and no adjugate

### Spoke 2. An operator on one space

It teaches one to understand repetition, by finding what an operator keeps.

*One operator*
- Which lines and subspaces does an operator keep? **Some**
- Which polynomial equations does an operator satisfy? (Cayley–Hamilton.) **Some**: only $2 \times 2$
- When are two operators the same up to a change of basis? (Rational and Jordan forms.) **Some**: block sizes are recovered, but the form is not shown to exist

*Several operators, and functions of one*
- When can several operators be made simple at once? (Commuting families, Engel, Kolchin.) **Some**
- Which operators commute with a given one? **Nothing**
- What does it mean to take the exponential of an operator? **Nothing**

### Spoke 3. A form

It teaches one to classify ways of measuring, and to study a geometry through the group that preserves it.

*Forms*
- When are two quadratic forms the same? (Diagonal forms, Sylvester's law of inertia.) **Nothing**
- What remains of a form when its trivial planes are removed? (Witt's theorems.) **Nothing**
- How does an alternating form pair off the vectors? (Symplectic bases, the Pfaffian.) **Some**: inside extraspecial groups

*Their groups*
- What are the symmetries of a form made of? (Reflections and transvections.) **Some**: the plane
- How can a rotation be multiplied like a number? (Quaternions, Clifford algebras, spin.) **Nothing** beyond finite groups of quaternions

### Spoke 4. Lengths that must be kept

It teaches one to use orthogonality, where the answers are stable and each proof is also an approximation.

*Right angles*
- What is the nearest point of a subspace? (Projection, least squares.) **Enough**
- Which operators have perpendicular eigenvectors? (The spectral theorem.) **Enough**
- What does a linear map do to the unit sphere? (Singular values, polar decomposition.) **Some**: a definition and one example

*Order among symmetric matrices*
- When is one symmetric matrix larger than another? (Positive matrices, Schur complements.) **Nothing**
- How far can eigenvalues move when a matrix moves? (Courant–Fischer, Weyl, interlacing.) **Nothing**

### Spoke 5. Many vectors at once

It teaches one to make a multilinear question linear by enlarging the space.

- What does a bilinear map become when it is made linear? (Tensor products.) **Enough**
- How can a whole subspace be written as one vector? (Exterior algebra.) **Nothing**
- How do the symmetries of a space act on its tensors? (Schur–Weyl duality.) **Nothing**
- How few simple tensors are needed? (Tensor rank.) **Nothing**

### The ground: inequalities

It teaches one to reason where only positive combinations are allowed.

- When does a system of linear inequalities have a solution? (Farkas's lemma, duality.) **Nothing**
- What does a convex set look like from its corners? (Carathéodory, Minkowski, Birkhoff.) **Nothing**
- What does a matrix with positive entries do in the long run? (Perron–Frobenius.) **Nothing**

### The ground: large and noisy matrices

It teaches one to separate a hard problem from a bad method, and to expect order in large random objects.

- What does rounding do to an answer? (Condition numbers, backward stability.) **Nothing**
- How can eigenvalues be found at all? (Power, QR and Krylov methods.) **Nothing**
- What does a large random matrix look like? (Wigner's semicircle law, random projections.) **Nothing**

## Turning it

**Change which bases may change.** This is the turn that makes the wheel. Rank, Jordan form, signature and singular values move into one row, as complete answers to one question, asked for different groups. Where two groups share elements, two spokes meet. If $P$ is orthogonal then $P^{T} = P^{-1}$, so a real symmetric matrix is then treated as a form and as an operator at once. The spectral theorem makes it diagonal in both senses, and Sylvester's signature counts its positive and negative eigenvalues. Likewise the singular values of $A$ are the square roots of the eigenvalues of $A^{*}A$.

**Exchange vectors and measurements.** Subspaces change places with their annihilators, images with kernels, points with hyperplanes, and vertices of a polytope with the facets of its polar, when the origin lies inside. For a linear map $f$ between finite-dimensional spaces, the kernel of the dual map $f^{*}$ is the annihilator of the image of $f$. So $f$ and $f^{*}$ have equal rank, which is why row rank equals column rank. For inequalities the turn gives Farkas's lemma: $Ax = b$ has a solution with $x \ge 0$ exactly when no $y$ has $y^{T}A \ge 0$ and $y^{T}b < 0$.

**Let the operator become a scalar.** A space with an operator is a module over $K[t]$. Operators then stand beside abelian groups, eigenvalues beside primes, and Jordan blocks beside cyclic groups of prime power order. One theorem on modules over a principal ideal domain gives both classifications. In particular the similarity classes of nilpotent $n \times n$ matrices over a field, and the abelian groups of order $p^n$ up to isomorphism, are both listed by the partitions of $n$.

## Bridges

| Inquiry here | Field there | What is there | Kind | The mathematics that carries it |
|---| --- |---| --- |---|
| What is left of a map when both bases may be chosen? | group-theory | Why is something counted the same number of times over every point? | is a case of | The $m \times n$ matrices of rank $r$ over $K$ are one orbit of $GL_m(K) \times GL_n(K)$, so over a finite field orbit and stabiliser count them. |
| What does elimination decide? | group-theory | How do flags organise all invertible matrices? | same proof | Reducing an invertible matrix by upper triangular operations on both sides ends in exactly one permutation matrix: this is the Bruhat decomposition. |
| Why do all bases have the same size? | fields-and-galois | How many free parameters does a field have? | same proof | The exchange argument for linear dependence works for algebraic dependence, and gives the transcendence degree. |
| When are two operators the same up to a change of basis? | ring-theory | What does linear algebra become when division is not allowed? | is a case of | Finite-dimensional spaces with an operator are the finitely generated torsion $K[t]$-modules, a case of the theorem there. |
| When can several operators be made simple at once? | group-theory | What does linear algebra see of a group of prime power order? | is a case of | A finite $p$-group of matrices in characteristic $p$ consists of unipotent matrices, so its common fixed vector is a case of Kolchin's theorem. |
| Which operators have perpendicular eigenvectors? | analysis | Which operators on a Hilbert space have enough eigenvectors? | is a case of | A compact normal operator on a complex Hilbert space has an orthonormal basis of eigenvectors, and finite dimension is the simplest case. |
| Which operators have perpendicular eigenvectors? | physics | What can a measurement find? | dictionary | In a finite quantum system an observable is a self-adjoint operator, and the probability of a value in a unit state is the squared length of its projection to that eigenspace. |
| When are two quadratic forms the same? | number-theory | When does an equation of degree two have a rational solution? | uses | Hasse–Minkowski: nondegenerate quadratic forms over $\mathbb{Q}$ are equivalent exactly when they are so over $\mathbb{R}$ and over every $\mathbb{Q}_p$. |
| How can a rotation be multiplied like a number? | topology | What does a loop remember after it is deformed? | uses | Unit quaternions form a simply connected three-sphere that covers the rotations of space twice, so the fundamental group of the rotation group has order two. |
| How can a whole subspace be written as one vector? | geometry | What space do all the lines form? | dictionary | Plücker: the $k$-dimensional subspaces of $V$ correspond to the lines spanned by the nonzero decomposable vectors of $\Lambda^k V$. |
| When does a system of linear inequalities have a solution? | combinatorics | How much can flow through a network? | is a case of | The equality of maximum flow and minimum cut is linear programming duality, with whole-number solutions for whole-number capacities because the constraint matrix is totally unimodular. |
| What does a matrix with positive entries do in the long run? | probability | When does a random walk forget where it began? | is a case of | A finite, irreducible and aperiodic Markov chain converges to its unique stationary distribution, a case of the Perron–Frobenius theorem. |
| How can eigenvalues be found at all? | fields-and-galois | Which equations can be solved by radicals? | uses | Every monic polynomial is the characteristic polynomial of its companion matrix, so by Abel–Ruffini no formula in radicals gives the eigenvalues of all matrices of a size above four. |
| How few simple tensors are needed? | computation | How fast can matrices be multiplied? | dictionary | The exponent of matrix multiplication is the growth rate of the tensor rank of the multiplication maps. |

**False friend.** The formula for $\dim(U + W)$ looks like counting a union of two sets. It does not extend to three subspaces as counting does: three distinct lines through the origin of a plane would give a sum of dimension $3$.

## What is there now

The atoms with linear identifiers include 104 statements and 48 definitions, and 93 of the statements have a proof. More linear algebra is filed among the matrix groups and the modules. All are drafts. Only 7 of the 152 have a title and a gist, and many describe one worked example and not the general fact, so a count flatters the library.

What is solid: bases and their existence, maps determined by a basis, elimination and the uniqueness of the reduced form, rank and nullity, laws of the determinant, independence of eigenvectors, cyclic subspaces, idempotents and involutions, orthogonal complements, the spectral theorem for normal operators on a finite-dimensional complex space, and the tensor product of two spaces. The spectral theorem rests on the algebraic closure of $\mathbb{C}$, which is quoted.

What is absent: Cayley–Hamilton in general, and the existence of Jordan forms, rational forms and singular values. No statement or definition speaks of Sylvester's law, Hermitian matrices, Clifford algebras, condition numbers, Farkas or Perron. No reading on linear algebra exists. The frozen graph has one node, on vector spaces.

## An order of growth

1. **What is left of a map when both bases may be chosen?** It shows the idea of the wheel in its easiest case, and leans on the existing readings about orbits. Missing: the normal form of a matrix of rank $r$; equality of row and column rank; the count of matrices of given rank over a finite field.
2. **Which operators have perpendicular eigenvectors?** The main theorem is proved. Missing: existence of adjoints; the real symmetric case; commuting normal operators.
3. **What does a linear map do to the unit sphere?** It follows from 2 and shows two spokes meeting. Missing: existence of singular values; polar decomposition; best approximation by lower rank.
4. **Which polynomial equations does an operator satisfy?** It prepares 5. Missing: invariance of the characteristic polynomial; triangular form; Cayley–Hamilton; primary decomposition.
5. **When are two operators the same up to a change of basis?** To be written together with the first inquiry in [the order for rings](ring-theory.md#an-order-of-growth). Missing: existence and uniqueness of the rational and Jordan forms.
6. **When are two quadratic forms the same?** It opens spoke 3, which is almost empty. Missing: bilinear and quadratic forms; diagonal form when $2 \ne 0$; Sylvester's law; forms over finite fields of odd order.
7. **How can a whole subspace be written as one vector?** It gives the determinant its meaning. Missing: exterior powers and their bases; the determinant as the action on the top power; Plücker's relations.
8. **When does a system of linear inequalities have a solution?** It opens the ground and leads to combinatorics. Missing: convex sets and cones; separation; Farkas's lemma; duality of linear programmes.
9. **What does a matrix with positive entries do in the long run?** It opens the way to probability. Missing: Perron's theorem; Frobenius's extension to irreducible matrices; convergence of powers.

Some results can only be quoted for now: the solution of Horn's problem on the eigenvalues of a sum of Hermitian matrices, the best bounds on the exponent of matrix multiplication, and universality for random matrices. Hasse–Minkowski must wait for number theory.

## What I am unsure of

1. **Whether the wheel helps a beginner.** It is clear to one who has seen several classifications. The first readings may need a plain path through the hub.
2. **Whether the ground belongs here.** Convexity could go to geometry, and rounding to computation. I kept them because their proofs are linear algebra.
3. **How to verify numerical mathematics.** Statements about rounding depend on a model of the machine, and our evidence rules were made for exact statements.
4. **Where infinite dimension begins.** Bases of infinite spaces are in the hub, but operators on Hilbert spaces are left to analysis.
5. **What to do with the older atoms.** Many were written around a single example. Rewriting them may cost more than writing new ones, and leaving both would add duplicates.
