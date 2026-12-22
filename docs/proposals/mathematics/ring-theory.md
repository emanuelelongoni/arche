# A forked tree for ring theory

**Status: 22 December 2026. A proposal, drafted by an Opus 5.6 subagent. The mathematics is from memory. The owner has ruled on none of it, except that the first four inquiries of the trunk are already planned in [the ring theory maps](../../vision/maps/ring-theory.md).** GPT-6.3 Astra gave every bridge and turn a first read on 22 December, and its corrections are made. That read was briefed by the writer, so it is not the independent review, which is still owed. What it says about the library was found by searching the atoms.

## The shape

A ring theorist seldom studies a ring by staring at its elements. They study what the ring acts on, its modules, and read the ring from them. If the ring is commutative they also treat it as the functions on a space, and move to one point to see better.

The arrangement follows from one idea: **a ring is known through its modules**. A tree is natural, but the trunk forks early. If multiplication commutes, there are points, and the subject turns towards geometry and numbers. If it does not, there may be no points at all, and the subject turns towards simple modules and representations. The forks meet again in a **crown**, because the length of a resolution means something on both sides.

## The tree

The marks rest on a keyword search of all atoms, a reading of the titles or identifiers of the ring and module statements, and opening about twenty atoms. **Exists**, **Enough**, **Some** and **Nothing** mean what they mean in [the proposal for group theory](group-theory.md). Headings in italics are bubbles.

### Trunk: making rings, and letting them act

It teaches one to build a ring to order, and to replace a question about the ring by one about a module.

*Making, splitting, factoring, seeing* (the planned inquiries)
- When an equation is imposed on a ring, which universal solution does it have, and what survives of the old ring? **Exists**: one reading
- When does a ring come apart as a product, and how can one tell from inside? **Enough**
- What does it take for factorisation to be unique, and what can be done when it is not? **Enough**
- What do field values lose, and what does local information recover? **Some**: values are ready, the passage from local to global is not

*Modules*
- What can a ring act on, and what do its actions say about it? **Some**
- What does linear algebra become when division is not allowed? (Modules over a principal ideal domain.) **Some**: proved over $\mathbb{Z}$ only
- What does a tensor product keep, and what does it destroy? (Flatness.) **Some**

*Finiteness*
- What can be proved about a ring whose ideals cannot climb for ever? **Enough**

### Branch 1. Rings as spaces

It teaches one to treat an ideal as a place and a ring as the functions there. Algebraic geometry proper begins where this branch ends.

*Points*
- When does a system of polynomial equations have a solution? (Hilbert's Nullstellensatz.) **Some**: the hard half is quoted
- What shape do the prime ideals of a ring make? **Some**
- What happens to the primes when the ring is enlarged? (Integral extensions.) **Nothing**

*Near one point*
- What does a single point know about its surroundings? (Nakayama's lemma, localised modules.) **Some**: only rings are localised
- What can be solved in power series that could not be solved before? (Completion, Hensel's lemma.) **Some**: only the ring of formal series
- What replaces prime factorisation for an ideal that is not a product of primes? (Primary decomposition.) **Nothing**

*Size and smoothness*
- How many equations does it take to cut a space down to a point? (Krull's height theorem.) **Nothing**
- How can algebra tell that a point is smooth? (Regular local rings.) **Nothing**
- What does the growth of a graded ring measure? (Hilbert functions.) **Nothing**

### Branch 2. Ideals as numbers

It teaches one to compute with ideals where elements fail.

- When is every ideal a product of primes? (Dedekind domains.) **Some**: one worked ring
- What measures the failure of unique factorisation? (Class groups.) **Nothing**
- What can be seen of a field through its valuations? **Nothing**

### Branch 3. Ideals by machine

It teaches one to turn existence theorems into procedures.

- How can a machine decide whether a polynomial lies in an ideal? (Gröbner bases.) **Some**: one variable only
- What relations hold among the relations? (Syzygies.) **Nothing**
- When do finitely many invariants suffice? **Some**: only elementary symmetric polynomials

### Branch 4. Rings that do not commute

It teaches one to know a ring by its simple modules, and to notice which commutative habits fail.

*Simple pieces*
- When does every module fall into simple ones? (Artin–Wedderburn.) **Some**: Maschke's theorem, and matrix rings over division rings
- What is left of a ring when its simple modules see nothing? (The Jacobson radical, the density theorem.) **Some**: the commutative case

*Division*
- Which division rings have a given field as centre? (The Brauer group.) **Some**: Wedderburn's theorem on finite division rings is proved
- When can fractions be formed without commutativity? (Ore, Goldie.) **Nothing**

*Operators*
- What ring do multiplication by $x$ and differentiation generate? (The Weyl algebra.) **Nothing**
- When do two different rings have the same modules? (Morita equivalence.) **Nothing**

### Branch 5. Algebras drawn as pictures

It teaches one to turn a classification of modules into linear algebra on a diagram.

- What can a drawing of arrows say about an algebra? (Quivers, Gabriel's theorem.) **Nothing**
- Is there only one way to break a module into indecomposable ones? (Krull–Schmidt.) **Some**: proved for groups
- When can the indecomposable modules not be listed? **Nothing**

### Crown: measuring by resolutions

It teaches one to measure how far a module is from being projective, and is where the two forks meet.

- How far is a module from being projective? (Projective dimension.) **Some**: projective modules and the first lift
- In how many ways can one module sit on top of another? (Ext.) **Some**: only for groups
- When is a projective module free, and what does $K_0$ see of the difference? (The group $K_0$.) **Nothing**
- When does a ring have a duality with itself? (Frobenius and Gorenstein rings.) **Nothing**

## Turning it

**From the ring to its space.** Quotients move next to closed subsets, making an element invertible next to removing its zeros, and splitting a ring next to a space falling into two pieces. The turn is real: for a commutative ring $R$, the idempotents of $R$ correspond one to one to the subsets of $\operatorname{Spec} R$ that are both open and closed.

**From the whole to the points.** Factorisation, projective modules and class groups come together, since each asks what is true near every point but not everywhere. A module over a commutative ring is zero exactly when its localisation at every maximal ideal is zero. Being free does not pass from the points to the whole: a finitely generated module is projective exactly when it is finitely presented and free at every prime. In $\mathbb{Z}[\sqrt{-5}]$ the ideal $(2, 1 + \sqrt{-5})$ is projective and not free.

**From the ring to its modules.** Now $D$ and the matrices $M_n(D)$ stand in the same place, and what matters is the category. Morita's theorem: the left modules of $S$ and of $R$ form equivalent categories exactly when $S \cong \operatorname{End}_R(P)^{\mathrm{op}}$ for some finitely generated projective left $R$-module $P$ that generates all $R$-modules.

**From size to the length of resolutions.** Commutative and noncommutative rings mix. A Dedekind domain that is not a field stands beside the path algebra of a finite quiver without oriented cycles that has an arrow: both have global dimension $1$. The theorem of Auslander, Buchsbaum and Serre makes the turn real: a Noetherian commutative local ring is regular exactly when its global dimension is finite.

## Bridges

| Inquiry here | Field there | What is there | Kind | The mathematics that carries it |
|---| --- |---| --- |---|
| When an equation is imposed on a ring, which universal solution does it have? | group-theory | When can the fibres themselves be multiplied, so that they form a group? | same proof | Cosets multiply through their members exactly when they are cosets of an ideal, as for normal subgroups; the additive part is the group theorem itself. |
| What does linear algebra become when division is not allowed? | group-theory | What is an abelian group made of, and where does the description stop? | is a case of | A finitely generated abelian group is a finitely generated module over $\mathbb{Z}$, so its classification is a case of the one here. |
| What does linear algebra become when division is not allowed? | linear-algebra | When are two operators the same up to a change of basis? | is a case of | A space with an operator $T$ is a $K[t]$-module on which $t$ acts as $T$, and similar operators give isomorphic modules. |
| When does every module fall into simple ones? | group-theory | When does a linear action fall into pieces? | is a case of | For a finite group $G$ and a field $K$, the ring $K[G]$ is semisimple exactly when the characteristic of $K$ does not divide the order of $G$ (Maschke and its converse). |
| When do finitely many invariants suffice? | group-theory | When does a linear action fall into pieces? | same proof | If the order of a finite group is invertible, averaging projects the ring onto its invariants, linearly over them, and Hilbert's finiteness argument follows. |
| Which division rings have a given field as centre? | group-theory | What does a choice of representatives leave behind when it is not a homomorphism? | dictionary | For a finite Galois extension $L/K$, the Brauer classes over $K$ that become trivial over $L$ form a group isomorphic to $H^2(\operatorname{Gal}(L/K), L^\times)$. |
| What happens to the primes when the ring is enlarged? | fields-and-galois | What does the group of an equation do to its roots? | uses | If $A$ is integrally closed and $B$ is its integral closure in a finite Galois extension of its fraction field, the Galois group permutes transitively the primes of $B$ over each prime of $A$. |
| When does a system of polynomial equations have a solution? | geometry | What do equations know about their solutions, and solutions about their equations? | dictionary | Over an algebraically closed field, radical ideals of the polynomial ring correspond to algebraic subsets of affine space, with inclusions reversed. |
| What shape do the prime ideals of a ring make? | logic-and-set-theory | What does the finiteness of proofs force on infinite structures? | dictionary | The primes of the Boolean ring of propositions modulo a theory are the valuations satisfying it, and propositional compactness is the compactness of that spectrum. |
| When is a projective module free? | topology | How twisted can a family of vector spaces be? | dictionary | Serre–Swan: for a compact Hausdorff space $X$, real vector bundles on $X$ correspond to finitely generated projective modules over the continuous real functions on $X$. |
| When is every ideal a product of primes? | number-theory | How do primes behave in larger rings of numbers? | is a case of | The ring of integers of a number field is a Dedekind domain, so its ideals factor uniquely. |
| What can be solved in power series? | analysis | How does Newton's method find a root? | same proof | Hensel's lemma for a simple root is Newton's iteration, with convergence measured by powers of an ideal in a complete ring. |
| How can a machine decide whether a polynomial lies in an ideal? | linear-algebra | What does elimination decide? | is a case of | On linear polynomials Buchberger's algorithm is Gaussian elimination, and in one variable it is Euclid's algorithm. |
| What can a drawing of arrows say about an algebra? | group-theory | What does a group generated by mirrors remember of its mirrors? | dictionary | Gabriel: a connected quiver has finitely many indecomposable representations exactly when its graph is of type $A$, $D$ or $E$, and these correspond to the positive roots. |

**False friend.** A normal subgroup with a normal complement resembles an ideal with a complementary ideal. But the complement of an ideal is unique and that of a normal subgroup need not be, as the library already says.

## What is there now

The atoms with ring identifiers include 614 statements and 115 definitions, and all but five of the statements have a proof. Those with module identifiers include 40 statements, all proved, and 26 definitions. All are drafts. Of the ring statements and definitions, 676 have a title and a gist; of those on modules, none has.

The library is deep on ideals and quotients, Chinese remainders, divisibility, unique factorisation, Euclidean domains, polynomials, prime and maximal ideals, chain conditions, and commutative Artinian rings. Hilbert's basis theorem is proved. The Akizuki–Hopkins–Levitzki theorem is proved for commutative rings and quoted for the rest. The strong Nullstellensatz is stated, with its hard inclusion quoted.

Modules are thin and scattered: free modules, tensor products with their adjunction, $\operatorname{Tor}$ of cyclic groups, mapping cones. No statement or definition contains "semisimple", "Nakayama", "Krull dimension", "integral closure", "primary ideal", "Gröbner", "Morita" or "quiver". One reading on rings exists.

## An order of growth

The decided order stands: the spine of **splitting** comes first. The list below is for new inquiries.

1. **What does linear algebra become when division is not allowed?** It needs few new atoms and joins groups to operators at once. Present: the integer case, and the $K[t]$-module of an operator. Missing: over a principal ideal domain, submodules of finite free modules, Smith's form, the structure theorem and its uniqueness.
2. **What can be proved about a ring whose ideals cannot climb for ever?** Most of it is written. Missing: Noetherian modules; a proof of the general Hopkins–Levitzki theorem.
3. **When does every module fall into simple ones?** It opens the second fork and serves group representations. Missing: semisimple modules; Schur's lemma for modules; the group algebra; the Artin–Wedderburn theorem.
4. **What does a single point know about its surroundings?** Every later commutative inquiry uses it. Missing: localised modules and exactness; Nakayama's lemma; the tests at maximal ideals.
5. **When does a system of polynomial equations have a solution?** It gives branch 1 its first great theorem. Missing: integral elements; Noether normalisation; a proof of the hard inclusion.
6. **When is every ideal a product of primes?** It repays the promise of "factorisation". Missing: discrete valuation rings; invertible ideals; the equivalent definitions; integral closure in a finite separable extension.
7. **How many equations does it take to cut a space down to a point?** Missing: lying over and going up; dimension; the height theorem; the dimension of polynomial rings.
8. **How far is a module from being projective?** It begins the crown. Missing: comparison of resolutions in all degrees; Ext; global dimension; Hilbert's syzygy theorem.
9. **What can a drawing of arrows say about an algebra?** It opens branch 5 with finite linear algebra. Missing: representations of quivers; path algebras; reflection functors; Gabriel's theorem.

Little here is out of reach of proof. I would only quote Drozd's theorem that a finite-dimensional algebra over an algebraically closed field is either tame or wild, and the Brauer groups of number fields.

## What I am unsure of

1. **One tree or two.** People on the two forks seldom do the same work. I kept one tree for the sake of modules and the crown.
2. **Where homological algebra lives.** I kept its uses here and assume that the general machinery belongs to another proposal.
3. **Who owns the canonical forms of an operator.** The theorem on modules is here and the question about matrices is in [linear algebra](linear-algebra.md). Two inquiries with one proof may be one too many.
4. **Whether branches 2 and 3 are branches.** Each is a single bubble, and branch 2 may belong to number theory.
5. **When modules should enter.** The planned inquiries avoid them. Early modules would shorten later proofs but burden the first readings.
