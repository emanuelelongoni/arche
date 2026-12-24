# A grove for logic and set theory

**Status: 22 December 2026. A proposal, drafted by an Opus 5.6 subagent. The mathematics is from memory, and the owner has ruled on none of it.** GPT-6.3 Astra gave every bridge and turn a first read on 22 December, and its corrections are made. That read was briefed by the writer, so it is not the independent review, which is still owed. What it says about the library was found by searching the atoms.

## The shape

A logician builds structures in which a sentence holds or fails, finds what can be defined or computed with given means, and measures which assumptions a theorem needs. The one idea is that a language and the worlds it describes determine each other only in part, and that the gap can be studied.

One tree is not natural here. The five parts share their first few results and then become separate professions. I propose a **grove**: a short common trunk, five stems from the same root, and crowns that touch again higher up. Beside it stands a **measuring rod**, the ladder of strength, on which many familiar theorems can be compared. It runs from weak systems of arithmetic, through full arithmetic and the usual axioms of set theory (ZFC), to large cardinals.

The working mathematician needs the trunk, and a little of each stem. For every stem I say what that is, and what the specialist does beyond it.

## The tree

The marks **Exists**, **Enough**, **Some** and **Nothing** have the meanings given in [the proposal for group theory](group-theory.md). No reading on logic exists yet.

### Trunk: language, truth, proof, size

It teaches one to say what is being assumed, and to separate "true", "provable" and "computable".

*Truth and proof*
- What does it mean for a sentence to be true in a structure? **Some**: used informally in two atoms
- Why does everything that is true in every structure have a proof? (Gödel's completeness theorem.) **Nothing**
- What does the finiteness of proofs force on infinite structures? (Compactness, Löwenheim–Skolem, ultraproducts.) **Nothing**

*The diagonal*
- What one argument do Cantor, Russell, Gödel and Turing share? **Enough** for Cantor and Russell; the other two are explained or absent
- What can a theory of arithmetic not prove about itself? **Nothing** beyond an explanation

*Size and choice*
- When do two infinite sets have the same size? **Some**
- How does one count beyond the finite? (Ordinals, transfinite recursion.) **Some**: well-orderings, no ordinals
- What does it cost to choose? (Zorn's lemma and the axiom of choice.) **Enough**

### Stem 1. Set theory

It teaches one to build universes and to compare them. The working mathematician needs the axioms, and the knowledge that some questions are left open by them. The specialist constructs models by forcing, and studies how large cardinals decide questions about small sets.

*Universes*
- What are sets made of, if they are made from nothing? (The axioms and the cumulative hierarchy.) **Some**: Russell's paradox and proper classes
- How large can the power set of a cardinal be? (Cofinality, König, Easton, Silver.) **Nothing**
- What is the smallest universe that contains all the ordinals? (Gödel's $L$.) **Nothing**
- How can a new set be added to a universe? (Forcing.) **Nothing**
- What do the usual axioms leave undecided in the rest of mathematics? **Nothing**

*Sets of reals and higher infinities*
- Which sets of real numbers behave well, and why? (Descriptive set theory, determinacy.) **Some**: Baire category and a Vitali set
- How hard is it to classify a kind of object? (Borel reducibility.) **Nothing**
- What does a very large cardinal know about small sets? **Nothing**

### Stem 2. Model theory

It teaches one to find the definable sets of a structure and to do geometry with them. The working mathematician needs compactness and transfer. The specialist sorts theories by the combinatorics of their definable sets, and applies the result to fields, groups and number theory.

*Definable sets*
- What can be defined once the language is fixed? (Quantifier elimination.) **Nothing**
- Which truths pass from one structure to another? (The Lefschetz principle, Ax–Grothendieck.) **Nothing**
- When does an order rule out wild sets? (O-minimality.) **Nothing**

*Sorting theories*
- When does a theory have just one model of a given size? (Ryll-Nardzewski, Morley.) **Nothing**
- What does independence mean where there are no vectors? (Strongly minimal sets, stability.) **Nothing**
- Which structures extend every finite partial symmetry? (Fraïssé limits.) **Nothing**

### Stem 3. Computability

It teaches one to prove that no procedure exists, and to compare impossibilities. The working mathematician needs the halting problem and the idea of a reduction. The specialist studies the order of the degrees, and the computable content of constructions elsewhere.

*What a procedure can do*
- What can be computed at all? **Nothing**
- Which ordinary mathematical questions admit no procedure? **Some**: the word problem is defined, with no theorem
- When is one unsolvable problem harder than another? (Turing degrees.) **Nothing**

*Measuring descriptions*
- How many quantifiers does a notion need? (The arithmetical hierarchy.) **Nothing**
- What makes a single sequence random? **Nothing**

### Stem 4. Proof theory

It teaches one to treat a proof as an object and to extract more from it than its conclusion. The working mathematician needs to know that a proof can hide a bound, and that a theorem may need less than its proof uses. The specialist transforms proofs, and measures theories by ordinals.

- What does a proof contain besides its theorem? (Cut elimination, extracted bounds.) **Nothing**
- Which axioms does a theorem really need? (Reverse mathematics.) **Nothing**
- How is the strength of a theory measured? (Gentzen, $\varepsilon_0$, Goodstein sequences.) **Nothing**

### Stem 5. Types and constructive mathematics

It teaches one to read "there exists" as "here is one". The working mathematician needs to recognise where a proof uses excluded middle or choice, and what a proof assistant checks. The specialist designs type theories, proves that they compute, and finds their models.

- What remains when a proof of existence must produce the thing? **Some**: excluded middle fails in one small example
- In what sense is a proof a program? **Nothing**
- What must one trust when a machine accepts a proof? **Nothing**: the library has thousands of Lean certificates and no atom that explains them
- When are two things equal? (Identity types, univalence.) **Nothing**

## Turning it

**From theories to spaces.** Fix a language. Sentences become the sets that are both open and closed, theories become closed sets, and complete consistent theories become points. This is Stone duality, applied to the Boolean algebra of sentences up to provable equivalence. The turn is real because the compactness theorem of logic says precisely that this space is compact.

**By strength.** Forget the subject of a theorem and ask which axioms are equivalent to it over a weak base. Over the weak system RCA$_0$ of second-order arithmetic, "every countable commutative ring with $1 \neq 0$ has a prime ideal" is equivalent to weak König's lemma, and so is the completeness theorem for countable languages. For maximal ideals one needs arithmetical comprehension, which is strictly stronger. Over ZF the same split returns one storey up, for all nonzero commutative rings: prime ideals amount to the Boolean prime ideal theorem, and maximal ideals to the full axiom of choice.

**By the complexity of a definition.** Arrange sets by the quantifiers needed to define them. Computability and topology then show the same ladder. Post's theorem makes it exact for sets of natural numbers: a set has definitions with $n+1$ alternating quantifiers over computable relations, one beginning with each kind, exactly when it is computable from the $n$-th jump of the empty set. For sets of reals, Suslin's theorem says that a set which is both analytic and coanalytic is Borel.

**By changing the universe.** Ask what stays true in an inner model or a forcing extension, where the natural numbers are the same. Arithmetic is absolute there, and the continuum hypothesis need not be. A useful theorem follows from Gödel's $L$, which has the same natural numbers: an arithmetical sentence proved in ZF with choice and the generalised continuum hypothesis can be proved in ZF alone.

## Bridges

Where the kind is "is a case of", the matter in the other field is a case of the inquiry here, unless the last column says otherwise.

| Inquiry here | Field there | What is there | Kind | The mathematics that carries it |
|---| --- |---| --- |---|
| What does it cost to choose? | group-theory | Putting a group structure on a set | same theorem | In ZF, the axiom of choice is equivalent to the statement that every nonempty set carries a group structure. |
| What does it cost to choose? | ring-theory | What shape do the prime ideals of a ring make? | same theorem | In ZF, the axiom of choice is equivalent to the statement that every nonzero commutative ring has a maximal ideal (Hodges). |
| What does the finiteness of proofs force on infinite structures? | topology | What does compactness let one do? | same theorem | In ZF, the compactness theorem for arbitrary languages is equivalent to Tychonoff's theorem restricted to compact Hausdorff spaces. |
| Which ordinary mathematical questions admit no procedure? | group-theory | What can no procedure decide about a presentation? | dictionary | By Higman's embedding theorem, a finitely generated group embeds in a finitely presented one exactly when its relations can be listed by a procedure. |
| Which ordinary mathematical questions admit no procedure? | number-theory | Solving polynomial equations in integers | dictionary | A set of natural numbers is Diophantine exactly when a procedure can list it (Matiyasevich, after Davis, Putnam and Robinson), so Hilbert's tenth problem has no solution. |
| Which truths pass from one structure to another? | geometry | Injective polynomial maps | uses | An injective polynomial map $\mathbb{C}^n \to \mathbb{C}^n$ is surjective, because the statement holds over the algebraic closure of every finite field and transfers to $\mathbb{C}$ (Ax–Grothendieck). |
| When does an order rule out wild sets? | number-theory | Rational points on transcendental sets | uses | For a set definable in an o-minimal expansion of the real field, the Pila–Wilkie theorem bounds the rational points of height at most $T$ off the algebraic part by $C_\varepsilon T^\varepsilon$ for every $\varepsilon > 0$. |
| Which structures extend every finite partial symmetry? | dynamics | Groups whose compact actions all have fixed points | dictionary | The automorphism group of a Fraïssé limit is extremely amenable exactly when the finite structures in its class are rigid and have the Ramsey property (Kechris, Pestov and Todorcevic). |
| What do the usual axioms leave undecided in the rest of mathematics? | group-theory | Whitehead's problem on abelian groups | uses | Shelah showed that ZFC does not decide whether every abelian group $A$ of size $\aleph_1$ with $\operatorname{Ext}^1(A, \mathbb{Z}) = 0$ is free. |
| What one argument do Cantor, Russell, Gödel and Turing share? | computation | Is there a question that no procedure can answer? | same proof | In a table of all programs against all inputs, a halting test would let one compute a changed diagonal that is not a row. |
| What remains when a proof of existence must produce the thing? | category-theory | What logic lives inside a category? | same theorem | By Diaconescu's theorem choice implies excluded middle, and for a topos this reads: if every epic arrow splits, then the internal logic is classical. |
| In what sense is a proof a program? | category-theory | When can functions themselves be an object? | dictionary | Proofs in the logic of conjunction and implication, typed lambda terms, and arrows of a free cartesian closed category are the same things up to the natural equalities. |
| When are two things equal? | topology | When are two spaces the same up to deformation? | dictionary | Voevodsky's model interprets types as Kan complexes and proofs of equality as paths, and satisfies the univalence axiom. |

**False friends.** The incompleteness theorems concern consistent theories that contain enough arithmetic and whose axioms a procedure can list. They do not show that physics or the mind is incomplete. "Independent" in logic (neither provable nor refutable) is unrelated to independence in probability.

## What is there now

There is no logic cluster. I searched every atom for some fifty terms and opened about twenty.

- **Order and choice** is the strong part, with 1,047 atoms. In ZF it proves the equivalence of choice, Zorn's lemma, Hausdorff's principle, the well-ordering theorem and Tukey's lemma, and that group structures on all nonempty sets give choice. It also has fixed point theorems, bases of vector spaces, and a Vitali set.
- **The diagonal** is good. Cantor's theorem, Russell's paradox and Lawvere's fixed point theorem are proved among the category atoms. Tarski and Gödel are explained there, not proved.
- **Sets seen from categories**: natural numbers objects, power objects, and an order of subobjects in which excluded middle fails.
- **Borrowed facts.** Schröder–Bernstein, Hartogs' lemma and $|X \times X| = |X|$ for infinite $X$ are used but not proved.

"Ultraproduct", "quantifier elimination", "Turing", "halting", "Heyting" and "large cardinal" do not occur at all. No planned map covers this field.

## An order of growth

1. **What does it cost to choose?** Its core is proved, and it has bridges to groups, rings and topology at once. Missing: the Boolean prime ideal theorem and its place below choice; Hodges's theorem on maximal ideals and Blass's on bases, quoted at first; what fails without countable choice.
2. **What one argument do Cantor, Russell, Gödel and Turing share?** The table argument is there. Missing: a definition of computable function sufficient for the halting problem; the undefinability of arithmetical truth.
3. **When do two infinite sets have the same size?** Other atoms already lean on it. Missing: Schröder–Bernstein; countable unions of countable sets, with their use of choice; $|X \times X| = |X|$; the continuum hypothesis, stated.
4. **How does one count beyond the finite?** Missing: ordinals, transfinite recursion, Hartogs' lemma, cardinals as initial ordinals.
5. **What does it mean for a sentence to be true in a structure?** The gate to stems 2 and 4. Missing: languages, structures, satisfaction, elementary equivalence.
6. **What does the finiteness of proofs force on infinite structures?** Missing: ultrafilters, Łoś's theorem, compactness by ultraproducts, both Löwenheim–Skolem theorems. It can precede completeness, since the proof by ultraproducts needs no proof system.
7. **What can be defined once the language is fixed?** The first leaf of stem 2, written beside algebraic geometry. Missing: quantifier elimination for algebraically closed fields, Chevalley's theorem over a field, Ax–Grothendieck, the Nullstellensatz as a corollary.
8. **What can be computed at all?** Missing: machines, universality, listable sets, reductions.
9. **Which ordinary mathematical questions admit no procedure?** It grows from the word problem already defined among free groups. The unsolvable word problem (Novikov, Boone) and Hilbert's tenth problem are provable, but the proofs are long and should be quoted at first.
10. **In what sense is a proof a program?** It would let Archē explain its own certificates. Missing: natural deduction, typed lambda terms, normalisation.

Forcing should be the first large undertaking after these. Its proof is within reach, but needs steps 3 to 5 and the axioms. Morley's theorem is within reach later. Projective determinacy from Woodin cardinals can for a long time only be quoted.

## What I am unsure of

1. **Whether this is one field.** Set theory might deserve a tree of its own. I kept them together because the trunk and the ladder are shared.
2. **Whether the ladder is really a ladder.** Many familiar theories line up by consistency strength, but incomparable examples exist, and how far the pattern reaches is disputed. The rod is an observation, not a theorem.
3. **What our proof rules mean here.** A Lean certificate for "ZFC does not prove the continuum hypothesis" is a theorem about a formalised ZFC, assumed consistent, inside Lean. The reader must be told which theory speaks about which.
4. **Where basic set theory belongs.** Functions, equivalence relations and countability might be roots under all the trees, with only the difficult part kept here.
5. **Whether computability belongs here or with computation.** I left efficient computation to the other field, but the two share their first inquiry.
