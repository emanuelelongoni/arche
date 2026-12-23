# A turntable for category theory

**Status: 22 December 2026. A proposal, drafted by an Opus 5.6 subagent. The mathematics is from memory, and the owner has ruled on none of it.** GPT-6.3 Astra gave every bridge and turn a first read on 22 December, and its corrections are made. That read was briefed by the writer, so it is not the independent review, which is still owed. What it says about the library was found by searching the atoms.

## The shape

A category theorist finds the right category for a piece of mathematics, proves that its constructions are forced by the arrows, and keeps track of identities that hold only up to a chosen isomorphism. The one idea is that an object is known by its arrows, so a change of arrows is a change of view.

I do not think this is a tree. The central notions define one another: an adjunction is a family of representing objects, and both limits and adjoints are Kan extensions. One may enter anywhere and come round to the same place. What lies further out is not more of the same, but categories suited to one part of mathematics: modules, tensors, varying sets, spaces.

So I propose a **turntable**: a small **hub**, whose inquiries lie on a ring, and five **spokes**, each ending in another field's tree. The hub has a second use. When the atlas turns another tree, the turn should be made here, by naming the functor or adjunction that carries it. If none can be named, the turn may still be a good comparison, but category theory is not what carries it.

## The tree

The marks **Exists**, **Enough**, **Some** and **Nothing** have the meanings given in [the proposal for group theory](group-theory.md). No reading on category theory exists yet.

### The hub

It teaches one to solve a problem once, by its arrows, and to recognise it when it returns.

*What an object is to the others*
- Is an object anything more than the arrows into it? (Yoneda.) **Enough**
- What does a category forget about its objects? **Enough**
- When are two categories the same? **Some**: the definition only
- How large may a category be? **Enough**

*Solving a problem once*
- Why does a universal property leave nothing to choose? **Enough**
- From which few constructions do all limits come? **Enough**
- When is a map a quotient followed by an inclusion? **Some**

*Going and returning*
- What does an adjunction look like when there is at most one arrow each way? (Galois connections.) **Enough**
- What do free groups, discrete spaces and function sets have in common? (Adjunctions.) **Some**: the definitions and the unit, no general theorem
- When does a functor have an adjoint? **Nothing**
- What does a round trip leave behind? (Monads.) **Some**: the definition and one family of examples

*One construction behind the others*
- What is the best way to extend a functor beyond where it was defined? (Kan extensions.) **Nothing**
- How is every set-valued functor glued from representable ones? **Nothing**
- Which limits commute with which colimits? **Nothing**

### Spoke 1. Categories of algebras

It teaches one to separate an algebraic theory from the sets that carry its models.

- Can a group be made of something other than elements? (Internal groups.) **Enough**
- Which categories are categories of algebras? (Monadicity, Lawvere theories.) **Nothing**
- How can a small set of objects generate a large category? (Locally presentable categories.) **Nothing**

### Spoke 2. Categories that behave like modules

It teaches one to compute with kernels and quotients, and then to measure what a functor destroys.

*Exactness*
- What is needed to do linear algebra without vectors? (Abelian categories.) **Some**
- When do two rings have the same modules? (Morita theory.) **Nothing**

*Complexes*
- What recovers the exactness that a functor loses? (Derived functors.) **Some**: resolutions and particular Tor groups
- What remains when quasi-isomorphisms are made invertible? (Derived categories.) **Some**: mapping cones, no localisation

### Spoke 3. Categories that multiply

It teaches one to calculate with objects that can be combined, where the combination is structure and not a universal property.

*Tensor*
- Why may brackets be ignored? (Mac Lane's coherence theorem.) **Nothing**
- What does it mean for an object to have a dual? (Traces, string diagrams.) **Some**: vector spaces only
- What if the arrows form a space, a complex or a number? (Enrichment.) **Nothing**

*Reconstruction*
- Can a group be recovered from its representations? (Tannaka duality.) **Nothing**
- Which knots can a category tell apart? (Braided and ribbon categories.) **Nothing**

### Spoke 4. Varying sets

It teaches one to pass between local and global, and to reason inside a category as if its objects were sets.

*Local and global*
- When do local pieces determine something global? (Sheaves.) **Nothing**
- How is an object glued from pieces that agree only up to isomorphism? (Descent, stacks.) **Nothing**

*A category doing the work of sets*
- When can functions themselves be an object? **Enough**
- Can the numbers be defined by what one can do with them? **Enough**
- What must a category have to do the work of sets? (Elementary toposes.) **Enough**
- What logic lives inside a category? **Some**: propositions, no quantifiers
- When is a topos a space, and when is it a theory? **Nothing**

### Spoke 5. Arrows between arrows

It teaches one to replace equations by chosen comparisons, and to ask when the choices agree.

- What changes when two arrows can themselves be compared? (2-categories.) **Some**: natural transformations only
- How does a category become a space? (Nerves.) **Nothing**
- What survives when some arrows are declared invertible? (Model categories.) **Some**: the homotopy category of spaces, as a quotient
- Can all laws hold only up to coherent choice? (Infinity-categories.) **Nothing**

## Turning it

**Reverse every arrow.** Products move next to sums, subobjects next to quotients, injectives next to projectives. The turn is real by the duality principle: a sentence in the language of categories that holds in every category has a dual that holds in every category. It is not a symmetry of each single category. The opposite of the category of sets is equivalent to the category of complete atomic Boolean algebras.

**Replace each object by the arrows into it.** Limits of all kinds move next to one another, because each now asks whether a certain functor is representable. By Yoneda's lemma nothing is lost: two objects are isomorphic exactly when their functors are naturally isomorphic.

**Go round an adjunction.** This turn makes dictionaries. Every adjunction restricts to an equivalence between the objects at which its unit is an isomorphism and those at which its counit is. The Galois correspondence, the Nullstellensatz and Stone duality thereby stand in a row. The general theorem is easy, and the work lies in finding which objects are fixed.

**Work over a base.** An object over $X$ is a family of objects that varies along $X$. Sets move next to bundles, and schemes to families of schemes. The simplest theorem is that sets over a set $I$ are equivalent to $I$-indexed families of sets. The strong one is that every slice of an elementary topos is again an elementary topos.

As for turning another tree: a group is a category with one object. An action is then a functor to sets, a representation is a functor to vector spaces, the set of orbits is a colimit and the set of fixed points is a limit. Four parts of group theory move together.

## Bridges

Where the kind is "is a case of", the matter in the other field is a case of the inquiry here.

| Inquiry here | Field there | What is there | Kind | The mathematics that carries it |
|---| --- |---| --- |---|
| Is an object anything more than the arrows into it? | group-theory | Every group is a group of permutations | is a case of | For a group seen as a category with one object, the Yoneda embedding is the action by translation, and its faithfulness is Cayley's theorem. |
| What does an adjunction look like when there is at most one arrow each way? | fields-and-galois | How do the fields in between match the subgroups? | is a case of | Fixing gives a Galois connection for any extension, and the fundamental theorem says that for a finite Galois extension every element on both sides is closed. |
| What does an adjunction look like when there is at most one arrow each way? | logic-and-set-theory | Quantifiers | is a case of | For $f : X \to Y$, inverse image on subsets has a left adjoint, "for some point of the fibre", and a right adjoint, "for every point of the fibre". |
| Can a group be made of something other than elements? | topology | Why do higher loops commute? | uses | The functor $\pi_1$ preserves products, so it sends a topological group, based at its identity, to a group internal to groups, and by Eckmann–Hilton such a group is abelian. |
| Which categories are categories of algebras? | topology | What does compactness let one do? | is a case of | By Manes's theorem compact Hausdorff spaces are exactly the algebras for the ultrafilter monad on sets, the operation being to take the limit of an ultrafilter. |
| What is the best way to extend a functor beyond where it was defined? | group-theory | How do the representations of a subgroup produce those of the group? | is a case of | Left Kan extension along the inclusion of a subgroup is induction and right Kan extension is coinduction, and the two agree when the index is finite. |
| What recovers the exactness that a functor loses? | group-theory | What does a choice of representatives leave behind when it is not a homomorphism? | uses | Group cohomology is the sequence of right derived functors of taking invariants, and its second term classifies the extensions with a given abelian kernel and a given action on it. |
| When do local pieces determine something global? | geometry | Cohomology of sheaves on a space | uses | Taking global sections is left exact, and the first right derived functor receives the obstruction to lifting a global section that lifts locally. |
| Which limits commute with which colimits? | ring-theory | What does a single point know about its surroundings? | uses | A localised module over a commutative ring is a filtered colimit of copies of the module, and filtered colimits of modules are exact. |
| Can a group be recovered from its representations? | group-theory | Finite groups | dictionary | A finite group is the group of tensor-compatible automorphisms of the functor that sends a finite-dimensional representation to its vector space. |
| What if the arrows form a space, a complex or a number? | analysis | Metric spaces | is a case of | A metric space is a category enriched in $[0, \infty]$, ordered by $\geq$, with addition as tensor, the triangle inequality being composition. |
| When can functions themselves be an object? | computation | What does a program prove? | dictionary | Simply typed lambda theories with products correspond to cartesian closed categories, abstraction being transposition. |
| What does it mean for an object to have a dual? | physics | Two-dimensional topological field theories | dictionary | Symmetric monoidal functors from oriented two-dimensional cobordisms to vector spaces are equivalent to commutative Frobenius algebras. |

**A false friend.** "Canonical" does not mean functorial. No choice of maps between centres makes $G \mapsto Z(G)$ a functor on all homomorphisms: a composite $C_2 \to S_3 \to C_2$ is the identity, while the centre of $S_3$ is trivial.

## What is there now

The library has 1,417 atoms in the category clusters: 396 statements, 159 definitions and 405 proofs. I read the identifiers of all the definitions and statements, searched every atom for some sixty terms, and opened about fifty.

| Region | Statements and definitions | Honest state |
|---|---:|---|
| Arrows, isomorphism, monic and epic, examples, duality | 124 | Deep. The duality principle is proved with its formal language. |
| Limits and colimits | 197 | Deep. All small limits from products and equalisers is proved. |
| Exponentials | 40 | Good, with Lawvere's fixed point theorem. The spaces that are exponentiable are quoted. |
| Subobjects, classifiers, numbers, internal logic | 107 | Surprisingly far. Power objects are shown to give exponentials. |
| Functors, natural transformations, Yoneda, adjunctions | 75 | Uneven. Yoneda is proved and Galois connections are rich. General adjunctions have three atoms. |
| Size | 12 | Good. |

Cones, projective resolutions, and tensor with Hom are held with modules. The frozen graph adds four entries.

A search finds no "Kan extension", "presheaf", "sheaf", "functor category", "nerve", "simplicial", "monadic", "Morita" or "2-category". That right adjoints preserve limits is proved only for ordered sets. Only one of the 1,417 atoms has a title and a one-line summary, so every leaf needs editing. Many atoms are told through small stories (tiles, desks, receipts), and their identifiers hide the mathematics. No planned map covers this field.

## An order of growth

Each step should be written beside a reading in another tree.

1. **What does an adjunction look like when there is at most one arrow each way?** Almost everything is there, in groups, orders, categories and fields, stated separately. Missing: quantifiers as adjoints; the closed sets of polynomial zeros as an instance.
2. **Is an object anything more than the arrows into it?** The lemma is proved. Missing: Cayley's theorem deduced from it; isomorphic functors give isomorphic objects, as a separate statement.
3. **Can a group be made of something other than elements?** It joins groups, topology and categories in one argument, and both forms of Eckmann–Hilton are there. Missing: product-preserving functors carry internal groups to internal groups; the abelian fundamental group of a topological group.
4. **What do free groups, discrete spaces and function sets have in common?** It needs 1 and 2. Missing: adjoints are unique; the two definitions agree; right adjoints preserve limits; the free group and discrete space adjunctions, stated as such.
5. **When are two categories the same?** Missing: a full, faithful and essentially surjective functor is an equivalence, with its use of choice; finite-dimensional spaces and matrices; the equivalence inside every adjunction.
6. **What is the best way to extend a functor beyond where it was defined?** It should be written with induced representations, which group theory also needs. Missing: the definition, the pointwise formula, both adjunctions, and the case of a subgroup.
7. **What recovers the exactness that a functor loses?** It uses the module atoms. Missing: general derived functors, the long exact sequence for them, and group cohomology as an instance.
8. **When do local pieces determine something global?** The first new spoke. Missing: presheaves, sheaves on a space, stalks, sheafification.

## What I am unsure of

1. **Whether the hub should be read as a subject at all.** I lean towards writing it, but opening no inquiry before two of its instances exist as readings elsewhere.
2. **Where the spokes belong.** Derived functors, sheaves and nerves have equal claims to live in algebra, geometry and topology. I give them a leaf here for the general construction only.
3. **Whether every turn of the atlas can name its functor.** Turns by technique often cannot. The rule should label them, not forbid them.
4. **How to treat infinity-categories.** An honest inquiry might have to rest on quoted theorems for years.
5. **Whether the existing stories help.** I cannot tell whether the desks and tiles should be rewritten or replaced.
