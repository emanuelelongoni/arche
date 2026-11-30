# Case study: a finite product of compact spaces is compact

## Summary for the owner

**What was done.** Agents tried to design the whole teaching of one theorem with what is known today, from units to measurement and to how the library is made. The attempt produced 161 questions that could not be answered (14 block any design) and thirteen findings. No learner or mathematician took part; nothing was compiled.

**Findings, and what each means for Archē.**

1. *The formal check does not check what is taught* (F1; H10, P4, P8). Mathlib proves the theorem by ultrafilters; neither taught proof was found there, and the anchor check confirms only that a name exists. "Machine-checked" must say what is checked; the taught proofs need Archē's own Lean.
2. *The repository's two proofs are one idea* (F2; H6, H9). The tube lemma and the closed projection are one statement by complements. "Same idea" needs a stated test.
3. *The unit model broke on one theorem* (F3, F4; H4, H5, H15, P5). Four cuts gave 83, 40, 38 and 40 units. Formulations, false statements, logical principles and techniques had no place. A stored proof needs nothing beyond the statement, so "a proof within reach" decided nothing.
4. *Techniques have no stopping rule* (F5; H3). The technique can be a unit, but it is also a theorem, has no standard name, and "where else" depends on which proofs are held. Only decree stopped the regress.
5. *Two of H1's senses could not be measured* (F6; H1, H22): "illuminates", and seeing a connection unprompted. Stated confidence has no reference.
6. *No live AI (P3) and checking typed proofs (H20) cannot both hold* (F7).
7. *Hours, importance and build order are unstable* (F8; P7, P9, H11): all are computed from units that are not fixed.
8. *Outside libraries disagree, and none read holds this technique* (F9; H11). Seven errors were found in wiki pages on this one theorem.
9. *The theorem's neighbours are false statements* (F10; H1, H4). Six properties fail for a product of two spaces; the tube lemma rescues five when one factor is compact.
10. *Every explanation was a proof's idea; pieces written apart did not compose* (F11; H5, P5).
11. *Agents erred checkably at every stage; review is the scarce resource* (F12; H8, P4).
12. *The learning science leaned on was almost never about proofs* (F13; H16, H22, H23). Seven of twenty-five claims rest on studies of university proofs; none on mature adults.

**Confidence.** High on the mathematics and on what Mathlib and the libraries hold: sourced, re-derived, attacked. Medium on the structural findings: one theorem, agents only. Nothing about how people learn is established here.

**What stays unknown.** Whether any of this generalises beyond one theorem. Everything about real learners. How reliably a written proof can be judged. Whether a unit model exists that survives F3 and F4.

**Ideas not considered before.**
- "And/or" prerequisites: they attach to proofs, equivalences make cycles, and reach needs a rule of well-foundedness.
- A "refuted claim" kind, and a status for statements independent of the usual axioms.
- A technique stored as a theorem with a use pattern, as Mathlib holds this one.
- Unseen instances of a technique as a finite resource that teaching and measurement both spend.
- A contract of vocabulary and notation, without which computed lessons do not read as one text.
- How an answer was judged (rule, formal check, model, learner) recorded as evidence in its own right.
- A database of proofs built from "standard moves", announced elsewhere in 2025: a possible source of techniques.

### Contents

1. What this report is, and how to read it
2. The mathematics the design rests on
3. The attempted design, end to end (3.1 the cut; 3.2 connections; 3.3 what a learner must know, the learner and the assumptions of the run; 3.4 explanations and worked examples; 3.5 exercises; 3.6 measuring understanding; 3.7 the technique and the regress; 3.8 routes and one sitting; 3.9 making, checking and keeping the library; 3.10 examples and near neighbours)
4. Findings F1 to F12
5. The decisions that could not be made (5.2 to 5.13 by theme; 5.14 indexes by field and by how each could be settled)
6. What the attempt says about each hypothesis
7. Objections of the second agents, and answers
8. Sources and what was read
9. How this report was made, and its limits

Appendices: A the proofs in full; B the worked example, the lesson rule and the worked counterexample; C twelve sample items; D the technique unit; E one sitting in full; F examples and their uses; G errors found and corrected in this session's own material.

## 1. What this report is, and how to read it

### 1.1 What it is

This is the first case study of the research wave. It is a naive attempt, with only what is known today, to design the complete teaching of one theorem in Archē: a finite product of compact spaces is compact. The attempt was made by agents. No learner took part, no mathematician read it, and no Lean was compiled.

The point of the attempt is its failures. Its product is section 5: every decision that could not be made, written as a question, with the research fields that might answer it. Section 3 is the design that was attempted, carried from the library record to a lesson, to practice, to measurement and to review for one learner. Section 4 gives the findings. Section 6 gives a verdict on each hypothesis of the vision statement. Section 7 prints the objections of the second agents who attacked the report, with the answers.

Nothing in section 3 is a recommendation. Where the design needed a choice that nobody could justify, the choice is marked "assumed" with the number of the question it leaves open.

### 1.2 Labels

- **H1–H27** are the hypotheses of the vision statement (`docs/vision/vision-statement.md`), by its numbers.
- **P1–P9** are the nine proposals that the vision statement lists as not yet ruled on, in its order: P1 no points, streaks or leaderboards; P2 the profile is drawn from ordinary work after the entrance examination; P3 AI is spent when a unit is made, not when a learner acts; P4 three visible content states; P5 a unit is one thing of exactly one kind, with explanations, worked examples and exercises attached and the lesson computed; P6 every connection carries a reason that can be checked, and the library can say "no connection is known"; P7 estimated hours choose routes and judge the library, and stay out of the daily view; P8 alternative formalised proofs live in Archē's own Lean project; P9 gaps on learners' routes set the build order.
- **A–P** are the research fields of the vision statement, by its letters.
- **Q1, Q2, …** are the questions of section 5.
- **D1–D6** are the six designers of section 3, each an agent working blind to the others: D1 units, D2 routes, D3 measurement, D4 technique, D5 making, D6 explanations.

### 1.3 How evidence is graded

Each claim that a sceptical reader might question carries a tag.

For mathematics:

- `[M-formal: Name]`: stated or proved in the pinned Mathlib under that name. The source was read at the pinned commit; nothing was compiled.
- `[M-text: Author]`: found in a textbook or reference. Section 8 says how much of it was read.
- `[M-here]`: proved in this session. Section 7 says which of these a second agent attacked.
- `[M-unverified]`: carried at second hand.

For everything else, by kind of evidence:

- `[C]` controlled study, `[O]` observation, `[T]` expert testimony, `[I]` this report's own inference or a design assumption. With `[C]` and `[O]` the tag says who was studied: school pupils, undergraduates or mathematicians.
- `[assumed, not read; field X]`: a claim about how people learn that the design leaned on from memory. None of these is a finding. Each is listed in section 8.5 for the report on field X to test.

Almost everything in sections 3 to 6 is grade `[I]`: the inference of agents from one worked case. The mathematics of section 2 is the part that stands on firmer ground.

Section 8 uses five words for what was read: "read in full", "read in part", "abstract only", "secondary summary only", "not read".

### 1.4 Names made up here

The labels of the proofs (A, A′, B0, B1, B2, C), the labels of the statements, the names of the moves inside the proofs, and the name of the technique ("local to uniform by a finite subcover") were made up in this session. No source read gives the technique a standard name.

### 1.5 Numbers

The designers had to invent figures to make their designs run: minutes of study, token costs, confidence values, counts of units in a full library. They are seeds, not findings, and this report does not print them as results. Where a number appears it is either a count of something in this report (units, questions, items, sources) or is marked "seed guess".

## 2. The mathematics the design rests on

Every proof named here was written out in the session's notes by one agent and re-derived by another for this section and Appendix A. The tag `[M-here]` means that; "critic-checked" is added where the session's critic also checked the argument, as one designer had written it. Nothing was compiled: statements about the pinned Mathlib come from reading its source. The labels S4 to S10, PL, A, A′, B0, B1, B2 and C were invented in this session.

### 2.1 The statements

Conventions. A space is a topological space; no separation axiom is assumed. Compact means that every open cover has a finite subcover; it does not include Hausdorff. The empty space is a space and is compact. A subset K ⊆ X is compact if every family of open subsets of X that covers K has a finite subfamily that covers K. A subset of X × Y is open if around each of its points it contains an open rectangle U × V. A closed map sends closed sets to closed sets and is not assumed continuous. Three of these are choices nobody could justify: compactness by covers (assumed; Q02), the product topology by rectangles (assumed; Q150), and the space form with two factors as the head statement (assumed; Q03).

| Label | Name | Statement |
|---|---|---|
| S4, space form | two-factor theorem | If X and Y are compact spaces, then X × Y is compact. |
| S4, subset form | two-factor theorem | If K ⊆ X and L ⊆ Y are compact subsets of spaces X and Y, then K × L is a compact subset of X × Y. |
| S5 | n-factor theorem | For every integer n ≥ 0 and all compact spaces X₁, …, Xₙ, the space X₁ × ⋯ × Xₙ of n-tuples is compact. For n = 0 it is a one-point space. |
| S6 | tube lemma, point form | Let Y be a compact space, X a space, x₀ ∈ X, and N ⊆ X × Y open with {x₀} × Y ⊆ N. Then some open U ∋ x₀ has U × Y ⊆ N. |
| S7 | generalised tube lemma | Let A ⊆ X and B ⊆ Y be compact subsets and N ⊆ X × Y open with A × B ⊆ N. Then there are open U ⊇ A and V ⊇ B with U × V ⊆ N. |
| S8 | closed projection | If Y is a compact space, then π_X : X × Y → X is a closed map for every space X. |
| S9 | converse (Kuratowski–Mrówka) | If π_T : T × Y → T is a closed map for every space T, then Y is compact. |
| PL | preimage lemma | Let f : E → B be a closed map, not assumed continuous, whose fibres f⁻¹({b}) are all compact subsets of E. Then f⁻¹(K) is a compact subset of E for every compact subset K ⊆ B. |
| S10 | proper map | f : X → Y is proper if it is continuous and f × id_Z : X × Z → Y × Z is a closed map for every space Z. |

S4 (space form), S5, S6, S8, S9 and PL are proved in Appendix A `[M-here]`. S6 is the case A = {x₀}, B = Y of S7, which no proof below uses `[M-formal: generalized_tube_lemma]`. The two forms of S4 are equivalent given two standard facts not proved in this report: a subset is compact exactly when it is a compact space in the subspace topology, and the subspace topology on K × L is the product of the subspace topologies. S7 is sometimes called Wallace's theorem (Wikipedia; primary source not read; Mathlib does not use the name); S8 is credited to Kuratowski (1931) and S9 to Mrówka (1959) by papers that cite them, neither read.

"Proper map" has at least three inequivalent meanings in the sources read. S10 fixes the first (assumed; Q10).

- (a) S10. For continuous f it is equivalent to "closed, with compact fibres" `[M-text: Stacks project, Theorem 5.17.5]` `[M-formal: isProperMap_iff_isClosedMap_and_compact_fibers]`. The Stacks project and Mathlib call it Bourbaki's definition; Bourbaki was not read.
- (b) f is continuous and f⁻¹(K) is compact for every compact K. This is strictly weaker. Meaning (a) gives (b), by the equivalence just cited and PL. For an uncountable set X with a point p, the identity from discrete X to X with open sets "those that miss p or have countable complement" satisfies (b) and is not closed `[M-here; example from the nLab page "proper map"]`.
- (c) Meaning (a) (for continuous f, "universally closed") and separated: the diagonal X → X ×_Y X is a closed map. This is the Stacks project's "proper" for topological spaces; for schemes "of finite type" is added `[M-text: Stacks project, Definitions 5.17.2 and 5.4.1]`. This is strictly stronger: a compact space that is not Hausdorff maps to a point properly in sense (a) and not in sense (c) `[M-here]`.

Under (b), "π_X is proper" says that K × Y is compact for every compact K ⊆ X. That contains the theorem, so a proof of S4 "by proper maps" is circular under (b) `[M-here]`.

### 2.2 Three proofs and what each needs

Throughout, X and Y are compact, 𝒲 is an open cover of X × Y, and a subset of X × Y is *finitely covered* if finitely many members of 𝒲 cover it.

**Proof A (open covers and the tube lemma).**

1. For each x the slice inclusion y ↦ (x, y) is continuous, so the sections {y : (x, y) ∈ W} of the members W of 𝒲 are open in Y.
2. They cover Y, so each slice {x} × Y is finitely covered (compactness of Y).
3. The union N of those members is open and contains the slice. S6 gives an open U ∋ x with U × Y ⊆ N (compactness of Y again, inside S6).
4. Let 𝒪 be the set of all open U ⊆ X such that U × Y is finitely covered. By step 3 it covers X.
5. Finitely many U₁, …, U_m ∈ 𝒪 cover X (compactness of X).
6. X × Y is the union of the finitely many finitely covered sets Uⱼ × Y.

**Variant A′ (the lemma inlined).** Steps 1 to 3 become the proof of S6 run on "finitely covered" in place of "inside N". For fixed x, the open V ⊆ Y such that some open U ∋ x has U × V finitely covered form a cover of Y, since a rectangle inside one member of 𝒲 is finitely covered. Finitely many cover Y, and the intersection U of their partners has U × Y finitely covered. No lemma is cited, and the compactness of Y is used once for each point, not twice.

**Proof B (closed projections).**

- B0 is S8 proved directly. For C closed and x₀ ∉ π_X(C), the open V ⊆ Y such that some open U ∋ x₀ has U × V disjoint from C form a cover of Y. Finitely many suffice, and the intersection of their partners is an open set around x₀ that misses π_X(C).
- B1 goes through PL: (1) π_X is closed, by B0; (2) each fibre {x} × Y is a compact subset; (3) by PL, π_X⁻¹(X) = X × Y is compact. In PL, the fibre over b ∈ K lies in the union W of finitely many members of a given cover; V = B ∖ f(E ∖ W) is open, contains b, and has f⁻¹(V) ⊆ W; finitely many such V cover K.
- B2 goes through the converse: (1) for any space Z, the projection Z × (X × Y) → Z is a re-bracketing homeomorphism onto (Z × X) × Y followed by the projections to Z × X and to Z; (2) both projections are closed by B0, with fibres Y and X; (3) so Z × (X × Y) → Z is closed for every Z; (4) by S9, X × Y is compact. The proof of S9 turns a cover with no finite subcover into a test space T, the set Y with one point added, and a closed subset of T × Y whose projection is not closed.

**Proof C (ultrafilters).**

1. Let 𝒰 be any ultrafilter on the set X × Y.
2. Its images under π_X and π_Y are ultrafilters (lemma C1).
3. They converge, to some x and some y, because X and Y are compact (lemma C2).
4. So 𝒰 converges to (x, y): an open set around (x, y) contains some U × V = π_X⁻¹(U) ∩ π_Y⁻¹(V) (lemma C4).
5. Every ultrafilter on X × Y converges, so X × Y is compact (lemma C3).

| Proof | Idea | Definitions needed | Results cited | Logical principle | What it proves |
|---|---|---|---|---|---|
| A | fibre, then base: thicken each finitely covered slice to a tube; finitely many tubes cover | topology; continuous map; product topology by rectangles; compact space by covers | S6; continuity of the slice inclusion; rectangle identities; a finite union of finite sets is finite | none; direct | space form; the subset form by the same steps |
| A′ | as A | as A, without continuous map | as A without S6 and the slice inclusion | none; direct | as A |
| B1 | a closed map with compact fibres pulls compact sets back to compact sets | as A, and closed set, closed map, compact subset, image and preimage | S8 (B0), PL, compactness of slices | none; complements | space form; also K × Y for compact K ⊆ X |
| B2 | compactness is closedness of all projections, and closed maps compose | as A (continuous map only for the re-bracketing homeomorphism), and closed set, closed map, closure, the axioms of a topology (for the test space), a product of three spaces | S8 for arbitrary base spaces, twice; S9; re-bracketing homeomorphism | none; S9 by contradiction | space form only |
| C | every ultrafilter converges; convergence in a product is coordinatewise | filter, ultrafilter, image of a filter, convergence of a filter; product topology; compact space by covers | C1, C2, C3, C4 | ultrafilter lemma | space form; the subset form by the same steps `[M-formal: IsCompact.prod]` |

Choice. A, A′, B1 and B2 can be written with no arbitrary choice, and Appendix A writes them so `[M-here]`. The phrase "for each x choose a tube U_x" is avoided: no function x ↦ U_x is ever formed. The text defines 𝒪 as the set of *all* open sets with a property, proves that it covers X, lets compactness return finitely many members, and picks witnesses for those only. Finitely many picks need no choice principle.

Proof C uses the ultrafilter lemma (every proper filter is contained in an ultrafilter) at exactly one place: lemma C3, "every ultrafilter converges ⇒ compact", applied once, to X × Y, in step 5. Steps 1 to 4 and lemma C2 make no choice `[M-here]`. So C spends a principle that the theorem does not need. The lemma is unprovable in ZF (set theory without choice) and strictly weaker than the axiom of choice; C3 for all spaces is equivalent to it over ZF `[M-text: Herrlich 1997]`; the consistency proofs were not read. Whether a principle is a prerequisite is open (Q09).

### 2.3 The tube lemma and the closed projection are one statement

For spaces X and Y write Tube(X, Y) for the statement: every x₀ ∈ X and every open N ⊆ X × Y with {x₀} × Y ⊆ N admit an open U ∋ x₀ with U × Y ⊆ N. Write Proj(X, Y) for the statement: π_X : X × Y → X is a closed map.

**Proposition 2.3** (Proposition 5.1 in the session's notes; PlanetMath states and proves it in this form). For every pair of spaces X and Y, with no hypothesis on either, Tube(X, Y) holds if and only if Proj(X, Y) holds.

Proof. For S ⊆ X × Y let F(S) = {x ∈ X : {x} × Y ⊆ S}, the set of points whose whole fibre lies in S.

1. For every C ⊆ X × Y we have X ∖ π_X(C) = F((X × Y) ∖ C). Indeed x ∉ π_X(C) ⇔ no y has (x, y) ∈ C ⇔ {x} × Y ⊆ (X × Y) ∖ C.
2. For U ⊆ X and N ⊆ X × Y we have U × Y ⊆ N ⇔ U ⊆ F(N). So Tube(X, Y) says: for every open N, every point x₀ of F(N) has an open U with x₀ ∈ U ⊆ F(N). That is: F(N) is open for every open N.
3. Proj(X, Y) says that X ∖ π_X(C) is open for every closed C. By step 1, and because C ↦ (X × Y) ∖ C is a bijection from the closed sets onto the open sets, this also says: F(N) is open for every open N. ∎ `[M-here; critic-checked]` `[M-text: PlanetMath]`

The proof uses no compactness and holds for each pair separately; if X is discrete, both statements hold for every Y. So for a fixed space Y: Y is compact ⇔ Tube(X, Y) for every X ⇔ Proj(X, Y) for every X. The middle equivalence is the proposition; the compactness sits in the outer implications, S6 and S9. S6 and S8 are one statement read through complements. The nLab page "tube lemma" calls these forms, each with its compactness hypothesis, "virtually tautologically equivalent", assuming excluded middle for the closed form `[M-text: nLab]`. Whether such a translation "adds nothing" is undecided (Q151).

### 2.4 Which proofs are the same

No agreed test says when two proofs are the same. The session's notes used four tests of their own `[I]`. (1) Translation: each step of one proof becomes a step of the other by unfolding definitions, taking complements or renaming, with no new mathematical input. (2) Dependencies: after that, the two rest on the same prior results and principles. (3) Use of hypotheses: each is used equally often, at corresponding places. (4) Reach: the two extend to the same further statements at the same cost.

| Pair | Translation | Dependencies | Hypotheses | Reach | Verdict |
|---|---|---|---|---|---|
| A, B1 | holds | holds, by Proposition 2.3 | holds | nearly | one idea, two packagings |
| A, B2 | fails: S9 has no counterpart in A | fails: S9, re-bracketing | fails: B0 is used twice, over arbitrary bases | fails: B2 composes | one key lemma, two architectures |
| A, C | fails | fails: ultrafilter lemma | fails: C is symmetric in X and Y | fails: C needs no induction | different |

For A against B1, read PL with f = π_X and K = X. Covering the fibre by finitely many members with union W is steps 1 and 2 of A. The set V = X ∖ π_X((X × Y) ∖ W) is F(W) in the notation of section 2.3, the largest set U with U × Y ⊆ W. That it is open is B0, which is S6 by Proposition 2.3. So this is step 3 of A, with "the largest tube" for "some tube". The rest of PL is steps 4 to 6 of A `[M-here]`.

Three cautions. The tests are this session's own, and field D was not surveyed. The verdict "B1 is A step for step" rests on one author's translation, re-checked once by one designer (D1) and re-derived here; the critic's list of checked arguments does not name it. And read strictly, test 3 separates A from its own variant A′ (the compactness of Y twice for each point, against once), so the tests do not say what a variant is `[I]` (Q12, Q13).

### 2.5 From two factors to n

The n-fold product is the set of n-tuples; a subset is open if around each of its points it contains a box U₁ × ⋯ × Uₙ of open sets. Let P(n) say that every product of n compact spaces is compact.

- P(0): the product is a one-point space, and a cover of it has the whole space as a member.
- P(n−1) ⇒ P(n) for n ≥ 1: X′ = X₁ × ⋯ × Xₙ₋₁ is compact by P(n−1); X′ × Xₙ is compact by S4; the map φ : X′ × Xₙ → X₁ × ⋯ × Xₙ that appends the last coordinate is continuous and onto; a continuous image of a compact space is compact.

So the induction needs four things `[M-here]`: the n-fold product defined, including n = 0; the map φ, for which a continuous surjection is enough (φ is a homeomorphism, and that is not used); "a continuous image of a compact space is compact"; and S4 for arbitrary compact spaces, since X′ is not one of the given factors. The case n = 1 is the step from P(0), with S4 applied to a one-point space and X₁. If the finite product is defined instead as an iterated product of two, S5 needs no φ, and φ returns when ℝⁿ, a set of n-tuples, is to be a product (Q150).

Proof C needs no induction: take the images of the ultrafilter under the n projections, take n limits, and use that a box is an intersection of n preimages `[M-here]`. A and B1 reach n factors only by repetition. B2 moves the induction into "a composite of n closed maps is closed", with re-bracketing maps still needed.

### 2.6 What the pinned Mathlib holds

Paths are under `Mathlib/Topology/`; numbers are lines at the pinned commit; after its first mention a file is named by its last component. Each row was confirmed by opening the file `[M-formal: the declaration named in the row]`.

| Taught statement | Mathlib declaration | Relation | How Mathlib proves it |
|---|---|---|---|
| Compact, by open covers (definition) | `IsCompact`, `CompactSpace` (`Defs/Filter.lean` 294, 301) | different notion: every proper filter containing s has a cluster point in s; a property of a subset of an ambient space | it is a definition |
| The same, as a theorem | `isCompact_iff_finite_subcover` (`Compactness/Compact.lean` 387) | same as the cover definition of a compact subset; the index type lies in the universe of X | ⇒ `IsCompact.elim_finite_subcover` (208), from `elim_directed_cover` (188), from `induction_on`; ⇐ `isCompact_of_finite_subcover` (359), by contraposition with `choose`. No ultrafilter is named |
| Product topology, by open rectangles (definition) | `instTopologicalSpaceProd` (`Constructions/SumProd.lean` 51) | different notion: the infimum of the topologies induced by the two projections | it is a definition; the description by rectangles is the theorem `isOpen_prod_iff` (445) |
| Compact ⇔ every ultrafilter converges (C2 with C3) | `isCompact_iff_ultrafilter_le_nhds` (137) | same, in subset form | by `Filter.forall_neBot_le_iff`, which rests on the ultrafilter lemma `Ultrafilter.exists_le`. Those two are in `Mathlib/Order/Filter/Ultrafilter/Defs.lean`, not among the saved files; read in the session's checkout of the same commit |
| S4, subset form | `IsCompact.prod` (1073) | same | proof C in nine source lines holding eight tactic calls: rewrite by `isCompact_iff_ultrafilter_le_nhds'`, map the ultrafilter along both projections, finish with `nhds_prod_eq` and `le_inf` |
| S4, space form | unnamed instance `CompactSpace (X × Y)` (1098) | same | `isCompact_univ.prod isCompact_univ` |
| S5 | no induction from two factors. `isCompact_pi_infinite` (1163), `isCompact_univ_pi` (1174), `Pi.compactSpace` (1177) | stronger: the product theorem for an arbitrary index type; the product is a space of functions, not of tuples | proof C with one image per coordinate and `choose` to pick the limits |
| S6 | no declaration of this shape. Nearest: `IsCompact.eventually_forall_of_forall_eventually` (461) | different formulation ("for all x near x₀"), from which S6 follows | from `IsCompact.prod_nhdsSet_eq_biSup` (417), which rests on `induction_on` |
| S7 | `generalized_tube_lemma` (748) | same as S7; stronger than S6 | `IsCompact.nhdsSet_prod_eq` (707), from `nhdsSet_prod_eq_biSup` (412), from `mem_nhdsSet_prod_of_forall` (402), from `induction_on`. No finite subcover appears and no ultrafilter is named |
| S8 | `isClosedMap_fst_of_compactSpace` (`Maps/Proper/Basic.lean` 332), `isClosedMap_snd_of_compactSpace` (337) | same | a proper map is closed; `isProperMap_fst_of_compactSpace` (322) is a homeomorphism composed with `isProperMap_id.prodMap (isProperMap_const ())`; `IsProperMap.prodMap` (162) is proof C for maps. Not derived from the tube lemma. A relation form of S8, `IsClosed.relPreimage_of_isCompact` (`UniformSpace/Compact.lean` 199; not among the saved files, read in the checkout), is derived from the "near x₀" form of the tube lemma |
| S9 | no single declaration. `isProperMap_iff_universally_closed` (`Maps/Proper/UniversallyClosed.lean` 98) with `isProperMap_const_iff` (`Basic.lean` 306) | different formulation: stated for maps, needs a bridge, and test spaces lie in the universe of X | one test space, the ultrafilters on X (`isProperMap_iff_isClosedMap_ultrafilter`, 70), and the closure of the set of pairs (x, principal ultrafilter at x) |
| PL | `IsProperMap.isCompact_preimage` (`Basic.lean` 210) | weaker: its hypothesis `IsProperMap` includes continuity | ultrafilters, through `isCompact_iff_ultrafilter_le_nhds` |
| Proper map, meaning (a) | `IsProperMap` (`Basic.lean` 77); `isProperMap_iff_isClosedMap_and_compact_fibers` (225); `isProperMap_iff_universally_closed` | the definition is a fourth, equivalent formulation: continuous, and every cluster point of the image of a filter is the image of a cluster point. Meaning (b) is proved equivalent only for a Hausdorff, compactly coherent codomain: `isProperMap_iff_isCompact_preimage` (`Maps/Proper/CompactlyGenerated.lean` 29) | (225): ⇒ by `isCompact_preimage`; ⇐ by filters and closures, with no ultrafilter named |
| The technique as a checklist: a property that holds of ∅, passes to subsets, survives the union of two sets and holds near each point of a compact set holds of the set | `IsCompact.induction_on` (`Compact.lean` 77) | no taught statement matches it; it is equivalent to compactness `[M-here]` | from the filter definition: `Filter.comk`, then `compl_mem_sets_of_nhdsWithin` (65) and `compl_mem_sets` (57) |
| The technique in its plainest form: a neighbourhood given at each point of a compact set; finitely many of them cover | `IsCompact.elim_nhds_subcover` (237) | same | from `elim_finite_subcover` applied to interiors, through two intermediate lemmas |

Three things follow. Mathlib's order is the reverse of a textbook's: the filter definition, then `induction_on`, then finite subcovers. None of A, B1 and B2 is in the pinned Mathlib as a proof of the product theorem: a search of the pinned tree by the session's gatherer, repeated in part here, finds one theorem and one instance, and the instance is a corollary of the theorem; a proof under an unrelated name would escape the search. And Mathlib reaches S8, as stated here, by the argument of proof C, not by tubes.

### 2.7 What the retired nodes claimed, set against this

The retired node for the theorem offered two routes, the tube lemma and universal closedness, and one anchor, `IsCompact.prod`, which Mathlib proves by neither. The retired tube-lemma node stated S6 and was anchored to `generalized_tube_lemma`, which is S7: a stronger statement, proved with no finite subcover in sight. The lesson note of the third node said that proving the projection closed "is a tube-lemma argument in disguise". That is right for B0, by Proposition 2.3, and for B1; it is not right for B2, the route the node offered ("a composite of proper maps"), whose last step is S9, which the node asked the learner only to state. Last, the 27 November record called the Lebesgue number lemma and uniform continuity the second and third contexts of the technique in the tube lemma; the retired nodes prove uniform continuity "by contradiction with subsequences", and they meet the Lebesgue number lemma only inside a proof that starts from sequential compactness, where a finite subcover is the thing to be proved `[I]`.

## 3. The attempted design, end to end

This section carries one cut of the library, and one learner, from the library's record to a lesson, to practice, to measurement and to review. It answers the ticket's list in this order:

- the statements, proofs, techniques and examples involved, in 3.1;
- how they connect, in 3.2;
- what a learner must know to read each, in 3.3;
- explanations and worked examples, in 3.4;
- exercise types, in 3.5;
- how understanding of the theorem and of its techniques would be measured, in 3.6;
- the technique as a unit of its own, and the regress, in 3.7;
- routes, unlocking and one sitting, in 3.8;
- how the library is made, checked and kept, in 3.9;
- examples and near neighbours, in 3.10.

Six designers first worked blind to one another, one on each part. Their designs did not fit together: they cut the ground into different units, and assumed different answers to the same questions. For this report one cut and one learner were therefore fixed (3.1), together with 23 assumptions of the run (R1 to R23 at the end of 3.3). The other subsections redo the designers' work on that cut.

Each assumption is marked with the number of the question in section 5 that it leaves open. None of them is a recommendation. Each subsection ends with "where it failed".

### 3.1 One cut, carried from end to end

For this run a unit is one definition, theorem, proof, technique or example that can be stated in full without pointing inside another unit, carries one "to read it you must know" list, and is cited by some other unit apart from its siblings (designer D1's rule; assumed; Q01, Q04). Each citable formulation is its own unit and a bridge between two is a theorem; the two-factor space form heads the theorem and the subset form is left outside the cut (assumed; Q01, Q03). To stay near forty units the cut folds: four definitions are bundles, one holds two consequences, two theorems each state two facts, and ten lemmas hold their proof inside the statement unit; each fold breaks the rule and is marked in the kind column (assumed; Q04, Q06). A need that is not a unit is written in words, as background or as "outside the cut", with no identifier (Q153); identifiers carry a kind prefix (assumed; Q11).

The proof labels A, A′, B1, B2 and C and the technique's name were invented in this session. A slice is a set {x} × Y; a tube around it is a set U × Y with U open and x ∈ U; the tube property says that every open set containing a slice contains a tube around it. A proof's list holds what its own steps cite and silently includes its statement.

| id | kind | what it is | to read it you must know |
|---|---|---|---|
| def-topological-space | definition (bundle) | A topology on a set: open sets, closed sets, closure; finite intersections stay open. | background: sets |
| def-continuous-map | definition (bundle) | Continuous map: preimages of open sets are open. Homeomorphism. | def-topological-space |
| def-compact | definition (bundle) | Compact space, compact subset: every open cover has a finite subcover. | def-topological-space |
| def-product-2 | definition | Product topology on X × Y: unions of open rectangles U × V. | def-topological-space |
| def-product-n | definition | Product of n ≥ 0 spaces: n-tuples; open sets are unions of open boxes. | def-topological-space |
| def-closed-map | definition (holds two consequences) | Closed map: images of closed sets are closed; continuity is not assumed. | def-topological-space. The two consequences: a composite of closed maps is closed; a homeomorphism is closed (this one needs def-continuous-map) |
| def-proper-map | definition (ruling assumed; Q10) | Proper map: continuous, and f × id_Z is closed for every space Z. | def-continuous-map, def-closed-map, def-product-2. No unit of the cut cites it |
| def-filter | definition (bundle) | Filter on a set; proper filter; pushforward along a function; convergence to a point. | background: sets; def-topological-space for convergence |
| def-ultrafilter | definition | Ultrafilter: a proper filter containing every subset or its complement. | def-filter |
| def-sequentially-compact | definition | Sequentially compact space: every sequence has a convergent subsequence. | def-topological-space; background: sequences |
| thm-product-2 | theorem | If X and Y are compact spaces, then X × Y is compact. | def-compact, def-product-2 |
| thm-product-n | theorem | For every n ≥ 0, a product of n compact spaces is compact. | def-compact, def-product-n |
| thm-tube | theorem (point form) | Tube lemma: with Y compact, an open set containing a slice contains a tube. | def-compact, def-product-2 |
| thm-closed-projection | theorem + proof | For compact Y, every projection X × Y → X is closed. | def-compact, def-product-2, def-closed-map. Folded proof cites thm-tube and thm-tube-iff-closed-projection |
| thm-tube-iff-closed-projection | theorem + proof | Bridge: for any X and Y, tube property ⇔ π_X is a closed map. | def-product-2, def-closed-map. Folded proof: complements only, no compactness |
| thm-preimage | theorem + proof | A closed map with compact fibres has compact preimages of compact subsets. | def-closed-map, def-compact |
| thm-converse-km | theorem | Kuratowski–Mrówka converse: if every T × Y → T is closed, Y is compact. | def-compact, def-product-2, def-closed-map. The maps are the projections; T runs over all spaces |
| thm-rebracketing | theorem + proof (two facts) | Re-bracketing maps of finite products (add a factor; shift brackets) are homeomorphisms. | def-product-n, def-product-2, def-continuous-map. The two maps: (X₁ × ⋯ × Xₙ₋₁) × Xₙ → X₁ × ⋯ × Xₙ and Z × (X × Y) → (Z × X) × Y |
| thm-slice-continuous | theorem + proof | Slice inclusions y ↦ (x, y) of Y into X × Y are continuous. | def-product-2, def-continuous-map |
| thm-continuous-image | theorem + proof | A continuous image of a compact subset is a compact subset. | def-continuous-map, def-compact |
| thm-compact-iff-ultrafilters | theorem + proof | A space is compact exactly when every ultrafilter on it converges. | def-compact, def-ultrafilter, def-filter. The folded proof of "if" assumes prin-ultrafilter-lemma |
| thm-ultrafilter-coordinates | theorem + proof (two facts) | Pushforwards of ultrafilters are ultrafilters; a filter converges if both its coordinate pushforwards do. | def-ultrafilter, def-filter, def-product-2 |
| prin-ultrafilter-lemma | principle (assumed; Q09) | Every proper filter on a set is contained in an ultrafilter. | def-filter, def-ultrafilter |
| thm-seq-product-2 | theorem + proof | A product of two sequentially compact spaces is sequentially compact. | def-sequentially-compact, def-product-2 |
| thm-closed-box | theorem | Every closed box in ℝⁿ is a compact subset. | def-compact; background: ℝⁿ as a metric space |
| thm-heine-borel | theorem + proof | In ℝⁿ a subset is compact exactly when it is closed and bounded. | def-compact; background: ℝⁿ as a metric space. Folded proof: "if" cites thm-closed-box and, outside the cut, "a closed subset of a compact space is compact"; "only if" needs, outside the cut, "a compact subset of a metric space is closed and bounded" |
| pf-tube | proof | Proof of thm-tube: finitely many rectangles inside N cover the slice; intersect their bases. | cites def-product-2, def-compact, def-topological-space |
| pf-converse-km | proof | Proves thm-converse-km: test space Y ∪ {∞} built from a cover; the diagonal's closure. | cites def-topological-space (a topology is checked; closure), def-product-2, def-compact (the goal); cites no theorem |
| pf-product-2-a | proof | Proof A: finitely cover each slice, widen to a tube by thm-tube, cover X. | cites thm-slice-continuous, thm-tube, def-compact |
| pf-product-2-a-inline | proof | Proof A′: tube argument inlined on the cover itself; no continuity, no separate lemma. | cites def-product-2, def-compact, def-topological-space |
| pf-product-2-b1 | proof | Proof B1: thm-preimage applied to the closed projection X × Y → X. | cites thm-closed-projection, thm-preimage, thm-slice-continuous, thm-continuous-image, def-compact (a space is a compact subset of itself) |
| pf-product-2-b2 | proof | Proof B2: compose two closed projections over any base Z; finish by thm-converse-km. | cites thm-closed-projection, thm-converse-km, thm-rebracketing (the shift of brackets), def-closed-map (both consequences) |
| pf-product-2-c | proof | Proof C: push an ultrafilter to each factor, take limits, combine. | cites thm-ultrafilter-coordinates, thm-compact-iff-ultrafilters; assumes prin-ultrafilter-lemma |
| pf-product-n-induction | proof | Induction on n from the one-point space (n = 0), by thm-product-2 and re-bracketing. | cites def-product-n, def-compact (for n = 0), thm-product-2 (for arbitrary compact spaces), thm-rebracketing (only: adding a factor is continuous and onto), thm-continuous-image; background: induction. The case n = 1 comes from the step |
| pf-closed-box-product | proof | Box as continuous image of a product of intervals; passes through thm-product-n. | cites thm-product-n, thm-continuous-image, def-product-n; outside the cut: the subspace topology, "[a, b] is compact", "the Euclidean topology of ℝⁿ is the product topology" |
| pf-closed-box-subdivision | proof | Halve the box repeatedly, by contradiction; does not pass through the theorem. | cites def-compact; background: nested intervals, ℝⁿ as a metric space |
| pf-closed-box-sequences | proof | Bolzano–Weierstrass, then the metric equivalence; does not pass through the theorem for compactness. Its background hides thm-seq-product-2: Bolzano–Weierstrass in ℝⁿ applies it n − 1 times, a subsequence taken once per coordinate. | cites def-sequentially-compact; background: the Bolzano–Weierstrass theorem in ℝⁿ; outside the cut: "in a metric space, compact and sequentially compact agree" |
| tq-local-to-uniform | technique | Local to uniform by a finite subcover: finitely many local witnesses, combined. | def-compact; background: the order of quantifiers |
| tq-sequence-contradiction | technique | Suppose no uniform witness; extract a convergent subsequence of counterexamples; contradict at the limit. | def-sequentially-compact; background: sequences in metric spaces |
| ex-unit-square | example | The square [0, 1] × [0, 1] in ℝ². | background: ℝ² (the object only; each use in 3.2 has its own needs) |
| ex-hyperbola | example | The hyperbola xy = 1, a closed subset of ℝ × ℝ. | def-product-2; background: ℝ, continuity of multiplication |
| ex-sorgenfrey-line | example | The Sorgenfrey line: ℝ with the intervals [a, b) as a basis. | def-topological-space; background: ℝ |
| ex-cantor-cube | example | {0, 1}^𝒫(ℕ): the product of continuum many two-point discrete spaces. | outside the cut: the product topology for infinitely many factors |
| ex-finite-times-compact | example | F × K with F finite discrete and K compact (a family). | def-compact, def-product-2 |
| claim-lindelof-product | refuted claim (assumed; Q07) | False: "the product of two Lindelöf spaces is Lindelöf". | def-product-2; outside the cut: the Lindelöf property |
| claim-compact-sequentially-compact | refuted claim (assumed; Q07) | False: "every compact space is sequentially compact". | def-compact, def-sequentially-compact |

The cut has 46 units. Their mathematics is from the gathering notes, each proof checked by its one author [M-here]; the completeness critic re-checked the bridge, the preimage lemma, the converse and the ultrafilter equivalence [M-here, second agent]. The lists of needs were rebuilt here from those proofs and checked by no second agent (Q125). The pinned Mathlib states the subset form and proves it as in proof C [M-formal: IsCompact.prod].

**Background the cut does not hold.** Beneath the cut lies a layer with no units (assumed; Q05): logic; sets, functions and the identities for rectangles; finite sets and induction; the real numbers; real sequences; metric spaces, ℝⁿ among them; and, for this learner, sequential compactness of metric spaces and the Bolzano–Weierstrass theorem in ℝⁿ. Proofs cite it in words, so nothing in it can be checked, taught or recorded. Four of its notions are metric cases of units in the cut, and nothing says what the special case gives towards the general one (Q115). Eight further needs are units a library would hold and this cut does not (Q153).

**Where the cut failed.**

- *The rule and its breaches.* Designer D1 applied it and reached 83 units. This cut reaches 46 by folding, and a fold hides or invents a need: with def-compact one unit, the table cannot show that B1 alone needs compact subsets; with thm-rebracketing one unit, B2 seems to need def-product-n (Q04, Q06).
- *Boundaries follow the proofs chosen.* thm-slice-continuous is a unit because proof A takes the slice by continuity; written through a homeomorphism of {x} × Y with Y, the unit would be another lemma (Q11).
- *Four counts.* 83, 40, 38 and 40 differ because a lemma and its proof are two units for D1 and one for D2; because the floor of general topology is inside D2's cut, outside D5's and absent from D3's; and because proofs, neighbours and techniques (five, one, seven and three units) were admitted by eye (Q122, Q18).
- *Boundary by eye (Q110).* The lower edge sits where this learner's holdings end; another learner would move it.
- *Cycles (Q111).* The bridge gives thm-closed-projection from thm-tube and the reverse; thm-heine-borel rests on thm-closed-box, one of whose proofs passes through the theorem. Nothing says which derivations count.
- *Generality (Q115).* The learner holds open sets, continuity, products and sequential compactness for metric spaces; the cut holds each once, for all spaces.
- *Kinds.* A false statement (Q07) and a logical principle (Q09) needed kinds H4 lacks; a theorem with one hypothesis dropped got no unit.
- *Examples (Q08).* ex-unit-square needs nothing as a set and "[0, 1] is compact" as an instance of thm-product-2; ex-cantor-cube cannot be read inside the cut.
- *"Proper" (Q10).* No unit cites def-proper-map: B2 is stored without the word. With it, the argument is B2 under the ruling used, B1 under "closed with compact fibres", and circular under "preimages of compact sets are compact".
- *Formulation against statement (Q01, Q02, Q03).* thm-tube and thm-closed-projection are two units for one condition. Covers head compactness and rectangles the product topology; the pinned Mathlib defines both otherwise (source read, not compiled) and anchors the subset form.

### 3.2 How the units connect

Ten types are used. "Cites" and "tells apart" come from H1, "proves" from H5, "uses technique" from H3. The other six are provided by neither H1 nor P6 and are marked.

| from | type | to | reason that can be checked |
|---|---|---|---|
| pf-tube | proves | thm-tube | Its last line is U × Y ⊆ N; compactness of Y is used once, to take finitely many sets. |
| pf-product-2-a | cites | thm-slice-continuous | First step: pulls the cover 𝒲 back along y ↦ (x, y) to an open cover of Y. |
| pf-product-2-a | cites | thm-tube | Third step: applied at x to N = W_x, the open set covering the slice {x} × Y. |
| pf-product-2-a-inline | variant of (assumed; Q34) | pf-product-2-a | The first three steps become one cover of Y by sets V with some U × V finitely covered. |
| pf-product-2-b1 | variant of (assumed; Q34) | pf-product-2-a | Dictionary: the largest U with U × Y ⊆ W_x is X ∖ π_X((X × Y) ∖ W_x), open by thm-closed-projection. |
| pf-product-2-b1 | cites | thm-preimage | Applied to f = π_X and K = X; each fibre {x} × Y is compact. |
| pf-product-2-b2 | cites | thm-closed-projection | Twice: base Z × X with fibre Y, then base Z with fibre X. |
| pf-product-2-b2 | cites | thm-converse-km | Last step: the projection Z × (X × Y) → Z is closed for every space Z. |
| pf-product-2-b2 | tells apart | pf-product-2-a | One shared lemma, up to the bridge; B2 handles no cover of X × Y and needs the test space. |
| pf-product-2-c | cites | thm-compact-iff-ultrafilters | "Only if" for X and for Y; "if" for X × Y, the one use of prin-ultrafilter-lemma. |
| pf-product-2-c | tells apart | pf-product-2-a | No step translates; C treats X and Y alike and assumes a principle the theorem does not need. |
| thm-tube | same statement by a bridge (assumed; Q34) | thm-closed-projection | thm-tube-iff-closed-projection, applied to each X: complements only, no compactness. |
| thm-product-2 | special case of (assumed; Q34) | thm-product-n | n = 2, reading ordered pairs as 2-tuples. |
| pf-product-n-induction | cites | thm-product-2 | Applied to X₁ × ⋯ × Xₙ₋₁ and Xₙ, so it needs the theorem for arbitrary compact spaces. |
| pf-product-n-induction | cites | thm-rebracketing | Uses only that the map adding a factor is continuous and onto. |
| pf-closed-box-product | cites | thm-product-n | Second step: the product of the n subspaces [aᵢ, bᵢ] is compact. |
| pf-closed-box-sequences | proves | thm-closed-box | Cites neither product theorem for compactness: the box is sequentially compact, hence compact as a metric space. Its background, Bolzano–Weierstrass in ℝⁿ, applies thm-seq-product-2 n − 1 times to closed intervals. |
| thm-closed-box | special case of (assumed; Q34) | thm-heine-borel | A closed box is closed and bounded. |
| pf-tube | uses technique | tq-local-to-uniform | Property U × {y} ⊆ N at each y ∈ Y; witness an open U ∋ x₀; combine ∩; default X. |
| pf-product-2-a | uses technique | tq-local-to-uniform | Last three steps, at each x ∈ X: witness a finite subset of 𝒲 covering a tube; combine ∪; default ∅. |
| thm-preimage | uses technique | tq-local-to-uniform | In its folded proof: witness a finite subset of the cover; combine ∪. |
| tq-local-to-uniform | tells apart | tq-sequence-contradiction | Same goal and local hypothesis; the second needs sequential compactness, argues by contradiction and builds no witness. |
| ex-unit-square | instance of (assumed; Q34) | thm-product-2 | X = Y = [0, 1]; the check needs "[0, 1] is compact", outside the cut. |
| ex-finite-times-compact | instance of (assumed; Q34) | thm-product-2 | Checked without the theorem: F × K is a finite union of compact slices {a} × K. |
| ex-hyperbola | non-instance of (assumed; Q34) | thm-tube | Y = ℝ is not compact; the complement of H contains {0} × ℝ and no tube around it. |
| ex-hyperbola | non-instance of (assumed; Q34) | thm-closed-projection | H is closed and its projection ℝ ∖ {0} is not. |
| ex-sorgenfrey-line | refutes (assumed; Q34) | claim-lindelof-product | The line is Lindelöf; in its square the antidiagonal is closed, discrete and uncountable. |
| ex-cantor-cube | refutes (assumed; Q34) | claim-compact-sequentially-compact | It is compact; the sequence fₙ(A) = 1 if n ∈ A, else 0, has no convergent subsequence. |
| thm-product-2 | tells apart | thm-seq-product-2 | Both true; extracting subsequences proves the second, and the first only where the two properties agree. |
| thm-product-2 | tells apart | claim-lindelof-product | The same sentence with "Lindelöf" for "compact"; false. |

The dictionary between B1 and A is one author's table, re-read once by designer D1 [M-here, single agent]. Both refutations are proved in the gathering notes by one agent [M-here]; the cube's compactness is Tychonoff's theorem for infinitely many factors, not proved here [M-formal: Function.compactSpace].

**Proofs grouped by idea (H6).** The gathering notes state four tests of sameness, all their own: (1) translation: each step of one proof becomes a step of the other by unfolding definitions, complements or renaming; (2) the same prior results and principles; (3) each hypothesis used equally often at corresponding places; (4) the same reach. The run groups by test 1 read loosely, so that a lemma may be inlined and two uses of a hypothesis merged (assumed; Q12): A, A′ and B1 are one idea, B2 a second, C a third. The notes ran the tests on A against B1 (three hold, the fourth nearly), B2 and C (all fail), never on A′. Run here, unchecked [M-here]: A′ fails test 2 (it does not cite thm-slice-continuous) and test 3 (it uses the compactness of Y once at each point, A twice). By key lemma B2 would join the first idea; by formal dependency in the pinned Mathlib it would join C (designer D1's reading; Q13, Q64).

**Where it failed.**

- *A second population (Q33).* Thirty connections on 46 units, and the table is not complete. Each use of an example is one, with its own check and needs. They have text and prerequisites and need a place in the learner's record; "attached" in P5 does not describe them.
- *Types (Q34).* Six of the ten types rest on neither H1 nor P6, and each needs its own form of reason. Reasons point at numbered steps and, for thm-preimage, inside a folded proof (Q06).
- *"Illuminates" (Q35).* No row has this type. The candidate is ex-finite-times-compact against pf-tube: in K × F the tube is a finite intersection and compactness has nothing to do. That it is a special case can be checked; what a learner comes to see by it cannot.
- *"No connection is known" (Q36).* No row. Two of designer D1's three candidates were wrong on inspection and the third lies outside the cut. Between C and A the cut could say only "no translation known", which needs the test of Q12.
- *Near neighbours (Q113).* The refuted claims and thm-seq-product-2 are here because the run's brief named their witnesses. The designers' sets have three, two, twelve and one member; no test says which neighbours exist or when the set is complete.

### 3.3 What a learner must know to read each unit

Lists are closed under what a cited unit itself needs.

| unit | must know to read the statement | must know to read this proof, beyond the statement | logical principle used |
|---|---|---|---|
| thm-product-2 | def-topological-space, def-compact, def-product-2 | — | — |
| pf-product-2-a | — | def-continuous-map, thm-slice-continuous, thm-tube (its proof pf-tube adds nothing) | none |
| pf-product-2-a-inline | — | nothing | none |
| pf-product-2-b1 | — | def-continuous-map, def-closed-map, thm-slice-continuous, thm-continuous-image, thm-preimage, thm-closed-projection and, through its folded proof, thm-tube and thm-tube-iff-closed-projection | none |
| pf-product-2-b2 | — | def-continuous-map, def-closed-map, thm-closed-projection (with thm-tube and thm-tube-iff-closed-projection), thm-converse-km with pf-converse-km, thm-rebracketing and, only because that unit states two facts, def-product-n | none |
| pf-product-2-c | — | def-filter, def-ultrafilter, thm-ultrafilter-coordinates, thm-compact-iff-ultrafilters | prin-ultrafilter-lemma, only through the "if" half of thm-compact-iff-ultrafilters |
| thm-product-n | def-topological-space, def-compact, def-product-n | — | — |
| pf-product-n-induction | — | def-product-2, def-continuous-map, thm-product-2 with one of its proofs, thm-rebracketing, thm-continuous-image | none; induction on n is background |
| thm-tube | def-topological-space, def-compact, def-product-2 | — | — |
| pf-tube | — | nothing | none; only finitely many sets are picked |
| thm-closed-projection | def-topological-space, def-compact, def-product-2, def-closed-map | folded proof: thm-tube with pf-tube, thm-tube-iff-closed-projection | none; the bridge argues by complements |
| thm-converse-km | def-topological-space, def-compact, def-product-2, def-closed-map | — | — |
| pf-converse-km | — | nothing, because closure and the check that a family of sets is a topology lie inside def-topological-space | none; by contradiction |
| thm-closed-box | def-topological-space, def-compact; background: ℝⁿ as a metric space | — | — |
| pf-closed-box-product | — | def-product-n, def-continuous-map, thm-continuous-image, thm-product-n with pf-product-n-induction and what that needs (def-product-2, thm-rebracketing, thm-product-2 with one of its proofs); outside the cut: the subspace topology, "[a, b] is compact", "the Euclidean topology of ℝⁿ is the product topology" | none in its own steps |
| pf-closed-box-subdivision | — | nothing from the cut; background: nested intervals | not examined in the notes |
| pf-closed-box-sequences | — | def-sequentially-compact; background: the Bolzano–Weierstrass theorem in ℝⁿ, which applies thm-seq-product-2 n − 1 times; outside the cut: "in a metric space, compact and sequentially compact agree" | not examined in the notes |

The table bears out H5 on this cut: the five proofs of thm-product-2 have five different lists, and the three proofs of thm-closed-box share no unit beyond its statement. It empties the second clause of H15: pf-product-2-a-inline needs nothing beyond the statement, and so does a proof by contradiction through a "bad point", reconstructed in the notes, found in no source read, and outside the cut. So the theorem unlocks the moment its statement can be read (Q44). "Must know" was taken as in R13: every definition listed is held and every theorem listed has a proof within reach; techniques and principles are not counted (assumed; Q37). The principle prin-ultrafilter-lemma cannot be proved in ZF and is strictly weaker than the axiom of choice [M-text: Herrlich 1997]; the consistency proofs were not read.

### The learner and the assumptions of the run

One learner is carried through the report: designer D2's learner (b), who has come up through analysis. Two snapshots are fixed, since no designer's record covers both; they are fixtures of the run, not design choices.

- **At entry.** Taken as held, with no entries because background has no units: logic, sets, induction, the real numbers, real sequences, metric spaces (open sets, continuity by preimages, the product metric) and the Bolzano–Weierstrass theorem in ℝⁿ. Held in metric form only: def-sequentially-compact and the metric cases of def-topological-space, def-continuous-map and def-product-2 (Q115). No evidence on any other unit. thm-seq-product-2 is within reach for metric spaces and unproved.
- **Missing between this learner and the theorem.** To read the statement: def-topological-space, def-product-2, def-compact. For the first proof (R17), by R13: also def-continuous-map; thm-slice-continuous and thm-tube need only a proof within reach. The run has thm-slice-continuous held beforehand, which is the snapshot's choice and not the rule's; thm-tube and pf-tube are met inside the lesson.
- **On the day of the first lesson.** The four definitions and thm-slice-continuous have the status "held" (R19) for stating and using them, from work four to nine days old (designer D2's sitting starts so). One holding is imported from designer D6's nearby learner and absent from D2's record: "[0, 1] is compact", outside the cut, without which ex-unit-square is no instance of the theorem (assumed; Q41). No other unit has evidence; nothing is on trust.

**Assumptions of the run.**

- R1. One unit per citable formulation; a bridge is a theorem unit; small lemmas keep their proof inside the statement unit (assumed; Q01, Q04).
- R2. Open covers head compactness, open rectangles the product topology; other characterisations are theorems (assumed; Q02).
- R3. thm-product-2 heads the theorem; thm-product-n is a separate unit; the subset form is outside the cut (assumed; Q03).
- R4. Background has no units and is named in words, as are needs outside the cut (assumed; Q05, Q153).
- R5. A false statement is a unit of kind "refuted claim"; a theorem with one hypothesis dropped is only a "non-instance" connection (assumed; Q07).
- R6. An example unit is the object; each use is a connection with its own check and needs (assumed; Q08).
- R7. A logical principle is its own kind, declared on each proof that assumes it: no prerequisite, no debt (assumed; Q09).
- R8. "Proper" means continuous with f × id_Z closed for every space Z; "compact" includes no separation axiom; the empty space is a space (assumed; Q10).
- R9. One proof unit per fixed text: A′ is a unit joined to A by "variant of"; ideas group proofs by the translation test and are not units (assumed; Q13, Q12).
- R10. Two technique units, tq-local-to-uniform and tq-sequence-contradiction; other moves are tags on steps (assumed; Q18).
- R11. Tagged with tq-local-to-uniform: pf-tube; the last three steps of pf-product-2-a; pf-product-2-a-inline, twice; the folded proof of thm-preimage (assumed; Q25).
- R12. The technique is named at the end of the first lesson, after two tagged contexts; before that its steps are shown unnamed (assumed; Q26).
- R13. A statement is readable when every definition it lists is held in the form named. A proof is within reach when its statement is readable, the definitions it cites are held and every theorem it cites has a proof within reach; nothing may be missing (assumed; Q37, Q111).
- R14. A lock withholds recommendation and forbids nothing; work on a locked unit is recorded and marked (assumed; Q38).
- R15. Units out of reach are shown by title with what is missing, no hours; reading one is logged and moves no entry (assumed; Q40).
- R16. A refutation with its witness out of reach (ex-cantor-cube) is shown as "false; witness beyond reach" and enters no answer key (assumed; Q43).
- R17. The first proof met is pf-product-2-a, with thm-tube and pf-tube in the same lesson; one proof to a first lesson (assumed; Q44).
- R18. No live AI in an ordinary sitting: rule checks, prepared questions and self-comparison; a self-compared proof reaches "seen once" at most (assumed; Q93, Q90).
- R19. A profile entry is one status word for a unit or connection in one facet; "held" means two successes on independent items, one uncued, no failure since (assumed; Q79).
- R20. The learner sees status words with their basis: no numbers, totals or counts of empty cells (assumed; Q81).
- R21. The technique goes by its working name, "local to uniform by a finite subcover", with the four slots of the table below (assumed; Q30, Q124).
- R22. Proofs are written in the notation of the table below (assumed; Q124).
- R23. Stored proofs write the empty cases and make no avoidable choices; a learner's proof is not failed for omitting either (assumed; Q116).

| term or symbol | fixed meaning for the run |
|---|---|
| property | what is wanted at every point of the compact set |
| witness at each point | an object that makes the property hold on an open set around the point |
| combine step | an operation on two witnesses that keeps each valid where it was |
| default | the witness that serves when the compact set is empty |
| X, Y | X is the base; Y is the compact factor, so slices are {x} × Y |
| 𝒲 | the given open cover of X × Y |
| finitely covered | contained in the union of finitely many members of 𝒲 |
| W_x | a union of finitely many members of 𝒲 that contains the slice {x} × Y |
| U_x | an open set with x ∈ U_x and U_x × Y ⊆ W_x; the stored proofs take the set of all such sets and pick finitely many |
| x₀, N | in thm-tube: the point, and the open set containing {x₀} × Y |

### 3.4 Explanations, worked examples and the lesson

Designer D6 wrote the pieces; this section runs them on the cut of 3.1 for the run's learner.

**What an explanation turned out to be.** Four explanations of why thm-product-2 is true were written, and two pieces on why it is not obvious. The table gives each as the learner would meet it, in the run's words (R21, R22). The titles are this report's.

| piece | as the learner meets it | what it is | what it belongs to in the cut |
|---|---|---|---|
| The picture | Draw X × Y as a square and the members of 𝒲 as regions. Around each point of a slice a rectangle fits inside one member. Y is compact, so finitely many stack along the slice, and their bases intersect in the base of a finitely covered tube. X is compact, so finitely many tubes cover the square. | a sketch of pf-product-2-a-inline, with a figure | that proof unit |
| One witness for all points (the designer's title: "a choice at each point becomes one choice") | On a compact space, a witness that serves on an open set around each point, with a combine step, gives one witness for the whole space. The theorem is this pattern twice: on Y with x fixed, where a witness is an open set around x with a finite part of 𝒲; then on X, where a witness is a finite part of 𝒲 that covers a slice. | tq-local-to-uniform with its slots filled twice | a "uses technique" connection from that proof, which has no row in 3.2 |
| Closed projections | Y is compact exactly when every projection Z × Y → Z is a closed map: forgetting a compact coordinate never damages a closed condition. Forget the coordinates of Z × X × Y one at a time. Closed maps compose. | pf-product-2-b2, entire | that proof unit |
| Coordinate by coordinate | A space is compact exactly when every ultrafilter on it converges. An ultrafilter on X × Y converges to (x, y) once its two pushforwards converge to x and to y, because U × V = (U × Y) ∩ (X × V). | pf-product-2-c, entire | that proof unit |
| The slice attempt (not obvious) | Each slice is finitely covered, but finitely many slices do not fill X × Y, so each slice must bring a tube. Must an open set that contains a slice contain a tube? In ℝ × ℝ the complement of the hyperbola xy = 1 contains {0} × ℝ and no tube. | a failed argument with its counterexample | thm-tube, which pf-product-2-a cites; ex-hyperbola in one use |
| The two-projections attempt (not obvious) | Keep finitely many members of 𝒲 whose projections cover X, and likewise for Y. In the unit square, [0, 2/3) × [0, 2/3) and (1/3, 1] × (1/3, 1] pass and miss (1/10, 9/10). A check follows: an argument that still reads as correct with "countable" for "finite" is wrong, since claim-lindelof-product is false. | a failed argument and a check | thm-product-2 |

Each explanation of why the theorem is true is the idea of one proof; none explains the theorem apart from a proof (Q58) `[I]`. Two tell one proof, and two are a proof's whole text. For P5 three things follow. "Attached to units" fails: the witness explanation belongs to a connection, and a worked example to a pair of a proof and an example (Q61). Each explanation needs at least what its proof needs, so choosing one is not apart from choosing a proof (Q59). Under R9 the picture is attached to pf-product-2-a-inline, so for pf-product-2-a, which this learner reads (R17), the explanation rule finds nothing; to serve both variants the picture would attach to the idea, which is not a unit (Q17, Q64).

**The lesson for the run's learner.** The designer's lesson rule (L0 to L8, appendix material) was run by hand for this learner on the day of the first lesson.

| step | what the learner meets | chosen by | guess |
|---|---|---|---|
| 1 | The statement of thm-product-2 | L1: the statement is readable and pf-product-2-a is within reach | rests on R13 (Q37) |
| 2 | The slice attempt, set as a task: "find the gap". It ends on the question that thm-tube answers | L4: a piece linked to the chosen proof, here through thm-tube, goes before the explanation | guess: before the proof, and as a task (Q56) |
| 3 | The picture, with its figure | L3 finds nothing linked to pf-product-2-a; the picture is taken across the "variant of" connection | guess (Q64, Q17); that it precedes the proof (Q117) |
| 4 | thm-tube, then pf-tube | no rule; R17 | guess: inside this lesson, and before the proof that cites it (Q44, Q112) |
| 5 | pf-product-2-a in full | R17, against L2 | guess (Q44) |
| 6 | The worked example on ex-unit-square, then its faded stages | L5 | guess: a proof read minutes before counts as held (Q154); the order of fading (Q74). The last two stages are self-compared, so the profile ends at "seen once" for the proof (R18, R19) |
| 7 | pf-tube run on ex-hyperbola | L6: one failure of something the proof uses | guess: one failure, and this one; how many examples serve one role, and which comes first, has no id among the questions cited here |
| 8 | ex-finite-times-compact, as K × F: the tube is an intersection over the points of F | L6: one instance in which the key step is visible | guess: this is the "illuminates" connection that 3.2 could not record (Q35) |
| 9 | The technique named, with its four slots; the witness explanation, now in reach | R12, R21; L7 | guess: named after two contexts (Q26); reach recomputed inside the lesson (Q154) |
| 10 | A closing list: the two-projections attempt; "subsequences do not prove this theorem: false, witness beyond reach"; the titles of the two other explanations, with what is missing | L7; R15, R16; the line on subsequences by no rule | guess: what is listed, and when neighbours are met (Q40, Q43, Q114) |

L2 alone chooses pf-product-2-a-inline, which adds nothing to the statement's needs; R17 overrides it (assumed; Q44). That moves the seam and does not remove it: with the inline variant the worked example and the hyperbola piece need a proof and a lemma the lesson never supplies, and with pf-product-2-a the picture and the witness explanation tell the other variant (Q64, Q124). The order leans on two claims, that a failed attempt before a proof helps and that a worked example with fading helps `[assumed; source located, abstract only and read in part; studied mostly school pupils on school concepts, and pupils and undergraduates on short procedures; field A]`; those studies had learners invent methods before instruction, not find a gap in a shown argument, and compared fading with example–problem pairs, with gains in near transfer only.

**The worked example, its fading and the counterexample.** The worked example runs pf-product-2-a on an infinite cover 𝒲 of ex-unit-square: for each c with 0 < c ≤ 1, a lower and an upper rectangle with bases around c, G_c and J_c, and one strip M along the edge x = 0 (exact sets in the appendix material). The run produces a tube base U_x for each slice, four points whose tubes with M cover the square, so nine members of 𝒲. Without the point 0 and M no finite part covers: the compactness of X at work. The critic checked the designer's numbers, recomputed here in exact arithmetic `[M-here, second agent]`.

The faded sequence has five stages. Three give less each time (the last two steps removed; three bands and no steps; discs for rectangles) and are checked by interval arithmetic. Two ask for the general proof and, under R18, can only be compared with the stored one (Q74).

The counterexample runs pf-tube on ex-hyperbola, with Y = ℝ and N the complement of the hyperbola. Step 3 fails: the open sets V with U × V ⊆ N for some open U ∋ 0 cover ℝ, each is bounded, and no finitely many cover ℝ `[M-here, one agent; re-derived at reconciliation]`.

**The n-factor theorem.** The critic found that thm-product-n, the theorem of the title, has one written proof, two measurement items and no explanation. The lesson below was written for this report, not attacked.

> You hold thm-product-2. Take three compact spaces. (X₁ × X₂) × X₃ is a product of two compact spaces, the first compact by the theorem. Two things are missing.
>
> The theorem was applied to X₁ × X₂, which is not one of the given spaces. So it is needed for arbitrary compact spaces; a theorem about intervals would not do.
>
> The points of (X₁ × X₂) × X₃ are pairs; those of X₁ × X₂ × X₃ are triples. The map ((x₁, x₂), x₃) ↦ (x₁, x₂, x₃) is continuous and onto (thm-rebracketing), and a continuous image of a compact space is compact (thm-continuous-image). The map is a homeomorphism; that is not needed.
>
> The induction is on "every product of n compact spaces is compact", for all n-tuples at once. It starts at n = 0: the product is one point, and a cover of a one-point space has the whole space as a member. The case n = 1 is the step applied to that space and X₁.

It needs def-product-n, thm-rebracketing and thm-continuous-image, none held on the first day. Nothing says whether such a theorem needs an explanation (Q121), or whether the induction is read or set as an exercise (Q72).

**A definition and an example.** Nobody designed either. A lesson on def-compact would need the statement; instances and non-instances with their checks ("[0, 1] is compact" lies outside the cut); a reason for the definition (H7); and its difference from the sequential compactness this learner holds, whose witness is beyond reach (R16, Q115). Undecided: which characterisation leads (Q02); examples before or after (Q41, Q55); neighbours now or later (Q114); and the first work, since every protocol in Q117 acts on a proof.

For ex-sorgenfrey-line the unit is the object (R6). Its one use in the cut refutes claim-lindelof-product, needs the Lindelöf property from outside the cut, and has a check that designer D1 calls longer than proof A. A lesson on it is a lesson on a connection (Q08, Q33). Nothing says whether to show the check, set it as work or state it on trust (Q43).

**Truthfulness.** The designer recorded what each piece might wrongly teach, as pairs.

| piece | false belief it invites | counterexample that refutes it | unit of the cut |
|---|---|---|---|
| The picture | Open sets of X × Y are rectangles | The complement of the hyperbola contains (2, 0) and (0, 1/2) and not (2, 1/2) | ex-hyperbola |
| One witness | A witness at each point is enough | f(x) = 1/x on (0, 1], f(0) = 0: bounded at each point of [0, 1] and unbounded. The witness must serve on an open set | none |
| One witness | Any two witnesses combine | z ↦ z² on the unit circle is injective near each point and sends 1 and −1 to 1 | none |
| One witness | What holds for finite sets holds for compact spaces | An injective map of a finite set to itself is onto; x ↦ x/2 on [0, 1] is injective and not onto | none |
| One witness | A property that sounds like compactness passes to products | claim-lindelof-product is false | ex-sorgenfrey-line; its use is beyond this learner's reach |
| Closed projections | Projections are closed maps; a product of two closed maps is closed | The hyperbola is closed and its projection ℝ ∖ {0} is not; that projection is the product of id_ℝ and ℝ → {∗}, both closed | ex-hyperbola |
| Coordinate by coordinate | Subsequences, one coordinate at a time, prove the theorem | {0, 1}^𝒫(ℕ) is compact and has a sequence with no convergent subsequence | ex-cantor-cube; beyond reach |
| The slice attempt | The tube fails only when Y is unbounded | X = ℝ, Y = (0, 1] and N = {(x, y) : −y < x < y}: N is open and contains {0} × Y, and U × Y ⊆ N forces U = {0} | none |

The rows were re-derived here by one agent and again at reconciliation `[M-here]`; the cube's compactness is Tychonoff's theorem, not proved here `[M-formal: Function.compactSpace]`. A limit is a false statement with a counterexample, so it can be checked; under R5 it would be a refuted claim (Q62). Four of the eight counterexamples are not units of the cut, and two that are lie beyond this learner's reach (R16). Nothing shows that learners draw these inferences or that the list is complete.

**Where it failed.**

- *Not a thing apart (Q58).* Each of the four explanations is one proof's idea, so H5's "each idea many explanations" became "each theorem many proofs, each with a telling".
- *The rule could not be completed.* It needs four preferences nobody has (which proof, and how many, Q44; which explanation, Q59; the failed argument before or after, Q56; what a returner receives, Q54) and a meaning for reach inside a lesson (Q154).
- *All relative to the chosen proof (Q56, Q61).* The worked example is pf-product-2-a performed on a cover. Before pf-product-2-c the slice attempt means nothing, and the designer's instructive failure is not the hyperbola.
- *No worked example for B2 or C (Q61).* pf-product-2-b2 never handles a cover; pf-product-2-c ends by contradiction through prin-ultrafilter-lemma. Neither computes a finite subcover, and no substitute was written.
- *Pieces do not compose (Q124).* The designer wrote "blobs", "choice", "merge" and "shadow" (in two senses) where the run has 𝒲, witness, combine step and pushforward, and two pieces follow the variant the lesson does not use. This section had to rename three sets.
- *Concrete and abstract (Q55).* The designer assumed concrete first for a learner going up `[assumed; source located, abstract only to read in part; studied children on equivalence problems and undergraduates on a three-element group; fields O, A]`, where the studies read conflict; the rule gives that learner the general proof first, and a worked example cannot precede a proof it needs. Nor does the square need the idea: two proofs in the cut reach boxes without it.
- *Unasked on the page (Q57).* H3 wants technique links shown unasked and H19 a quiet page; the design put links and limits behind closed lines, which may not count as shown.
- *Prose no machine can check (Q63).* A limit can be checked; a gloss cannot. One arose unsourced in passing: that proofs A and C spend finiteness alike.

### 3.5 Exercises and practice

Designer D3 wrote thirty-eight items, then sorted them into twenty-five forms in four tiers, by what it takes to check an answer. Twelve are printed in the appendix of sample items, numbered 1 to 12 and re-cut to the units of 3.1, their keys re-derived here by one agent and again at reconciliation [M-here]. Five forms have no item.

| tier (items, of 38) | what the learner does | how it is checked with no live AI | what it can and cannot give evidence of |
|---|---|---|---|
| 1. Rule-checked (22) | Selects, completes from menus, matches, orders or tags steps, finds the first wrong line, predicts the effect of a change, enters a number, a set or a formula | Equality with a stored key; a table of every filling of the menus; brute force on finite spaces; a formula evaluated at sampled values, which is a heuristic (Q76) | Can: a statement recognised and told apart; a shown proof followed; a proof's structure under a change; a counterexample inside a family; whether the technique reaches a stated claim. Cannot: an argument produced; a technique chosen, since every menu is a cue [assumed; source located, read in full; studied university foundation-programme students on algebra; fields G, A]; anything the item's author did not foresee |
| 2. Formal (2) | Fills a hole in a formal skeleton; writes a formal proof | The proof assistant's kernel, with named lemmas removed | Can: the formal goal was closed. Cannot: by which proof (Q98). Needs Lean beyond the mathematics (Q127); no Lean text was compiled |
| 3. Judged (12) | Writes a proof, a translation of one, a repaired definition, a statement of their own | It is not. Under R18: self-comparison with criteria written with the item, prepared questions, rule-checked follow-ups | With a judge: producing, adapting, selecting unprompted. Under R18: "seen once" at most, on the learner's own comparison |
| 4. Self-assessed (2) | Recalls, then compares with a checklist; explains at three lengths; predicts their own success | By the learner | Can: how far the learner's judgement agrees with checked answers (Q90). Cannot: anything about the mathematics [assumed; source located, read in full and abstract only; studied undergraduates predicting recall of prose, and people rating how well they explain devices, neither on mathematics; fields A, G]. D3 lets it raise no entry; R18 departs from that for a typed proof |

| kind of unit | forms that serve it in this cluster |
|---|---|
| statement | Select all that hold; complete from menus; count the open sets of a small finite space; repair a broken definition; use in a new problem (judged) |
| proof | Tag each step with the hypothesis it uses; order steps and discard intruders; find the first line that does not follow; change a hypothesis and say which stage fails; write or repackage it (judged) |
| technique | Carry it out when named, or prove an unseen statement with nothing named (both judged); sort claims into "follows by it" and "false" |
| example | Enter a point, a set or a formula; say which statements an object refutes |
| connection | Match the steps of two proofs, keyed by the connection's stored reason; translate when told (judged) |

**H1 against the four kinds.**

| H1's sense | statement | proof | technique | example |
|---|---|---|---|---|
| Fluent in its language and concepts; for a proof, "prove it" | Rule-checked: item 1; completion from menus; counting open sets of a finite product. Recall: item 12, self-report | Follow: item 3. Rebuild: an ordering item. Produce: item 9, judged; item 8, formal | Carry out when named: judged only | Item 7 |
| Sees what it uses and illuminates, and what uses and illuminates it | Used in a new problem: judged only. Same statement by the bridge: item 11. Illuminates: none | Which hypothesis where: item 3. What each stage yields: item 5. Illuminates: none | Where else: item 10, judged, on unseen instances only. Illuminates: none | Which statements an object refutes: matching items, not printed. Illuminates: none |
| Knows it apart from its near neighbours | Items 1 and 2; a table of neighbouring properties | Items 2 and 4 | Where it fails: item 6. Apart from sibling techniques: none | The hyperbola with a bounded or a compact second factor, not printed |

No cell is quite empty, and none in the second row is full. The gaps: "illuminates" in all four columns, where every item tests logical use and the one other item found asks the learner (Q35); a technique told apart from its siblings (Q70); and producing a proof or carrying out a technique, which have judged items only, so under R18 the first sense stops at following and rebuilding.

**Practice for the technique.** Designer D4's plan has thirteen contexts: a warm-up on a finite set, eight instances, three groups of non-instances, one mixed set. One thing changes at a time: the witness and combine step (max, ∩, ∪, min), most fillings used twice; then the source of the local step; then whether slots are given, supplied or withheld. A non-instance follows each group: 1/x on (0, 1] with 0 at 0 (no bound near 0); {|xy| < 1} around {0} × ℝ (no finite subcover); z ↦ z² on the circle (no combine step). "Twice" and the placing were chosen by taste (Q67). Two contexts are in the cut (R11); four need cover proofs that the library D4 assumed does not hold (Q24).

Practice collides with measurement. Selection shows only on an instance not met before, with nothing named (item 10) [assumed; source located, read in full; studied undergraduates on volume formulas and pupils on slopes; fields A, G], studies of learning by mixed practice, not of measuring selection. D3 counted about twenty at this level [I], each spent once. D3's item for "carry out when named" is the plan's second context and item 10 its ninth: the same instances must teach and measure. Here all teach and are measured at first meeting (assumed; Q68). H3 has every proof show where else its technique appears, which names them in advance; here the list follows the attempt, unstudied contexts as counts (assumed; Q69), where D4 lists titles. Both choices assume that the system knows what a learner met elsewhere (Q145) and that a sitting with nothing named exists (Q138).

**Where it failed.**

- *Decoys (Q70, Q71).* Three hand-made decoys were wrong. "Assume C compact", drafted as a wrong repair for item 4, is a valid one: the projection of a closed compact set is closed [M-here, critic-checked]. Two claims drafted as beyond the technique (a continuous real function on a compact space attains its supremum; decreasing non-empty closed sets in a compact space have a common point) are instances on D3's reading; D4 files one under another method, one under a relative. No source read fixes the boundary, so no "does not apply" key can be trusted without proof. Item 6 keeps false claims only.
- *A key barred by reach (Q43).* Item 2 meets the argument this learner is likeliest to write; its one false option is claim-compact-sequentially-compact, refuted only by ex-cantor-cube, and R16 leaves it unscored.
- *Not an attachment (Q120).* Item 4 gives evidence on thm-closed-projection and on ex-hyperbola, with the reach of neither. P5 attaches an exercise to one unit; such an item needs its own identifier, reach and content state. Items 1, 2 and 8 need things outside the cut (Q73).
- *No hints (Q118).* The attempt record has a field for hints; no item has one.
- *No feedback, no order.* Nothing says what a learner sees after an answer (Q147) or how items are chosen and ordered (Q138).

### 3.6 Measuring understanding

**What is recorded.** For each attempt: item and variant; kind of sitting; cues (units named in the stem or opened earlier, hints taken); whether item, family and statement are met for the first time; the learner's prediction; the raw answer, kept so that entries can be recomputed when a unit is split; the method of check; a verdict for each option or criterion; the time taken, stored and unused (Q91). An entry belongs to a target (a unit or a connection) in one facet (R19). D3's facets (assumed; Q79):

| kind of target | facets |
|---|---|
| statement | recognise; state; use; why each hypothesis; tell apart from neighbours |
| proof | follow; rebuild from pieces; produce; adapt to a changed statement; relate to other proofs |
| technique | recognise in a shown proof; carry out when named; select unprompted; know where it fails |
| example | verify; recall what it serves; produce on request; construct a new member of its family |
| connection | recognise; carry out when told; use unprompted |

The status words are none, reported, inferred, seen once, held, contradicted and stale. "Held" means two successes on independent items, one uncued, and no failure since (R19). The learner sees the word and its basis (R20).

**The run's learner after the first sitting.** The lesson holds thm-tube, pf-tube and pf-product-2-a (R17) and names the technique at its end (R12). R18 lets a sitting write three kinds of event: a rule-checked answer, an answer to a prepared question, a self-comparison. Suppose it yields all it can: items 3, 5 and 7 right, item 12 done, a proof typed for item 9 and compared by the learner with its criteria.

| target and facet | status | basis |
|---|---|---|
| the four definitions and thm-slice-continuous: state, use | held | as on the morning of the lesson |
| thm-tube: state | reported | item 12 |
| ex-hyperbola non-instance of thm-tube: carry out when told | seen once | item 7, sampled check |
| pf-product-2-a: follow | seen once | item 3 |
| pf-product-2-a: adapt | seen once | item 5, whose stem names the stages |
| pf-product-2-a: produce | seen once | item 9, typed and self-compared |
| pf-tube: every facet | none | read in the lesson; no item given |
| tq-local-to-uniform: every facet | none | named and shown in two contexts; no item given |

Nothing new is held: every success came inside the lesson that named its units, so none is uncued. The profile cannot say that the typed proof is valid (samples α and γ below leave the same row), that the learner could do this tomorrow, that they would choose the technique, or what they wrongly believe (Q119). It never says the theorem is understood (Q80).

**A month later.** Designer D2 has the proof recalled at widening gaps, each time in another form: an outline from a blank page; "where is the compactness of Y used?"; the argument by contradiction; a use in thm-product-n; "why does the sequence proof not suffice?" [assumed; source located, read in part and in full; studied mostly young adults and undergraduates on verbal material; field A]; the meta-analysis supports spacing, not widening gaps. Under R18 and R19 the first and third are typed text and stay "seen once"; the second is item 3 again; the fourth needs new units; the fifth is item 2, with its barred key. "Follow" and "adapt" reach "held" only if an item that displays or outlines the proof can count as uncued, which R19 does not say. "Produce" never reaches "held", and no rule says whether the first day's entries are now stale (Q84).

**Evidence of connections.** Three levels were set: recognise, carry out when told, use unprompted. For the bridge between thm-tube and thm-closed-projection the first has matching items (one object refutes both statements once compactness is dropped) and the second has item 11. An item meant for the third (enter a closed set whose projection is not closed, beside an open set with no tube) proved to be cued. The best candidate left is judged: for Y compact and f : X → Y with closed graph, prove f continuous. Either statement gives a proof [M-here, critic-checked]; it shows the connection only if the learner writes in the language of the statement their profile lacks, which needs a judge who names the route and a learner caught holding one end. For pf-product-2-b1 as a variant of pf-product-2-a there is one matching item. Recognition and translation on request can be measured; seeing unprompted could not (Q32).

**Stated confidence (H22).** D3 took confidence to be the estimated chance of success today on an item from a stated reference class (same target and facet, not met before, no cue), truthful if entries stated near a value succeed at about that rate (Q77). A statement completed exactly from menus earns near-certainty about choosing from menus; beside the unit's name it is untrue. For a proof passed by a judge the estimate turns on how often the judge passes a flawed proof, which no study found measures for learners' proofs (8.5), and on a prior nobody can defend. For unprompted selection the class is small and each member is spent once, so the estimate never sharpens. Calibration, moreover, tests the profile against Archē's own next item: nothing outside can show it false (Q108). And it needs data pooled over learners who are few for each entry, which may never exist (Q109). The run shows words (R20): honest, and uncheckable.

**Review against un-learning.** For a proof meant to be rebuilt, not recited, D3's test is an outline with one step expanded, no time limit; D2 protects the ability to regenerate it within a set time, after one unaided reproduction (Q82, Q83). R18 can score neither. On supply, reviewing every target at widening gaps for a decade asked for roughly ten times as many events as D3 found distinct items for, on assumed figures. Review must then come from later work that uses the units; whether using a theorem keeps its proof is unknown (Q78); the design's source is Math Academy's account of implicit repetition [assumed; source located, read in part; studied no one: the maker's testimony on mostly procedural mathematics, with no evaluation; fields L, F].

**Judging a typed proof.** Three samples answer item 9.

| sample | the text, in short | what the run can do (R18) | what breaks |
|---|---|---|---|
| α: correct | The slice is compact as a continuous image of Y; finitely many members cover it; thm-tube gives U_x; "do this for every x"; X is compact; assemble | The learner ticks the five criteria. Entry: produce, seen once | Nothing checks the ticks. The first step cites thm-continuous-image, which the stored proof does not, so which stored proof is this (Q97)? "For every x" picks infinitely many sets; R23 lets it pass, on no stated norm (Q116) |
| β: correct, proves less | Takes metrics on X and Y and the maximum metric on X × Y; extracts twice; returns to compactness. Every line is true for metric spaces | A rule on words ("metric", "subsequence") queues item 2. Entry from the text: none | The criteria describe proof A, so a valid proof in another form matches none (Q94). Nothing says what a proof of a narrower claim writes (Q89). Item 2 is unscored where it matters (R16) |
| γ: one error | As α to the slice; open U_y × V_y ⊆ W_x around each (x, y); U_x = ⋂ U_y over all y ∈ Y; U_x × Y ⊆ W_x, which is true; "the U_x cover X and X is compact, so finitely many cover X" | The learner believes a tube was built and ticks as for α. If they tag their own steps truly, a rule sees the compactness of Y used for the slice only and queues item 4 | U_x need not be open: for X = Y = [0, 1] and 𝒲 = {X × Y}, taking U_y = (x − 1/n, x + 1/n) ∩ X when y = 1/n and U_y = X otherwise gives U_x = {x} [M-here; re-derived at reconciliation]. Every sentence before the last is true. The net rests on self-tagging [I] |

Under R18 the verdict is always "unjudged". D3's design called a live judge: two passes that must agree with each other and with the criteria, otherwise "unjudged", with rule-checked follow-ups writing the entry. That breaks P3 (Q93), leaves a correct proof in an unforeseen form unrecognised (Q94) and gives the learner no recourse (Q126). No norm says which omissions are gaps (Q116). Recognising a technique fares no better: of designer D4's three typed proofs of the statement of item 10, the one that stops at "by the usual compactness argument" holds every cue phrase of the complete one (Q95, Q28). The one reliable judge today, a proof assistant, needs learners who write Lean (Q127).

**The entrance examination and P2.** D3's script for this cluster (a self-report, four rule-checked items, one judged proof) reaches few entries, nearly all at the level of recognition; on assumed figures a whole library leaves far less time for a cluster, so most entries must be inferred along connections by rules nobody has measured (Q85). Under P2 an entry left open stays open until ordinary work touches it, which for a learner who knows the cluster may be never. A probe chosen to fill it is an examination by another name (Q78).

**Where it failed.**

- *No judge, so no "held" (Q93).* Under R18 every typed proof is unjudged, and under R19 "produce" stays at "seen once" for ever: the facet that H1's first sense and H20 name is the one the run cannot fill.
- *α and γ leave the same record;* β leaves none.
- *The rule for "held" (Q79).* Nothing supports "two". "Independent" is undefined inside a family of variants. "Uncued" has no meaning for an item that displays the proof, and after a lesson that names its units no success is uncued (Q86).
- *Words missing.* No status says "shown" (Q155) and none holds a false belief (Q119). Refuted claims, the principle and the ten folded units have no facet list; D3 and D4 list different facets for a technique.
- *Nothing outside.* The profile is tested only against Archē's own items (Q108), on pooled data that may never exist (Q109).
- *Blame and fading.* A failed item with several targets has no rule for which entry falls (Q87); "stale" has no rate (Q84); "forgotten" has no test R18 can score (Q82).

### 3.7 The technique as a unit of its own, and the regress

This section runs designer D4's technique unit on the cut of 3.1.

**The unit as designed.** The working name is "local to uniform by a finite subcover" (invented; R21). The cue: one object is wanted at every point of a compact set, and each point has one that serves on an open set around it. Its slots, in the run's words, are property, witness at each point, combine step and default (the designer wrote six). The outline takes all open sets that carry a witness, so that nothing is chosen, then a finite subcover, then combines. A table shows why infinitely many witnesses cannot be merged. Four failures and five relatives follow. The cut's must-know list is def-compact and the order of quantifiers. The designer put an instance first, assuming the schema cannot be read cold `[assumed; source located, abstract only to read in part; studied children on equivalence problems and undergraduates on a three-element group; fields O, A]`, where the studies read conflict.

**Four formulations, and the technique as a theorem.** The gatherer proved three forms equivalent to one another and to compactness `[M-here, one agent]`: local to finite; with a combine step (the unit's body); a checklist (a property of subsets that holds of ∅, passes to subsets and to unions of two, and holds near each point, holds of the compact set). It also wrote out a translation to a fourth, filter form, a tube lemma whose second factor carries any filter, and asked for a second reader; none checked it. The first and third are declarations of the pinned Mathlib `[M-formal: IsCompact.elim_nhds_subcover; IsCompact.induction_on]`, and so is the filter form `[M-formal: IsCompact.mem_nhdsSet_prod_of_forall]`, a formulation of the technique only through that unchecked translation. Mathlib calls the checklist an induction principle, and picks among the three by no evident rule: it proves K·V ⊆ U in a topological group, an instance of the tube lemma, by the checklist `[M-formal: compact_open_separated_mul_right]`. That the tube lemma for filters is the technique's general form is one agent's inference, carried at second hand and unproved here `[M-unverified]`; designer D1 hung a typed connection on it.

So the technique is also a statement, against H4's separate kinds and P5's one kind per unit (Q19). D4 counts citing `IsCompact.induction_on` as using it and citing the tube lemma as not; D5 names two other declarations as its formal counterparts. H5 gives a theorem many proofs but a technique no slot for formulations (Q20); the designer made them sections of one unit.

**Introducing proofs, and "where else" (H3).** The designer's first meeting was "a locally bounded function on a compact space is bounded", the smallest full instance. The cut holds no unit for it; the run meets the technique in pf-tube and pf-product-2-a and names it at the end of that lesson (R11, R12, R17). Under H14 any proof may be a first meeting, so the designer stored every instance with its slots filled (Q26).

The panel is a function of the proofs held, computed from their tags. Beside pf-product-2-a its contents on the cut are pf-tube and the proof's own last three steps, pf-product-2-a-inline (within reach for this learner) and the folded proof of thm-preimage (one definition away) `[I]`: nothing beyond this theorem and its lemmas. D4 shows such entries by title; the run shows unstudied ones as counts, after the attempt (assumed; Q69). The 27 November record named the Lebesgue number lemma and uniform continuity as further contexts. The retired nodes prove Heine–Cantor "by contradiction with subsequences", and meet the Lebesgue number lemma only inside a proof from sequential compactness, where a finite subcover is what is to be proved `[I]`. So the panel shows no context in analysis, or lists statements with no proof by the technique held (Q24), as D4 did given a reviewed outline and D2 without one. By the designer's tags proof C uses the technique only inside the "only if" half of thm-compact-iff-ultrafilters, and B2 only through thm-closed-projection; R11 tags neither (Q15).

**The regress.** The designer listed the moves made in proofs A, B and C and found thirty-three (fifteen from the note on proofs, eight more from the note on the technique, ten its own; re-checked by the critic). A rule of five tests decides which move gets a unit.

| test | a move fails it when | example among the thirty-three | a move that fails it becomes |
|---|---|---|---|
| two citations | it is one application of one statement or definition | take the finite subcover | a use, recorded on that statement |
| not subject-free | it is valid for any statements whatever | case split; the empty case | a packaging tag, tallied per learner, no page |
| a free slot | the goal fixes it; nothing is chosen | take the set of all witnesses | a tag on steps |
| a way to fail | no held example makes it tempting and wrong | the same | a tag on steps |
| two homes | held proofs of only one statement use it | build a test space from the data (the converse only) | a candidate, noted on its one proof, if this is its only failure |

At the designer's assumed holdings (proofs of the theorem, seven other cover proofs, only sequence proofs in analysis) the rule keeps three (names invented in this session): the technique; fibre then base (run it in one factor, then the other); dualise by complements, this last only by the designer's tags. The rest: five candidates, one move with no home, seven packaging, thirteen uses, four others. Run on the cut, the two-homes test would drop tq-sequence-contradiction, with which no proof of the cut is tagged (R11); the cut keeps it by assumption (R10; Q18).

| rule | units kept at those holdings | promotes first | what stops it |
|---|---|---|---|
| five tests | 3 of 33 | moves with a choice, a failure and two homes | downwards, two decrees; upwards and sideways, nothing |
| frequency (27 November record, read as three proofs in two areas) | 16 of 33; fibre then base and dualise are not among them | the smallest moves (covering, combining, logic): 15 of the 16 fail the five tests | nothing; the output grows with the library |
| the learner: a unit while not made unprompted | varies by learner | whatever this learner lacks | per learner; all 33 must be written |

No rule stopped the regress. Downwards the five tests stop it by decree, at a price: a beginner's real gaps, such as combining finitely many witnesses or the empty case, get no page (Q05). The two-citation test is unstable: once `IsCompact.induction_on` is held, the technique itself is one citation. The two-homes test ties unit-hood to holdings and tagger, so learners' records must survive re-cuts (Q11, Q25). The library's floor, not the rule, ends the downward walk. Upwards nothing bounds it: the cue "one witness for all points" is shared with Baire and measure arguments, "reduce to finitely many" with the finite intersection property, "local to global" with partitions of unity; three parents make a lattice, not a tree (Q22). Sideways nothing bounds it: four formulations (Q20), and relatives with relatives of their own (Q31).

The designer's chain rule: a technique's must-know list holds statements, definitions and techniques earlier in a fixed order without cycles; a relative is a card of at most four lines, never queued; opening it is the learner's act, logged and not followed up; a lesson holds at most one technique unit. Tried on two learners, it stopped the system pulling but not one learner, who went on from card to relative to its relatives; for the other, who lacked sequential compactness, the card was locked, leaving H1's third leg unmet. The order is, in the designer's words, an editorial act (Q111 asks the like for statements). The cap has no reason, and by the designer's tags pf-product-2-a uses two techniques (Q139).

**The second technique, and moves for definitions and conjectures.** tq-sequence-contradiction supposes no uniform witness, picks a counterexample for each n and contradicts at the limit of a subsequence. "No uniform witness, so a point near which none works" is the contrapositive of the combine-step form, and Mathlib proves the checklist form by it, with a filter for the sequence `[M-formal: IsCompact.induction_on]`. But the sequence technique needs sequential compactness, cannot prove the tube lemma in general spaces and builds no witness. H6 has no test for one technique or two (Q21), and no statement of the cut has a proof by each to show side by side.

For H7 the designer wrote a defining move (read off what the proof used, and name it) and a conjecturing move (change one word, ask what survives). The defining task keys "closed map; compact fibres" for what proof A uses of π_X; but pf-product-2-a cites thm-tube and never uses that π_X is closed, so the key depends on the proof variant and is not mechanically checkable. Both are practised without a judge only by recognition (Q27).

**Recognising the technique in a typed proof (H20).** The designer typed three proofs that a compact set and a disjoint closed set in a metric space lie at positive distance: proof 1 runs every step; proof 2 stops at the finite subcover and ends "by the usual compactness argument"; proof 3 argues by sequences.

| way to recognise | live AI at use | tells proof 2 from proof 1 |
|---|---|---|
| cue phrases matched to tagged library proofs | no | no: proof 2 has every cue of proof 1 |
| a live model fills a fixed tag form | yes, against P3 and R18 | perhaps; no study of such a gap was found (8.5) |
| the learner picks the technique and names the slots | no | only if the learner names the combine step, which is what proof 2 lacks |
| formal entry, tags read from the lemmas cited | no | the gap fails to check, but the lemma cited does not fix the technique |

The designer let a model propose and the learner confirm; under R18 the model is excluded, and no other way both catches proof 2's gap and names the technique (Q95). The designer accepted a collapsed step only with witness and combine named, and one that is only read is evidence of nothing (Q28). "Leans on" needs free-choice events of unknown frequency (Q29).

**Where it failed.**

- *The boundary.* "A continuous function on a compact space attains its supremum" is an instance for D3, which withdrew it as a decoy, and a problem for another method for D4, which lists attaining a minimum among the sequence technique's relatives. "Decreasing non-empty closed sets in a compact space have a common point" is the technique for D3 and the finite intersection property, a relative, for D4. No source read fixes the boundary (Q21, Q70).
- *Where it is tagged, and when named.* D1 tags two places, D5 four proofs, D4 five places, the run four proofs (R11) (Q25). D4 names it at first meeting, D6 after one earlier proof, D2 and the run after two contexts (Q26).
- *Choosing the property (Q23).* No formulation holds the step that takes thought. For Heine–Cantor, uniform continuity on a set fails the union test; a one-sided version passes at the price of a halving `[M-here, one agent]`, and Mathlib states that version, calling it stronger than uniform continuity on the set `[M-formal: IsCompact.uniformContinuousAt_of_continuousAt]`. The designer made it a facet of the technique, practised by withholding the property; nothing records whether the learner can do it.
- *Units the cut lacks.* The unit's introducing proof, most of its failure examples, and all its relatives but one (Q156).

### 3.8 Routes, unlocking and one sitting

**Three working rules.** Designer D2 fixed three assumptions first. A statement is *intelligible* when every definition it names is held in the form it uses, at "can state it, with one example and one non-example". A proof is *within reach* when its statement is intelligible and some stored variant cites only units held at "proved" or on recorded trust. *Hours* are the minutes of the nearest retired node, or a guess by analogy, times three, to a first unaided reproduction.

The run replaced the first two by R13 (assumed; Q37): "held" is R19's word, a cited theorem needs only a proof within reach, and nothing is on trust. The third is not used: its figures are seed guesses (Q46), designer D5 adds the same seeds without the factor of three, and the critic found three of D2's lists of needs wrong.

**Five learners.** D2's marks are read into R19's words: "produced" as held, "can state" or "was told" as not held (assumed; Q79). Reach is recomputed from 3.1 and 3.3.

| learner | holds, in the cut's forms | within reach today (R13) | first proof to unlock, and why | on trust |
|---|---|---|---|---|
| (a) from the computational years | nothing; sets informal, logic unrecorded | def-topological-space, if "sets" counts as held; background has no units, so R13 cannot say (R4) | pf-product-2-a-inline (and pf-tube, for thm-tube, at once), the moment def-topological-space, def-compact and def-product-2 are held: it needs nothing more. pf-product-2-a needs def-continuous-map as well | nothing |
| (b) metric spaces and sequences (the run's learner, at entry) | nothing: open sets, continuity, products and sequential compactness in metric form only (Q115) | def-topological-space. thm-seq-product-2 only in its metric case, which no unit states | as for (a). The run has thm-slice-continuous held before the lesson and meets pf-product-2-a first (R17) | nothing |
| (c) filters and some category theory | def-topological-space, def-continuous-map, def-filter, def-ultrafilter. Compactness by ultrafilters and the product as the coarsest topology making projections continuous: neither in the form R2 names | def-compact and def-product-2 in the named forms; def-closed-map, def-product-n, def-sequentially-compact | pf-product-2-a-inline, pf-product-2-a and pf-product-2-c at once, when def-compact and def-product-2 are held. R13 cannot choose among them (Q44). The ultrafilter form they can prove today is no unit (R2, R3; Q01) | nothing: the bridge thm-compact-iff-ultrafilters, told and never proved, has a proof within reach, so it is cited unread; the ultrafilter lemma is declared (R7) |
| (d) wants Heine–Borel in ℝⁿ by a date | nothing; real numbers and sequences as background, no metric spaces | def-topological-space. thm-heine-borel needs ℝⁿ as a metric space, background this learner lacks; its proof needs facts outside the cut, so its reach cannot be computed (Q153) | towards the target, pf-closed-box-subdivision, as soon as def-compact is held and the background is in place; it passes round thm-product-2. The other two proofs of thm-closed-box need facts outside the cut | D2's debt, "the Euclidean topology of ℝⁿ is the product topology", lies outside the cut: neither its reach nor a debt on it can be recorded |
| (e) proved it five years ago | as recorded in 2021: the four definitions, thm-slice-continuous, thm-tube, pf-tube, thm-product-2, pf-product-2-a, thm-continuous-image, def-product-n, thm-product-n, thm-closed-box, thm-heine-borel | cannot be computed: R19 sets no time after which "held" becomes "stale" (Q84). If "held" stands: def-closed-map, def-filter, pf-product-2-a-inline and their neighbours. If not: as for (a) | none: the theorem unlocked in 2021, and whether it is unlocked now is the same open question | nothing |

Rows (a) to (c) are recomputed in full, (d) in part and (e) not at all.

**H15 at work.** Three things happened to H15's rule for unlocking.

The second clause decided nothing. pf-product-2-a-inline needs nothing beyond the statement (3.3); so does the bad-point proof, outside the cut and found in no source read. For every learner above, the theorem unlocks when its statement can be read (Q44).

"The statement" is a family. The two-factor space form heads it (R3), the n-factor form needs a definition of its own, learner (b) can prove the sequential statement for metric spaces and learner (c) the ultrafilter form. Judged in the form named, as by R13, (c) cannot read a theorem they can prove; judged in any form, (b) would unlock it by a proof of a narrower statement (Q37, Q01, Q115).

The factoring of lemmas decides prerequisites. A and A′ are one idea in the run's grouping, yet A needs def-continuous-map, thm-slice-continuous and thm-tube, and A′ nothing (Q13, Q04). The first proof came from outside H15 (R17), and H15's sentence on trust found no place (Q39). Nor does anything say what the library must hold before a theorem is offered (Q121).

**Route choice.** The lists of needs below nest, but the routes do not, since each ends in a different proof text; an ordering needs a cost for each text, which only D2's seed guesses supply `[I]`.

*A novice.* The route to pf-product-2-a-inline needs the statement's three definitions; the route to pf-product-2-a adds def-continuous-map, thm-slice-continuous, thm-tube and pf-tube. On D2's seeds fewest hours ends in the bad-point proof, reviewed by nobody (Q42), and on the cut in A′: no continuous map, no example in ℝ, no lemma used again (Q41). D2 and D5 nevertheless taught A first, and D6 A′. The run used A (assumed; Q44), which fewest hours would not choose (Q45).

*The learner who wants Heine–Borel.* Three statements share the name; the run pinned the cover form (R2; Q50). Designer D6's rule takes the proof on the route to the target: here one that never meets the theorem (Q44). pf-closed-box-subdivision needs def-compact and background; pf-closed-box-product needs nine units more, thm-product-2 and a proof of it among them, and three facts outside the cut. On those seeds the cheapest route passes round the theorem, which a planner minimising cost never teaches this learner (Q45, Q106). Nor can the run say whether a route meets the date: it shows no hours (R15), and a date is where P7 cannot hold (Q51, Q46).

*Debts.* D2 recorded three. Under the run's rules the bridge for learner (c) is cited unread with nothing written, the Euclidean topology for (d) lies outside the cut (Q153), and Zorn's lemma is a principle with no debt (R7). H15 keeps trust for computational, notation-heavy results; the run's one candidate is not a unit (Q39).

**From the target down.** *Written for this report, not attacked.* No designer built such study (Q112). Learner (d) opens thm-heine-borel. Its statement needs def-compact, which opens def-topological-space, and ℝⁿ as a metric space, which has no unit: the first gap the descent cannot open (R4, Q05). In its proof, "only if" rests on a fact outside the cut, and "if" cites thm-closed-box and one more outside fact, named only in words (Q153). At thm-closed-box it must choose among three proofs. Through pf-closed-box-subdivision it ends four levels below the target. Through pf-closed-box-product it runs down thm-product-n, pf-product-n-induction, thm-product-2, pf-product-2-a, thm-tube, pf-tube and def-product-2 to def-topological-space, ten levels, with six more units opened beside the chain. It stops being decidable at three places: which proof to descend through (Q44, Q45); whether a gap with no unit stops the descent (Q05); and what is recorded for a proof read above lemmas not yet read (Q112). Under R15 the descent leaves the profile as it found it.

**One sitting.** The run's learner on the day of the first lesson (3.1): the lesson of 3.4, items of 3.5 placed by hand (assumed; Q138), ending in the profile of 3.6 with two overrides logged. Minutes are seed guesses. The first override follows D2's sitting; the second departs from it, as D2's needed hints and units the cut lacks.

| min (seed guess) | the learner | the system shows | checked with no live AI by | written to the profile |
|---|---|---|---|---|
| 0–5 | Enters U ∋ 0, V ∋ 1 with U × V ⊆ {x < y}; names a point missed by three members of a cover | The plan: two recalls, the lesson on thm-product-2, items. No minutes | Interval rules | def-product-2, def-compact: held, as before |
| 5 | **Override 1.** Chooses to prove thm-product-2 unaided | One line, once: "Recommended first: the lesson" (assumed; Q51) | none | override logged (assumed; Q51) |
| 5–27 | Writes a sequence argument through metrics on X and Y; presses "done" | A blank page and no help (assumed; Q118). Then the connection "thm-product-2 tells apart thm-seq-product-2" with its reason, and "every compact space is sequentially compact: false; witness beyond reach" (R16; on error only, assumed; Q114) | Nothing judges the text (R18). A rule on the words "metric" and "subsequence" queues item 2 | text stored; no entry (Q89, Q93); nothing for what was shown (Q155) |
| 27–40 | Returns to the plan; finds the gap in the slice attempt; reads the picture | The slice attempt as a task; the picture | The line chosen, against the stored one | none: attached pieces have no entries (R19) |
| 40–58 | Reads thm-tube, pf-tube and pf-product-2-a, then does items 3 and 5 (assumed; Q117) | The three units; two items | Equality with keys | pf-product-2-a: follow, adapt: seen once |
| 58–75 | Works the cover of ex-unit-square and five faded stages | The worked example; the stages | Three stages by interval arithmetic, two self-compared (R18) | stored; pf-product-2-a stays "seen once" |
| 75–86 | Runs pf-tube on ex-hyperbola; does item 7; reads K × F | ex-hyperbola; ex-finite-times-compact | Item 7 by evaluation at sampled δ (Q76) | ex-hyperbola, non-instance of thm-tube: carry out when told: seen once |
| 86–92 | Reads the technique's name and slots | tq-local-to-uniform, after two contexts (R12, R21); the witness explanation (3.4) | none | tq-local-to-uniform: none (Q155) |
| 92–110 | Types a proof of thm-product-2 (item 9); writes thm-tube from memory (item 12) | Five criteria; then the stored statement | Self-comparison | pf-product-2-a: produce: seen once. thm-tube: state: reported |
| 110–113 | Reads the closing list | The two-projections attempt; the line on subsequences; two titles out of reach with what is missing (R15); tomorrow: item 2 first | none | none |
| 113–121 | **Override 2.** Opens pf-product-2-c, out of reach, and reads it | The text under "not within reach", with what is missing and the principle declared (R14, R7) | none | a log line, "read while out of reach"; no entry (R15) |

Nothing new is held (3.6): every success came inside the lesson that named its units. The "find the gap" task was set after the learner's own naive attempt of another kind; nothing recomputed it (Q56).

**Finding it for oneself (H18).** The run has no rule for recommending what to find (Q52). The lesson offered one discovery, the gap in the slice attempt, which ends on the question thm-tube answers. D2's rule (prerequisites held, a gap of one move, a check a machine can make) would add thm-tube as the missing lemma, and whether "Y compact" can be dropped, checked on ex-hyperbola. Without a judge, "found" means a hint level (the run has none; Q118), a checked instance or a self-comparison; none certifies an argument (Q93).

*The spoiler (Q130).* The plan named thm-product-2 by its statement before anything could be found; the lesson states thm-tube before the proof that needs it; the closing list states results not yet met. D2 set this learner "the statement as a conjecture" to find while its own opening screen listed it. Proofs could be found, statements never; hiding them needs neutral labels, which H3's "where else" panels defeat (Q69).

**The day after (H17).** D2 split thickening from extending by whether the target statement is held. Under R19 nothing is held after the first sitting, so all work the next day extends. With "met" for "held", thickening is an outline from a blank page, item 2 and pf-product-2-a-inline. The cut's one use of thm-product-2, pf-product-n-induction, needs a new statement and three new units, and the bridge from thm-tube to thm-closed-projection waits on def-closed-map: whatever thickens by a connection also extends (Q53).

**The long life of the theorem (H13, H23).** D2 planned recalls at widening gaps in changing forms (3.6) `[assumed; source located, read in part and in full; studied mostly young adults and undergraduates on verbal material; field A]`, though the meta-analysis supports spacing, not widening gaps; and later regeneration from the statement and the technique instead of recitation `[assumed, not read; field A]`. D2's protected set admits a proof after one unaided reproduction following a delay, and under R18 a typed proof never passes "seen once", so this proof never enters it and H23's first duty has no object here (Q82, Q83). As the profile grows, R13 brings B1 within reach with def-closed-map, B2 with def-product-n as well, and C with filters and ultrafilters, so the theorem gains proofs for years; nothing says when each is offered or whether reading it thickens (Q54, Q53).

**What a lock does, as assumed.** A lock withholds recommendation and forbids nothing (R14). Units out of reach appear by title with what is missing, no hours; reading one is logged and moves no entry (R15). A refutation with its witness out of reach shows as "false; witness beyond reach" and enters no answer key (R16). Designers differed: counts first, or titles by default; "told, not shown" recorded, or nothing (Q38, Q40). Under R14, "unlocked" means only "may be recommended". The second override shows three gaps. "What is missing" has no set depth: two units directly and four in all for pf-product-2-c, four and seven for pf-product-2-b2; the run's screen showed all (Q40). A need outside the cut has only words (Q153). And the log records a proof read above four unread units, neither a status nor a debt (Q39, Q155).

**Where it failed.**

- *H15 (Q44, Q37, Q39).* A proof needing nothing beyond its statement emptied the second clause; R17 set the first proof against the cost ordering. R13 tells learner (c) they cannot read a theorem they can prove (Q115), and has no place for a debt.
- *Uncomputable rows.* Needs outside the cut leave the reach of thm-heine-borel, and learner (d)'s row, partial (Q153); with no rule for old evidence, learner (e)'s row cannot be computed (Q84).
- *Orderings without hours (Q45, Q46, Q51).* No ordering of routes holds without a cost for each proof text. On seed guesses fewest hours gives the novice A′ or an unreviewed proof and sends the learner with a target round the theorem; a date cannot be served at all.
- *From the target down (Q112).* The descent met three undecidable points.
- *The sitting (Q93, Q155).* The only unaided work wrote nothing and nothing new was held. A stuck learner had no help (Q118); the plan was not recomputed after an override (Q138).
- *Spoilers, thickening, protection (Q130, Q53, Q82, Q83).* A titled statement cannot be found; under R19 nothing was there to thicken; the proof never entered the protected set.

### 3.9 Making, checking and keeping the library

This runs designer D5's design on the cut of 3.1. Agents wrote every unit and nobody reviewed any: all 46 are draft (assumed; Q101).

**What the pinned Mathlib holds, and what the anchors claimed.** Mathlib proves the theorem for subsets in nine source lines by ultrafilters, pushing an ultrafilter on X × Y forward along both projections and combining the limits `[M-formal: IsCompact.prod]`: that is pf-product-2-c. Searches by name and conclusion found no proof by A, A′, B1 or B2; one under another name would escape them. thm-closed-projection comes from proper maps by the same argument, thm-product-n from Tychonoff's theorem `[M-formal: isClosedMap_fst_of_compactSpace; Pi.compactSpace]`; a relation form of the closed projection is derived from the tube-lemma family `[M-formal: IsClosed.relPreimage_of_isCompact]`.

The anchor check is a generated file of `#check @Name` lines after `import Mathlib`. A passing build shows only that each name resolves to a declaration Mathlib accepted, not its kind, statement, hypotheses, proof or coverage `[I]`; whether it passes at the pin was not established. The theorem's retired node, five of its prerequisites and six neighbours carry 24 anchor entries naming 23 declarations, classed below by one agent and again by a second who had seen the first's table `[I]`; the node's other 23 prerequisites were not examined. The node itself, marked `verification: formal`, has one anchor, `IsCompact.prod`: more general, proved by neither of its routes, silent on n factors and boxes.

| class of anchor entry | entries | example |
|---|---|---|
| not a theorem | 4 | `IsCompact` (a definition); `isCompact_Icc` (a class field) |
| more general than the clause it stands for | 7 | `IsCompact.prod` (subsets of any two spaces) |
| one direction of a taught equivalence | 1 | `Continuous.prodMk` |
| the same statement | 6 | `isClosedMap_snd_of_compactSpace` |
| another formulation, needing a bridge | 6 | `isProperMap_iff_universally_closed` |

What "verified" may say:

| what is shown | what would support it | thm-product-2 today | pf-product-2-a today |
|---|---|---|---|
| "a declaration of this name exists" | `#check @IsCompact.prod` | the most the retired anchor certifies; not run here | nothing |
| "statement formalised" | Archē's cover-form statement type-checks | no; planned | — |
| "statement proved" | a kernel-checked proof of exactly that statement | no; would follow from proof C and a bridge | — |
| "this proof formalised" | a step-aligned formal proof of the unit | — | no |
| "assumes no principle" | an import certificate on the file holding the proof | — | no |

Once the bridge compiles, the honest sentence is D5's: "the statement is proved in Lean, by a proof you have not been shown". Today a name resolves.

**What "machine-checked" can mean, kind by kind.** Designer D5's residues, carried onto the cut:

| kind, in the cut | what a machine could check | what it cannot |
|---|---|---|
| definition (def-) | a formal counterpart type-checks; its equivalence with Mathlib's definition is kernel-checked | that the sentence a learner reads says what the formal definition says (Q99); which form heads (R2) |
| theorem (thm-) | a formal statement type-checks and has a kernel-checked proof; a term matches it to a Mathlib declaration | the same link to the sentence; conventions the sentence leaves unsaid, such as the empty space (R8) and universes |
| proof (pf-) | a formal proof with one block per numbered step compiles, each block citing only declarations matched to the units its step names; an import certificate backs "assumes no principle" (R7) | that each prose step says what its block states; whether blocks can follow the steps at all (Q102) |
| technique (tq-) | that formal counterparts exist (`IsCompact.induction_on`, `IsCompact.elim_nhds_subcover`); a "uses technique" edge where a formal step cites one | the cue, slots, failures and name (R21); uses made without citing a counterpart, which is how every tag of R11 was set (Q25) |
| example, refuted claim (ex-, claim-) | each claim "this object has this property" or "this object refutes that statement" as a formal theorem | the role in each use, and that use's needs (R6) |
| connection (3.2) | for "cites", that the formal proof cites the target and the reason names an existing step; for a bridge, that it compiles | the reason's sentence; "variant of" and "tells apart"; an entry missing from a must-know list (Q125) |
| explanation (3.4) | a lint: each assertive sentence links to a unit or is typed as a heuristic with a failure example | whether it explains; any gloss (Q63) |

The first link, from the learner's sentence to the formal statement, is checked by nothing (Q99), and the word covers no technique or explanation as a whole (Q101).

**The Lean plan (P8).** Designer D5's layout, mapped onto the cut, with Archē's own cover definition and one bridge (assumed; Q103). Nothing was compiled.

| file (planned) | units of the cut | certificate |
|---|---|---|
| `Arche/Compact/Cover/Basic.lean` | the cover form of def-compact; singletons, finite unions and thm-continuous-image re-proved | `assert_not_exists Ultrafilter` |
| `…/Cover/Tube.lean` | thm-slice-continuous; thm-tube with pf-tube; pf-product-2-a; pf-product-2-a-inline | the same |
| `…/Cover/ClosedProj.lean` | thm-tube-iff-closed-projection; thm-closed-projection; thm-preimage; pf-product-2-b1 | the same |
| `…/Cover/Finite.lean` | thm-rebracketing; pf-product-n-induction | the same |
| `…/Bridge.lean` | the cover form of def-compact ⇔ Mathlib's `CompactSpace` | none: it imports Mathlib's compactness |
| `…/Match.lean` | one term per statement unit and form, built from Mathlib's declaration | the directions that compile |
| `…/Ultra.lean` | pf-product-2-c: Mathlib's proof, re-exported with step labels | none |
| `Arche/Audit/Cites.lean` | the constants each proof term cites directly | — |
| not in the first pass | pf-converse-km; pf-product-2-b2; the three proofs of thm-closed-box | — |

Matched by type, not name (the space form is unnamed at the pin); declarations `[M-formal]`, not compiled; relations `[I]`:

| unit | nearest declaration at the pin | relation |
|---|---|---|
| def-compact | `IsCompact`, `CompactSpace`; `isCompact_iff_finite_subcover` | another definition, by filters; equal to the cover form through the bridge |
| def-product-2 | `instTopologicalSpaceProd`; `isOpen_prod_iff` | another definition, an infimum of induced topologies; rectangles are a theorem |
| thm-tube | `IsCompact.eventually_forall_of_forall_eventually`; `generalized_tube_lemma` | no declaration of this shape: one in "eventually" language, one more general |
| thm-closed-projection | `isClosedMap_fst_of_compactSpace` | same statement |
| thm-preimage | `IsProperMap.isCompact_preimage` | weaker: it assumes continuity, which the unit does not |
| thm-converse-km | `isProperMap_iff_universally_closed` with `isProperMap_const_iff` and a homeomorphism | another formulation, for maps; as a converse it asks less, since test spaces lie in Y's universe only |
| thm-product-2 | unnamed instance `CompactSpace (X × Y)`; `IsCompact.prod` | same; the subset form is more general |
| thm-product-n | `Pi.compactSpace` | more general, with products as functions on an index type, not tuples |
| prin-ultrafilter-lemma | `Ultrafilter.exists_le` | a theorem, from Zorn's lemma; not an axiom |
| ex-sorgenfrey-line, claim-lindelof-product | `Counterexample.SorgenfreyLine`, in the separate Counterexamples library | outside what the anchor check imports; nothing there on the Lindelöf property |

Each proof is stored as numbered steps, one labelled formal block each, and an audit checks that a block cites only the units its step names. That checks skeleton and citations, not prose; tactics may blur steps. D5 aligns A and B1, not B2; designer D1 would mark proofs by another idea "human-reviewed only". The run takes D5's plan (assumed; Q102).

R7 declares the ultrafilter lemma on pf-product-2-c alone; that the other proofs assume nothing is a negative claim, on which the certificates disagree (Q15):

| certificate | what it says | the one-line proper-map proof of thm-product-2 | a cover proof citing Mathlib's finite-union lemma |
|---|---|---|---|
| direct citation | the proof's own term names no ultrafilter constant | passes, though it reaches ultrafilters | passes |
| transitive closure | no ultrafilter constant is reached | fails | fails: that lemma is proved with ultrafilters |
| imports | no ultrafilter constant exists in the file | cannot be written there | cannot be written there; basics must be re-proved on minimal imports |

The run takes imports for "assumes nothing" and direct citation for "cites" (assumed; Q15). By a parser's count, the files defining compactness and the product topology import no ultrafilters; Mathlib itself confirms the first. The axiom report cannot help: the ultrafilter lemma is a theorem there, and classical choice is expected throughout (not run), so nothing certifies "uses no choice".

**Review by one person.** D5 assumed that agents write everything, from facts notes, and that one person reviews on "a small daily budget" (the repository's words). The reviewer sees statement matches, house rulings (R2, R3, R8), the form of thm-tube, sameness verdicts (R9) and technique units; never proof prose, reasons, example roles, explanations or exercises, which learners read most. Designers D3, D4 and D6 relied on a person outside that list, for item keys (Q71), step tags (Q25) and unsourced glosses (Q63). The run adds the reasons of 3.2 and the must-know lists of 3.3, which nothing checks for omissions (Q125). None was budgeted (Q100). Two choices were never made: that agents write everything (Q136), and that one reviewer can judge any unit at any level, though H11's sources reach the Stacks project and Kerodon (Q137). One person's time is bounded and H4's library is not, so the reviewed share falls as it grows `[I]`.

**Simpler proofs (H8), importance (H11), unity (H9).** Target n factors; D5's six measures, then the cut's:

| measure | order, simplest first |
|---|---|
| minutes from a start knowing no filters (seed guesses) | A; C with the ultrafilter lemma as a principle; B1; B2; C with the lemma proved |
| minutes from a start knowing filters and the lemma (seed guesses) | C, A, B1, B2 |
| steps of the main argument | C; A after one lemma; B1 after two |
| logical strength | A = B1 = B2, then C |
| formal length | C (read), then A and B1 (guessed) |
| reach beyond the theorem | C, B2, A |
| must-know list of 3.3, for a learner who can read the statement | A′ (empty), A (3), C (4 and a principle), B1 (8), B2 (9) |

D5's six gave four orders, A first by two and C by four (Q47). The minutes are seeds, and D5's flip with the start rested on a direct ultrafilter proof for n factors, which the cut lacks (Q122). On the cut the order depends on holdings: A before C for a learner who can read the statement, a tie for learner (c) of 3.8 `[I]`. Nor is "shorter" automatic: A′ re-cuts its route's units.

For the goal thm-closed-box, D5's three formulas give, on the cut `[I, computed here, unchecked]`:

| formula | thm-product-2 | thm-tube | tq-local-to-uniform |
|---|---|---|---|
| necessity: share of the seven routes that contain it | 5 of 7 | 3 of 7; 4 if A′'s inlined argument counts (Q16) | 0: routes hold statements and proofs only |
| hours saved by its presence | no hours in the run (Q46); 0 on D5's seeds | the same | 0 |
| used-by: proofs that cite it | 1 | 2 | 0 by citation; 4 if R11's tags count |

On routes a technique scores zero (Q48). Drop the two proofs of thm-closed-box that bypass the theorem and its necessity is 5 of 5: a computed canon moves with every proof added.

D5 sorted fourteen links, most into other areas:

| class | links | what the class could not hold |
|---|---|---|
| connection between statements | 7 | two (a spectrum's quasi-compactness; the compactness theorem of logic) connect at def-compact and have "no connection is known" at thm-product-2 (Q36) |
| connection true of one proof and false of another | 3 (separating compact sets in a Hausdorff space; Lindelöf × compact; uniform continuity and the Lebesgue number) | a link that ends on a proof |
| analogy with a dictionary | 2 (proper morphisms of schemes; a computational reading of compactness), both carried from memory `[M-unverified]` | entries that fail (one, for schemes), with nobody named to check them |
| resemblance | 1 ("compact sets behave like finite sets") | a slogan most sources teach, which predicts falsely |
| none | 1 (Baire, partitions of unity, the finite intersection property) | contrast |

Every link into another area ends outside the cut, so a one-theorem cut cannot hold H9's cross-area unity (Q34, Q110).

**Sources (H11).** As read by one agent on 29 November 2026, several pages in part, some re-checked by a second on 30 November `[O]`; licences as stated, not legal advice.

| source | its unit | holds the two-factor theorem? | separates statement and proof? | records prerequisites how | licence |
|---|---|---|---|---|---|
| Topospaces | typed wiki page | no: a table row, two links to missing pages | no | "facts used" annotations; per-step columns | CC BY-SA 3.0 |
| ProofWiki | page per theorem, subpage per proof | yes, as a false "if and only if" | yes, where it has several proofs | a link at each step | CC BY-SA 3.0 and GFDL |
| Stacks project | permanent tag | no: arbitrary products only | no | cross-references in proofs; definitions not counted | GFDL (COPYING: version 1.2) |
| nLab | page with numbered items | as a corollary and as a section, three proofs on three pages | no | links in prose | informal permission |
| Wikipedia | article | an item in a list | no | links | CC BY-SA 4.0 |
| Mathlib | declaration | yes, for subsets; the space form an unnamed instance | no: the proof has no address | imports; constants in proof terms | Apache 2.0 |
| Tau Ceti | declaration on top of Mathlib | none found in the 23 of 49,848 files searched, which reuse Mathlib's | as Mathlib | as Mathlib | Apache 2.0 |
| π-Base | record per space, property, trait | no: holds the Sorgenfrey plane as a space, but cannot state that compactness passes to products | does not apply | deduction over one-space implications | CC BY 4.0 |
| Kerodon | tag | nothing found | — | — | none found |
| Morris | numbered item in a book | yes, for n factors | no | order of the book | all rights reserved |
| Clark | numbered item in notes | yes, as a corollary | no | order of the notes | none found |
| Bradley–Bryson–Terilla | numbered item in a book | no: Tychonoff, proof deferred | no | order of the book | open access; licence not confirmed |

They disagree on the "same" result at twelve places, among them the meanings of "compact" and "proper", space or subset, two factors or n, and four tube lemmas; R2, R3, R8 and the cut's point-form thm-tube take sides on six. One agent, redoing the mathematics and following links, found seven errors `[O]`, each check written out `[M-here, single agent]`; on 30 November a second agent found the ProofWiki statement and step and the nLab hypothesis still there `[O]`:

| source | error | refuted by, or how found | what would catch it |
|---|---|---|---|
| ProofWiki | the theorem as "if and only if" without "non-empty" | ∅ × ℝ, by the site's own convention | a formal statement, if the text matches it (Q99) |
| ProofWiki | a step misstates an inclusion | redoing the step | a step-aligned formal proof |
| ProofWiki | a prerequisite link to a page lacking the fact | following the link | a citation audit |
| Topospaces | "compact implies sequentially compact", stored as a relation | ex-cantor-cube | a formal statement |
| nLab | a hypothesis on the wrong factor | the hyperbola inside [0, 1] × ℝ | a formal statement |
| nLab | a pointer to notes that now hold another proof | following the pointer | nothing; it does not arise in text written fresh |
| Wikipedia | a sentence left from a withdrawn proof, deriving the theorem from a restatement of itself | reading the wikitext | the same |

"In Archē's own words" (Q105) needs a ruling at each disagreement (Q10) and writers who see facts notes, not sources; short statements still overlap, and pf-converse-km keeps the structure of an nLab proof. Archē's licence, deciding what share-alike and GFDL text may be adapted, is undecided. The fallback (Q104) brings the filter definition, the subset form, proof C alone and no technique, reversing R2, R3, R10 and R17. H11's list omits ProofWiki and π-Base, the only sources read holding proofs or examples as units.

**Build order (P9).** Gaps on routes demand only units on a chosen route, and routes hold statements and proofs: no technique, example or refuted claim lies on one. With the shortest lists as cost, learner (b)'s route to thm-product-2 ends in pf-product-2-a-inline and learner (d)'s to thm-heine-borel in pf-closed-box-subdivision (3.8): 8 of 46 units demanded, never thm-tube, B1, B2, C or the converse `[I, computed here, unchecked]`. Counting a gap needs a stub for the missing unit (Q153) and hours for unwritten ones (Q46; Q106).

What must exist before a theorem is offered was set three ways (Q121). Under designer D2's standard (a proof, a counterexample per hypothesis, a neighbour told apart) thm-product-2 would not be offered: it has five proofs and two such neighbours, but the cut records no non-instance for either hypothesis (X × ℝ would serve). D5's warning that "finite" in thm-product-n lacks a counterexample can never clear: the statement holds for any family of compact spaces `[M-formal: isCompact_pi_infinite]`. Nothing says when a theorem has enough proofs (Q122): the notes list fourteen, designers kept four to seven by eye, the cut five, and sameness verdicts grow with the pairs: ten for five proofs, ninety-one for fourteen. The notes' three reconstructed proofs, in no source read and checked only by their author, lie outside the cut, yet on seed guesses one is the cheapest unlock; a learner's proof matching no stored proof has no way in (Q123; Q42).

**Identity and change.** The run's identifiers are readable with a kind prefix (assumed; Q11); designer D1 assumed frozen readable identifiers, D5 opaque ones with tombstones. The cut's folds are splits waiting: def-compact (spaces, subsets), thm-rebracketing and thm-ultrafilter-coordinates (two facts each), thm-compact-iff-ultrafilters (only its "if" half assumes the lemma), and ten theorem units holding their proof. Unfolding one, or promoting a move to a technique (3.7), changes the kind, so a kind prefix cannot be permanent. Edges are re-pointed by reading the citing step, confirmed by audit only where a proof is formalised. R19 keeps one status word per unit and facet; nothing records whether learner (b)'s evidence for def-compact concerned spaces or subsets, so a split copies "held" to both or drops it. Tagged events (designers D4, D5) can be recomputed only for splits the tags foresaw. A correction of meaning voids evidence whose key changed and raises what the learner is told (Q92).

**Where it failed.**

- *"Verified" (Q99, Q102).* At best the statement is proved by a proof the learner never sees; nothing checks the taught proof against its text.
- *Lean and review (Q103, Q100, Q136, Q137).* The plan is a sketch; four designs leaned on a reviewer whose time and competence nobody counted; who writes was never decided.
- *H8, H11, H9 (Q47, Q48, Q34, Q110).* "Simpler" depends on holdings; importance has three answers and gives the technique zero on routes; cross-area links leave a one-theorem cut.
- *Sources (Q104, Q105).* Twelve disagreements need rulings; seven errors surfaced only by redoing the mathematics and following links.
- *Offering (Q106, Q121).* Route gaps never ask for techniques, examples or second proofs; D2's standard withholds the theorem.
- *Identity (Q11).* The folds are splits waiting; per-unit status cannot follow them.

### 3.10 Examples and near neighbours

**Examples as units.** The run takes an example unit to be the object, each use a connection with its own check and needs (R6; Q08); the object in one role, and the family (ex-finite-times-compact; the powers of {0, 1}), stay open. The gathering recorded thirty examples and sixty-seven rows of use. One agent checked all but three, some in part; Terasaka's space in βℕ [M-text: Terasaka 1952], a Dowker space and the Michael line [M-unverified] rest on citation. Twelve serve three or more uses. In ten of those twelve, what must be known changes with the use: ex-cantor-cube needs coordinatewise convergence for one refutation and Tychonoff's theorem for another. The check too: ex-unit-square is an instance of thm-product-2 only given "[0, 1] is compact".

The hubs (Appendix F): ex-hyperbola, against thm-tube, thm-closed-projection and three outside statements; the intervals (−1/n, 1/n), the bare mechanism of those failures; the powers of {0, 1}, four questions; two cofinite spaces, no separation axiom; ex-sorgenfrey-line, three neighbours; ω₁ × (ω₁ + 1), normality against a compact factor.

**Near neighbours (H1's third leg).** Each row puts another property in place of "compact"; no definition carries a separation axiom (R8; Q10). "One factor compact": does X × K have it whenever X does and K is compact? A one-point space has every property here, so a failure for two factors extends to more by one-point factors ("no (pad)", same status). [M-here]: proved by the gathering agent; "re-checked": re-derived here by a second agent; "3.10": first argued here, re-derived once at reconciliation. "no": can fail. Mathlib: pinned source, read, not compiled; Counterexample names lie in its separate Counterexamples library, beyond the anchor check.

| property | product of two | countable product | arbitrary product | one factor compact | witness or reason | status |
|---|---|---|---|---|---|---|
| Compactness | yes | yes | yes | yes | Two: thm-product-2. Countable and arbitrary: Tychonoff's theorem. One factor compact: thm-product-2 again. | two: [M-formal: IsCompact.prod]; countable, arbitrary: [M-formal: isCompact_pi_infinite]; over ZF the arbitrary case is equivalent to the axiom of choice: [M-text: Herrlich 1997] |
| Sequential compactness | yes | yes | no | no | Two: thm-seq-product-2; extract a subsequence on which the first coordinate converges, then a further one for the second. Countable: nested infinite sets N₁ ⊇ N₂ ⊇ ⋯ with the k-th coordinate convergent along N_k; the k-th element of N_k, for k = 1, 2, …, gives a subsequence along which every coordinate converges. Arbitrary: in ex-cantor-cube, {0, 1}^𝒫(ℕ), let fₙ(A) = 1 if n ∈ A, else 0; along any n₁ < n₂ < ⋯ the coordinate A = {n_k : k odd} alternates, so no subsequence converges. This uses continuum many factors; the least number of factors at which a product can fail is the distributivity number 𝔥 ≤ 𝔰, and 𝔰 for powers of {0, 1}. One factor compact: a one-point space times the cube, which is compact and so also refutes claim-compact-sequentially-compact. | two, countable, arbitrary: [M-here, re-checked]; the countable case uses dependent choice; 𝔥, 𝔰: [M-text: Lipparini 2022, read in part; primary sources not read]; the cube's compactness: [M-formal: Function.compactSpace] |
| Countable compactness (each countable open cover has a finite subcover) | no | no (pad) | no (pad) | yes | Two: Terasaka's countably compact R ⊆ βℕ, with R × R not countably compact; or Novák's pair X, Y ⊆ βℕ, each countably compact, with X ∩ Y = ℕ, where {(n, n) : n ∈ ℕ} is infinite, closed and discrete in X × Y. One factor compact: for a countable cover 𝒲 of X × K and each finite ℱ ⊆ 𝒲, let U_ℱ be the union of the open U with U × K ⊆ ⋃ℱ; by thm-tube these countably many sets cover X, and finitely many suffice. | two, pad: [M-text: Terasaka 1952, read in full; Novák 1953 not read]; the argument given Novák's pair [M-here, re-checked], with facts on βℕ from memory; one compact: [M-here, re-checked; M-text: Mynard 2010] |
| Lindelöf property | no | no (pad) | no (pad) | yes | Two: ex-sorgenfrey-line refutes claim-lindelof-product. The line is Lindelöf (the points not inside some Euclidean (x, b) with [x, b) in a member of the cover are countable, by an injection into ℚ; the rest is a union of such (x, b), countably many of which suffice because ℝ is second countable). In its square the antidiagonal {(x, −x)} is closed, discrete and of size 𝔠, and a closed subspace of a Lindelöf space is Lindelöf. One factor compact: as for countable compactness, taking countably many U_ℱ. | [M-here, re-checked] throughout; one compact also [M-text: Mynard 2010] |
| Pseudocompactness (each continuous real function is bounded) | no | no (pad) | no (pad) | yes | Two: Novák's pair (Terasaka's R × R likewise); the function equal to n at (n, n) and 0 elsewhere is continuous, since D = {(n, n)} is closed and each of its points is isolated, so D and its complement are open; it is unbounded. One factor compact: for continuous f on X × K with K non-empty, g(x) = max over y ∈ K of \|f(x, y)\| is continuous ({g < c} is open by thm-tube, {g > c} because projections are open maps), hence bounded. | two, pad: existence [M-text: Terasaka 1952], the function [M-here, re-checked]; one compact: [M-here, re-checked; M-text: Mynard 2010] |
| Paracompactness (each open cover has a locally finite open refinement) | no | no (pad) | no (pad) | yes | Two: the Sorgenfrey line is paracompact: a cover is refined by clopen intervals [x, b), countably many C₁, C₂, … suffice, and the sets Cₙ ∖ (C₁ ∪ ⋯ ∪ Cₙ₋₁) form a disjoint, hence locally finite, open refinement. Its square is Hausdorff and not normal, and a paracompact Hausdorff space is normal. One factor compact: the open U with U × K finitely covered cover X; refine them locally finitely and cut each V × K by its finitely many members. | line paracompact: [M-here, 3.10]; plane not normal: [M-formal: Counterexample.SorgenfreyLine.not_normalSpace_prod]; paracompact Hausdorff implies normal: [M-formal: NormalSpace.of_paracompactSpace_r1Space]; one compact: [M-here, re-checked; M-text: Wikipedia] and an unnamed instance in Topology/Compactness/Paracompact.lean [M-formal] |
| Normality (disjoint closed sets lie in disjoint open sets) | no | no (pad) | no (pad) | no | Two: the Sorgenfrey plane: every subset A of the antidiagonal L is closed, and separating each A from L ∖ A would inject 𝒫(L), of size 2^𝔠, into 𝒫(ℚ²), of size 𝔠. Also ω₁ × (ω₁ + 1). One factor compact: ω₁ × (ω₁ + 1), where ω₁ + 1 is compact Hausdorff; the diagonal and ω₁ × {ω₁} cannot be separated. | Sorgenfrey plane: [M-formal: Counterexample.SorgenfreyLine.not_normalSpace_prod] and [M-here, re-checked; M-text: Wikipedia]; the line itself normal: an unnamed CompletelyNormalSpace instance in Counterexamples/SorgenfreyLine.lean [M-formal] and [M-here, re-checked]; ω₁ × (ω₁ + 1): [M-formal: Counterexample.Omega1Space.product_of_normal_not_normal], a negated universal statement whose proof uses this witness, and [M-formal: Counterexample.Omega1Space.not_normalSpace_Iio_prod_Iic_omega_one] |
| Limit point compactness (each infinite subset has a limit point) | no | no (pad) | no (pad) | yes | Two: Terasaka's space or Novák's pair; its spaces are T₁, where this property is countable compactness. A simpler pair without T₁: not checked here. One factor compact: if π_X(A) is infinite, take a limit point x₀; were no (x₀, y) a limit point of A, each y would have a rectangle U_y × V_y meeting A at most in (x₀, y); finitely many V_y cover K, and the intersection of their U_y meets π_X(A) at most in x₀. If π_X(A) is finite, one slice holds infinitely many points of A, and K supplies the limit point. | two, pad: existence [M-text: Terasaka 1952], the failure [M-here]; one compact: [M-here, re-checked], found in no source read (Q123) |
| Local compactness: a compact neighbourhood at each point | yes | no | no | yes | Two: K × L, compact by thm-product-2. Countable: ℝ^ℕ (or ℕ^ℕ); a neighbourhood of a point contains a basic set with Uₙ = ℝ for n ≥ m, so if it were compact its image ℝ under πₘ would be compact. One factor compact: a compact space has the property. | two: [M-here, re-checked] and an unnamed instance in Topology/Compactness/LocallyCompact.lean [M-formal]; countable: [M-here, re-checked]; one compact: [M-here, 3.10] |
| Local compactness: a base of compact neighbourhoods | yes | no | no | no | Two: inside a rectangle U × V take compact neighbourhoods inside U and inside V. Countable: ℝ^ℕ, as above. One factor compact: a one-point space times ℚ ∪ {∞}, the one-point compactification of ℚ (open sets: those of ℚ, and the complements of closed compact subsets of ℚ with ∞ added). It is compact. A compact neighbourhood of a rational q inside (q − 1, q + 1) ∩ ℚ would be a compact subset of ℝ containing some (q − ε, q + ε) ∩ ℚ, hence closed in ℝ and containing irrationals. | two: [M-formal: Prod.locallyCompactSpace]; countable: [M-here, re-checked]; one compact: [M-here, 3.10] (the gathering carried this witness from π-Base unchecked) |
| σ-compactness | yes | no | no | yes | Two: the sets Kₙ × Lₘ, compact by thm-product-2. Countable: ℕ^ℕ (or ℝ^ℕ); for compact K₁, K₂, … each πₙ(Kₙ) is finite, bounded by some bₙ, and (b₁ + 1, b₂ + 1, …) lies in no Kₙ. One factor compact: a compact space is σ-compact. | two: [M-here, re-checked] and an unnamed instance in Topology/Compactness/SigmaCompact.lean [M-formal]; countable: [M-here, re-checked]; one compact: [M-here, 3.10] |
| Metrisability | yes | yes | no | no | Two: the larger of the two distances. Countable: a weighted sum of truncated distances. Arbitrary: with uncountably many T₁ factors of at least two points, as in {0, 1}^𝒫(ℕ), the product is not first countable: countably many basic neighbourhoods of a point restrict countably many coordinates, and a neighbourhood restricting any other coordinate to a proper open set contains none of them. One factor compact: K need not be metrisable (two points, two open sets). | two: [M-formal: TopologicalSpace.metrizableSpace_prod]; countable: [M-formal: PiCountable.metricSpace], a metric on a countable product of metric spaces, built on the product uniformity; arbitrary: [M-here, re-checked]; one compact: [M-here, 3.10] |
| Connectedness | yes | yes | yes | no | Two: X × Y is the union, over (x, y), of the connected sets ({x₀} × Y) ∪ (X × {y}), which all contain (x₀, y₀). Countable and arbitrary: with the product topology. One factor compact: K need not be connected (two points, discrete). | two: [M-here, 3.10]; countable, arbitrary: [M-formal: isConnected_univ_pi]; one compact: [M-here, 3.10] |
| Hausdorff property | yes | yes | yes | no | Two points that differ, differ in one coordinate; pull back disjoint open sets. One factor compact: K need not be Hausdorff (two points, two open sets). | [M-here, re-checked]; countable, arbitrary: [M-formal: Pi.t2Space]; one compact: [M-here, 3.10] |

Nine of the 56 cells rest on Terasaka's space or Novák's pair [M-text: Terasaka 1952]; the rest are proved in this session or stated in the pinned Mathlib or its Counterexamples library. The cut has units for three rows (thm-product-2; thm-seq-product-2 with claim-compact-sequentially-compact; claim-lindelof-product, its property outside); the rest would be units under R1 (Q153).

**What the tube lemma rescues.** Five properties fail for two factors and survive a compact factor. Four proofs cite thm-tube (each x has an open U with U × K finitely covered); the fifth, for limit point compactness, repeats the pattern of pf-tube. The property of X then replaces X's compactness in pf-product-2-a: a countable subcover, a finite subcover of a countable cover, a locally finite refinement, a bound, a limit point. So tq-local-to-uniform does the step over K in all five, and these neighbours show where else it works; R11 tags none of them (Q25). A compact factor cannot rescue what a compact space may lack; normality fails even against a compact Hausdorff factor.

**Where false statements live.** Thirty-two cells say "no"; under R5 each is a refuted claim (assumed; Q07), twenty without the padded cells. Designer D3 held the table as one unit. The Counterexamples library of the pinned Mathlib keeps the normality claim inside a negation, product_of_normal_not_normal, with ω₁ × (ω₁ + 1) in its proof, and the Sorgenfrey plane in another declaration; one content state on the claim hides which witness was checked (Q101).

**Witnesses out of reach.** Three rows rest, for two factors, on Terasaka's space or Novák's pair, built in βℕ by a transfinite recursion of length 2^𝔠 that nobody here re-derived (Terasaka's paper read, Novák's not); π-Base reports a standard book's construction of Novák's space wrong. R16's "false; witness beyond reach" (assumed; Q43) does not separate "beyond this learner" from "unverified". The run's learner can reach the rescues, not the failures.

**Other statuses (Q129).** Whether {0, 1}^ℵ₁ is sequentially compact is independent of ZFC [M-text: Lipparini 2022; Blass 1994; primary sources not read]; the countable case uses dependent choice; a table for "finite" would meet a cell reported open: whether the box product ℝ^ℕ is paracompact without the continuum hypothesis [M-unverified].

**No rule for the set (Q113).** The rows are one agent's list, each changing one word; the designers' sets had three, two, twelve and one members. Designer D6's check of explanations against it is no more complete than the list (Q62). When neighbours are met is also open (Q114).

**What outside sources could not express.** π-Base (read in part by the gathering agent) holds spaces, properties, and theorems about one space. X × Y can be a space there, not the product of X and Y, so the torus's compactness is asserted by hand. Product behaviour is free text on 59 of 251 property pages (pattern search), and none of the six properties failing for two factors records the failure. Nine of the thirty examples are not spaces (subsets, maps, covers, functions). A pattern search of the pinned Mathlib found no product statement for the Lindelöf property or countable compactness, and no pseudocompactness or limit point compactness; its Counterexamples library's refutations are negated theorems, none on the Lindelöf property.

**Where it failed.**

- *One example (Q08).* A fact several uses share ("H is closed"; "the Sorgenfrey line is Lindelöf") has no home under R6 (Q158). The closed box is an example in the gathering and a theorem in the cut.
- *False statements (Q07).* Up to thirty-two refuted claims for one theorem; for normality two witnesses, two checks, one inside a negation.
- *Trust (Q43).* Nine cells rest on a witness this learner cannot check and the library has not verified.
- *Definitions (Q10).* One cell flips with the definition of local compactness; a book with a separation axiom in "paracompact", "pseudocompact" or "normal" prints another table.
- *Sources.* Neither π-Base nor the pinned Mathlib can hold the table as data, or a cell whose status is unknown (Q129).

## 4. Findings

Each finding says what was found, on what evidence and of what grade, which hypotheses it bears on, what it means for Archē, and how much confidence is held. The objections raised against each finding by the second agents, and the answers, are in section 7 under the same number.

All twelve rest on one theorem. None is known to generalise.

### F1. The formal library does not check what is taught

**Found.** The pinned Mathlib defines compactness by filters, not open covers, and proves the product theorem (`IsCompact.prod`) by ultrafilters. Neither proof the repository teaches was found there. Its tube lemma (`generalized_tube_lemma`) is a stronger statement than the one taught, and its two closed-projection lemmas come from the theory of proper maps, not from a tube argument (a relation form elsewhere does use the tube-lemma family). The repository's anchor check confirms only that a name exists. The retired node for the theorem and eleven nodes around it (five of its prerequisites and six neighbours) carry 24 anchor entries. Of these, 4 are not theorems (a definition, a class, an instance, a class field), 7 are more general than the clause they stand for, 1 gives only one direction of a taught equivalence, 6 are a different formulation that needs a bridge, and 6 say the same as the taught clause. The other 23 prerequisites of the node were not examined.

**Evidence.** The Mathlib source at the pinned commit, read in part by one agent and re-read at every declaration used by a second; nothing compiled `[M-formal]`. The 24 comparisons are judgements, made by one agent and redone by a second who had seen the first's table; they differ on one entry `[I]`.

**Bears on.** H10, P4, P8; also H5, H11.

**Means for Archē.** "Checked against Lean" is not one claim. For a statement it can mean that a formal statement exists, that it matches the sentence shown to the learner, or that it is proved. For a proof it can mean that the statement is proved somehow, or that this proof is. Today only the weakest of these is checked, and the link between the learner's sentence and the formal statement is checked by nothing. If Archē teaches proofs that the upstream libraries do not hold, it needs its own formal proofs (P8) and probably its own cover-form definition with a bridge theorem.

**Confidence.** High on what Mathlib holds. Medium on the anchor counts. The size of the work to formalise the taught proofs is unknown: nothing was compiled.

**Leaves.** Q99, Q101, Q102, Q103, Q107.

### F2. The repository's two proofs share one idea; the second idea lies elsewhere

**Found.** For every pair of spaces X and Y, the tube lemma holds for the pair if and only if the projection X × Y → X is a closed map. The proof is two lines by complements and uses no compactness (section 2.3). So "by the tube lemma" and "by closed projections" start from the same fact in two vocabularies. One way of finishing the closed-projection proof (through the preimage lemma) is the tube-lemma proof step for step. The other way (through the converse, with a test space) does add an idea. A third idea, ultrafilters, is the one the formal library uses; the repository did not hold it. Which of these counts as "the proper-map proof" depends on which of at least three inequivalent meanings of "proper" is in force, and under one of them that proof is circular.

**Evidence.** The equivalence was proved in this session and checked by a second agent `[M-here]`; it is also stated and proved in exactly this form on PlanetMath ("equivalent formulation of the tube lemma", read in full) `[M-text]`. "Same idea" was judged by four tests made up in this session, applied by one agent, re-read once by one designer and re-derived for section 2 `[I]`. That no agreed test of sameness exists is also the view of a mathematician who asked the question in public (Gowers 2007, read in full) `[T]`; Escardó states the per-pair equivalence as a lemma (2009 preprint, read) `[M-text]`.

**Bears on.** H6, H9, H5; P5, P6.

**Means for Archē.** Whether two proofs are one idea is not visible from their names or their lemmas. It needs a stated test, someone to apply it, and a record of the verdict. Unity (H9) did not come out as yes or no: the two statements are one fact, and were still cut into two units and a bridge, because sources, learners and proofs cite them separately.

**Confidence.** High on the mathematics. Medium on the sameness verdicts: the tests are this report's own.

**Leaves.** Q01, Q10, Q12, Q14, Q17.

### F3. Four kinds of unit, each "one thing of one kind", did not survive one theorem

**Found.** Four designers cut the same ground into 83, 40, 38 and 40 units. The rule "a unit is one thing of exactly one kind" (P5) gave no answer in at least seven places: two formulations of one statement; one concept with several equivalent definitions; a technique whose exact form is a theorem; a tempting false statement; a logical principle such as the ultrafilter lemma; the "idea" above several proofs; and an example, whose prerequisites depend on what it is used for. Unit boundaries followed the proofs chosen: a two-line lemma is a unit only because one proof takes that route. Explanations, worked examples and exercises did not attach to single units: each explanation was the idea of one proof, a worked example belonged to a pair of a proof and an example, and an exercise gave evidence about several units at once.

**Evidence.** Six design attempts made blind to one another, and a critic's comparison of them `[I]`.

**Bears on.** H4, P5; also H1, H9, H17.

**Means for Archē.** The data model cannot be fixed from H4 and P5 as written. The same pressure appeared for every kind: something above (a statement, an idea, a technique, an object) and several things below (formulations, variants, forms, uses), with prerequisites and learners' records wanting to attach below and names and connections above. Whether that two-level shape is the answer is itself open.

**Confidence.** High that H4 and P5 are under-specified. Low on what should replace them.

**Leaves.** Q01–Q11, Q17, Q19, Q33, Q58, Q61, Q110, Q115, Q120.

### F4. Prerequisites belong to proofs, and then "a proof within reach" decides nothing here

**Found.** H5 held: the closed box in ℝⁿ has three proofs with three different lists of what must be known, and only one passes through the theorem. It went further: lists differ between variants of one proof and between formulations of one statement. But a stored proof of the two-factor theorem, and a reconstructed one outside the cut, need nothing beyond what the statement itself needs. So H15's second clause, "at least one proof is within reach", never decided anything: once the statement can be read, the theorem is unlocked. What a learner met first was then decided by how lemmas had been factored and by which proof was reviewed. No two designers computed "within reach" by the same rule. Because equivalences are proved in both directions, the prerequisite structure has cycles between alternative proofs, and nobody stated the rule that keeps a learner's record well founded.

**Evidence.** The must-know lists of section 3.3, checked against the proofs of appendix A `[M-here]`; the designers' three rules for reach `[I]`.

**Bears on.** H5, H15, H14; P6, P7.

**Means for Archē.** Unlocking needs a precise predicate before anything can be built on it: which form of each definition, whether cited lemmas need proofs in reach, whether a technique counts, at what strength of evidence. The library also needs a rule of well-foundedness for an and/or structure, which the retired validator (a cycle is an error) does not give.

**Confidence.** High for this theorem. Whether proofs that add nothing to the statement's needs are common elsewhere is unknown.

**Leaves.** Q13, Q37, Q38, Q39, Q44, Q111, Q121, Q125.

### F5. The technique can be written as a unit, but nothing found says where techniques stop

**Found.** The technique of the tube-lemma proof (turn a choice made at each point into finitely many choices that work everywhere) could be written as a unit with a cue, slots, an outline and a list of failures. Five things then went wrong. It has no standard name, and no catalogue or library read holds it as a unit; the one catalogue of techniques read, the Tricki (frozen since 2010, a snapshot online), has no article on it. A project announced in 2025 to build a database of proofs generated by "standard moves" was found late and read only in its announcement; whether it will hold such techniques is not known `[T]`. It has four equivalent formulations, and three of them have declarations in the formal library (one only by one agent's unchecked translation), so it is a technique and a statement at once. "Where else it appears" (H3) turned out to depend on which proofs the library holds: of the two results named as its other contexts, the retired nodes prove one by subsequences and meet the other only inside a proof from sequential compactness, so in the repository the technique lives in one corner of one course. The designers disagreed about its boundary: one result was an instance for one designer and a different method for another. And the regress did not stop. One designer listed the moves made in three proofs of the theorem and found thirty-three; a rule with five tests kept three of them as units, and a rule by frequency kept sixteen; neither stops the regress downwards except by decree, and says nothing about families above a technique or relatives beside it. The step that takes thought, choosing the property to which the technique is applied, is in none of the formulations.

**Evidence.** One designer's enumeration and rule, compared with four other cuts by a critic `[I]`; the reading of catalogues and libraries in section 8 `[O]`; the formal statements `[M-formal]`.

**Bears on.** H3, H4, H1, H7; P5.

**Means for Archē.** H3 cannot be built as written. Three things are missing: a test for when a move earns a unit, a test for when two techniques are one, and a decision whether the library may list a context for which it holds no proof by that technique. The ticket's hard case, teaching related techniques in separate units without rabbit holes, was met only by rules of thumb (at most one technique unit in a lesson; a fixed order among techniques), none of them argued.

**Confidence.** High on the name, the catalogues read, the formal statements and the retired nodes; "no catalogue" is dated to November 2026 and to the sources read. Medium on the regress: the enumeration is one agent's.

**Leaves.** Q18–Q31, Q15, Q16, Q113.

### F6. Two of H1's three senses of understanding could not be measured

**Found.** Items could be written for stating, using and proving the theorem, and for telling it from its neighbours. No item could be written for "what it illuminates", and none for seeing a connection unprompted: only for recognising it, or translating when handed the dictionary. Measuring whether a learner chooses a technique unprompted needs instances the learner has not seen named; about twenty were found, each can be used once, and H3 shows them in advance. Three decoys written by hand were wrong: two drafted as beyond the technique were instances on one designer's reading, and a repair drafted as wrong was valid. "Stated confidence" (H22) had no meaning without saying what is being predicted and how often the judge errs, and nothing outside Archē's own items could show a profile to be false. On the designer's assumed schedule, review asked for about ten times as many items as exist.

**Evidence.** One designer's thirty-eight items and measurement model, with keys re-checked by a critic `[I]`. The claims about memory and testing that the model leans on stay assumptions `[assumed; sources located, read in full, in part or as abstracts; studied mostly undergraduates and young adults on verbal recall, prose and algebra; fields A, G]`.

**Bears on.** H1, H3, H17, H22, H23; P1, P2.

**Means for Archē.** The aim says progress is judged by the understanding itself. On this theorem only part of H1 could be turned into anything observable, and the part that could not is the part that separates understanding from competence. Unseen instances of a technique are a scarce supply that teaching and measurement both spend.

**Confidence.** Medium. The gaps are real for this design; a better designer might fill some of them.

**Leaves.** Q32, Q35, Q68–Q71, Q77–Q92, Q108, Q109, Q119.

### F7. No live AI in a sitting (P3) and checking a typed proof (H20) cannot both hold today

**Found.** Every design that asked the learner to write a proof either called a live judge or fell back on prepared questions and self-comparison, recorded as weak evidence. With no live AI the system could not tell a complete proof from one that says "by the usual compactness argument", nor a proof of the theorem from a valid proof of less. A formal check is the one judge that is reliable today, but it does not say which proof was used, a library lemma can close the goal, and it requires the learner to write Lean. Help for a learner stuck at a point nobody foresaw meets the same limit.

**Evidence.** Four designs and three sample proofs `[I]`. How reliable an AI judge of written proofs is was not established here. A check of recent studies (section 8.5) found none that tests the case the designs feared, a proof whose every sentence is true but one inference invalid; the related studies, mostly of olympiad proofs written by models, found judges erring both ways, lenient in some and harsher than human graders in one undergraduate course `[O; mostly machine-written proofs; one study of undergraduates]`. Undergraduates themselves judged clearly flawed proofs valid about half the time, and mathematicians split on one elementary proof `[O; undergraduates, mathematicians]`.

**Bears on.** H20, P3; also H18, H22, H25.

**Means for Archē.** This is the sharpest conflict between two statements of the vision. The owner has already marked "how written proofs can be judged reliably" as a critical design question; this case gives it three concrete samples and the questions around it: the standard of rigour a proof is held to, what happens when the judge is unsure, and what recourse a learner has.

**Confidence.** High that the conflict is real. Nothing here says how to resolve it.

**Leaves.** Q93–Q98, Q28, Q116, Q118, Q126, Q127.

### F8. Hours, importance and build order are unstable because nothing fixes the units they count

**Found.** No estimate of study time has a source. Two designers who read the same seed figures differ by about a factor of three, and one stretch of ground costs three times as much after being cut into smaller units. The order of the proofs by cost flips with the learner's starting point. Fewest hours sends a beginner through a proof by contradiction that was reconstructed in this session and reviewed by nobody, and sends the learner who wants Heine–Borel in ℝⁿ round the theorem altogether. Three formulas for "importance relative to a goal" (H11) gave three answers, and a technique scored zero under all of them when only citations count. A build order driven only by gaps on learners' routes (P9) never asks for a second proof, a technique or an example.

**Evidence.** Two designers' route computations on invented seeds `[I]`. The findings are about orderings and structure, not the figures.

**Bears on.** P7, P9, H8, H11, H16; also H15.

**Means for Archē.** Anything computed from the network (routes, importance, what to build next, whether a new proof made a route shorter) inherits every open decision about what a unit is. Shortest is not best: the measure has to value what a route leaves behind. If the things H3 and H5 care about are to be built, something other than route gaps must ask for them.

**Confidence.** Medium. The instabilities are structural; their size is unknown.

**Leaves.** Q45–Q51, Q106, Q109, Q122.

### F9. Outside libraries do not agree on the unit, and none holds what H3 and H5 need

**Found.** The sources named in H11 each cut this theorem differently. The two-factor theorem is a thing of its own in only a few of them. No source read holds this technique as a unit, and only the Tricki holds any technique as one. Statement and proof are held apart in one source only, and only where it has several proofs. Prerequisites are recorded in four ways that do not match, and nowhere with reasons. On the "same" result the sources disagree in a dozen places (whether compact includes Hausdorff, which tube lemma, which "proper"). Redoing the mathematics and following links found seven errors or misleading passages in wiki pages on this one theorem. The properties database can hold a particular product as a space but cannot state that a property passes to products. Licences differ, and one book forbids reproduction.

**Evidence.** Pages and files of about a dozen sources read by one agent, several only in part, with a second agent re-opening the pages for three of the seven errors, which were still there `[O]`; section 8.4 gives what was read.

**Bears on.** H11, H10, H3, H5, H9.

**Means for Archē.** The human material is messy at exactly the points the vision cares about. But the fallback of H11 is not neutral either: starting from the formal libraries fixes the filter definition, the subset form of the theorem and the ultrafilter proof as defaults. "In Archē's own words" forces a house ruling at every disagreement, and each ruling meets the meanings a learner brings from elsewhere.

**Confidence.** Medium to high for the sources read; they are a sample.

**Leaves.** Q10, Q104, Q105, Q123.

### F10. The neighbours of the theorem are false statements, and the technique explains which survive

**Found.** Compactness is preserved by products. Six neighbouring properties are not preserved even by a product of two: countable compactness, the Lindelöf property, pseudocompactness, paracompactness, normality and limit point compactness. For five of the six the product is saved when one factor is compact, by the tube lemma or the pattern of its proof; normality is the exception. So the near neighbours that H1 asks a learner to tell apart are mostly false statements with a counterexample each, and the fact that organises them is the technique. A false statement has no kind in H4. Some counterexamples are far out of a learner's reach, and one status ("independent of the usual axioms") fits no field that anyone designed. Of thirty examples recorded, twelve serve three or more uses, and for ten of those what must be known depends on the use.

**Evidence.** The table of section 3.10, each cell proved here or tied to a source with its status `[M-here]`, `[M-text]`, `[M-unverified]` as marked there.

**Bears on.** H1, H4, H5, H7; P4, P6.

**Means for Archē.** The third leg of H1 needs false statements, their witnesses, and a rule for which neighbours belong. Examples behave like hubs with several faces, not like single units.

**Confidence.** High on the standard facts. Lower on the cells marked unverified.

**Leaves.** Q07, Q08, Q43, Q113, Q114, Q129.

### F11. Every explanation was the idea of one proof, and pieces written apart did not make one lesson

**Found.** Four explanations of why the theorem is true were written; each turned out to be the idea of one proof. A worked example could be written for the cover proof on an explicit cover of the unit square; the proofs by the converse and by ultrafilters compute nothing and have no such example. The naive argument that fails and the counterexample that teaches were also relative to the proof chosen. A rule for computing the lesson could be written and run by hand, but could not be completed: it needed a preference among explanations, a rule for which proof and how many, and something to give a learner who returns, and none exists. The six design files, written independently on one theorem, used four vocabularies for the technique and did not read as one text when put together. The slogan "compact sets behave like finite sets" predicts false statements about the theorem's neighbours.

**Evidence.** One designer's texts and lesson rule; the critic's reading of all six files `[I]`. The claims about worked examples, fading and failed attempts that the lesson leans on stay assumptions `[assumed; sources located, read in part or as abstracts; studied school pupils and undergraduates on short procedures and school concepts; fields A, B, O]`.

**Bears on.** H5, H6, H19; P3, P5.

**Means for Archē.** "Each idea has many explanations" may reduce, for theorems, to "each theorem has many proofs, each with a telling". A lesson computed by selecting independent pieces needs a contract of vocabulary and notation, or it needs rewriting for each combination. An explanation's limits can be recorded as pairs of a false belief and a counterexample, and those can be checked; its gloss cannot.

**Confidence.** Medium. One designer wrote the explanations; another might have found one that is not a proof's idea.

**Leaves.** Q54–Q66, Q117, Q124.

### F12. Agents made checkable errors at every stage, and review is the scarce resource

**Found.** This session is itself a small sample of agent-written mathematics. The gather notes and designs contained slips that a second reading caught: three wrong decoys, wrong must-know lists, a refutation paired with the wrong witness, a mis-described test space, an overstated claim about sequential compactness, and two of three "no connection is known" entries that were wrong. Three proofs were reconstructed here and found in no source read; on seed guesses one of them is the cheapest way to unlock the theorem. Each design quietly relied on a person reviewing something (statement matches, item variants, step tags, glosses), and together they ask for far more review than one person with a small daily budget can give. "Agents write everything" was assumed by the designer of making and logged by nobody.

**Evidence.** This session's own error log (Appendix G and section 7) `[O]`, on agents, not learners; a small sample.

**Bears on.** H8, H10; P3, P4.

**Means for Archē.** "Who or what produced a proof does not matter" holds only if something checks it, and for most kinds of content (explanations, techniques, exercise keys, must-know lists) nothing mechanical does. What "reviewed by a human" covers has to be chosen, because it cannot cover everything.

**Confidence.** Medium to high that the pattern is real; the rates are unknown.

**Leaves.** Q63, Q71, Q99, Q100, Q123, Q125.

### F13. The learning science the design leaned on was almost never about proofs

**Found.** The designers leaned on about twenty-five claims about how people learn, all written from memory. Two agents then located and read the sources (section 8.5). Of the twenty-five, seven rest on studies of proofs at university: undergraduates reading short proofs with or without self-explanation training or a structured format, validating proofs, writing them in a first course, reordering proof lines, answering comprehension tests on them, or having them judged by a model. The other eighteen rest on school pupils, undergraduates working on something other than proofs, or a single adult working on word lists, prose, facts, procedures, school concepts or a throwing task. No study read concerned mathematically mature adults, topology, or proofs longer than about a dozen lines. Several sources say less than the design took from them. The spacing meta-analysis supports spacing, not widening gaps. Fading was compared with example–problem pairs, not with unaided solving, and helped near transfer only. The varied-practice study was of children throwing. Knowledge tracing was built for rules of a programming language and assumes no forgetting. The one adaptive placement system read reports its accuracy on procedural items only. Where proofs were studied, two formats tested against plain text (structured proofs; proofs with line-by-line audio-visual commentary) did not beat it, and a short generic training in explaining each line to oneself did.

**Evidence.** The two checks of section 8.5, each source graded there by kind and by who was studied; read-status ranges from read in full to abstract only `[O on the literature, sampled, not surveyed]`.

**Bears on.** H16, H20, H22, H23; P2, P5; fields A, B, G, H.

**Means for Archē.** Every rule of the design that comes from memory research (review at widening gaps, fading, interleaving, the order of a lesson, a learner model) is borrowed from other learners and other material. It may transfer; nothing read shows that it does. The reports on fields A and B can start from this list, and from the few proof studies, whose results did not always favour the formats the designers proposed.

**Confidence.** High that the mismatch of population and material holds for the sources read. Low on whether the conclusions transfer: that is the open question.

**Leaves.** Q41, Q55, Q67, Q78, Q82, Q84, Q159, Q160, Q161.

## 5. The decisions that could not be made

### 5.1 How the list was made, and how to read it

This list is the product of the case study. The later reports of the wave carry it.

It was built in five layers.

1. The six designers each logged the decisions they could not make while designing (135 entries).
2. One agent merged those into 107 questions, recording where designers had assumed different answers.
3. A completeness critic read all six designs and wrote 23 questions that nobody had logged.
4. A further agent went through four more sources: the 57 undecidable points listed at the end of the five fact-gathering notes, 24 choices the critic found a designer had made silently, 15 contradictions between designs, and the 17 parts of the design the critic found nobody had covered. It kept as new questions only those that no existing question would decide (19 more).
5. The writers of this report added the decisions they met while carrying one learner through the design.

Every question was then checked by a script: it must end in a question mark, name at least one research field and at least one way to settle it, and use only hypothesis numbers that exist. The script printed the list below from those records. Agents shortened the "arose" lines and the options, and did not touch the questions.

Each entry gives:

- the question;
- its weight: *blocks the design* (no end-to-end design can be written until it is answered), *changes the design*, or *detail*;
- where it arose;
- the options the designers saw, each with its main cost;
- where designers had assumed different answers, how they differed;
- the hypotheses it bears on;
- the fields that might answer it;
- how it could be settled: by research, by a prototype, by a ruling of the owner, or by a named sequence of these.

The weights and the fields are the judgement of the agent that wrote each entry `[I]`. A question listed under a field is one that field's report might help to answer. Most questions need more than one field, and no field is expected to settle any question alone.

There are 161 questions; 14 of them block the design. Section 5.14 gives an index by field, then lists the questions that need only a ruling by the owner and those that need a prototype.

### 5.2 Units: kinds, grain and identity

**Q01.** When a statement has several citable formulations (space form or subset form of the theorem, point form or Wallace form of the tube lemma, a definition it names held by covers or by ultrafilters), is the library's unit the formulation or the statement, and by what test are two formulations the same statement: the same wording, the same 'to read' list, logical equivalence, or equivalence by a translation that adds nothing?

- *Blocks the design.* Arose: When the tube lemma and the closed projection, one statement by complements, and the space and subset forms of the theorem, had to be cut into units.
- Options: (a) One unit per citable form, with bridge theorems: near-duplicate units; a learner's record splits one fact; (b) One unit with forms inside: lists, proofs and edges attach to forms, which have no identity; (c) One canonical form only: a learner holding another form is told they do not understand it; (d) Merge forms only when the bridge adds nothing: needs the undecided sameness test (Q12); (e) No yes-or-no, sameness shown as the bridge's cost: H9 and H6 have nothing to group by.
- Designers differed: The designers of units and of routes assumed one unit per form; the designer of making, and the measurement designer's cut, assumed one unit carrying its forms.
- Bears on H1, H4, H5, H9, H11, H15, P5. Fields: B, C, D, E. Could be settled by: research, then owner ruling.

**Q02.** When a concept has several equivalent characterisations (compactness by open covers, by filters, by closed sets with the finite intersection property, by closed projections), is one of them 'the' definition and the rest theorems, or is the concept a thing above its characterisations, and may the answer differ from learner to learner?

- *Changes the design.* Arose: When compactness by open covers had to be filed beside Mathlib's filter definition, the finite-intersection form and the closed-projection characterisation, and a learner arrived holding ultrafilter convergence.
- Options: (a) Covers privileged: a learner arriving from filters finds their definition filed as a theorem; (b) A concept object with equal characterisations: a fifth kind; intelligibility becomes relative to the learner; (c) A definition chosen for each learner: every statement's 'to read' list is computed, not stored.
- Bears on H4, H5, H10, H14, H15. Fields: B, C, D, E. Could be settled by: research, then owner ruling.

**Q03.** Which formulation heads a theorem that has siblings (two factors or n factors; spaces or subsets; point form or Wallace form): the form the formal library anchors, the form most human sources use, or the smallest one? And are the siblings shown to a learner as separate theorems or folded into one lesson?

- *Changes the design.* Arose: When the two-factor theorem and its siblings (n factors, subsets) needed a head form, while Mathlib anchors the subset form and every explanation was written for two factors.
- Options: (a) Human sources' space form as head, for two factors: every formal match needs a bridge; (b) One unit 'finite', induction inside the proofs: two-factor explanations sit under a title that says more; (c) Mathlib's form as canonical (subset form, Wallace form): not what any taught proof is written for; (d) Siblings shown as separate theorems: four 'new' theorems, of which three are nearly free; (e) Siblings folded into one computed lesson: one sitting writes to four units' records.
- Bears on H4, H6, H11, H15, H17, P5. Fields: B, C, E, O. Could be settled by: research, then prototype, then owner ruling.

**Q04.** What rule decides that a small true fact (a two-line lemma, a set identity, one direction of an equivalence) is a statement unit with its own proof unit, and is that rule a property of the library or computed for each learner?

- *Changes the design.* Arose: When a two-line fact, continuity of the slice inclusion y ↦ (x, y), became a statement unit with a proof unit and one cut reached 83 units.
- Options: (a) By citation (a unit if another unit cites it): the count grows with every proof added; (b) By distance from a definition: needs a ruling on what one application of a definition is; (c) By failure mode (only if a tempting false variant exists): drops facts that proofs cite; (d) By the learner (a unit while not yet automatic): granularity is no longer a library property.
- Designers differed: Only the units designer logged it, with separate statement and proof units; the routes designer's cut holds the same continuity facts with their proof as one unit.
- Bears on H4, P5. Fields: A, B, E, F. Could be settled by: research, then owner ruling.

**Q05.** Is there a layer beneath the library (logic, set algebra, finite sets, induction, the basic moves of writing a proof) that has no units, and if so where is a learner who lacks it taught, and how is it recorded?

- *Changes the design.* Arose: When the units designer declared logic and set algebra 'background, never a unit' but could not define it, and the technique designer met seven logical-packaging moves.
- Options: (a) A background layer without units, tallied per learner: a learner lacking it is taught nowhere; (b) Units like any other: their 'where else' panels are most of the library; (c) A separate proof-writing strand with its own practice form: content outside H4's four kinds.
- Designers differed: The designers of units and of technique assumed a layer without units; the cuts of the routes and making designers hold logic, sets and induction as units that proofs cite.
- Bears on H4, H6, H12, H20, P5. Fields: B, F, G. Could be settled by: research, then owner ruling.

**Q06.** Can anything smaller than a unit be pointed at (a form, one direction of an equivalence, a first consequence, a numbered proof step) by a citation, a connection or an attachment, or is the library flat?

- *Changes the design.* Arose: When a proof cited two consequences held inside the closed-map unit, connections pointed at numbered proof steps, and an explanation belonged to a connection, not a unit.
- Options: (a) Flat: a statement unit and a proof unit for every one-line fact; (b) Parts with two-level identifiers: 'a unit is one thing' fails and citations go to parts; (c) Proof steps as addressable parts: every rewrite of a proof breaks the connections into it; (d) Four kinds of address (units, steps, connections, proof–example pairs): P5's 'attached to units' no longer holds.
- Designers differed: The units designer assumed a flat library, with three admitted breaches and step numbers carried on connections; the explanations designer assumed four kinds of address.
- Bears on H3, H4, H17, P5, P6. Fields: E, K. Could be settled by: prototype.

**Q07.** What is a tempting false statement ('Lindelöf × Lindelöf is Lindelöf', 'a product of two normal spaces is normal') in the library: a statement unit with a truth value, a theorem about its negation, a label on a counterexample, or a row in a table of neighbours? And which content states can it have?

- *Changes the design.* Arose: When 'Lindelöf × Lindelöf is Lindelöf' and theorems with a hypothesis dropped (the hyperbola xy = 1 refutes several) had to be filed and tested by exercises.
- Options: (a) A statement unit with truth value false: H4's first kind doubles; the library prints false sentences; (b) A theorem of the negation, as Mathlib has for normality: the tempting sentence is never shown; (c) A label on the counterexample only: the false statement has no identity or profile entry; (d) A table row (property data as π-Base, or one neighbours unit): no profile entry per statement; (e) A unit for every theorem with a hypothesis dropped: an explosion of units.
- Designers differed: Three different homes. Units designer: a refuted-claim unit, or a label when one hypothesis is dropped. Measurement designer: one table unit. Making designer: a statement unit with a truth field.
- Bears on H1, H4, H15, H18, P4, P5. Fields: A, B, D, E, G. Could be settled by: research, then owner ruling.

**Q08.** What is one example (the object, the object in one role, a family, or the pair of an example and the statement it serves), and do its prerequisites and its check belong to the example or to each use of it?

- *Changes the design.* Arose: When the hyperbola xy = 1 served six uses, five of them needing that it is closed, and tube-lemma examples differed in what a novice could check.
- Options: (a) The object is the unit, with a list on each use: uses become unit-like things (Q33); (b) The object in a role: five units for one curve, and reuse across statements is lost; (c) The pair (example, statement): no example exists apart from the statements it serves; (d) Prerequisites stored per example: wrong for most examples with several uses; (e) Prerequisites per pair of example and role, and per way of checking: exact, many records.
- Bears on H4, H5, H9, P5. Fields: D, E, G, O. Could be settled by: research, then prototype.

**Q09.** Is a logical principle (the ultrafilter lemma, Zorn's lemma, choice) a prerequisite that a learner holds or lacks, a declared assumption shown on the proof, or an ambient setting? Does it cost hours on a route, and is assuming one a debt?

- *Changes the design.* Arose: When the ultrafilter proof assumed the ultrafilter lemma, which the theorem does not need, and counting it as a prerequisite changed which proof was cheapest from one start.
- Options: (a) An ordinary unit, proved and costed: nearly every learner owes a lifelong debt on Zorn's lemma; (b) A declared assumption labelled on each proof: a new status beside 'debt', or a fifth kind; (c) Ambient and free, or a learner's setting: hides that the theorem needs no choice principle; (d) Listed as a caution only: a choice-free theorem is taught through a choice principle almost unremarked.
- Designers differed: The making designer counted principles as prerequisites that cost time; the designers of units and routes took them off the prerequisite list; the explanations designer listed them as a caution.
- Bears on H4, H5, H15. Fields: B, D, E. Could be settled by: owner ruling.

**Q10.** How do house conventions (whether 'compact' includes Hausdorff, whether the empty space is a space, which 'proper', which 'locally compact', which tube lemma) meet the meanings a learner brings from elsewhere, and where is the convention stated when an answer key depends on it?

- *Changes the design.* Arose: When 'proper map', which has three inequivalent meanings, was pinned to one, and exercise answer keys turned on whether 'compact' includes Hausdorff and whether the empty space counts.
- Options: (a) Pin one meaning and attach aliases: the profile cannot tell a learner who holds another meaning; (b) Hold every meaning as a unit: three inequivalent notions under one word; (c) Conventions as switchable settings: every statement's truth and every proof's idea becomes relative; (d) One line of convention in each exercise: long, and a cue; (e) A library-wide convention the learner has adopted: the sources in H11 disagree.
- Bears on H9, H11, H22. Fields: B, C, E. Could be settled by: owner ruling.

**Q11.** When unit boundaries move (a unit splits when one direction is first cited alone, a move is promoted to a technique unit, a move becomes a lemma), what stays permanent about an identifier, which piece keeps the old one, and how do learners' records follow?

- *Changes the design.* Arose: When 'compact iff every ultrafilter converges', one unit today, was seen to split once one direction is cited alone, and the tube lemma split into two forms.
- Options: (a) Frozen readable slug with split and merge records: slugs go stale; learners' records need migrating; (b) Opaque tags, or identity derived from content: unreadable, or a new unit at every rewording; (c) Supersede the old identifier, or let it keep the canonical form: edges re-pointed, or Q03 first; (d) Never split, only add forms, or an editors' fixed catalogue: forms need records; a disguised canon; (e) Recompute records from stored attempts, or accept lost progress: attempts must be tagged for unforeseeable splits.
- Designers differed: The units designer assumed readable frozen slugs, the old one pointing to its parts; the making designer assumed opaque identifiers, the old one retired and superseded.
- Bears on H4, H8, H10, H11, H17, H22, P4, P5. Fields: E, G, K. Could be settled by: owner ruling, then prototype.

**Q110.** Is a 'cluster' (H4) a stored object with a boundary, an owner of units and a name, or a neighbourhood computed around any unit, and by what rule is the boundary drawn; and when a second cluster's authoring run meets a unit the first already holds (the hyperbola, the technique, the cofinite topology), how is that found?

- *Changes the design.* Arose: When every cost figure, report and examination budget was counted per cluster, though each designer had drawn the cluster's boundary by eye.
- Options: (a) Stored clusters with editorial boundaries: a drafted canon by another name; shared units belong to several; (b) Computed neighbourhoods: importance and breadth change with the radius; authoring has no unit of work; (c) Clusters only as authoring batches, invisible to learners: H2's 'point' and H16's breadth need another definition; (d) Shared units, search first or merge later: sameness tests at scale, or duplicates and split records.
- Designers differed: Every designer drew a boundary by eye and none logged it; the four working cuts hold 83, 40, 38 and 40 units.
- Bears on H2, H4, H11, H16, P9. Fields: E, F, K. Could be settled by: research, then prototype.

**Q115.** Does the library hold a notion once, at its greatest generality, or at each level of generality a learner may hold (open set, continuity and compactness in a metric space; in a topological space), each with its own proofs; and what does holding the special case give towards the general one, in reach, hours and the profile?

- *Changes the design.* Arose: When a learner from analysis held open sets, continuity and compactness for metric spaces only, and one route needed a metric unit of compactness the cut lacked.
- Options: (a) One unit at greatest generality: a learner from analysis is told they do not hold 'continuity'; (b) A unit per level, joined by 'special case of' connections: units multiply at every theorem above; (c) One unit with a 'scope held' mark in the profile: reach must be computed per scope; (d) Transfer credit by rule (the special case halves the cost): a number with no source.
- Designers differed: The routes designer assumed a scope mark with invented half credit; the units, measurement and making designers one unit at greatest generality, unlogged; the explanations designer left it to Q55.
- Bears on H4, H5, H12, H14, H15, H22. Fields: B, E, G, O. Could be settled by: research, then owner ruling.

**Q129.** Beyond 'theorem' and 'refuted claim' (Q07), does the library record that a statement is independent of the ambient axioms, true only with a named principle, open, or of status unknown to the library, and relative to which foundation?

- *Detail.* Arose: When a table of variants needed one truth value for products of sequentially compact spaces, where the first failing number of factors was not checked here.
- Options: (a) Two values over one fixed foundation: 'independent' and 'open' cannot be said; (b) A status field, each value sourced: each needs its own check; 'independent' has no machine check; (c) Leave such statements out: the neighbour most instructive for H7 is missing.
- Designers differed: The technique designer wrote 'false' in that cell; the measurement designer left the cell out of its item.
- Bears on H4, H7, H8, H9, P4, P6. Fields: D, E. Could be settled by: owner ruling.

**Q133.** Does the library hold structured facts about objects and properties (this space has this property; this space is the product of those two; this property survives that construction) from which instances and tables are computed, or only authored units and prose?

- *Changes the design.* Arose: The nearest existing database of examples cannot express a product of two spaces and holds product behaviour as free text; another source files facts about properties separately.
- Options: (a) Structured relations between objects, properties and constructions: instances computed; a data model beyond H4's four kinds; (b) Authored units and prose only: nothing new to build; each instance and table written by hand; (c) Structured data for properties of single objects only: matches the existing database; products stay prose.
- Bears on H4, H9, H10, P5. Fields: E, K. Could be settled by: prototype, then owner ruling.

**Q150.** Which construction of a product does the library fix as the subject of its statements: for two factors, the topology given by open rectangles or the coarsest topology making both projections continuous; for n factors, n-tuples, iterated products of two, or functions on a finite index set?

- *Changes the design.* Arose: The induction from two factors to n needed different steps under each product model; Mathlib uses an infimum topology and function spaces; most designs used rectangles, unlogged.
- Options: (a) Tuples and open rectangles: closest to learners' texts; every formal match needs a bridge theorem; (b) Mathlib's models, infimum topology and function spaces: anchors match; no taught proof is written for them; (c) Iterated products of two: the induction needs no re-bracketing map; corollaries about ℝⁿ need a bridge; (d) Any space with the universal property: one statement for every model; presupposes the universal property.
- Bears on H4, H5, H10, H15, P8. Fields: B, E. Could be settled by: prototype, then owner ruling.

**Q152.** Is a lemma stated with exactly the hypotheses its stored proof uses, or with the hypotheses of the named notion it is filed under?

- *Changes the design.* Arose: Stored proofs use less than their statements assume: the preimage lemma holds for closed maps without continuity, and the induction needs only a continuous surjection, not a homeomorphism.
- Options: (a) Exactly what the stored proof uses: most reusable; fits no source or anchor, changes with proofs; (b) The source's or anchor's hypotheses: names and anchors fit; a learner finds hypotheses used nowhere; (c) Source's statement plus a remark on unused hypotheses: keeps both; the remark needs its own check.
- Bears on H4, H5, H8, H9, H10. Fields: C, D, E. Could be settled by: prototype, then owner ruling.

**Q153.** How does a 'to read it you must know' list refer to something the library does not yet hold as a unit: by a stub unit with an identifier and no text, by a name in words, by a pointer into an outside library, or not at all?

- *Changes the design.* Arose: Eight needs, among them the subspace topology and Tychonoff's theorem, lay outside the run's forty-six units; five units and three connections cite them; no design logged the choice.
- Options: (a) A stub unit marked 'missing': reach and gaps computable; a fourth content state, individuated before written; (b) A name in words: cheap; reach not computable, lists unchecked, one gap under several names; (c) Publish a unit only once its needs exist: every list resolves; the library grows only upwards; (d) Pointer into an outside library or book: reach computable; that source's cut and wording become Archē's.
- Bears on H4, H10, H11, H14, H15, P4, P6, P9. Fields: E, F, K. Could be settled by: prototype, then owner ruling.

**Q158.** Where does a proved property of one example live when several uses cite it ('H is closed'; 'the Sorgenfrey line is Lindelöf'; 'ω₁ + 1 is compact'): inside the example unit, repeated in each use's check, as a theorem unit whose subject is the example, or as a property record from which checks and tables are computed?

- *Changes the design.* Arose: That the hyperbola is closed is needed by five of its uses, that the Sorgenfrey line is Lindelöf by two; one check per use stores each proof repeatedly.
- Options: (a) Inside the example unit: one copy; no proof can cite it and no record hold it; (b) In each use's check: P5 holds; text duplicated, and corrections made in several places; (c) A theorem unit about the example: citable, with proofs and reach; units multiply, straining P5; (d) A property record (object, property, truth, reason): tables computable; a data layer outside H4.
- Bears on H4, H10, H17, P5, P6. Fields: D, E, F. Could be settled by: prototype, then owner ruling.

### 5.3 Proofs, ideas and variants

**Q12.** By what test are two proofs one idea (step-by-step translation with no new input, the same key lemma, the same formal dependencies, the same reach), who or what applies the test, and how is the verdict recorded and revised?

- *Changes the design.* Arose: When the closed-map proof had to be judged the same idea as the tube proof or a new one, and translation and dependency tests gave opposite verdicts.
- Options: (a) Step-by-step translation: rests on 'no new input', which had to be judged for a four-line lemma; (b) Same key lemma, or same formal dependencies: each merges two ideas that the other tests separate; (c) Reach: splits a proof from its own inlined variant; (d) Decider an author, reviewer, agent, formal checker or the learner: none is known to be reliable; (e) No grouping, only stored differences in dependencies, choice and reach: H6's grouping is abandoned.
- Bears on H5, H6, H8, H9, H20, P8. Fields: C, D, E. Could be settled by: research, then owner ruling.

**Q13.** Is a proof one unit whose steps have variants (the text assembled for each learner, the prerequisites an and/or formula), one unit per fixed text, or one canonical text? And is a variant with a shorter prerequisite list still a variant of the same proof?

- *Changes the design.* Arose: When the slice step of the tube proof ({x} × Y is finitely covered) had three routes with different prerequisites, so twelve texts were counted for 'one proof'.
- Options: (a) One unit with step variants, text assembled per learner: each assembled text needs making and checking; (b) One unit per fixed text: many near-duplicates, and variants of one idea differ in reach; (c) One canonical text with the cheapest prerequisites: loses the fit to the learner.
- Designers differed: The routes designer assumed one proof unit with variant steps for reach and one canonical text for display; the units designer held the inlined variant as a separate proof unit.
- Bears on H5, H6, H15, P3, P5. Fields: E, K, M. Could be settled by: prototype.

**Q14.** Along which axes can two texts of one idea differ: H6's three logical forms only, or also open or closed vocabulary, lemma cited or inlined, and the generality of the middle statement? And is the classification a fixed grid or free text?

- *Changes the design.* Arose: When the tube proof and its variant with the tube lemma inlined were compared, and three of the four differences inside one idea had no name in H6.
- Options: (a) H6's three logical forms only: three of the four differences found have no name; (b) More axes (open or closed vocabulary, citing or inlining, generality): a grid of mostly empty cells; (c) Free text: nothing to compute with.
- Bears on H5, H6. Fields: B, D. Could be settled by: research.

**Q15.** What does 'proof P uses X' mean when X (a notion, a principle, a lemma, a technique) enters only through something P cites: P's own steps only, one level down, the full transitive closure, or imports? And what certifies the negative claim 'P does not use X'?

- *Changes the design.* Arose: When three certificates for 'this proof does not use ultrafilters' gave three answers, and the ultrafilter proof used the finite-subcover technique only inside a lemma it cites.
- Options: (a) Direct citation, the proof's own steps only: passes as ultrafilter-free a proof that rests on ultrafilters; (b) Full transitive closure: needs an audit tool, and nearly every compactness proof carries the technique tag; (c) One level, shown apart: the depth is arbitrary, and lemma proofs must be held and tagged; (d) Imports: separate files and own definitions, kept up at each upstream bump.
- Designers differed: The making designer assumed direct citation for positive 'uses' edges and imports for negative claims; the technique designer assumed one level of inheritance, shown apart.
- Bears on H3, H5, H6, H15, P6, P8. Fields: D, E. Could be settled by: owner ruling, then prototype.

**Q16.** Does a proof that carries an inlined copy of a lemma's argument, without citing the lemma, count as a use of the lemma's unit: for necessity counts, for 'where used' lists and for the learner's record?

- *Changes the design.* Arose: When the share of routes needing the tube lemma differed, counted by citation or by idea, since some proofs inline its argument and three sources leave it unnamed.
- Options: (a) Citation only: misses most real uses; (b) Idea-level tagging by an agent: an unchecked judgement; (c) Require every proof to cite: every step some proof inlines must become a unit.
- Bears on H3, H4, H5, H11, H20. Fields: D, E. Could be settled by: research, then owner ruling.

**Q17.** Is the 'idea' of H6 a unit of its own kind, a group record over proofs, or the same thing as a technique?

- *Detail.* Arose: When the technique unit 'one factor at a time', with the finite-subcover technique used twice, came close to being the idea of the tube proof itself.
- Options: (a) A unit of a fifth kind: needs its own text and 'to read' list; (b) A group record: no place in a learner's record, though recognising the idea is H6's point; (c) Identified with techniques: fits the ultrafilter idea, but the tube idea is two techniques.
- Bears on H3, H4, H6, P5. Fields: D, E. Could be settled by: research, then owner ruling.

**Q122.** Beyond being correct, what must a further proof of an already proved theorem offer to enter the library (a shorter route for some start, a new idea, a new technique context, nothing), and is there a point at which a theorem has enough proofs?

- *Changes the design.* Arose: When fourteen proofs or variants of the theorem had been listed, sameness judgements grew with the square of their number, and H8 set no bound.
- Options: (a) Admit every correct proof (H8 as written): fourteen and rising for one theorem; many sameness judgements; (b) Admit only a proof shortening some route: a new idea with no saving is refused; (c) Admit only a proof with a new idea or technique context: needs the sameness test (Q12); (d) Admit all, show few: what to show is the same question again.
- Designers differed: Of fourteen known proofs or variants the units designer wrote seven, the routes designer five, the making and measurement designers four each; each chose by eye, with no rule.
- Bears on H5, H6, H8, P8, P9. Fields: C, D, E, K. Could be settled by: research, then owner ruling.

**Q151.** Is a translation that uses excluded middle (passing to complements) a translation that 'adds nothing', so that the tube lemma and the closed projection are one statement and proofs A and B1 one idea?

- *Changes the design.* Arose: The bridge between the tube lemma and the closed projection passes to complements, which needs excluded middle; the test making proofs A and B1 one idea allowed it.
- Options: (a) Classical logic ambient, never recorded: what every source does; misleads a constructive reader about sameness; (b) Record excluded middle per proof and bridge: difference kept; an author must judge every proof; (c) Record it only where a source read makes the point: cheap; silence then means nobody looked.
- Bears on H6, H9, P6. Fields: D, E. Could be settled by: research, then owner ruling.

### 5.4 Techniques

**Q18.** Which of the moves made in a proof get a technique unit with its own text, introducing proof, 'where else' panel and progress, given that H3 reads as 'all of them' and one proof carries about twenty?

- *Blocks the design.* Arose: When thirty-three moves were counted in the tube, closed-projection and ultrafilter proofs, and a five-test rule kept three as technique units where a frequency rule kept sixteen.
- Options: (a) All moves, as H3 reads: one proof alone carries about twenty tags; (b) A rule of five tests: thirty of thirty-three moves get no page, some being beginners' gaps; (c) By frequency across proofs and areas: promotes the smallest moves first and grows with the library; (d) By the learner (a unit until made unprompted): everything must be authored and logical fluency measured.
- Designers differed: Only the technique designer logged it, but the five cuts hold five, one, seven, three and three-plus-one technique units, and disagree on which moves are units.
- Bears on H1, H3, H4, H17, H22. Fields: B, C, F, G, J. Could be settled by: research, then prototype, then owner ruling.

**Q19.** When a technique has an exact formulation that is a theorem (IsCompact.induction_on; the tube lemma for filters), is the technique a kind apart from that statement, a statement used as a method, or a 'use pattern' attached to a statement? And is a technique unit authored text or a view computed over tagged proof steps?

- *Changes the design.* Arose: When the finite-subcover technique was written beside the tube lemma, a statement unit, and its checklist form turned out to be Mathlib's theorem IsCompact.induction_on.
- Options: (a) Separate kinds, an authored technique unit linked to its theorem: two units for one fact; (b) A technique is a statement used as method: cue, failure modes and slot-filling have no home; (c) A 'use pattern' attached to a statement: some techniques have no single statement to attach to; (d) A view computed over tagged proof steps: no text of its own; tags are agent judgements.
- Bears on H3, H4, H10, P5, P8. Fields: C, D, E, J. Could be settled by: research, then prototype, then owner ruling.

**Q20.** Is a technique with several equivalent formulations (local-to-finite with a combine step, a checklist, a filter form) one unit with sections, several units, or a unit with a 'formulations' slot parallel to 'proofs of a theorem'?

- *Changes the design.* Arose: When the technique unit, written as a witness near each point, a finite subcover and a combine step, also needed a short form and a checklist form.
- Options: (a) One unit, witness form as body, others as sections: three vocabularies; two forms are also statements; (b) Two units, 'reduce to a finite subcover' and 'then combine': the first merely applies a definition; (c) A new slot, 'formulations of a technique': a new relation and reach computation the vision lacks; (d) No technique unit, only the theorem IsCompact.induction_on: hides the witness and the cover.
- Bears on H3, H4, H5, P5. Fields: B, D, E. Could be settled by: research, then owner ruling.

**Q21.** By what test are two techniques one technique? Concretely: is the sequence-and-contradiction argument the cover technique in another packaging, or a different technique?

- *Changes the design.* Arose: When a second technique unit, the sequence-and-contradiction argument, was written beside the cover technique, with a record linking them; the missing boundary also produced two wrong exercise decoys.
- Options: (a) Two units linked as relatives: if they are one idea the library invents a boundary; (b) One unit, two packagings: different prerequisites and reach; 'knows the technique' may mean half of it; (c) A family page above two units: a further level in the library (Q22).
- Bears on H3, H6, H9. Fields: B, C, D. Could be settled by: research.

**Q22.** Do the things above a technique (the cue that calls for it, such as 'one w for all x'; a family, such as 'local-to-global' or 'reduce to finitely many') exist in the library, and as what, given that choosing among sibling techniques is the skill of picking one unprompted?

- *Changes the design.* Arose: When recognising the cue 'one w for all x' (a quantifier swap) was listed as a move, and Baire arguments were found to share the cue.
- Options: (a) A computed index over techniques that share a cue: choosing among siblings has no home; (b) A fifth kind, 'cue' or 'problem type': beyond H4's four kinds; (c) Each technique's own cue field: duplication.
- Bears on H1, H3, H4, H9. Fields: B, C, D, J. Could be settled by: research.

**Q23.** Is choosing the property to which a technique is applied (for example one-sided uniform continuity) part of the technique, a technique of its own, or no technique, and how is the ability recorded?

- *Changes the design.* Arose: When the technique's slots were written down and the creative step proved to be choosing the property, as in Heine–Cantor practised with the property withheld.
- Options: (a) A facet of each technique: the same skill elsewhere is never seen as one thing; (b) Its own unit: no outline of steps can be written, and it has no introducing proof; (c) Not a technique, practised by withholding the property: nothing records whether the learner can do it.
- Bears on H3, H7, H20, H22. Fields: B, C, G, J. Could be settled by: research.

**Q24.** May the 'where else' panel of a technique list a statement as a context when the library holds no proof of that statement by that technique?

- *Changes the design.* Arose: When the technique's 'where else' panel wanted Heine–Cantor and the Lebesgue number lemma, which the library holds only with sequence proofs.
- Options: (a) Contexts are tagged steps of held proofs only: 'where else' reflects authoring order; (b) Allow 'applies; no proof held': an unproved mathematical claim in the library, against P6; (c) Statements proved by a relative technique request a proof by this one: build order follows symmetry.
- Bears on H3, H5, H8, H18, P6, P9. Fields: E, K. Could be settled by: owner ruling.

**Q25.** Who or what tags library proofs step by step with the moves they make, in what vocabulary, and how is agreement between taggers tested?

- *Changes the design.* Arose: When the technique designer's step-by-step tags of the proofs differed from two earlier taggings of the same proofs, and the count of units changed with the tagger.
- Options: (a) AI tags when the unit is made, a person reviews: no agreed vocabulary; disagreement rate unknown; (b) Tags from formal proofs: Mathlib's proof is rarely the one taught; (c) Tag units only, not steps: loses what record migration (Q11) and proof recognition (Q95) need.
- Bears on H3, H10, P3, P4, P6. Fields: E, H, K, M. Could be settled by: prototype.

**Q26.** Must every proof that uses a technique be able to serve as a learner's first meeting with it, or does the system route through designated introductions?

- *Changes the design.* Arose: When a learner with no record of the finite-subcover technique opened the proof that the projection X × Y → X is closed for compact Y.
- Options: (a) Every proof stored expanded and slot-annotated, introductions only recommended: authoring cost on every proof; (b) Introductions are prerequisites of proofs using the technique: constrains H14; a technique routes like a statement; (c) Offer the technique unit after two meetings: an arbitrary threshold; the first meeting passes unnamed.
- Bears on H14, H15, H16, P5. Fields: A, B, F, O. Could be settled by: prototype.

**Q27.** Are moves for making definitions and conjectures ('read off what the proof used, and name it'; 'change one word and ask what survives') units of the same kind as proving techniques, and how are they practised without judging free text?

- *Changes the design.* Arose: When two units were written for moves that make definitions and conjectures ('name what the proof used'; 'change one word'), each with one practice task.
- Options: (a) The same kind and record as proving techniques: vague steps; practice needs false statements (Q07); (b) Not units, only prompts on definitions and theorems: 'practised' leaves no record; (c) Units practised in judge-free forms (tick, pick, guess then reveal): recognition in place of production.
- Bears on H4, H7, H18, P5. Fields: B, C, G, N. Could be settled by: research, then prototype.

**Q28.** When may a step be displayed, or accepted from a learner, as 'by the usual compactness argument', and what does a collapsed step show about the learner?

- *Changes the design.* Arose: When proofs had to be displayed to learners of different experience, and a sample typed proof stopped at the finite subcover with 'by the usual compactness argument'.
- Options: (a) Collapse after k contexts; accept learners' collapse only with witness and combine named: k is arbitrary; (b) Never collapse: boilerplate for the experienced; (c) Accept a bare collapse above a threshold: the record cannot tell knowing from waving.
- Bears on H17, H20, H22, H23, P2. Fields: A, B, G. Could be settled by: prototype.

**Q29.** What counts as a learner 'leaning on' a technique, and when, if ever, should the system push against the preference instead of only showing alternatives?

- *Changes the design.* Arose: When the profile was imagined reporting, after months of typed proofs, a preference for the sequence argument over the cover argument, and four ways of widening were drafted.
- Options: (a) Share of free-choice events, push above a threshold: few events, and a style is no fault; (b) Never push, only show alternatives: H20's 'widens' is unmet; (c) Push by setting problems where the preferred technique is unavailable: may be felt as obstruction.
- Bears on H19, H20, H22, H23. Fields: C, G, I, J, P. Could be settled by: research, then owner ruling.

**Q30.** Who names a technique, a pattern or a picture that has no standard name, whose words does the library use, and what does a wrong or home-made name cost the learner?

- *Detail.* Arose: When the technique, which has no standard name in any source read, needed a name, and explanations used home-made words ('choice', 'merge', 'shadow', 'finitely covered').
- Options: (a) The library coins a descriptive name ('local to uniform by a finite subcover'): unsearchable elsewhere; (b) Borrow the commonest existing name ('local-to-global principle'): too broad, and for some things none exists; (c) Mathlib's name ('induction'): there is no induction a learner would recognise; (d) No name, only a schematic sentence and an identifier: a collapsed step needs a handle; (e) Both the library's term and the sources' terms, with a note: clutter.
- Bears on H1, H3, H9, H11. Fields: B, C, E. Could be settled by: owner ruling.

**Q31.** How are a technique's relatives shown so that 'know it apart from its near neighbours' (H1) is served without drawing a learner through an unbounded chain, when a relative may be out of reach and any unit may be opened at any time?

- *Detail.* Arose: When a rule that the system never queues a technique's relatives was tested on two learners: one followed an unending chain, the other found the relative's card locked.
- Options: (a) Four-line cards, never queued by the system: a locked card leaves H1's 'near neighbours' unmet; (b) List only relatives within reach: the gap is silent; (c) Queue relatives as next lessons: the chain has no end.
- Bears on H1, H3, H14, H19, H22. Fields: B, F, I. Could be settled by: prototype.

**Q156.** Are a technique's failure examples, relatives and introducing proofs units that its page links to, each with its own needs, reach and place in the learner's record, or text inside the technique unit?

- *Changes the design.* Arose: One design linked its technique to an introducing proof, four failure examples and five relatives; the run held two as units and the rest as unidentified text.
- Options: (a) Linked units with own needs: telling apart computable; seven or eight more units for one technique; (b) Text inside the technique unit: cheap; nothing records telling apart, and shared objects are rewritten everywhere; (c) Failure examples as example units, relatives as unrecorded cards: two regimes, only one reaching the profile.
- Bears on H1, H3, H4, P5, P6. Fields: D, E, G. Could be settled by: prototype, then owner ruling.

### 5.5 Connections

**Q32.** What counts as evidence that a learner sees a connection (that the tube lemma and the closed projection are one statement; that proof B1 is proof A step for step), as opposed to translating when handed the dictionary?

- *Blocks the design.* Arose: When exercises were written to test whether a learner sees the tube lemma and the closed projection as one statement; one proved cued, another needed a judge.
- Options: (a) Accept translation when told: measures compliance with a dictionary; (b) Unprompted transfer only: such exercises are hard to make and need a judge; (c) Savings in time or hints learning one end after the other: needs timing and a baseline; (d) Self-report: records the feeling.
- Bears on H1, H6, H9, H17. Fields: A, B, D, G. Could be settled by: research, then prototype.

**Q33.** Are connections first-class things with their own text, check, prerequisites, attachments and place in the learner's record?

- *Changes the design.* Arose: When each use of the hyperbola xy = 1 had its own check and prerequisites, and an explanation belonged to a connection between a technique and a proof.
- Options: (a) Yes: a second population as large as the units, with its own lists and review states; (b) No, each use becomes a statement unit with a proof unit: eleven units for one example; (c) No, reasons stay one line: the check is lost and P6's checkable reason fails.
- Bears on H1, H3, H17, P5, P6. Fields: E, G. Could be settled by: prototype.

**Q34.** Which types of connection exist (same statement, proof translation, uses, refutes, where else, special case, differs from, contrast), what may each end on (statements only, or also proofs, techniques and examples), and does each type need its own form of reason and its own rule of evidence in the learner's record?

- *Changes the design.* Arose: When the cluster's connections were listed: some held of one proof only, some were connections at one end and not the other, and one listing needed seven kinds.
- Options: (a) Keep three classes: no home for near neighbours; false for links true of one proof only; (b) Add 'contrast' and let links end on proofs and techniques: more link types to check; (c) One kind with a type field: a single evidence rule cannot fit them; (d) Several kinds, each with its own rule: seven rules to design; (e) Dictionaries with a status per entry and a named checker: review time.
- Designers differed: The making designer assumed four classes; the measurement designer needed seven kinds for the same cluster and designed an evidence rule for none of them.
- Bears on H1, H3, H9, H17, P6. Fields: C, D, E, G. Could be settled by: research, then owner ruling.

**Q35.** Is 'illuminates' (H1) a connection distinct from logical use? If it is, can its reason be checked, when half of the reason ('what becomes visible') is a claim about a learner and not about mathematics, and what is evidence that a learner sees it?

- *Changes the design.* Arose: When two examples (shrinking intervals; finite discrete × compact) were filed as illuminating steps of the tube lemma's proof, and the measurement table's row for 'illuminates' stayed empty.
- Options: (a) Require a mathematical relation plus 'what shows': the second half is a claim about a learner; (b) Keep the mathematical relation alone, illumination as use: half of H1's second sense is dropped; (c) Free text: P6 fails; (d) Evidence by asking the learner which unit made another clearer: records a feeling; (e) Evidence by savings or better transfer after meeting the illuminating unit: needs many learners.
- Designers differed: The units designer kept 'illuminates' as its own connection, naming a mathematical relation and what becomes visible; the measurement designer treated illumination as use and left its cells unfilled.
- Bears on H1, H2, H17, P6. Fields: B, C, D, G. Could be settled by: research, then owner ruling.

**Q36.** What does 'no connection is known' assert (to whose knowledge, after what search, by which test), where is it recorded, and when does it lapse?

- *Detail.* Arose: When an instance of 'no connection is known' was sought among the cluster's units: two candidate pairs turned out to be connected before a third was recorded.
- Options: (a) Scoped to named sources and dated: weak but honest; (b) Scoped to named tests ('no translation known'): needs the sameness test of Q12; (c) Unscoped: cannot be checked; (d) Recorded only where a name or source suggests a link: silence elsewhere is ambiguous.
- Bears on H9, P6. Fields: D, E. Could be settled by: owner ruling.

**Q113.** H1's third leg needs a relation 'is a near neighbour of' on statements, proofs, techniques and examples. By what test does a thing enter it (one word changed, one hypothesis dropped, confused by learners, contrasted in sources, an author's judgement), who generates the set, and when is it complete enough to say a learner knows the theorem apart from its neighbours?

- *Changes the design.* Arose: When each design listed the theorem's near neighbours, such as the sequential and Lindelöf analogues, and the lists differed in every design.
- Options: (a) Syntactic (drop one hypothesis or change one word): mechanical; an explosion, most members unconfusable; (b) Empirical (what learners in fact confuse): needs learner data that may never exist (Q109); (c) From sources (what textbooks set beside the theorem): the source survey found sources thin, sometimes wrong; (d) Author's or agent's judgement with an adversarial pass: what the designers did; five different sets; (e) A fixed quota (one neighbour per hypothesis and key word): complete by fiat.
- Designers differed: The units designer kept three neighbours of twelve, the routes designer two, the measurement designer a table of twelve, the making designer one; none logged the choice.
- Bears on H1, H3, H7, H9, H22. Fields: A, B, C, D, G. Could be settled by: research, then owner ruling.

### 5.6 Reach, unlocking and trust

**Q37.** What must a learner hold, and how firmly, for H15's two clauses to be true? For 'statement fully intelligible': each definition in the form the statement uses, or in any form, and at what mark. For 'a proof within reach': each cited theorem with a proof of its own within reach (recursively) or as a statement only; a technique held as a unit or merely met once; at what confidence. And does 'within reach' mean nothing is missing, or within some distance?

- *Blocks the design.* Arose: When 'within reach' was computed for the tube proof, citing the tube lemma, and for explanations needing one form of the product topology or a technique 'met once'.
- Options: (a) Strict readings (definitions by form, lemmas proved recursively, high threshold): one missing proof upstream locks everything; (b) Loose readings (any form, statements only, technique merely seen): proofs run on unproved lemmas without debt; (c) 'Within reach' means no unit is missing: sharp, but shows a learner almost nothing ahead; (d) 'Within reach' means within k units or h hours: needs hours that do not exist (Q46).
- Designers differed: No two designers computed reach alike: the units designer required cited lemmas proved recursively, the routes designer admitted recorded trust, the explanations designer counted a technique 'met once' as held.
- Bears on H5, H15, H22. Fields: B, F, G. Could be settled by: owner ruling, then prototype.

**Q38.** If any unit can be studied at any time (H14), what does 'locked' do: forbid, only withhold recommendation, or hide proofs while leaving statements open? And how is work on a locked unit recorded?

- *Blocks the design.* Arose: When, in a simulated sitting, the learner set the computed plan aside, opened the theorem itself and worked on it unaided.
- Options: (a) A lock forbids: contradicts H14 and H19; (b) A lock only stops recommendation: H15 becomes a rule about the recommender; (c) A lock hides proofs but not statements: withholds material from a learner who chose to read.
- Designers differed: The routes designer assumed work on a locked unit is recorded; the explanations designer assumed that reading material out of reach writes nothing to the profile.
- Bears on H14, H15, H18, H19. Fields: F, I. Could be settled by: owner ruling.

**Q39.** What may be taken on trust, who decides (the system, for results tagged computational, or the learner, for anything), does trust arise whenever a learner uses what they were told elsewhere, and does a debt ever fall due?

- *Changes the design.* Arose: When one learner's route needed the bridge between cover and ultrafilter compactness, and another's, under a deadline, needed 'the Euclidean topology on ℝⁿ is the product topology'.
- Options: (a) The system grants trust only to units tagged computational: misses the bridge and the foundations; (b) The learner may trust anything: 'proved' loses meaning unless debts are shown everywhere; (c) Trust arises whenever a learner uses what they were told elsewhere: truthful, but no longer rare.
- Bears on H15, H22. Fields: B, C, G. Could be settled by: owner ruling.

**Q40.** What does a learner see of units that exist but are out of their reach (nothing, counts, titles with what is missing, or the full text with a warning), how many and in what order, and what does the profile record if they read one?

- *Changes the design.* Arose: When a simulated sitting showed a fact whose two witnesses were out of reach, and a technique's 'where else' panel had three locked entries for one learner.
- Options: (a) Nothing (H5 read strictly): hides the library's size and that a shorter proof exists; (b) Counts only: honest, dry; (c) Titles with what is missing or a distance: may spoil discovery or discourage; against P7's spirit; (d) Readable with a warning: reading without understanding; unclear what the profile records; (e) A cap (five at most, nearest first, then another area): an ordering with no evidence.
- Designers differed: The routes designer assumed counts first and names on request; the technique and explanations designers assumed titles with what is missing by default. They also differ on what is recorded.
- Bears on H1, H2, H3, H5, H14, H15, H18, H19, P7. Fields: B, F, G, I. Could be settled by: prototype, then owner ruling.

**Q41.** Are there prerequisites that are not logical (a base of examples before an abstraction, some measure of proof experience), and if so are they gates, advice in the recommended route, or part of the profile?

- *Changes the design.* Arose: When, by the units alone, a learner with no ε–δ fluency could go straight to abstract topology, and the cheapest route held no example in ℝ.
- Options: (a) Logical prerequisites only: clean, and may send novices up a wall; (b) Soft prerequisites (examples first): the owner rejected this as a gate; as advice it needs evidence; (c) The profile carries a measure of proof experience: nobody knows how to state it.
- Bears on H12, H14, H16. Fields: B, O, P. Could be settled by: research.

**Q42.** Does content state gate reach: may a proof that is still draft, or reconstructed and unreviewed, be the proof that unlocks a theorem, or the first proof a learner is given?

- *Changes the design.* Arose: When one learner's cheapest route ended in a reconstructed, unreviewed proof by contradiction, and content state became the first tie-break between proofs.
- Options: (a) Any state may unlock and be chosen: a learner's first proof may be unchecked by anybody; (b) Unreviewed proofs may unlock but are never chosen first: a rule without evidence; (c) Only checked or reviewed proofs unlock: with the reviewer's budget of Q100, little unlocks.
- Bears on H8, H15, P4. Fields: H, K. Could be settled by: owner ruling.

**Q43.** What is done with a fact about a near neighbour (usually a refutation) whose only known witness is out of the learner's reach or unverified in the library: stated on trust, hidden, or shown in a third state? And may an exercise key rest on it?

- *Detail.* Arose: When refutations of near neighbours (countably compact products; compact against sequentially compact) rested on witnesses only cited or beyond reach, yet exercise keys and lessons used them.
- Options: (a) State the refutation on trust: trust becomes common for near neighbours, against H15's 'rare exception'; (b) Hide the claim until the witness is in reach: the neighbour most easily confused is withheld; (c) A third display state ('false, witness beyond reach'): one more state for a statement; (d) Include only machine-checked refutations: two exist in Mathlib.
- Designers differed: Four designers chose differently: a third state 'false, witness beyond reach' (units); 'told, not shown' (routes); kept out of scoring (measurement); stated on trust, nothing recorded (explanations).
- Bears on H1, H5, H10, H15, P4. Fields: B, E, G. Could be settled by: owner ruling.

**Q111.** With prerequisites stored per proof (H5) and equivalences proved in both directions, the dependency structure is an and/or structure with cycles between alternatives. What rule of well-foundedness does the library's validation use, what rule does 'within reach' use, and what does a learner's record say when they hold A by a proof from B and B by a proof from A?

- *Changes the design.* Arose: When the closed projection was proved from the tube lemma and the tube lemma from the closed projection, each proof carrying its own prerequisites.
- Options: (a) Forbid cycles by fixing one direction: discards one of two proofs, and H5 with it; (b) An and/or hypergraph, reach as a least fixed point: cheapest route becomes a shortest-hyperpath problem; (c) No global check, reach read from the learner's record: two statements each 'proved' from the other; (d) Ground the record in dated events: a dated chain per entry; recomputation when a unit splits.
- Designers differed: The units designer required a proof within reach for each cited lemma, cycles unaddressed; the routes designer read reach from the profile; the making designer enumerated routes by hand.
- Bears on H5, H10, H14, H15, P6, P7. Fields: D, E, G. Could be settled by: research, then prototype.

**Q121.** H15 says when a theorem unlocks for a learner. What is the matching rule on the library's side: which of a proof, an explanation, a counterexample for each hypothesis, a told-apart neighbour, the 'where else' contexts of its techniques, and exercises must exist, and in what state, before the theorem is offered?

- *Changes the design.* Arose: When three designs each wrote an unlogged standard for what must exist beside a theorem, and the old library held no counterexample on this route.
- Options: (a) A proof is enough: fast growth; theorems 'held' without H1's second and third legs; (b) A fixed complement of proof, counterexamples and neighbour: a template some theorems cannot fill; cost multiplies; (c) No gate, page and profile say what is missing: honest; pushes the cost onto the learner.
- Designers differed: Three unlogged standards: the making designer's thin-spot rules; the routes designer's one proof, one counterexample per hypothesis and one neighbour; the explanations designer's one explanation needing nothing beyond the statement.
- Bears on H1, H3, H5, H15, P4, P9. Fields: B, F, K, L. Could be settled by: owner ruling, then prototype.

**Q146.** H15 says when a theorem unlocks; when is a definition or an example within reach, and what does a first lesson on one consist of?

- *Changes the design.* Arose: Every lesson written was for the theorem; none exists for a definition, or for an example whose check outruns the proof.
- Options: (a) One rule for all kinds: simple; a definition can unlock with no example in reach; (b) A rule per kind, such as examples in reach for a definition: fitted; four unevidenced rules; (c) Definitions and examples met only inside a theorem's lesson: nothing new; H14 fails for them.
- Bears on H4, H7, H14, H15, P5. Fields: A, B, O. Could be settled by: research, then prototype.

**Q149.** When a learner's work shows that a prerequisite recorded as held is not held, what does the system do next: send them back to it, withdraw reach from what depends on it, or go on and record the gap?

- *Changes the design.* Arose: The designs record a failure against an item's listed targets; none says what follows when the cause lies beneath them, beyond one line for one returning learner.
- Options: (a) Route back to the prerequisite at once: repairs the base; overrides the learner's choice, against H19; (b) Withdraw reach from dependants until repaired: consistent with H15; units once open close again; (c) Record the gap and go on: no interruption; later work rests on what is not held.
- Bears on H14, H15, H19, H22, H23. Fields: A, F, G. Could be settled by: research, then prototype.

**Q157.** What does a learner see of what is within their reach: every unit by title, units grouped under the statement they serve, the computed plan only with the rest on request, or a count?

- *Changes the design.* Arose: At the first lesson over a dozen units, four of them theorems whose titles state them, lay within the learner's reach; two designs showed counts.
- Options: (a) Every unit by title: complete, as H5 reads; long, and theorem titles spoil discovery; (b) Grouped under the statement each serves: shorter, closer to H5; still states every theorem; (c) Computed plan only, the rest on request: quiet; H5's 'sees' becomes 'may ask to see'; (d) A count: honest about size only; a number about the learner, near the scores P1 excludes.
- Bears on H5, H14, H18, H19, P1, P7. Fields: F, I. Could be settled by: prototype, then owner ruling.

### 5.7 Routes, recommendation and the lesson

**Q44.** Among the proofs a learner can reach, which one do they meet first, by what rule, and does a first lesson carry one proof or several, given that some proofs need nothing beyond the statement, so that H15's second clause never discriminates?

- *Blocks the design.* Arose: When two proofs, a contradiction proof and the tube proof with its lemma inlined, unlocked with the statement for every learner, so reach could not choose between them.
- Options: (a) The cheapest proof in reach: ignores targets, and may leave no reusable lemma; (b) Tie-breaks (content state, then direct before contradiction, then a lemma kept separate): three rules without evidence; (c) By the target's route, or most-needed techniques: skips the technique H3 wants, or lacks a measure; (d) The learner picks from a list: free, but a novice cannot judge; (e) Two proofs per lesson: time, with H17's balance of thickening against extending unset.
- Designers differed: With no target, the explanations designer takes the proof adding least to the statement's needs; the routes designer breaks ties by content state and form, not cheapness.
- Bears on H3, H5, H6, H15, H16, H17, P4, P5, P7. Fields: A, B, D, F, G. Could be settled by: research, then prototype, then owner ruling.

**Q45.** What does route choice optimise: estimated hours alone, hours less a value for what the route leaves behind (reusable lemmas, techniques, the theorem itself), or hours only when the target has a date?

- *Changes the design.* Arose: When the route of fewest hours ended, for one learner, in a contradiction proof leaving no reusable lemma, and, for another, reached Heine–Borel without the product theorem.
- Options: (a) Hours only: simple, but yields routes that skip reusable lemmas or the theorem itself; (b) Hours less a value for what the route leaves behind: needs a goal-relative measure of value; (c) Hours only for dated targets, value otherwise: two planners.
- Bears on H3, H8, H16, P7. Fields: A, B, F. Could be settled by: research, then owner ruling.

**Q46.** Where do estimated hours come from before any learner has used the system, and hours to what endpoint (a first reading, a first unaided reproduction, something else), given that H13 says nothing is completed?

- *Changes the design.* Arose: When every route total rested on authors' guesses of minutes per unit, and re-cutting the same ground tripled one guess while some entry units had no number.
- Options: (a) Authors' guesses per unit: available now, unvalidated, and their sum changes with the cut; (b) Counts of steps or new symbols in the stored proof: mechanical, unvalidated; (c) No hours until a prototype has logs: honest, but P7 has nothing to choose routes with; (d) Hours per learner: needs a model nobody has.
- Bears on H13, H16, P7. Fields: F, G, L, P. Could be settled by: prototype.

**Q47.** For H8's claim that proofs get simpler and routes shorter, which measure counts (learner minutes from agreed reference starts, logical strength, formal length, or reach beyond the theorem), when six measures give four different orders and the minutes are unvalidated?

- *Changes the design.* Arose: When six measures of 'simpler proof, shorter route' put the proofs of the theorem in four different orders, and the route sums changed order with the starting point.
- Options: (a) Learner minutes from reference starts: needs validated minutes and an agreed set of starts; (b) Logical strength: ignores the learner; (c) Formal length: ranks Mathlib's ultrafilter proof first; (d) Reach beyond the theorem: not a measure of this route at all.
- Bears on H5, H8, H16, P7. Fields: D, E, G. Could be settled by: research, then prototype.

**Q48.** Which function of the network is 'importance relative to a goal' (H11)?

- *Changes the design.* Arose: When three measures of importance were tried for the goal 'closed boxes in ℝⁿ are compact' and ranked the theorem and the tube lemma three different ways.
- Options: (a) Necessity (the share of routes through the unit): needs weights on routes; (b) Minutes saved: zero for anything bypassed or inlined, and for every technique; (c) Used-by count: ignores goals and depends on the cluster boundary; (d) Several shown side by side: no single canon.
- Bears on H2, H11, H16, P7. Fields: C, E, F. Could be settled by: research, then prototype.

**Q49.** What rule turns 'the equivalent of an honours degree' into a set of units inside a cluster, and how does a technique ever enter that set when no syllabus lists techniques?

- *Changes the design.* Arose: When an 'honours-degree equivalent' had to be computed inside the cluster: no syllabus had been surveyed, and no source read holds a technique as a unit.
- Options: (a) Frequency in surveyed syllabuses: no survey exists, and it can never include a technique; (b) Importance from the network (Q48): not computable until the library is large; (c) A list drafted by the owner: against H11 as written.
- Bears on H2, H3, H11, H16, P9. Fields: C, E, F. Could be settled by: research, then owner ruling.

**Q50.** How is a learner's target pinned to one formulation when several statements share a name (three are called Heine–Borel), and what happens when a theorem is not on the cheapest route to its own corollary?

- *Changes the design.* Arose: When a learner's target was Heine–Borel in ℝⁿ, a name three statements share, and the cheapest route, by subdivision, bypassed the product theorem.
- Options: (a) The learner picks the form from a list: needs one unit per form (Q01); (b) The system infers it from an uploaded text: needs AI at upload and can be wrong; (c) The target is the family and any form counts: the date is met by the weakest.
- Bears on H11, H16, H21. Fields: E, F, H. Could be settled by: owner ruling.

**Q51.** When a learner chooses against the recommendation and the system thinks the choice is worse, what does it say: nothing, one line of reason once, or the cost in hours?

- *Changes the design.* Arose: When a learner twice chose against the plan in a simulated sitting, and another insisted on a route that would miss their date.
- Options: (a) Say nothing: respects choice, withholds what the system knows; (b) One line of reason, once: no evidence on its effect; (c) Show the cost in hours: against P7, though unavoidable for a dated target.
- Bears on H14, H19, H21, P7. Fields: F, I. Could be settled by: prototype.

**Q52.** Which results is a learner recommended to find for themselves, how long are they left to try, and what counts as having found one?

- *Changes the design.* Arose: When a table of results to 'find for yourself first' was drawn up for a learner coming from metric spaces, by a rule that had no source.
- Options: (a) A rule on prerequisites and 'one move': needs moves defined (Q18); (b) The learner chooses with no recommendation: gives up half of H18; (c) Recommend from other learners' records: needs learners.
- Bears on H3, H7, H18. Fields: A, B, C, G. Could be settled by: research, then prototype.

**Q53.** What separates thickening from extending when every use of a theorem needs new units, and is the 'recommended band' of H17 a share of time or a coverage rule?

- *Changes the design.* Arose: When the day after a first proof was planned: every use of the theorem needed new units, and for one learner the extension (Tychonoff) was nearer than thickening.
- Options: (a) Split by whether the target statement is already held: simple, leaks; (b) Split by connections made against units added: every new unit adds both; (c) The band as a coverage rule over H1's facets: not a dial the learner can set.
- Bears on H2, H17, H23. Fields: A, F, G. Could be settled by: research, then owner ruling.

**Q54.** Is 'the lesson on a theorem' a thing at all, and what does a learner who already holds the theorem receive when a new proof or explanation comes into reach?

- *Changes the design.* Arose: When a learner returned eight months after the tube proof, with an explanation and another proof newly within reach, and nothing said when the new view is offered.
- Options: (a) One lesson per theorem, later views are review: sits badly with H13; (b) No lesson, each sitting assembled from what is newly in reach: P5 needs rewording; (c) A lesson per proof: a task on a connection between two proofs belongs to no proof.
- Bears on H13, H17, H23, P5. Fields: A, F, I. Could be settled by: research, then owner ruling.

**Q55.** Are the concrete cases presented before the general theorem or after, and does the answer differ between learners?

- *Changes the design.* Arose: When the concrete cases (finite sets, finite × compact, [0, 1]², the hyperbola) and the general theorem were written out in both orders.
- Options: (a) Concrete first: risks anchoring on accidents; [0, 1]² has cheaper proofs that do not generalise; (b) Abstract first: risks a proof read with no instance in mind.
- Bears on H2, H14, H16. Fields: A, B, O, P. Could be settled by: research, then prototype.

**Q56.** Is the failed naive argument shown before the proof (as a task) or after it, given that which naive argument is relevant depends on the proof chosen?

- *Changes the design.* Arose: When the lesson rule had to place the failed naive arguments, and the one about slices and tubes meant nothing to a learner given the ultrafilter proof.
- Options: (a) Before, as a task: time, and the wrong argument may be what is remembered; (b) After: the learner never feels the difficulty; (c) The learner's standing choice (H18): a choice made before knowing what it means.
- Bears on H1, H18, P5. Fields: A, B, I. Could be settled by: prototype.

**Q57.** What is on a theorem's page unasked: are technique links ('where else') and the limits of an explanation open by default, closed lines, or raised by the engine in a later sitting?

- *Changes the design.* Arose: When the theorem's page was laid out and H3 ('so no learner has to think of asking') met H19 (the interface stays out of the way).
- Options: (a) Technique links and limits open by default: the page is no longer statement, explanation and proof; (b) Closed lines and margin marks: a learner who never opens them misses what H3 intends; (c) Raised by the engine in a later sitting: the link is not seen where it applies.
- Bears on H1, H3, H19. Fields: F, I. Could be settled by: prototype.

**Q112.** In target-down study (H14), does the learner read the target's statement and a proof first, with gaps opened on demand and a way back, or does the system only order the prerequisites from the bottom towards the target; in the first case what bounds the descent, and what does the profile record for a proof read above unproved lemmas?

- *Changes the design.* Arose: When a learner wanting Heine–Borel 'top-down' was given three routes, each listed from the foundations up, and no sitting began at the target.
- Options: (a) Bottom-up order towards the target only: safe; the target is met last; (b) Statement and proof of the target first, gaps opened in place: reading without understanding; long descents; (c) Target statement and outline only, then bottom-up: a compromise with no evidence either way; (d) The learner's choice each time: novices cannot judge a gap's depth; showing distances goes against P7.
- Bears on H14, H15, H16, H19, H21, P7. Fields: A, B, F, I. Could be settled by: research, then prototype.

**Q114.** Are a theorem's near neighbours and a technique's non-instances taught beside it at first meeting, for contrast, or held back until the theorem is firm, to avoid confusing the two?

- *Changes the design.* Arose: When the sequential neighbour appeared in a first sitting only because the learner tried the sequence argument, while another design put limits on the theorem's own page.
- Options: (a) Together at first meeting: sharpest contrast; the false statement may be what is remembered; (b) Apart, after the theorem is reproduced once: a false belief may stand unchallenged for weeks; (c) On error only: economical; a learner who never errs aloud never meets the contrast.
- Designers differed: The routes designer showed a neighbour only after the learner's error; the explanations designer together, behind a closed line; the technique designer together for techniques. None logged it for statements.
- Bears on H1, H16, H17, H23. Fields: A, B, F, L. Could be settled by: research, then prototype.

**Q117.** What is the default work on a proof the first time it is met (read with prompts to explain each step; complete a faded version; rebuild from an outline; attempt before reading), in what order, and which of these must have happened before the profile moves from 'read' to 'produced'?

- *Changes the design.* Arose: When three designs each assumed a different sequence of work on a first-met proof, and the hours, lesson rule and recall schedule each presupposed one.
- Options: (a) Read, then reproduce after a delay: simple, close to private study; reading may be passive; (b) Read with self-explanation prompts at each step: one undergraduate study, recalled not read; unjudged answers; (c) Worked example with fading: the evidence the designers recalled concerns procedures, not proofs; (d) Attempt first, then read: time; the wrong argument may stick; (e) The learner's standing choice: no default to plan hours with.
- Designers differed: The routes designer assumed a reading then later recalls; the explanations designer a failed attempt, explanation, proof, worked example and fading; the technique designer writing in stages over thirteen contexts.
- Bears on H13, H16, H18, H19, H22, P5. Fields: A, B, G. Could be settled by: research, then prototype.

**Q130.** If a learner means to find a theorem or a lemma for themselves (H18), what in the library is hidden from them, and for how long, given that titles, 'within reach' lists, 'where else' panels, targets and the profile all state results?

- *Detail.* Arose: When the theorem was to be found by a learner as a conjecture, though their opening screen listed it by name and the unit's title is the theorem.
- Options: (a) A discovery setting with neutral labels for titles ahead: proof and technique titles leak anyway (Q69); (b) Only a posed question hiding its answer until asked: the learner has already seen the title; (c) No protection: the half of H18 about finding statements is given up.
- Bears on H7, H18, H19. Fields: B, F, I. Could be settled by: prototype.

**Q138.** Is a sitting of one kind or of several (study of a chosen unit; mixed work with nothing named; review), by what rule is one composed from the profile and the library, and what does its plan show the learner?

- *Changes the design.* Arose: One design typed its sittings and relied on a mixed mode no other had; another opened with recalls and showed minutes per item; none stated a composing rule.
- Options: (a) One kind, engine-composed, recalls first: simple; unprompted selection is hard to measure inside it; (b) Several kinds the learner picks among: clear purposes; review becomes a mode that can be skipped; (c) No sittings, only an ordered queue: fits H19; nothing bounds a day or separates review; (d) A plan showing minutes per item: lets the learner budget; against P7's daily view.
- Bears on H13, H16, H19, H23, P2, P7. Fields: A, F, I. Could be settled by: research, then prototype.

**Q139.** How much that is new may one computed lesson hold (one technique unit, a number of new units, a budget of time), and what is deferred when a single proof uses more?

- *Detail.* Arose: One design capped a computed lesson at one technique unit, with no reason given, although by its own tags one proof uses two.
- Options: (a) A fixed cap per lesson: bounded load; a proof needing more is split or delayed; (b) No cap, whatever the chosen proof uses: the proof stays whole; a first meeting may overload; (c) A cap that moves with the learner's record: fitted; needs a measure of load nobody has.
- Bears on H3, H16, P5. Fields: A, B, F. Could be settled by: research, then prototype.

**Q140.** Does an explanation come before the proof it serves, after it or beside it, and is the order of a lesson's other pieces fixed for all learners or computed for each?

- *Detail.* Arose: The lesson design fixed the order statement, gap, explanation, proof, worked example, examples; two joints were logged as open, and explanation before proof was not argued.
- Options: (a) Explanation first: the proof is read knowing its idea; the idea is told, not found; (b) Proof first, explanation after: the learner meets the difficulty; a first reading without a guide; (c) Order computed per learner: fitted; needs a rule and evidence that nobody has.
- Bears on H5, H16, H18, P5. Fields: A, B, P. Could be settled by: research, then prototype.

**Q154.** Is a lesson computed once, from the profile as it stands when the sitting begins, or piece by piece, so that a piece counts as within reach when what it needs was supplied earlier in the same lesson and is not yet held?

- *Changes the design.* Arose: In the hand-run lesson, a worked example and a counterexample needed a proof and a lemma read minutes earlier, which the profile did not yet hold.
- Options: (a) Reach read once at the start: simple; a first lesson is one proof and nothing after; (b) Earlier pieces count as held until the lesson ends: computable; 'within reach' acquires two meanings; (c) A status 'read in this sitting': one meaning of reach; the profile moves without evidence; (d) Attached pieces inherit their unit's needs: nothing to compute; their own extra needs cannot be stated.
- Bears on H5, H15, H22, P2, P5. Fields: A, F, G. Could be settled by: prototype, then owner ruling.

### 5.8 Explanations and worked examples

**Q58.** Is an explanation a thing apart from the idea of a proof, when for this theorem every explanation of why it is true turned out to be the idea of one proof?

- *Changes the design.* Arose: When each of four explanations of the theorem was filed where it belongs, and the coordinate-by-coordinate convergence explanation proved to be the ultrafilter proof's own text.
- Options: (a) No explanation kind, each proof stores its idea: 'not obvious' pieces and heuristics have no home; (b) Attachments to proofs and statements: for two of four explanations the attachment duplicates the proof; (c) Explanations as units: progress and prerequisites are kept on things nothing depends on.
- Bears on H5, H6, P5. Fields: C, D, E. Could be settled by: research.

**Q59.** Which explanation comes first when several are in reach, and which for a reader with no profile?

- *Changes the design.* Arose: When a learner had the picture, the pattern and the convergence explanations all in reach, and a default was needed for a reader with no profile.
- Options: (a) The one adding least to the statement's needs: always the same explanation; nothing new is connected; (b) The one reusing most of what the learner holds: the heaviest machinery wins; (c) The one linked to the chosen proof: the proof rule (Q44) decides everything; (d) The learner picks from titles: choosing among unread things.
- Bears on H5, H17, H19, P5. Fields: A, B, C, P. Could be settled by: prototype.

**Q60.** How many explanations should one unit carry, what admits a new one, when are two explanations the same, and may a part of an explanation be shown when the whole is out of reach?

- *Changes the design.* Arose: When the picture and the pattern explanations told the same proof, and one paragraph of an unreachable explanation was reachable yet alone proved a weaker theorem.
- Options: (a) One per proof idea: one of two useful explanations goes; (b) Admit any with a new must-know list or attachment target: near-duplicates without bound; (c) Cut explanations into paragraphs with separate must-know lists: fragments that mislead alone.
- Bears on H5, H8, H9. Fields: C, D, F. Could be settled by: research, then owner ruling.

**Q61.** What is a worked example of a proof (an attachment to the pair of a proof and an example, or an example unit in a 'mechanism' use), and what replaces it for a proof that computes nothing?

- *Changes the design.* Arose: When the tube proof was worked on a concrete cover of the unit square, and two other proofs (ultrafilters; closed projections only) produced no finite subcover to work.
- Options: (a) An attachment to a pair (proof, example): the ultrafilter and closed-projection-only proofs have none; (b) An example unit in the use 'mechanism': the worked cover becomes a unit serving nothing else; (c) For those two proofs, a worked example of a lemma: heavy or trivial.
- Bears on H4, H5, P5. Fields: A, B, G. Could be settled by: research.

**Q62.** How are the limits of an explanation (the false beliefs it invites, such as 'compact spaces behave like finite sets') found, recorded and checked?

- *Changes the design.* Arose: When each explanation was audited for the false beliefs it invites, such as 'compact spaces behave like finite sets', and its record needed a 'limits' field.
- Options: (a) Limits as free text: unchecked; (b) Limits as pairs (false statement, counterexample): false statements need a home in the library (Q07); (c) No limits recorded: the explanation teaches 'compact is like finite' unqualified.
- Bears on H1, H10, P4, P6. Fields: D, E, H, M. Could be settled by: research, then prototype.

**Q63.** What gate must prose that no machine can check (a heuristic, an intuition, a gloss, a claim that two things are one) pass before a learner sees it, and under what label? Does it matter whether any named mathematician is known to hold it?

- *Changes the design.* Arose: When the slogan 'compact sets behave like finite sets' was seen to predict falsely, and the library's own gloss that two proofs spend finiteness alike had no source.
- Options: (a) No heuristics, or sourced glosses only: H7's conjecturing moves and the library's own observations are lost; (b) Typed heuristics with a required failure example and adversarial agent: unknown whether the agent finds failures; (c) A person reads each one first: never at scale, and the reviewer may not know either; (d) Shown under a mark ('unreviewed heuristic'): the learner carries the risk; few read the mark.
- Designers differed: The making designer showed AI-written heuristics marked unreviewed after an adversarial pass, no person; the explanations designer sent unsourced glosses to a person first. Q100's reviewer has time for neither.
- Bears on H5, H7, H8, H9, H10, H11, P3, P4. Fields: B, C, D, H, M. Could be settled by: research, then prototype, then owner ruling.

**Q64.** Which variant of a proof is an explanation 'of', when variants differ in how often a hypothesis is used?

- *Detail.* Arose: When the picture explanation followed the tube proof with its lemma inlined, and the worked example the version citing the lemma, which uses compactness twice.
- Options: (a) Variants count as one proof: explanation and proof disagree on how often a hypothesis is used; (b) Each variant has its own explanations: the count of explanations multiplies.
- Bears on H5, H6. Fields: D, E. Could be settled by: owner ruling.

**Q65.** Where does a reconciliation between two explanations that seem to disagree live, who writes it, and what is said when none is known?

- *Detail.* Arose: When two pairs of explanations seemed to disagree, on asymmetry and choice and on 'three lines' against 'not obvious', and each needed a reconciling note.
- Options: (a) On the pair, as a connection with a checkable reason: pairs grow quadratically; (b) Inside each explanation's limits: said twice, and may drift; (c) Only when a learner reports a conflict: needs a channel and someone to answer.
- Bears on H1, H9, P6. Fields: D, H. Could be settled by: prototype.

**Q66.** Are a figure and an interactive piece explanations in their own right or parts of one, what is their non-visual form, and can an interactive piece made of numbers and lengths strengthen a misreading (compactness as a metric notion)?

- *Detail.* Arose: When a figure of slice, stack and tube and an interactive piece on tubes over the unit square were made for the picture explanation and the worked example.
- Options: (a) Each is a further explanation with its own must-know list: the figure cannot stand without text; (b) Parts of an explanation: the interactive piece serves the worked example too, so lacks one parent; (c) Ship the interactive piece or not: whether numbers and lengths strengthen the metric misreading is unknown.
- Bears on H5, H19, P5. Fields: A, B, K, O. Could be settled by: prototype.

**Q124.** P5 computes a lesson by selecting pieces (statement, explanation, proof variant, worked example, figure, items) that were authored independently. What contract of notation and vocabulary must every piece meet for the selection to read as one text, who enforces it, or is the lesson re-written for each combination?

- *Changes the design.* Arose: When the six designs, written independently on one theorem, named the technique four ways, and one used 'shadow' for both a projected set and a pushed-forward ultrafilter.
- Options: (a) A house notation and vocabulary sheet per cluster, enforced by lint: clusters meet and sheets clash; (b) Pieces carry symbols as parameters, rendered per lesson: each piece is written against an abstract signature; (c) Lesson text generated and checked per combination: combinations multiply; each is new prose to trust; (d) Accept seams: the learner translates; the first reading of a hard proof is made harder.
- Bears on H5, H11, H19, P3, P5. Fields: B, E, K, M. Could be settled by: prototype.

**Q134.** For one role of an example (say, showing that a hypothesis cannot be dropped), how many examples does the library hold, what must a further one offer to be admitted, which is shown first, and are empty and one-point cases among them?

- *Changes the design.* Arose: Five candidate examples were found for one failure, differing in what they presuppose; the only counterexample to the unqualified converse has an empty factor.
- Options: (a) One example per role: small; the one chosen suits one starting point only; (b) Admit any example with a new prerequisite list or a new connection: near-duplicates without bound; (c) Order by fewest prerequisites: computable; the plainest example may connect to nothing else; (d) Degenerate cases as remarks, not examples: tidy; the only counterexample to a converse has no home.
- Bears on H1, H4, H5, H8. Fields: A, B, O. Could be settled by: research, then prototype.

**Q141.** Which roles of explanation does the library distinguish (why it is true; why it is not obvious; how one would find it; what it is for), or is an explanation untyped?

- *Changes the design.* Arose: One design declared four roles for an explanation and filled two; nothing written says why the theorem matters or how its statement or definitions might be found.
- Options: (a) Four named roles: H1 and H7 are served; a template many units cannot fill honestly; (b) Roles as optional labels: flexible; 'how to find' and 'what for' stay empty, as here; (c) No roles, free text only: nothing to author against; a missing kind of explanation goes unseen.
- Bears on H1, H5, H7, P5. Fields: B, C, D. Could be settled by: research, then owner ruling.

**Q159.** By default, is a proof shown as linear text, as a level-by-level outline, or as both with one chosen first?

- *Changes the design.* Arose: When the design proposed proofs laid out as outlines that open level by level, and the one controlled test of structured proofs found a gain only in recognising a summary.
- Options: (a) Linear text only: the global structure stays implicit unless a summary is attached; (b) Linear text with a summary at the head: a summary to write and keep true to each variant; (c) An outline that opens level by level: untested in this form; readers reported jumping around; (d) Both, the learner choosing: two texts to keep consistent; the choice becomes a profile signal.
- Bears on H6, H19, P5. Fields: B, K, M. Could be settled by: research, then prototype.

**Q160.** Does a proof carry commentary written for it (line-by-line explanations, highlighted links), or does the learner get only generic prompts to explain each line to themselves, or both, and in what order?

- *Changes the design.* Arose: When the sources were read: generic self-explanation training helped undergraduates read proofs, while proof-specific audio-visual commentary gave the same comprehension and worse retention.
- Options: (a) Generic prompts only: a weak reader may be left stuck with no help; (b) Commentary from the start: the retention loss observed once; authoring for every proof; (c) Commentary only after the learner's own attempt to explain: a gate to design and judge; (d) Both, the learner's choice: learners rate the comfortable option above its effect.
- Bears on H20, P3, P5. Fields: A, B, G. Could be settled by: research, then prototype.

### 5.9 Exercises and practice

**Q67.** For a technique met across many contexts, how often should one filling of its slots be repeated before the context varies, where do non-instances go, and how is practice spaced?

- *Changes the design.* Arose: When practice of the finite-subcover technique was planned across thirteen contexts and the number of repeats of one slot filling had to be chosen.
- Options: (a) Two contexts per slot filling, non-instances between groups: the numbers are taste; (b) Vary every time: the fixed skeleton may never be seen; (c) One context to fluency first: the technique fuses with one filling.
- Bears on H3, H16, H17, H23. Fields: A, B, J, O, P. Could be settled by: research, then prototype.

**Q68.** How should the roughly twenty unseen instances of a technique be spent: on teaching, on measuring unprompted selection, or on review?

- *Changes the design.* Arose: When items testing whether a learner selects the technique unprompted were written, and about twenty instances not yet shown to the learner were counted.
- Options: (a) Hold some back for measurement: withholds teaching material; (b) Use all for teaching and measure at first meeting: measurement then depends on the learner's route; (c) Generate synthetic instances: the trust problem of Q71.
- Bears on H3, H13, H23, P2. Fields: A, G, J. Could be settled by: research, then owner ruling.

**Q69.** H3 has every proof and exercise show where else its techniques appear. How is that reconciled with measuring whether a learner selects a technique unprompted, which needs instances not yet named to them?

- *Changes the design.* Arose: When an item asked for a proof without naming the technique, while the 'where else' list of the technique would already have named that instance to the learner.
- Options: (a) List shown after the attempt, unstudied entries as counts: no link while the learner works; (b) Show everything: unprompted selection becomes unmeasurable; (c) Hide on the learner's request: no cost recorded.
- Designers differed: The measurement designer showed unstudied contexts only as counts by area, to keep them usable for measurement; the technique designer listed them by title, locked ones included (Q40).
- Bears on H3, H18, H19. Fields: A, B, G. Could be settled by: prototype.

**Q70.** Who certifies the key of an item that says 'this technique does not apply here', when the technique has no agreed boundary?

- *Changes the design.* Arose: When two decoys written as cases where the technique does not apply (attaining the supremum; decreasing closed sets) turned out to be instances of it.
- Options: (a) Decoys are false claims only, classed by the failing hypothesis: sibling techniques go untested; (b) Expert review of every decoy: no source read gives an agreed boundary; (c) Drop the applicability form: no cost recorded.
- Bears on H3, H10, P4. Fields: C, D, G. Could be settled by: research, then owner ruling.

**Q71.** Can generated or hand-made variants of an exercise item, and their keys, be trusted, and by what check?

- *Changes the design.* Arose: When exercise items were multiplied by generators and by hand-made tables, and three of the designer's own decoys proved wrong.
- Options: (a) Template families resting on one proved key lemma: small coverage; (b) AI-written variants checked in Lean: most keys here are not formal statements; (c) AI-written variants reviewed by a person: the source survey found seven errors in fifty human-written pages; (d) No variants: no cost recorded.
- Bears on H8, H10, P3, P4. Fields: G, H, K. Could be settled by: research, then prototype.

**Q72.** Can one piece of mathematics (the step from two factors to n) be held both as a proof unit and as an exercise, and if so which holds the text and which the record?

- *Detail.* Arose: When the induction from two factors to n was written as a proof unit that a lesson might also set as an exercise.
- Options: (a) The induction as an exercise beside the proof unit: one text held in two places; (b) A proof unit only, which lessons may set as an exercise: the exercise has no record.
- Bears on H4, H18, P5. Fields: B, G. Could be settled by: prototype, then owner ruling.

**Q73.** When is an exercise within reach: when its intended solution is, or always (exercises are never locked)? In the second case, how does the system tell a hard exercise from an impossible one?

- *Detail.* Arose: When reach was computed for a learner's opening work, and an exercise could be opened as a discovery before its intended solution was within reach.
- Options: (a) Reachable when its intended solution is, or earlier as discovery: every exercise needs an intended solution; (b) Exercises are never locked: fits H18, but hard exercises cannot be told from impossible ones.
- Bears on H5, H18, P5. Fields: B, G. Could be settled by: prototype.

**Q74.** In a faded worked example of a proof, what is removed and in what order, are support and generality faded together or apart, and are the faded stages exercises?

- *Detail.* Arose: When the worked example of the tube proof on the unit square was faded in six stages, from reading it to proving the theorem with nothing given.
- Options: (a) Remove the last steps first: unknown for proofs; the evidence the designer recalled concerns procedures; (b) Remove the first steps first: the learner starts without the set-up; equally unknown; (c) Fade support and generality together or apart: together confounds them, apart doubles the material; (d) Treat the faded stages as exercises: the sequence then needs the exercise model.
- Bears on H16, P5. Fields: A, B, G. Could be settled by: prototype.

**Q75.** What is the key of an ordering item when the proof's dependency order is not fixed until small choices are made?

- *Detail.* Arose: When ordering items were written, the one made being linear, while the tube proof's slice step has three routes and so no fixed dependency order.
- Options: (a) Fix one route per item: correct orders along other routes are marked wrong; (b) Accept every linear extension of every route: authoring cost.
- Bears on H5, H6. Fields: E, G. Could be settled by: prototype.

**Q76.** How is a typed formula or set checked without a judge?

- *Detail.* Arose: When items asked for a typed formula or set, such as a closed subset of the plane whose projection is not closed, to be checked by rule.
- Options: (a) Numerical sampling: passes answers that are wrong off the sample; (b) Computer algebra: fails on unusual but correct forms; (c) Menus of templates: falls back to recognition.
- Bears on H19. Fields: K. Could be settled by: prototype.

**Q118.** When a learner working alone is stuck on a proof or an item and live AI is excluded, what help exists (hints written when the unit was made, for which impasses and how many levels; the next step of the stored proof; a live tutor at cost; nothing), and what does taking help write to the profile?

- *Changes the design.* Arose: When a learner seeking the theorem's proof unaided got stuck, and the three hints each served one foreseen impasse, with nothing for one stuck elsewhere.
- Options: (a) Authored hint ladder per proof step and item: cost on every unit; foreseen impasses only; (b) Reveal the stored proof step by step: always available; ends the attempt; (c) Live model as tutor, at cost: against P3, paid under H25; reliability of its mathematics unknown; (d) Nothing but the choice to stop and read: hours can be lost.
- Bears on H18, H19, H22, H25, P3. Fields: A, B, H, I, K. Could be settled by: research, then owner ruling.

**Q120.** Is an exercise an attachment to one unit (P5), or a thing of its own with an identifier, a content state, a reach and several evidence targets; and how many does a unit need?

- *Changes the design.* Arose: When one item gave evidence on eight targets (five examples, a table of neighbours, two connections), while two designs attached each exercise to one unit.
- Options: (a) Attachment to one unit, as P5 says: a many-target item sits under one; splits orphan it; (b) First-class item with a list of (target, facet) pairs: a further population with states and identifiers; (c) Generated on demand from templates, never stored: few families qualify; keys rest on one lemma each.
- Designers differed: The units and making designers assumed an exercise attached to one unit; the measurement designer built items of their own with several targets. Neither choice was logged.
- Bears on H17, H22, P4, P5. Fields: E, G, K. Could be settled by: research, then owner ruling.

**Q147.** After an answer, what is the learner shown and when (right or wrong only; the reason tied to the wrong option; the full solution; at once or after a delay), and who writes it?

- *Changes the design.* Arose: The items written carry keys and reasons for wrong options, but no feedback text and no rule for when feedback appears.
- Options: (a) Full solution at once: nothing is left wrong; the item is spent as later evidence; (b) Right or wrong only, solution on request: items stay usable; an error may stand uncorrected; (c) Feedback written per wrong option at authoring: aimed; cost on every item, and only foreseen errors; (d) Delayed to the sitting's end: fewer cues between items; the learner works on in error.
- Bears on H19, H22, H23, P3. Fields: A, G. Could be settled by: research, then prototype.

### 5.10 The profile and its evidence

**Q77.** What is the 'stated confidence' of H22 (a probability of success on the next unseen, uncued item of a stated reference class; an ordinal word; or only a list of evidence), and what would make it truthful?

- *Blocks the design.* Arose: When each profile entry was given an estimate, and another designer's threshold for 'within reach' was left unset for want of its meaning.
- Options: (a) Success probability for the next unseen, uncued item: needs calibration data one learner cannot supply early; (b) Ordinal words: honest but not checkable; (c) Evidence listed with no estimate: nothing for the engine of H23 to read.
- Bears on H22, H23, P1. Fields: A, G. Could be settled by: research, then prototype.

**Q78.** Are review probes and diagnostic items that the system chooses for what they reveal 'ordinary work' under P2, or an examination by another name? And can protection against un-learning (H23) be mostly implicit, through later work that happens to use a unit?

- *Blocks the design.* Arose: When review demand ran about tenfold over item supply on assumed figures, and a returning learner was set 'Lindelöf × compact is Lindelöf' as a diagnostic discovery.
- Options: (a) Explicit review per target: demand is about ten times item supply, on assumed figures; (b) Implicit review through later work using the unit: unproven for proofs and for selecting a technique; (c) Mixed, probes only where nothing later touches the cell: 'ordinary work' must include system-proposed review; (d) A short examination on return: against P2; (e) Ordinary work chosen for what it reveals, credit inferred downwards: an examination in all but name.
- Bears on H13, H17, H22, H23, P2. Fields: A, F, G. Could be settled by: research, then owner ruling, then prototype.

**Q79.** What is the grain of a profile entry (one mark per unit; one per pair of unit and facet; marks per form, proof and connection with source, date, confidence and debt), and what rule combines the marks into 'held'?

- *Changes the design.* Arose: When the worked case of the tube lemma showed one number per unit to be untrue, and five learners' profiles needed facet, form, source, date, confidence and debt.
- Options: (a) One number per unit: mixes recognising with producing; cannot say 'holds the metric form'; (b) Per pair of unit and facet: about 220 cells for this cluster, most empty for ever; (c) Six dimensions (facet, form, source, date, confidence, debt): nothing says how they combine into 'held'; (d) No aggregation, raw attempts stored and marks derived: useless for scheduling until a rule exists.
- Bears on H1, H17, H22, P2. Fields: A, F, G. Could be settled by: research, then prototype.

**Q80.** Does the profile ever say that a learner knows or understands a theorem? If so, is a learner who holds it in one form by one proof, or who passes every statement item but can give no proof, in that state?

- *Changes the design.* Arose: When one learner held the theorem only by the ultrafilter proof, with no open-cover argument, and another passed every statement item but could give no proof.
- Options: (a) One mark per theorem: readable, false; (b) A rule over cells: that is a score; (c) H15's rule (one proof within reach): no cost recorded; (d) Never, only cells or only the map: avoids scores, hard to read; (e) Marks per form, proof and connection ('by one proof of fourteen'): truthful, close to a score.
- Bears on H1, H2, H13, H15, H17, H22, P1. Fields: B, C, D, G, I. Could be settled by: research, then owner ruling.

**Q81.** What does a learner see of their own profile (estimates, empty cells, counts, totals), given that a visible profile can act as a scoreboard and a completion bar, and a hidden one withholds the 'truthful picture' from its owner?

- *Changes the design.* Arose: When the profile's display was audited for hidden rewards, and one wording, 'by one proof of fourteen', put a count against a total before the learner.
- Options: (a) Everything: a scoreboard and a completion bar; (b) Status words and their basis, no numbers or totals: no cost recorded; (c) Counts against totals ('one proof of fourteen'): truthful, close to a score; (d) On request only: no cost recorded; (e) Never, only recommendations: the truthful picture is hidden from its owner.
- Designers differed: The routes designer showed a count against a total ('by one proof of fourteen'); the measurement designer showed status words and their basis, with no numbers and no totals.
- Bears on H13, H22, H24, P1, P7. Fields: G, I. Could be settled by: research, then owner ruling.

**Q82.** What does the engine protect against un-learning for a proof (the text, an outline, or the ability to regenerate it), and so what does it mean to have forgotten a proof that was meant to be rebuilt, not recited?

- *Changes the design.* Arose: When a proof's first month, third year and tenth year of recall were planned, and forgetting a proof meant to be rebuilt, not recited, needed a definition.
- Options: (a) The text, tested by recitation: testable, the wrong thing, rewards rote; (b) An outline, with a chosen step expanded: testable by recall, needs a rule on time; (c) Regenerability: the right thing by the aim, costly to test, needs a time limit; (d) Adapting the proof to a changed statement: measures more than memory.
- Designers differed: The routes designer protected regenerability of the proof and wanted a time limit on the test; the measurement designer tested an outline plus one system-picked step, with no time limit.
- Bears on H1, H6, H13, H22, H23. Fields: A, B, C, G. Could be settled by: research, then owner ruling.

**Q83.** When does a unit enter the set that the engine protects (after a reading, or only after one unaided reproduction following a delay), and on what schedule is it then recalled?

- *Changes the design.* Arose: When a proof read once had to be placed in or out of the set the engine protects, and the recall days used were invented.
- Options: (a) Entry after reading: protects what was never learned; (b) Entry only after one delayed reproduction: leaves proofs read once to the engine's 'deepen' duty.
- Bears on H13, H22, H23. Fields: A, G. Could be settled by: research, then prototype.

**Q84.** How does confidence in old evidence fall (how fast do a statement, a proof and a technique fade, facet by facet), and what does the profile say about knowledge whose last evidence is years old?

- *Changes the design.* Arose: When a learner who proved the theorem five years ago returned, and the profile status 'stale' and its review intervals had no decay rule behind them.
- Options: (a) One curve borrowed from memory research on facts, or a decay rule: unsupported for proofs; (b) A curve per kind fitted to learner data: none exists; (c) No curve, show the age of the evidence: no cost recorded; (d) Confidence 'unknown' until fresh evidence: honest, and the planner has nothing to plan with.
- Bears on H16, H22, H23. Fields: A, B, G. Could be settled by: research, then prototype.

**Q85.** How can an entrance examination with well under a minute per cluster fill a profile?

- *Changes the design.* Arose: When a six-question entrance script for this one cluster was set against an examination that allows, on assumed figures, well under a minute per cluster.
- Options: (a) Sample clusters and infer along connections: the inference rules are unmeasured; (b) An examination spread over weeks: delays study; (c) Trust self-report and verify a sample: the rest is marked 'reported' or 'inferred'.
- Bears on H21, H22, P2. Fields: F, G. Could be settled by: research, then prototype.

**Q86.** Is practice the same stream as measurement, when items with options, named failure modes and feedback change what they measure?

- *Changes the design.* Arose: When items with options and feedback named the failure modes they test and the stages of the proof, so that an attempt was cued.
- Options: (a) One stream, each attempt marked with its cue level: evidence from cued attempts is weak; (b) Separate unassisted probes: an examination by another name (Q78).
- Bears on H19, H22, P2. Fields: A, G. Could be settled by: research, then owner ruling.

**Q87.** When an item that gives evidence about several targets is failed, which target takes the negative evidence?

- *Changes the design.* Arose: When one item asked which of five objects refute which of six statements, and a proof item drew on a proof, a technique and the tube lemma together.
- Options: (a) All targets equally: produces wrong entries; (b) By marking criterion: only possible where results have criteria, mostly judged items; (c) The target with the weakest prior: self-confirming; (d) No negative evidence from multi-target items: slow to learn.
- Bears on H17, H22. Fields: G. Could be settled by: research.

**Q88.** Does a valid proof by another route say anything about the learner not selecting a given technique?

- *Changes the design.* Arose: When an unprompted item asked for a positive distance between a compact set and a disjoint closed set in a metric space, which has three known routes.
- Options: (a) Nothing: evidence on selection arrives only when the learner happens to choose the technique; (b) Weak negative evidence: punishes a legitimate choice; (c) Ask for a second proof: the request is a cue.
- Bears on H3, H20. Fields: G, J. Could be settled by: research.

**Q89.** What does a valid proof of a narrower claim than the one asked (the sequence argument, valid for metric spaces) write to the profile?

- *Changes the design.* Arose: When a sample learner's proof of the theorem by sequences, valid only for metric spaces, had to be judged and entered in the profile.
- Options: (a) Success on the proof given and nothing else: no cost recorded; (b) Also a weak negative on telling the theorem from its neighbour: no cost recorded; (c) Depends on what the learner has studied: no cost recorded.
- Bears on H1, H5, H20. Fields: B, G. Could be settled by: research.

**Q90.** May a self-assessed item ever move a profile entry?

- *Detail.* Arose: When two self-checked items (write the tube lemma from memory and tick; say why the theorem holds in one sentence) and a prediction field were written.
- Options: (a) Never: then there is little reason to record it; (b) Only to measure how well the learner's judgement matches checked results: no cost recorded; (c) As weak evidence: rewards the feeling of understanding.
- Designers differed: The measurement designer let self-assessment measure only the learner's calibration; the routes and explanations designers recorded self-comparison with a stored proof as low-confidence evidence (Q93).
- Bears on H1, H22, P1. Fields: A, G, I. Could be settled by: research.

**Q91.** Are time taken and hints used evidence?

- *Detail.* Arose: When each attempt's record stored time taken and hints revealed, and a statement quickly rebuilt could not be told from one recalled unless time is used.
- Options: (a) Use both: rewards speed and hint-avoidance; (b) Store but do not use: 'rebuilt' cannot be told from 'recalled'; Q32's savings cannot be computed.
- Designers differed: The measurement designer stored time and hints without using them; the routes designer recorded a discovery as the hint level reached and wanted a time limit on regenerating a proof.
- Bears on H19, H22, P1. Fields: A, G, I. Could be settled by: research, then owner ruling.

**Q92.** What is a learner told when something they studied is later corrected in meaning or found false?

- *Detail.* Arose: When the table of changes to a unit reached 'corrected in meaning' (a missing 'non-empty') and 'found false', for a statement a learner had already studied.
- Options: (a) Recompute silently: the profile is faithful and the learner keeps the false belief; (b) Notify and schedule a corrective item: interrupts study, against H19; (c) Record a debt: stretches what a debt means.
- Bears on H15, H19, H22, H23. Fields: A, G, I. Could be settled by: research, then owner ruling.

**Q108.** Against what criterion outside Archē's own items is the measurement model validated (a question that bears also on the first fixed point, that progress is judged by the understanding itself): when the profile says a learner holds the theorem in given facets, what independent observation would confirm or refute it, and is that same criterion the outcome measure for every question in this list that is to be settled by a prototype?

- *Blocks the design.* Arose: When the profile was called truthful if calibrated against the next item of its own pool, and nobody asked how it could be found false.
- Options: (a) Internal calibration only: cheap; circular; a family of items can be learned as a family; (b) A mathematician examines sampled learners, blind to the profile: expert hours; examiners disagree; few learners; (c) Far transfer (later success on units using the theorem): slow; confounded by route and ability; (d) The learner's own judgement: the feeling, which the first fixed point excludes; (e) No criterion, the profile only schedules: honest; the aim's 'truthful picture' is given up.
- Bears on H1, H22, H23, P1, P2. Fields: A, B, C, D, G. Could be settled by: research, then owner ruling, then prototype.

**Q109.** Given who Archē is for (a rare kind of learner), many units, many proofs per theorem and many entry points, will there ever be enough learners per unit, item or route for any estimate that 'needs learners'; which mechanisms may rest on pooled data at all, what replaces them where they may not, and is pooled estimation a 'comparison' under P1?

- *Changes the design.* Arose: When several options across the list needed data from many learners, while this cluster alone has five entry profiles, at least seven proofs and about fifty item ideas.
- Options: (a) Every mechanism works for one learner with no pooled data: author-written priors for ever; honest, crude; (b) Pool across units by kind: assumes units of a kind behave alike, which nothing supports; (c) Borrow parameters from other populations (undergraduates, school data): available; wrong learners and wrong material; (d) Wait for data: hours, decay and calibration are absent for years; P7 has nothing to use.
- Bears on H16, H22, H23, P1, P7, P9. Fields: F, G, L, P. Could be settled by: research, then owner ruling.

**Q119.** When a learner's answer shows a specific false belief (open sets of a product are rectangles; compact means sequentially compact; a pointwise witness suffices), does the profile record that belief as an entry of its own or only a failure on the true target, and must wrong options be designed so that each points to one belief?

- *Changes the design.* Arose: When every wrong option carried a reason, such as 'every open set is a rectangle', yet no profile status said what the learner wrongly believes.
- Options: (a) Missing knowledge only: the engine cannot aim a counterexample at the belief behind the error; (b) Entry per false belief, cleared by a refutation: needs false statements as things (Q07), designed distractors; (c) A fixed catalogue of misconceptions per cluster: a second list to author and keep complete (Q113).
- Bears on H1, H22, H23, P2. Fields: A, B, G. Could be settled by: research, then prototype.

**Q128.** Does the profile hold anything about a learner other than what they know (declared taste, observed preference, a cognitive profile), and may the rules that choose a proof, an explanation or an order use it?

- *Changes the design.* Arose: When a rule chose between a picture, a pattern, maps and convergence by the learner's holdings alone, and every imagined learner differed only in prior knowledge.
- Options: (a) Knowledge only (H22 as written): two learners with the same holdings always get the same lesson; (b) Declared preferences ('pictures first'): cheap, respects H19; people misjudge what helps them; (c) Observed preferences from free choices: few events; following a preference narrows where H20 wants to widen; (d) A measured cognitive profile: nothing known to the designers supports it, and it invites labelling.
- Bears on H5, H16, H19, H20, H22. Fields: C, G, O, P. Could be settled by: research, then owner ruling.

**Q142.** Which facets of knowing does the profile distinguish for each kind of unit (statement, proof, technique, example), and are they derived from H1's three senses or set kind by kind?

- *Changes the design.* Arose: Two designs each gave four facets of knowing a technique, and one of the four differs, so their profiles cannot be compared cell for cell.
- Options: (a) One facet list for all kinds, from H1's three senses: uniform; ill-fitting for techniques and examples; (b) A list per kind, fixed by the library: fits each kind; four vocabularies to justify; (c) Facets read off the item forms: nothing to rule; the profile means whatever items exist.
- Bears on H1, H3, H17, H22. Fields: B, D, G. Could be settled by: research, then prototype.

**Q143.** Is the way an answer was judged (by rule, by formal check, by a model, by the learner) a recorded dimension of evidence with its own words, kept apart from the content states of P4?

- *Detail.* Arose: One design wrote 'machine-checked' on a learner's automatically marked answer, the words P4 uses for a state of content.
- Options: (a) A separate, named scale for how answers were judged: clear; one more vocabulary on the screen; (b) Reuse the content-state words: familiar; one phrase then means two different guarantees; (c) Record it but never show it: no clutter; the learner cannot weigh the profile's evidence.
- Bears on H22, P4. Fields: G, K. Could be settled by: owner ruling.

**Q144.** Is anything recorded when a learner reads an explanation or works a worked example, given that P5 keeps progress on units only and yet later choices depend on what has been shown?

- *Detail.* Arose: One design kept no progress on explanations, yet a learner's profile recorded one as read, and one explanation's prerequisites needed a record that a pattern had been met.
- Options: (a) Nothing recorded on attachments: P5 as written; the same explanation may be offered twice; (b) An exposure log, not evidence of knowing: selection can use it; a second record to keep; (c) Reading counts as weak evidence: one record; reading is taken for knowing.
- Bears on H5, H17, H22, P2, P5. Fields: G, K. Could be settled by: prototype.

**Q145.** How does the profile represent what a learner has met outside Archē (books, courses, uploaded notes), and can any item be treated as unseen by a learner who has studied elsewhere?

- *Changes the design.* Arose: Items meant to test unprompted choice assumed the system knows an instance is new to the learner; one such instance is a textbook exercise.
- Options: (a) Treat every instance as possibly seen: honest; evidence of unprompted choice is never clean; (b) Ask the learner each time: cheap; self-report, and the asking is itself a cue; (c) Use only instances written for Archē: likely new; a supply to author and to trust; (d) Read uploads as a list of things met: some coverage; needs AI at upload.
- Bears on H20, H21, H22, P2. Fields: G, H. Could be settled by: research, then prototype.

**Q155.** Does the profile record that a learner has been shown or told something (a technique named at the end of a lesson; a claim shown as 'false; witness beyond reach'; a list of where else a technique appears), as a status of its own, as a log kept apart from the profile, or not at all?

- *Changes the design.* Arose: After the first lesson the technique had been met in two contexts and named, yet each facet read 'none'; whether later items are cued depends on such events.
- Options: (a) No record: P5 as written; cue levels cannot be computed, and things may be shown twice; (b) A separate log of what was shown: usable by the engine; a second record to explain; (c) A status word 'shown': one record; having read stands beside knowing on one scale.
- Bears on H3, H17, H22, P2, P5. Fields: A, G, K. Could be settled by: prototype, then owner ruling.

### 5.11 Written proofs: entry and judging

**Q93.** Who or what judges a proof or other written answer that a learner enters, and is entering one part of an ordinary sitting, given that P3 allows no live AI in an ordinary sitting, H20 has the system check a typed proof, and H25 charges AI at cost?

- *Blocks the design.* Arose: When a learner's sequence attempt and own proof of the tube lemma had to be judged in a sitting, and twelve of thirty-eight items needed a judge.
- Options: (a) Live AI judging against prepared criteria: meets H20, breaks P3, paid under H25, reliability unknown; (b) Prepared questions and criteria, or self-comparison with a stored proof: covers only the foreseen; weak evidence; (c) Formal or structured entry checked by Lean or rule: reliable, a heavy burden on the learner; (d) Judged later, by overnight batch or another learner: no feedback in the sitting; unclear against P1; (e) Ordinary work needs no judge and proof entry is occasional: H20 becomes a side feature.
- Designers differed: The measurement designer assumed a live AI judge; the routes designer, prepared questions and self-comparison; the making designer, occasional live entry outside ordinary sittings; the explanations designer left judging open.
- Bears on H18, H19, H20, H21, H22, H25, P2, P3. Fields: G, H, K. Could be settled by: research, then prototype, then owner ruling.

**Q94.** What does the system do when it cannot trust its judgement of a proof, and how does it know that it cannot?

- *Blocks the design.* Arose: When three sample proofs by imagined learners were judged, and the design's model capped every proof entry because the false-acceptance rate is unknown.
- Options: (a) Trust verdicts above a threshold: the false-acceptance rate is unknown and caps every proof entry; (b) Two independent passes and a criterion table, else 'unjudged': unforeseen correct proofs go unrecognised; (c) A person in the loop: does not scale.
- Bears on H20, H22. Fields: G, H. Could be settled by: research, then prototype.

**Q95.** How are the techniques in a proof that a learner types recognised, in particular a step that names 'the usual argument' without carrying out its combine step?

- *Blocks the design.* Arose: When three typed proofs of one statement were compared, the second naming 'the usual argument' without carrying out its combine step.
- Options: (a) A live language model fills a tag form: against P3, paid at use, reliability unknown; (b) The learner tags from a menu and names slots: cannot name the untaught; changes the task; (c) Cue phrases matched against tagged library proofs: the incomplete proof is tagged like the complete one; (d) Formal entry, tags from the lemmas cited: the lemma cited does not determine the technique.
- Bears on H10, H20, H22, H25, P2, P3. Fields: G, H, K. Could be settled by: research, then owner ruling.

**Q96.** How does a learner write mathematics back to the system: typed with shortcuts for symbols, handwriting photographed, or structured steps?

- *Changes the design.* Arose: When the last two faded stages of the worked example asked the learner for a proof in prose, and the page needed a way to take it.
- Options: (a) Typed with shortcuts for symbols: slow; (b) Handwriting photographed: recognition errors; (c) Structured steps: forces the library's shape on the learner's proof.
- Bears on H19, H20. Fields: H, K. Could be settled by: prototype.

**Q97.** Which stored proof is a given typed proof: is a learner's text matched to the nearest library proof, or are only the criteria it meets recorded?

- *Changes the design.* Arose: When a sample typed proof could be read as the tube proof, its variant with the lemma inlined, or the closed-map proof, which may be one proof.
- Options: (a) Match to the nearest stored proof: rests on H6's missing sameness test (Q12); (b) Record the criteria met and name no proof: 'shows other approaches' loses its anchor.
- Bears on H3, H6, H20. Fields: D, H. Could be settled by: research.

**Q98.** What does a passing Lean item give evidence about, when the check does not say which proof was used and a library lemma or automation can close the goal?

- *Changes the design.* Arose: When one item asked for the last step of a Lean proof and another for a Lean proof of the theorem with the ultrafilter lemmas made unavailable.
- Options: (a) The statement only: IsCompact.prod or automation can close the goal; (b) A restricted environment per item: three notions of dependence disagree (Q15); bridge lemmas to write (Q103); (c) An audit of the proof term: tooling not built.
- Bears on H10, H20, P8. Fields: E, G, K. Could be settled by: research, then prototype.

**Q116.** For the library's own proofs and for a learner's, which omissions are gaps and which are acceptable (the empty case and n = 0, an avoidable infinite choice, an unstated routine step, a named but unexecuted argument); who sets the standard, and does it move with the learner?

- *Changes the design.* Arose: When the empty case Y = ∅ and an avoidable infinite choice in the tube proof were a required step in one design and optional in another.
- Options: (a) Full rigour, every case, no avoidable choice: marks down proofs textbooks would accept; long texts; (b) The norm of a good textbook at the learner's level: undefined; differs between sources and judges; (c) A norm per item, written as criteria with the item: the writer's own, unstated and inconsistent; (d) Norm moving with the learner's record: one text valid for one learner, a gap for another.
- Designers differed: Each designer used their own norm and none logged it; the same omission is a required step, an optional remark and a non-issue in three designs.
- Bears on H1, H6, H10, H20, H22. Fields: B, C, D, G, H. Could be settled by: research, then owner ruling.

**Q126.** When a rule-check, a sampled check or a judge rejects or fails to recognise a correct answer, what recourse does the learner have, who or what answers, and what does the profile hold meanwhile?

- *Changes the design.* Arose: When three checks were admitted to reject correct answers, namely computer algebra on unusual forms, a fixed order for steps, and a judge meeting an unforeseen proof.
- Options: (a) No recourse, raw answer kept and re-marked if the key changes: the profile is wrong meanwhile; (b) Learner's flag withdraws the event and queues review: burdens the one reviewer; flags can dodge failures; (c) A live judge on appeal only, at cost: its reliability is Q94 again; (d) Learners' flags count as review: changes what 'reviewed by a human' means; touches governance.
- Bears on H19, H22, H25, P3, P4. Fields: G, H, I, K. Could be settled by: owner ruling, then prototype.

**Q127.** Does a learner ever write Lean (or a structured formal language) in Archē; if so, is that skill taught in the library, as what kind of unit, and does it gate the items that need it?

- *Changes the design.* Arose: When two items asked the learner for Lean proofs, needing Lean and Mathlib's set library beyond the mathematics, and formal entry was the one reliable judge named.
- Options: (a) No Lean for learners: formally checked items go; judging rests on AI or self-report; (b) Optional input for those who know it: that evidence exists only for some learners; (c) Lean taught as a strand of the library: a second subject, with hours taken from mathematics; (d) A structured natural-language format checked by rule: unbuilt; forces the library's shape on the proof (Q96).
- Designers differed: The measurement designer wrote two Lean items and took the learner's ability to write Lean as given; the making designer assumed proof entry is occasional.
- Bears on H10, H19, H20, P3, P5, P8. Fields: B, E, H, K. Could be settled by: owner ruling, then research.

**Q148.** What of a learner's own writing (proofs, lemmas, notes) does Archē keep, and is it shown to them again (at review, beside the library's proof) or only its judgement stored?

- *Detail.* Arose: One design stored a learner's text uninterpreted and another left its free-writing form empty; nothing says where a learner's own proof or note is shown again.
- Options: (a) Keep and re-show the learner's own proofs: review uses their argument; unjudged errors are shown again; (b) Keep the text but show only the library's proofs: one trusted text; the learner's work vanishes; (c) Keep nothing but the judgement: least data; records cannot be re-marked or migrated later; (d) A notebook the system never reads: a desk indeed; nothing in it reaches the profile.
- Bears on H10, H19, H20, H22. Fields: C, F, K. Could be settled by: prototype, then owner ruling.

**Q161.** Which way should a judge of typed proofs be tuned to err, and how is its error measured on this library's proofs, given that published judges have erred both ways?

- *Changes the design.* Arose: When recent studies of judging written proofs by models were read: lenient on flawed olympiad solutions, harsher than human graders in one undergraduate course, none on one invalid inference.
- Options: (a) Reject when unsure: few false passes; correct unusual proofs go unjudged; (b) Tune to human graders of a course: inherits the graders' own misses; (c) Measure false acceptance on a seeded set of flawed proofs before any use: authoring and expert labels; (d) No machine verdicts on proofs: every judged item is lost.
- Bears on H20, H22, P3. Fields: B, G, H. Could be settled by: research, then prototype.

### 5.12 Making and trusting the library

**Q99.** What checks that the sentence a learner reads says what the formal statement says?

- *Blocks the design.* Arose: When machine checks left the match of text to formal statement unchecked, and a source's 'if and only if' error would survive a formal implication.
- Options: (a) A human reads every statement against its formal counterpart: the largest review item; (b) An independent model translates the formal statement back and texts are compared: unknown error rate; (c) Generate text from the formal statement: statements must first be formalised in a readable cover form; (d) Accept the gap and say so: a 'machine-checked' unit can still be false.
- Bears on H10, H22, P4. Fields: E, H, K, M. Could be settled by: research, then prototype.

**Q100.** With one reviewer and a daily budget of minutes, what does 'reviewed by a human' cover, and is it a claim about a unit or about a batch?

- *Blocks the design.* Arose: When the human minutes needed per theorem were set against one reviewer's daily budget and, on assumed figures, a large library took years to review.
- Options: (a) Review everything: infeasible beyond a few clusters; (b) Review by exception and sample: the state becomes a claim about a batch, not a unit; (c) More reviewers: governance, which is out of scope; (d) Drop the state: P4 loses its third state.
- Designers differed: The making designer's reviewer sees only statement matches, rulings, sameness judgements and technique units; three other designs rely on a person reviewing item variants, step tags and unsourced glosses.
- Bears on H8, H10, P4. Fields: H, K, L. Could be settled by: owner ruling, then research.

**Q101.** Is a visible content state (P4) a property of a unit or of each separate claim about it, and what can 'machine-checked' mean for kinds that are not formal statements: a technique, an explanation, an example in one use?

- *Changes the design.* Arose: When 'machine-checked' was found to mean eight different things by kind of unit, and never to cover a technique or an explanation as a whole.
- Options: (a) One state per unit, set by its weakest claim: nearly everything stays draft; (b) One state per claim: a panel of badges on every unit; (c) One word with a different meaning per kind: the word misleads the learner; (d) Prose 'machine-checked' when claims map to checked steps and limits to counterexamples: glosses fall outside; (e) 'Machine-checked' means nothing for prose or a technique: P4 is two-valued for those kinds.
- Designers differed: The making designer held that an explanation or technique never reaches 'machine-checked' whole, showing badges per claim; the explanations designer gave a whole explanation the state, glosses excepted.
- Bears on H3, H10, P4. Fields: E, H, K, M. Could be settled by: research, then owner ruling, then prototype.

**Q102.** What does 'machine-checked' mean for a proof unit when the formal library proves the statement by another idea? Can a formal proof be tied step by step to the text a learner reads, and for which proofs is that worth its cost?

- *Changes the design.* Arose: When Mathlib was found to prove the theorem by ultrafilters only, while the library also holds the tube proof and the closed-map proof for learners to read.
- Options: (a) The state belongs to statements only: P4 says nothing about proofs; (b) Formalise each proof in Archē's Lean project, step-aligned: guessed cost; may fail where tactics blur steps; (c) Generate the text from the formal proof: its quality as explanation is unknown; (d) A human attests the match: reviewer minutes that do not exist at scale (Q100); (e) Mark such proofs 'human-reviewed only': the three-state scheme has an asymmetric gap.
- Designers differed: The units designer left proofs by another idea unformalised, marked 'human-reviewed only'; the making designer would formalise two of them with step alignment and show the third as not formalised.
- Bears on H5, H6, H10, P4, P8. Fields: E, K, M. Could be settled by: prototype, then owner ruling.

**Q103.** Does Archē's Lean project state theorems with Mathlib's filter definition of compactness, or with its own cover definition and one bridge theorem?

- *Changes the design.* Arose: When Archē's own Lean project was laid out, and a certificate that a proof 'uses only covers' had to be an import fact.
- Options: (a) Mathlib's filter definition: 'uses only covers' is never an import fact; statements unreadable to the learner; (b) Own cover definition plus a bridge: basics re-proved at every Mathlib bump; a parallel library begins; (c) Both side by side: double maintenance.
- Bears on H5, H10, P8. Fields: E, K. Could be settled by: prototype.

**Q104.** Is the fallback of H11 (Mathlib, Tau Ceti and selected free books) acceptable for what it fixes by default, and is H11's source list right?

- *Changes the design.* Arose: When the fallback of H11 was seen to fix a filter definition, the subset form and one ultrafilter proof, and no techniques or examples.
- Options: (a) The fallback: a longer route from one start, on seed guesses; H3 cannot be tested; (b) Human sources first: costly gathering per cluster, twelve reconciliations, seven errors; (c) Statements from Mathlib; proofs, techniques and examples from human sources: every merge needs judgement.
- Bears on H3, H5, H8, H11. Fields: E, F, K. Could be settled by: prototype, then owner ruling.

**Q105.** What does 'in Archē's own words' require of the authoring pipeline, and what licence does Archē's content carry?

- *Changes the design.* Arose: When drafted statements overlapped sources nearly word for word, one proof kept the structure of an nLab proof, and the sources' licences differed.
- Options: (a) Clean room, writer sees only a facts note: another pass; a kept structure is still derived; (b) A share-alike licence for Archē: binds all later use, though wiki text may then be adapted; (c) Ideas only from reserved books: paraphrase checked by nobody.
- Bears on H11. Fields: K. Could be settled by: owner ruling.

**Q106.** What sets the order in which the library is built, when gaps on learners' routes (P9) never demand second proofs, techniques or examples, and can bypass the theorem itself?

- *Changes the design.* Arose: When four synthetic learner demands were run through the gap rule and 19 of 40 units, every technique and example among them, were never demanded.
- Options: (a) P9 alone: starves three of the four kinds; (b) P9 plus quotas from thin-spot rules: the quotas are a drafted canon under another name; (c) A skeleton of stub statements with guessed minutes first, then P9: someone must draw the skeleton.
- Bears on H3, H5, H8, H11, P9. Fields: F, K, L. Could be settled by: owner ruling, then prototype.

**Q107.** How does the formal side follow upstream libraries, and what state do units fall to when the build breaks?

- *Detail.* Arose: When Archē's bridge theorems and own definitions were tied to a pinned Mathlib, while Tau Ceti sits on another commit and is reported to bump hourly.
- Options: (a) A long pin: stale, and Tau Ceti's lemmas on another commit cannot be imported; (b) Frequent bumps: recurring agent work and states that flicker; (c) Vendored copies: drift from upstream.
- Bears on H8, H10, P8. Fields: E, K. Could be settled by: prototype.

**Q123.** When a statement or proof has no source a person wrote (reconstructed by an agent, or typed by a learner), what must it pass before it is shown, how is 'not found in any source read' recorded, and does a learner's correct proof that matches no stored proof enter the library at all, given that content lives in git and learner data in the database?

- *Changes the design.* Arose: When three proofs were reconstructed by an agent, found in that form in no source read, checked only by their author, one unlocking the theorem for a learner.
- Options: (a) Formal check for anything unsourced: the readable text must still match; most such items are unformalised; (b) Agent check plus the single reviewer: no reviewer minutes (Q100); the reviewer may not know either; (c) Shown marked 'not found in sources': the learner carries the risk; true only of sources read; (d) Learners' proofs never enter: H8's 'who produced it does not matter' is narrowed to agents; (e) Learners' proofs enter after the same gate: crosses H10's line between content and learner data.
- Bears on H8, H10, H20, P3, P4. Fields: C, E, H, K. Could be settled by: owner ruling, then prototype.

**Q125.** P6 gives every listed prerequisite a reason that can be checked. What checks that nothing is missing from a 'to read this you must know' list, for statements, proofs and above all prose pieces with no formal counterpart?

- *Changes the design.* Arose: When the designers' own prerequisite lists proved wrong, the converse being given a need its proof never cites and lacking compactness, which its conclusion states.
- Options: (a) Derive lists from formal statements and proofs: Mathlib's dependencies are not those taught; prose has none; (b) A second agent reads knowing only the listed units: cheap; an agent cannot un-know mathematics; (c) Learners' failures reveal missing entries: the first learners pay; failures have many causes (Q87); (d) A person reads each list: reviewer minutes that do not exist (Q100).
- Bears on H5, H10, H15, P4, P6. Fields: E, G, K, M. Could be settled by: research, then prototype.

**Q135.** When a unit's wording or meaning is changed, what happens to the content state of the units, connections and answer keys that depend on it, and how are they found?

- *Detail.* Arose: One source keeps a permanent tag and history per result, yet the wording of one tag changed and the results depending on it did not follow.
- Options: (a) Dependants fall back to draft until re-checked: safe; one edit strips the state from many units; (b) Dependants keep their state with a 'changed upstream' mark: cheap; stale claims stay visible as checked; (c) A changed meaning always makes a new unit: nothing goes stale; units multiply and records split.
- Bears on H8, H10, P4, P6. Fields: E, K. Could be settled by: prototype.

**Q136.** Who writes the library's units: agents throughout, people for some kinds, or text adapted from open sources, and may the answer differ by kind of unit?

- *Changes the design.* Arose: The one design of the making of the library had agents write everything; authorship by people, commissioned text and adapted text were not weighed.
- Options: (a) Agents write everything: scale; every sentence must then be trusted by some check; (b) People write explanations and techniques, agents the rest: a responsible author; few people, little text; (c) Adapt openly licensed text: written by people; against H11's 'own words', and source errors come along.
- Bears on H8, H10, H11, P3. Fields: H, K, L. Could be settled by: owner ruling, then prototype.

**Q137.** What does 'reviewed by a human' claim about the reviewer's command of the unit's mathematics, and what state can a unit reach when it lies beyond what any available reviewer can judge?

- *Changes the design.* Arose: The design assumed one reviewer able to judge any unit at any level, while the source universe reaches research-level references.
- Options: (a) Reviewed means read by whoever reviews: one meaning; the state is weakest where material is hardest; (b) Reviewed only within the reviewer's declared areas: honest; advanced units never leave 'machine-checked' or draft; (c) Outside specialists review by area: competent; recruiting them is governance, which is out of scope.
- Bears on H10, H11, P4. Fields: H, K, L. Could be settled by: owner ruling.

### 5.13 Sources and formal anchors

**Q131.** When the upstream formal library proves only a strictly more general statement than the one taught, does the unit carry its own formal statement in the taught form, derived in Archē's Lean project, or only a pointer to the upstream declaration?

- *Changes the design.* Arose: Several formal anchors read were strictly more general than the statements taught; one design restated each statement formally without logging that choice.
- Options: (a) Pointer to the upstream declaration only: 'machine-checked' then certifies a sentence the learner never reads; (b) Own restatement derived from upstream: exact; a parallel formal library to maintain at every upstream change; (c) Teach the general statement: no gap; the learner meets hypotheses the teaching did not intend.
- Bears on H4, H10, P4, P8. Fields: E, K. Could be settled by: prototype, then owner ruling.

**Q132.** Does the library record which of its sources give each proof and each formulation, and may a default, a label ('the usual proof') or a list of a technique's contexts rest on that without a proof-by-proof survey?

- *Detail.* Arose: What the formal library does could be read off; what textbooks usually do could not be said without opening them, and every such claim was from memory.
- Options: (a) Survey sources proof by proof: 'usual' becomes checkable; the whole source universe must be read; (b) Record only the sources actually read: honest; says nothing about what is usual; (c) Never say 'usual' or 'standard': no survey; rules preferring the commonest form have no basis.
- Bears on H3, H5, H11, P6. Fields: B, C, E. Could be settled by: research, then owner ruling.

### 5.14 Indexes
**Questions that block the design (14):** Q01, Q18, Q32, Q37, Q38, Q44, Q77, Q78, Q93, Q94, Q95, Q99, Q100, Q108.

**By field.** A question appears under every field that might answer it. Blocking questions are in bold.

| Field | Questions |
|---|---|
| A (46) | Q04, Q07, Q26, Q28, **Q32**, **Q44**, Q45, Q52, Q53, Q54, Q55, Q56, Q59, Q61, Q66, Q67, Q68, Q69, Q74, **Q77**, **Q78**, Q79, Q82, Q83, Q84, Q86, Q90, Q91, Q92, **Q108**, Q112, Q113, Q114, Q117, Q118, Q119, Q134, Q138, Q139, Q140, Q146, Q147, Q149, Q154, Q155, Q160 |
| B (68) | **Q01**, Q02, Q03, Q04, Q05, Q07, Q09, Q10, Q14, **Q18**, Q20, Q21, Q22, Q23, Q26, Q27, Q28, Q30, Q31, **Q32**, Q35, **Q37**, Q39, Q40, Q41, Q43, **Q44**, Q45, Q52, Q55, Q56, Q59, Q61, Q63, Q66, Q67, Q69, Q72, Q73, Q74, Q80, Q82, Q84, Q89, **Q108**, Q112, Q113, Q114, Q115, Q116, Q117, Q118, Q119, Q121, Q124, Q127, Q130, Q132, Q134, Q139, Q140, Q141, Q142, Q146, Q150, Q159, Q160, Q161 |
| C (36) | **Q01**, Q02, Q03, Q10, Q12, **Q18**, Q19, Q21, Q22, Q23, Q27, Q29, Q30, Q34, Q35, Q39, Q48, Q49, Q52, Q58, Q59, Q60, Q63, Q70, Q80, Q82, **Q108**, Q113, Q116, Q122, Q123, Q128, Q132, Q141, Q148, Q152 |
| D (41) | **Q01**, Q02, Q07, Q08, Q09, Q12, Q14, Q15, Q16, Q17, Q19, Q20, Q21, Q22, **Q32**, Q34, Q35, Q36, **Q44**, Q47, Q58, Q60, Q62, Q63, Q64, Q65, Q70, Q80, Q97, **Q108**, Q111, Q113, Q116, Q122, Q129, Q141, Q142, Q151, Q152, Q156, Q158 |
| E (59) | **Q01**, Q02, Q03, Q04, Q06, Q07, Q08, Q09, Q10, Q11, Q12, Q13, Q15, Q16, Q17, Q19, Q20, Q24, Q25, Q30, Q33, Q34, Q36, Q43, Q47, Q48, Q49, Q50, Q58, Q62, Q64, Q75, Q98, **Q99**, Q101, Q102, Q103, Q104, Q107, Q110, Q111, Q115, Q120, Q122, Q123, Q124, Q125, Q127, Q129, Q131, Q132, Q133, Q135, Q150, Q151, Q152, Q153, Q156, Q158 |
| F (38) | Q04, Q05, **Q18**, Q26, Q31, **Q37**, **Q38**, Q40, **Q44**, Q45, Q46, Q48, Q49, Q50, Q51, Q53, Q54, Q57, Q60, **Q78**, Q79, Q85, Q104, Q106, Q109, Q110, Q112, Q114, Q121, Q130, Q138, Q139, Q148, Q149, Q153, Q154, Q157, Q158 |
| G (74) | Q05, Q07, Q08, Q11, **Q18**, Q23, Q27, Q28, Q29, **Q32**, Q33, Q34, Q35, **Q37**, Q39, Q40, Q43, **Q44**, Q46, Q47, Q52, Q53, Q61, Q68, Q69, Q70, Q71, Q72, Q73, Q74, Q75, **Q77**, **Q78**, Q79, Q80, Q81, Q82, Q83, Q84, Q85, Q86, Q87, Q88, Q89, Q90, Q91, Q92, **Q93**, **Q94**, **Q95**, Q98, **Q108**, Q109, Q111, Q113, Q115, Q116, Q117, Q119, Q120, Q125, Q126, Q128, Q142, Q143, Q144, Q145, Q147, Q149, Q154, Q155, Q156, Q160, Q161 |
| H (24) | Q25, Q42, Q50, Q62, Q63, Q65, Q71, **Q93**, **Q94**, **Q95**, Q96, Q97, **Q99**, **Q100**, Q101, Q116, Q118, Q123, Q126, Q127, Q136, Q137, Q145, Q161 |
| I (19) | Q29, Q31, **Q38**, Q40, Q51, Q54, Q56, Q57, Q80, Q81, Q90, Q91, Q92, Q112, Q118, Q126, Q130, Q138, Q157 |
| J (8) | **Q18**, Q19, Q22, Q23, Q29, Q67, Q68, Q88 |
| K (43) | Q06, Q11, Q13, Q24, Q25, Q42, Q66, Q71, Q76, **Q93**, **Q95**, Q96, Q98, **Q99**, **Q100**, Q101, Q102, Q103, Q104, Q105, Q106, Q107, Q110, Q118, Q120, Q121, Q122, Q123, Q124, Q125, Q126, Q127, Q131, Q133, Q135, Q136, Q137, Q143, Q144, Q148, Q153, Q155, Q159 |
| L (8) | Q46, **Q100**, Q106, Q109, Q114, Q121, Q136, Q137 |
| M (10) | Q13, Q25, Q62, Q63, **Q99**, Q101, Q102, Q124, Q125, Q159 |
| N (1) | Q27 |
| O (11) | Q03, Q08, Q26, Q41, Q55, Q66, Q67, Q115, Q128, Q134, Q146 |
| P (9) | Q29, Q41, Q46, Q55, Q59, Q67, Q109, Q128, Q140 |

**Needing only a ruling by the owner (15):** Q09, Q10, Q24, Q30, Q36, Q38, Q39, Q42, Q43, Q50, Q64, Q105, Q129, Q137, Q143.

**Needing a prototype, alone or with something else (95):** Q03, Q06, Q08, Q11, Q13, Q15, Q18, Q19, Q25, Q26, Q27, Q28, Q31, Q32, Q33, Q37, Q40, Q44, Q46, Q47, Q48, Q51, Q52, Q55, Q56, Q57, Q59, Q62, Q63, Q65, Q66, Q67, Q69, Q71, Q72, Q73, Q74, Q75, Q76, Q77, Q78, Q79, Q83, Q84, Q85, Q93, Q94, Q96, Q98, Q99, Q101, Q102, Q103, Q104, Q106, Q107, Q108, Q110, Q111, Q112, Q114, Q117, Q119, Q121, Q123, Q124, Q125, Q126, Q130, Q131, Q133, Q134, Q135, Q136, Q138, Q139, Q140, Q142, Q144, Q145, Q146, Q147, Q148, Q149, Q150, Q152, Q153, Q154, Q155, Q156, Q157, Q158, Q159, Q160, Q161.

## 6. What the attempt says about each hypothesis

The verdicts below say what happened when the hypothesis was applied, as written, to this one theorem by designers who could not ask anyone. They are not verdicts on whether a hypothesis is true. "Broke as written" means the sentence could not be applied without a choice it does not make; it does not mean the idea behind it is wrong. Every verdict is this report's own inference from one case [I]. The question numbers point into section 5.

| | Verdict | What happened on this theorem | Questions |
|---|---|---|---|
| H1 | Needs sharpening | "Fluent" and "uses" could be given items. "Illuminates" could be given neither a checkable reason nor an item. "Near neighbours" needs false statements as things in the library, and no rule says which neighbours exist. | Q32, Q35, Q07, Q113 |
| H2 | Not tested | Depth and breadth inside one cluster existed only by convention. No design showed breadth becoming depth, and nobody could say what the "point" is. | Q53, Q110 |
| H3 | Broke as written | A technique unit could be written. "Every proof shows where else its techniques appear" could not be applied: one proof carries about twenty moves; what "appears elsewhere" depends on which proofs the library holds; showing the contexts in advance spends the instances that measurement needs. The ranking "just below theorems" was never put to a trade-off. | Q18, Q19, Q24, Q68, Q69 |
| H4 | Broke at its boundaries | Four kinds were not enough for one theorem: a false statement, a logical principle, an idea, the use of an example, and a technique that is also a theorem had no kind. "Small" has no rule: four cuts of the same ground gave 83, 40, 38 and 40 units. "Organic clusters" was not tested. | Q01–Q11, Q110, Q120 |
| H5 | Held up, and goes further | Prerequisites belong to proofs, not theorems: shown by the closed box, whose three proofs need different things. They also differ between variants of one proof, between formulations of one statement and between uses of one example. Nothing checks that a list is complete. | Q13, Q08, Q37, Q125, Q111 |
| H6 | Needs sharpening | Idea and packaging do separate. But grouping needs a stated test of "same idea" and someone to apply it; packaging has more axes than three; one proof changes its idea with the definition of "proper"; one proof has two tellings that are not logical packagings. | Q12, Q14, Q17, Q58 |
| H7 | Thinly tested | Two moves (a defining move and a conjecturing move) could be written as units. Their steps are vague, their practice needs false neighbours in the library, and judging a learner's own definition needs a judge. | Q27, Q52, Q129 |
| H8 | Needs sharpening | Only the measuring half was tested. Six measures of "simpler" gave four orders; "shorter" needs hours that have no source; a new proof can re-cut units. Nothing tested the finding of a new proof, what admits one, or a contribution to research. | Q47, Q122, Q123 |
| H9 | Needs sharpening | A true unity was found (the tube lemma and the closed projection are one statement) and was still cut into two units and a bridge. Unity came out as a bridge with a cost, not a yes or no. An unvetted unity claim arose beside it; only checking tells them apart. | Q01, Q12, Q34, Q63 |
| H10 | Needs sharpening | "Checked against Lean" must say which claim is checked. For this theorem the upstream library proves the statement by a proof the repository did not teach, from a definition it did not teach, and the retired check confirms only that a name exists. Nothing was compiled in this attempt. | Q99, Q101, Q102, Q103 |
| H11 | Needs sharpening | The fallback (Mathlib, Tau Ceti, free books) silently fixes the definition, the form and the proof. "Importance relative to a goal" had three formulas and three answers. Writing in Archē's own words forces a house ruling wherever sources disagree. No programme syllabus was read. | Q48, Q104, Q105, Q10 |
| H12 | Touched only | The units beneath the cluster (logic, sets, induction, the real numbers) were left as an undefined background by every designer. Nobody designed the first weeks of a learner at the stated starting point. | Q05, Q41 |
| H13 | Held up | Nothing in the cluster could be called complete in measurement terms. But estimated hours need an endpoint, and "the lesson on a theorem" is not one event for a learner who returns. | Q46, Q54, Q83 |
| H14 | Needs sharpening | Arrival from three directions gave three lessons. "From a target down" was computed only as a bottom-up route; the mode itself was not designed. "Any unit at any time" collides with locking. | Q38, Q112, Q26 |
| H15 | Broke as written | A stored proof, and a reconstructed one outside the cut, need nothing beyond the statement, so "at least one proof within reach" never decides anything here. "The statement" is a family of forms. No two designers computed reach with the same rule. The debts that made sense were a bridge theorem and a logical principle, not computational results. | Q37, Q44, Q39, Q09, Q121 |
| H16 | Not tested | No curriculum was computed; the one rule tried ran on four sources as a stand-in. Math Academy's principles were not applied; their published account was read in part afterwards (section 8.5). | Q49, Q114 |
| H17 | Needs sharpening | Progress on a connection could be recorded for recognising it and for using it when told, not for seeing it unprompted. To hold progress, connections had to carry text and prerequisites of their own. Thickening and extending are not disjoint. | Q32, Q33, Q53 |
| H18 | Needs sharpening | Recommending what to find is possible; knowing what was found is not, without a judge. Titles, lists and panels announce the results a learner is meant to find. | Q52, Q130 |
| H19 | Needs sharpening | Free choice by the learner worked in the sitting. It conflicts with showing technique links unasked, with hiding instances for measurement, and with every way tried of writing mathematics back. Whether the hours are spent inside Archē was not tested. | Q57, Q69, Q96 |
| H20 | Broke as written, against P3 | With no live AI in a sitting, the system could not check the proof the learner typed, nor tell a complete proof from one that names "the usual argument". A formal check says the statement is proved, not by which proof. The standard a proof is checked against was never stated. | Q93, Q94, Q95, Q98, Q116 |
| H21 | Touched only | One dated target was computed; the date forces hours into view. No upload was worked through. | Q50 |
| H22 | Needs sharpening | A profile entry needed several facets and several marks. "Stated confidence" has no meaning without a reference class and a judge's error rate. Nothing outside Archē's own items could show a profile to be false. | Q77, Q79, Q80, Q108, Q119 |
| H23 | Needs sharpening | Only the first duty was tried. "Forgotten" has no defined event for a proof meant to be rebuilt, not recited. On assumed figures, review asked for far more items than exist. The engine was never written as a rule. | Q78, Q82, Q83, Q84 |
| H24 | Touched only | A profile made of status words is not obviously something two learners can match on. | Q81 |
| H25 | Touched only | If judging a proof costs money, the learner who does not pay has a thinner profile. No cost of one judged proof was estimated. | Q93 |
| H26 | Cannot be tested by this theorem | Out of scope. | |
| H27 | Cannot be tested by this theorem | Out of scope. | |
| P1 | Held up as a constraint | No design needed points or comparison. But a truthful profile shown to its owner can act as a scoreboard, and estimating anything from other learners' data may be a comparison. | Q81, Q109 |
| P2 | Needs sharpening | Material the learner already knows never shows up in ordinary work. Review probes chosen for what they reveal are an examination by another name. | Q78, Q85, Q86 |
| P3 | Broke against H20 | Reading, rule-checked items and prepared questions need no live AI. Judging a typed proof, recognising its techniques, and helping a learner stuck at an unforeseen point do. | Q93, Q95, Q118 |
| P4 | Broke as written | One state per unit cannot be honest: "machine-checked" was eight different claims by designer D5's count, never covers a technique or an explanation, and for a proof unit means nothing when the formal library proves the statement another way. "Reviewed" is out of reach for most content with one reviewer. | Q99, Q100, Q101, Q102 |
| P5 | Broke as written | "One thing" is undefined for two formulations of one statement. "Exactly one kind" fails for a technique that is a theorem. Explanations attach to proofs or connections, worked examples to pairs, exercises to several units. A lesson could not be computed without preferences that do not exist, and pieces written apart did not read as one text. | Q01, Q19, Q58, Q61, Q120, Q124 |
| P6 | Held up, with limits | Every connection could be given a reason. Some reasons are units, some inline checks; none was checked by machine. "No connection is known" needs a scope and a date: two of three candidate entries for it were wrong. | Q33, Q36, Q125 |
| P7 | Broke for lack of hours | Hours with a source do not exist; their sum depends on where units are cut; a dated target forces them into the learner's view. | Q45, Q46, Q51 |
| P8 | Held up | The two taught proofs and the cover definition were found in no upstream formal library searched, so they would have to live in Archē's own project. Nothing was compiled. | Q102, Q103, Q107 |
| P9 | Broke as the only rule | Gaps on routes never ask for a second proof, a technique or an example, and can pass round the theorem itself. It does expose missing units. | Q106, Q121 |

## 7. Objections of the second agents, and answers

This section is written after the attack round. Until then it is empty.

## 8. Sources and what was read

### 8.1 How to read this section

- Read-status: "read in full"; "read in part" (the part named, or for a group of files the kind of part); "abstract only"; "secondary summary only" (the summary named); "not read". An unopened textbook is "not read (cited from memory)"; search snippets are a secondary summary.
- Kind: controlled study [C], observation [O], expert testimony [T], our own inference [I]. Texts that state mathematics studied nobody.
- Who was studied: school pupils, undergraduates, mathematicians; anything else is named.
- Gathering notes read on 29 November 2026, source checks on 30 November. † marks a status raised by a check that read more; where the notes read more, theirs stands.
- Nothing was compiled: Mathlib and Tau Ceti were read as source text at the commits named.

### 8.2 Formal libraries and the repository

M/ is https://github.com/leanprover-community/mathlib4/blob/6ebcce37335bcb6bca64596e5d57bb3035648030/ (the pin, dated 22 November 2026).

| Source | What was read | Status | Used for |
|---|---|---|---|
| M/Mathlib/Topology/Compactness/Compact.lean | lines 1–470, 700–850, 985–1257; the rest as names | read in part | `IsCompact` by filters; `IsCompact.prod`; `generalized_tube_lemma`; `IsCompact.induction_on`; `isCompact_pi_infinite` |
| M/Mathlib/Topology/Maps/Proper/: `Basic`, `UniversallyClosed`, `CompactlyGenerated` | whole | read in full | proper maps; closed projections from properness |
| Ultrafilter and Zorn: `Order/Filter/Ultrafilter/Defs`; `Order/Zorn`; `Order/ZornAtoms`, `Topology/Ultrafilter` | four ranges; lines 1–165 of 201; whole | read in part; read in part; read in full | where choice enters |
| M/Counterexamples/: `SorgenfreyLine`, `Omega1Space` (not in `Mathlib/`) | whole | read in full † | Sorgenfrey square not normal; normal × normal not normal (witness [0, ω₁) × [0, ω₁]) |
| About 60 further Mathlib files | line ranges around named declarations, or search hits | read in part | anchors; uses of the technique |
| Tau Ceti, commit e159acf14b144609cac61ff23c12fb438e35f069 (29 November 2026), https://github.com/TauCetiProject/TauCeti | README lines 1–140, 150–160 of 356; `Compactness/Lindelof.lean`, `lakefile.toml`; two files partly; 20 by search | read in part; read in full; read in part | no second product proof in 23 files; Lindelöf × compact by the tube lemma |
| Repository: vision statement; twelve retired nodes; all 56 nodes; `gen_anchor_check.py`, `lakefile.toml`, CI workflow; `Anchors.lean`, `SCHEMA.md`, the 27 November record | whole; whole; three fields by script; whole; anchor lines, the record's caveats and sources | read in full; read in full; read in part; read in full; read in part | labels; the old model; what the anchor check verifies |

### 8.3 Mathematical references

| Source | What was read | Status | Used for |
|---|---|---|---|
| Herrlich (1997), https://dml.cz/bitstream/handle/10338.dmlcz/118951/CommentatMathUnivCarolRetro_38-1997-3_10.pdf | whole | read in full | ultrafilter lemma ⇔ BPI, unprovable in ZF, weaker than choice; Tychonoff ⇔ choice; Hausdorff case ⇔ BPI |
| Kum (2003), https://www.koreascience.or.kr/article/JAKO200317069750666.pdf; Norwood (2013), https://zachnorwood.github.io/ucla/files/tychonoffimpliesac.pdf | whole | read in full | Kelley's proof flawed, repaired |
| Terasaka (1952), https://ir.library.osaka-u.ac.jp/repo/ouka/all/9233/omj04_01_02.pdf | whole scan | read in full † | countably compact R, R × R not |
| PlanetMath, https://planetmath.org/equivalentformulationofthetubelemma | whole | read in full | tube ⇔ closed projection for every pair |
| Escardó, preprint of 27 May 2009, https://arxiv.org/abs/2001.06050 | whole | read in full † | the same equivalence (Lemma 2.4); two-line product proof; his view [T] |
| Escardó (2004), https://www.cs.bham.ac.uk/~mhe/papers/entcs87.pdf; Escardó–Heckmann (2001), https://ncatlab.org/nlab/files/EscardoHeckmann-TopologiesOnFunctionSpaces.pdf | §0.5, ch. 7, parts of 8–9; §4 to Lemma 4.4 | read in part | "routine unwinding"; the "generic argument" |
| Lipparini arXiv:1303.0815; Blass arXiv:math/9405202; van Mill, https://staff.fnwi.uva.nl/j.vanmill/Collections/eric.pdf; Nyikos, https://people.math.sc.edu/nyikos/pon.pdf; Monk, https://euclid.colorado.edu/~monkd/cont_card.pdf | §6; §§1, 4; questions 14–17; pp. 1–2; p. 1 | read in part | 𝔰, 𝔥 and sequential compactness |
| Clementino–Tholen, https://tholen.mathstats.yorku.ca/files/2021/01/Kuratowski_Mrowka.pdf; Mynard arXiv:1002.3122; Noble arXiv:2102.10444; Piękosz–Wajch arXiv:1402.1286; Xu arXiv:2211.15027; Rodrigues et al. arXiv:2608.08943; Gardner, https://faculty.etsu.edu/gardnerr/5357/notes/ (Munkres §§26–28, 32, 41) | introduction; Corollaries 5–7; §0; Remark 4.12; Lemma 4.10; pp. 1–2; statements | read in part | test space; attributions; Engelking's and Munkres's numbers |
| Dan Ma, https://dantopology.wordpress.com/2011/05/01/the-tube-lemma/ | whole | read in full | one compact factor |
| Raman-Sundström, arXiv:1006.4131 | main text | read in full | history of the definition |
| Clementino–Tholen (1996); Chernoff; Kelley (Duke 1950); Nachbin; Bredon; Sutherland; Novák | none | secondary summary only (nLab, Wikipedia, Escardó, ProofWiki, π-Base) | other proofs; attributions |
| Kelley (Fund. Math. 1950); Sorgenfrey; Mrówka; Kuratowski; van Douwen; Booth; Halpern–Lévy; Blass (1977) | none | not read | attributions |
| Munkres; Engelking; Kelley (1955); Willard; Bourbaki; Rudin; Steen–Seebach; Lee; Bott–Tu; works on locales | none | not read (cited from memory) | numbering; placement |

Resting only on textbooks cited from memory: "Kelley, chapter 5, Theorem 12" for Wallace; which proof of Tychonoff Kelley and Willard give; Munkres's §37 proof and §26 exercises; Engelking on perfect maps; Rudin 2.40–2.41 as the subdivision proof's place; how standard each technique proof is; two analogy entries (schemes; compactness read computationally).

### 8.4 Other libraries of mathematics

| Source | Pages read | Status | Used for | Licence stated |
|---|---|---|---|---|
| ProofWiki, https://proofwiki.org/wiki/ | product of compact spaces (revision 515962) and its finite case, Tychonoff's Proof 1, definitions, Heine–Borel, Lebesgue, copyrights; Tychonoff, equivalent definitions, topological space | read in full; read in part | false "if and only if", still there | CC BY-SA 3.0 and GFDL (not re-opened 30 November) |
| Stacks project, https://stacks.math.columbia.edu/tag/ | 005M–005R, 08ZU, 08ZP, 0CY0, 01W1, tags †, about †; 004C, 004E, 0059, 08ZS, COPYING | read in full; read in part | permanent tags; tube lemma; characterisation; "proper" | GFDL; version 1.2 only or later not verified |
| nLab, https://ncatlab.org/nlab/show/ | "tube lemma", "closed-projection characterization of compactness" †, "proper map" †, "ultrafilter theorem", "compact subspaces of Hausdorff spaces are closed"; "Tychonoff theorem", "compact space", "Heine-Borel theorem", "Lebesgue number lemma", "Introduction to Topology -- 1" | read in full; read in part | the characterisation; "virtually tautologically equivalent"; Tychonoff ⇔ choice | "free and encouraged if you acknowledge the source" |
| Wikipedia, https://en.wikipedia.org/wiki/ | "Tube lemma", "Proper map" †, ten others; "Tychonoff's theorem", "Compact space", sixteen others | read in full; read in part | neighbours; choice remarks; "Wallace's theorem" | CC BY-SA 4.0 |
| Topospaces, https://topospaces.subwiki.org/ | "Compact space", "Tube lemma", 15 more; nine more, title list | read in full; read in part | schema; technique surveys; a false stored implication | CC BY-SA 3.0 |
| π-Base, commit 3e5220e8b1f35e3e48556b3ed31d2871dbfcec48, https://github.com/pi-base/data | README, T000001, P000016; CONTRIBUTING, data files by pattern and script | read in full; read in part | theorems concern one space | CC BY 4.0 |
| Tricki, August 2020 snapshot, https://www.tricki.org/ | home, article list, compactness hub, ∀∃ article; all 304 texts by search † | read in full; read in part | no article on the technique | not recorded |
| Morris (2024), https://www.topologywithouttears.net/topbook.pdf | contents; chapters 1, 7, 8, 10 in part | read in part | textbook cuts | all rights reserved: "No part … may be reproduced" |
| Clark (2026), https://plclark.github.io/PeteLClark/Expositions/pointset.pdf | contents; Sections 3.11, 5.4.2, 5.6 | read in part | the same | none found |
| Bradley–Bryson–Terilla, https://jterilla.github.io/TopologyBook/index.html | author's page; chapter 2 to the tube lemma | read in full; read in part | the same | "Open access"; licence not confirmed |
| Kerodon, https://kerodon.net/ | home, about, five searches | read in part | absence of the theorem | none found |

### 8.5 Learning science

None of these is a finding of this report. Each is an assumption of the design, listed so that the reports on the fields can test it.

| Claim | Source | Kind | Who, on what | Status | Field |
|---|---|---|---|---|---|
| Worked examples then fading | [Sweller–Cooper 1985](https://doi.org/10.1207/s1532690xci0201_3); [Renkl et al. 2000](https://www.psycharchives.org/handle/20.500.11780/196) | C | pupils, undergraduates; procedures | abstract only; read in part (Experiment 1, methods of 2) | A |
| Backward fading first | [Renkl et al. 2002](https://doi.org/10.1080/00220970209599510) | C | probably undergraduates; procedures | abstract only | A |
| Expertise reversal | [Kalyuga et al. 2003](https://doi.org/10.1207/S15326985EP3801_4) (review) | T | not stated | abstract only | A, P |
| Productive failure | [Sinha–Kapur 2021](https://doi.org/10.3929/ethz-b-000490417); [Kapur 2008](https://doi.org/10.1080/07370000802212669), [2014](https://doi.org/10.1111/cogs.12107) | C | mostly pupils; school concepts | read in part (not the study list); abstract only | A |
| Concrete first, or abstract better: unclear | [Fyfe et al. 2014](https://doi.org/10.1007/s10648-014-9249-3); [Kaminski et al. 2008](https://doi.org/10.1126/science.1154659); [Trninic et al. 2020](https://doi.org/10.1111/cogs.12851) | C | children (equivalence); undergraduates (a three-element group) | abstract only; secondary summary only (via Trninic); read in part (to discussion 6.1) | O, A |
| Typical pictures mislead | [Tall–Vinner 1981](https://doi.org/10.1007/BF00305619) | O | undergraduates; limits | read in full | B, O |
| Self-explanation aids proof reading | [Hodds et al. 2014](https://doi.org/10.5951/jresematheduc.45.1.0062) | C | undergraduates; short proofs | read in part (all three experiments) | B, A |
| Direct easier than contradiction: unclear | [Rabin–Quarfoot 2021](https://doi.org/10.1007/s40753-021-00152-x); [Leron 1985](https://doi.org/10.1007/BF00776741); [Brown 2018](https://doi.org/10.1016/j.jmathb.2016.12.010) | O; T | undergraduates writing proofs | read in part (review, methods, discussion); secondary summary only (Rabin–Quarfoot) | B |
| Wrong examples remembered (no source) or helpful | [Große–Renkl 2007](https://doi.org/10.1016/j.learninstruc.2007.09.008); [Durkin–Rittle-Johnson 2012](https://doi.org/10.1016/j.learninstruc.2011.11.001) | C | level not stated (probability); pupils (decimals) | abstract only | A, B |
| Outline beats prose: unclear | [Fuller et al. 2011](http://sigmaa.maa.org/rume/RUME_XIV_Proceedings_Volume_1.pdf); [Roy et al. 2017](https://doi.org/10.1007/s10649-017-9754-7); [Leron 1983](https://doi.org/10.1080/00029890.1983.11971184) | C, O | undergraduates reading proofs | read in part (sections 1–5.2); read in full; abstract only | B, M |
| Several proofs deepen | [Rittle-Johnson–Star 2007](https://doi.org/10.1037/0022-0663.99.3.561), [2009](https://doi.org/10.1037/a0014224); [Levav-Waynberg–Leikin 2012](https://doi.org/10.1016/j.jmathb.2011.11.001) | C | pupils comparing solution methods | abstract only; read in part (introduction); abstract only | B, D, A |
| Widening gaps (supports spacing only) | [Cepeda et al. 2006](https://doi.org/10.1037/0033-2909.132.3.354) | C | mostly young adults; verbal recall | read in part (not tables or theory) | A |
| Testing beats restudy | [Roediger–Karpicke 2006](https://doi.org/10.1111/j.1467-9280.2006.01693.x) | C | undergraduates; prose | read in full | A |
| Interleaving aids choosing | [Rohrer–Taylor 2007](https://doi.org/10.1007/s11251-007-9015-8); [Rohrer et al. 2015](https://doi.org/10.1037/edu0000001) | C | undergraduates (volume formulas); pupils (slopes) | read in full | A, G |
| Varied practice transfers: not checked | [Kerr–Booth 1978](https://doi.org/10.1177/003151257804600201) | C | children; throwing | abstract only | A, J |
| Knowledge tracing | [Corbett–Anderson 1995](https://doi.org/10.1007/BF01099821) | O | programming students (Lisp rules) | read in part (model; not results tables) | G |
| Adaptive placement | [Doignon–Falmagne 1985](https://doi.org/10.1016/S0020-7373(85)80031-6); [Cosyn et al. 2021](https://www.mheducation.com/content/dam/mhe/research/prek-12/essa-tier-4/aleks-practical-perspective-knowledge-space-theory.pdf) | T; O (makers) | pupils, college students; procedures | not read; read in part (sections 1–2, discussion) | G, F |
| Reordering measures construction: unclear | [Poulsen et al. 2021](https://doi.org/10.1145/3446871.3469741); [Denny et al. 2008](https://doi.org/10.1145/1404520.1404532) | O | undergraduates; proofs, programs | read in full; abstract only | G, B |
| Multiple choice tests comprehension: not checked | [Mejía-Ramos et al. 2012](https://doi.org/10.1007/s10649-011-9349-7), [2017](https://doi.org/10.1080/14794802.2017.1325776) | T; O | mathematicians interviewed; undergraduates, three proofs | read in part (sections 1–3, 5); abstract only | G, B |
| Validity judged poorly | [Inglis–Alcock 2012](https://doi.org/10.5951/jresematheduc.43.4.0358); [Inglis et al. 2013](https://doi.org/10.1111/tops.12019); [Selden–Selden 2003](https://doi.org/10.2307/30034698), [Weber 2010](https://doi.org/10.1080/10986065.2010.495468) | O | undergraduates, mathematicians; short proofs | read in part (not eye movements); read in full; abstract only | B, G |
| Math Academy's method | [Skycak, draft of 13 August 2026](https://www.justinmath.com/files/the-math-academy-way.pdf) | T (maker) | none; school to early-university procedures | read in part (chapters 2, 4, 5, 13, 17, 18, 29–30) | L, F |
| Relearning savings | [Ebbinghaus 1885](https://psychclassics.yorku.ca/Ebbinghaus/index.htm) | C | one adult; syllables | read in part (chapters 1, 7) | A, G |
| A model judges proofs: no study of the pattern | [Mahinpei et al. 2026](https://arxiv.org/abs/2602.23635); [Dekoninck et al. 2025](https://arxiv.org/abs/2506.21621); [Mahdavi](https://arxiv.org/abs/2504.01995), [Petrov](https://arxiv.org/abs/2503.21934), [Zhao](https://arxiv.org/abs/2406.10268) | O | mostly machine-written proofs; undergraduates in two | read in full; read in part (results sections) | H, G |
| Self-judgement poor | [Roediger–Karpicke 2006](https://doi.org/10.1111/j.1467-9280.2006.01693.x); [Rozenblit–Keil 2002](https://doi.org/10.1207/s15516709cog2605_1) | C | undergraduates (prose recall); people explaining devices | read in full; abstract only | A, G |
| Recognising overstates producing | [Sangwin–Jones 2017](https://doi.org/10.1007/s10649-016-9725-4) | C | foundation students; algebra | read in full | G, A |

### 8.6 Expert testimony

| Source | Status | Used for |
|---|---|---|
| Thurston (1994), https://arxiv.org/abs/math/9404236 | read in full | seven conceptions of the derivative, list open-ended |
| Tao, Companion draft, https://www.math.ucla.edu/~tao/preprints/compactness.pdf (page not verified) | read in full | "similar to finite sets"; "local-to-global" is not a name |
| Tao, *Compactness and Contradiction* draft, https://terrytao.wordpress.com/wp-content/uploads/2011/06/blog-book.pdf | read in part (section 4.3 opening; searches) | his phrase is the sequential argument |
| Gowers (2010), https://gowers.wordpress.com/2010/09/24/is-the-tricki-dead/ | read in part (post; some comments) | why the Tricki stalled |
| Gowers (2007), https://gowers.wordpress.com/2007/10/04/when-are-two-proofs-essentially-the-same/ | read in full † (comments not read) | sameness of proofs has no test |
| Gowers (2025), https://gowers.wordpress.com/2025/09/22/creating-a-database-of-motivated-proofs/ | read in part (post only) | a catalogue by moves under way |
| Lakatos, *Proofs and Refutations*, https://assets.cambridge.org/97811071/13466/toc/9781107113466_toc.pdf | read in part † (contents, excerpt, preface, index); mechanism secondary summary only ([Currie 1979](https://people.math.harvard.edu/~knill/graphgeometry/lakatos/currie.pdf); Wikipedia) | defining move, triggered by a counterexample |
| Pólya, *How to Solve It* | secondary summary only (https://en.wikipedia.org/wiki/How_to_Solve_It) | not at this grain |
| Hewitt (details not verified; https://www.jstor.org/stable/2309166 gave no text) | secondary summary only (a MathOverflow answer) | finite-set slogan |
| https://math.stackexchange.com/questions/371928, https://math.stackexchange.com/questions/485822, https://mathoverflow.net/questions/25977 | read in part (question and top answers) | technique described, unnamed |

The 27 November record's caveats: Kerr–Booth stays abstract only, its summary page contradicting the abstract; Lakatos partly lifted; Gowers 2007 and the Tricki lifted; Tau Ceti read at one commit only; self-reported figures (Mathlib's size, a textbook formalised in a week), prover rankings, "blueprints" and the oral-culture self-report not examined.

### 8.7 Claims carried at second hand or unverified

- The filter tube lemma as the technique's general form: one agent's inference.
- Novák's pair (unread); Terasaka's single space is read.
- The thresholds 𝔰 and 𝔥 (van Douwen unread).
- The consistency proofs under Herrlich's statements; Kelley's 1950 proof and its flaw (reported by Kum).
- Attributions to Kuratowski, Mrówka, Wallace, Sorgenfrey; Engelking's numbers.
- Claims on textbooks cited from memory (8.3).
- βℕ facts; the Dowker space and Michael line; paracompactness of box ℝ^ℕ as open; the Zariski plane compact; ω₁ + 1 not metrisable.
- Dirichlet, Heine and Cousin dates (through Raman-Sundström); Escardó and ProofWiki citing one proof (Sutherland unread); Escardó's "generic argument" as the tube-lemma steps (our inference).
- Testimony at second hand: Lakatos's mechanism; Pólya's catalogue; Hewitt's thesis.
- One-agent proofs nobody checked: the choice-free proof in ZF; countable sequential compactness and its failure for {0, 1}^𝒫(ℕ); the Sorgenfrey and ω₁ arguments; one compact factor, including limit point compact. A critic checked four others.
- Mathlib and Tau Ceti facts: read, not compiled; import closures from one parser; all design Lean and line estimates.
- No ProofWiki tube-lemma page; the Stacks and Bradley–Bryson–Terilla licences.
- Learning science at second hand: Kerr–Booth's beanbags; Kaminski's results; Brown's and Kapur's populations; Leron 1985; two 2026 benchmarks.

## 9. How this report was made, and its limits

### 9.1 The run

One cloud session wrote this report. It started on 29 November 2026 at 21:45 UTC and finished on 30 November 2026. The session orchestrated agents in rounds, read each round's output before starting the next, and wrote the summary, sections 1 and 4 to 7 and section 9 itself. The agents wrote the other sections; the session edited them. Every agent was told to read the vision statement and a sheet of corrections, and to change nothing in the repository.

| Round | What it did | Agents | Tokens used by agents | Wall-clock |
|---|---|---|---|---|
| 1. Gather | Mathlib at the pinned commit; the proofs; the technique; the examples; other libraries. Each note ends with the decisions it showed could not be made | 5 | 2.2 million | 100 minutes |
| 2. Design | Six designers, blind to one another (units, routes, measurement, technique, making, explanations); one agent merged their decisions; a completeness critic read all six | 8 | 2.8 million | 144 minutes |
| 3. Draft and check | One agent fixed one cut, one learner and the run's assumptions; seven drafted the sections; five checked the mathematics, the Mathlib declarations, the claims from learning science and the expert testimony against sources; one compiled the sources; three folded every remaining undecided point into the list and shortened its entries | 17, nine of them run twice | 6.8 million | about 130 minutes of running, in two halves five hours apart |
| 4. Integrate | Three agents reconciled every section with the source checks and with one another; one turned the writers' new decisions into list entries | 4 | 1.4 million | 42 minutes |
| 5. Attack | (pending) |  |  |  |
| 6. Revise | The session answered every objection (section 7) and made the changes; (pending) |  |  |  |

Round 3 was cut in two by a usage limit. Nine of its agents stopped before they finished, and the round was resumed about five hours later. Two of the stopped agents had already written complete files, and those were kept.

### 9.2 What this run tells the pilot

The vision statement lists four pilot questions that the first two reports settle.

- **Does the committed multi-agent setting work?** Yes, in this session. The setting took effect, and every round ran as a multi-agent workflow.
- **Does a session's first workflow launch stall for approval?** No. No launch in this session waited for approval.
- **May the orchestrating session push to the research branch?** Not tested: this was a report session, not the orchestrating one. See 9.4.
- **How many sessions can run at once?** Not tested: this was one session. Within it, two workflows ran side by side, with up to about fourteen agents at once.

Two further facts bear on the cost of a report. Agents in this one used about (pending) tokens over about (pending) hours of wall-clock time. And a usage limit stopped the run once for about five hours. A wave of reports run at the same time would meet that limit sooner.

### 9.3 Limits

**What was not done.** No learner took part and no mathematician read the design. Nothing was compiled: every statement about the pinned Mathlib comes from reading its source. No sitting, lesson or review was run; the one sitting in section 3.8 is a description. No claim about how people learn was established here: each is an assumption of the design, and section 8.5 says what was located and read. The designers' figures for hours, costs and confidence are seeds, not measurements.

**One theorem.** Every finding rests on one theorem in general topology, at one level. It is a theorem with several short proofs, one named technique, a closed-projection twin, and well-known neighbours. A theorem with one long proof, or a computational result, might break the design in other places.

**Agents judging agents.** The second agents who attacked this report are the same kind of agent as those who wrote it, with the same blind spots. Their objections are answered in section 7, but no person has checked the answers.

**Parts of the design that nobody covered.** The completeness critic listed seventeen parts of an end-to-end design that no designer wrote. This report wrote naive versions of three: the lesson for the n-factor theorem (3.4), a sitting that starts from a target and works down (3.8), and one cut carried from the library record to review for one learner (section 3 as a whole). The other fourteen remain unwritten:

- a lesson for a definition and for an example as a unit, beyond the short sketches in 3.4;
- explanations of how one would find the theorem, and of what it is for;
- worked examples for the proofs by closed projections and by ultrafilters;
- hints designed as objects;
- feedback after an answer, and the order and selection of items;
- the engine that turns a profile and the library into the next sitting;
- the profile as its owner sees it, in full, and in public form;
- the first weeks of a learner at the starting point H12 names;
- an upload worked through, as evidence or as target;
- a run of the authoring pipeline, with compiled Lean and a timed review;
- the cost of one judged proof or one tagged submission;
- the desk: what is kept of a learner's own writing;
- what happens after a failure below an item's listed targets;
- a second cluster meeting the first and reusing a shared unit.

Each of these hides decisions; section 5 lists those that could be named.

### 9.4 Branch

The ticket asks for the report on its own branch, and the vision statement says only the orchestrating session merges into `research/wave-1`. This session was told to push only to `research/wave-1`. The report is therefore one new file on that branch, and nothing else in the repository changed. A copy of the same commit is kept on a local branch of its own, ready to be pushed under its own name if the owner prefers.

## Appendix A. The proofs in full

The conventions and the labels are those of section 2.1. Each proof below was re-derived for this appendix by an agent other than its first author `[M-here]`; nothing was machine-checked. Four facts are used throughout.

- (R) Rectangles. U × (V₁ ∪ ⋯ ∪ Vₙ) = (U × V₁) ∪ ⋯ ∪ (U × Vₙ), and likewise for a union in the first factor. If U ⊆ U′ and V ⊆ V′ then U × V ⊆ U′ × V′. (U × Y) ∩ (X × V) = U × V.
- (F) An intersection of finitely many open sets is open. The intersection of no subsets of X is X; the union of no sets is ∅.
- (O) A set is open if each of its points lies in an open set contained in it. An open rectangle is open in X × Y, by the definition of the product topology.
- (Cl) The closure of A is the intersection of the closed sets containing A. So an open set that contains a point of the closure of A meets A.

Given a family 𝒲 of sets, a set S is *finitely covered* if S ⊆ ⋃𝒲₀ for some finite 𝒲₀ ⊆ 𝒲. (FC1) A subset of a finitely covered set is finitely covered. (FC2) A union of finitely many finitely covered sets is finitely covered, because a union of finitely many finite sets is finite. The word "pick" is used only for finitely many picks.

### A.1 The tube lemma, point form (S6)

Let X be a space, Y a compact space, x₀ ∈ X, and N ⊆ X × Y open with {x₀} × Y ⊆ N. Claim: some open U ∋ x₀ has U × Y ⊆ N.

1. Let 𝒱 be the set of all open V ⊆ Y for which there is an open U ⊆ X with x₀ ∈ U and U × V ⊆ N. This set is defined by a property; nothing is chosen.
2. 𝒱 covers Y. For y ∈ Y the point (x₀, y) lies in N. N is open, so there are open U ∋ x₀ and V ∋ y with U × V ⊆ N. Then V ∈ 𝒱 and y ∈ V.
3. Y is compact, so there are V₁, …, Vₙ ∈ 𝒱, n ≥ 0, with V₁ ∪ ⋯ ∪ Vₙ = Y.
4. For k = 1, …, n pick an open Uₖ ∋ x₀ with Uₖ × Vₖ ⊆ N. One exists because Vₖ ∈ 𝒱.
5. Put U = U₁ ∩ ⋯ ∩ Uₙ. It is open and contains x₀ (F).
6. U × Y = (U × V₁) ∪ ⋯ ∪ (U × Vₙ) ⊆ (U₁ × V₁) ∪ ⋯ ∪ (Uₙ × Vₙ) ⊆ N, by (R), by U ⊆ Uₖ, and by step 4. ∎

Empty case. n = 0 can happen only if Y = ∅. Then U = X and U × Y = ∅ ⊆ N, and steps 5 and 6 hold as written.

The same six steps, with "covers L" for "covers Y", prove the form for a compact subset L ⊆ Y: if {x₀} × L ⊆ N, some open U ∋ x₀ has U × L ⊆ N.

Uses: the definitions of a topology, of the product topology and of a compact space; (R), (F). No choice principle, no contradiction.

### A.2 Proof A of the two-factor theorem (S4, space form)

Let X and Y be compact spaces and 𝒲 an open cover of X × Y. "Finitely covered" refers to 𝒲. Claim: X × Y is finitely covered.

1. For W ⊆ X × Y and x ∈ X write W[x] = {y ∈ Y : (x, y) ∈ W}, the preimage of W under the slice inclusion y ↦ (x, y). That map is continuous (cited lemma; thm-slice-continuous in section 3.1), so W[x] is open in Y if W is open. Proof of the lemma: for y ∈ W[x] there are open U ∋ x and V ∋ y with U × V ⊆ W, and then y ∈ V ⊆ W[x] (O).
2. Fix x ∈ X. The sets W[x] with W ∈ 𝒲 are open and cover Y, because each point (x, y) lies in some W ∈ 𝒲. Y is compact, so finitely many of them cover Y. Pick W₁, …, Wₙ ∈ 𝒲 with W₁[x] ∪ ⋯ ∪ Wₙ[x] = Y, and put N = W₁ ∪ ⋯ ∪ Wₙ. Then {x} × Y ⊆ N.
3. N is open and finitely covered. By A.1 there is an open U ∋ x with U × Y ⊆ N. So U × Y is finitely covered (FC1).
4. Let 𝒪 be the set of all open U ⊆ X such that U × Y is finitely covered. By steps 2 and 3, every x ∈ X lies in a member of 𝒪.
5. X is compact, so there are U₁, …, U_m ∈ 𝒪, m ≥ 0, with U₁ ∪ ⋯ ∪ U_m = X.
6. X × Y = (U₁ × Y) ∪ ⋯ ∪ (U_m × Y), a union of finitely many finitely covered sets. So X × Y is finitely covered (FC2). ∎

Empty cases. If X = ∅ then m = 0, and X × Y = ∅ is covered by no members. If Y = ∅ then n = 0 is allowed in step 2, N = ∅, and A.1 returns U = X.

Choice. Steps 2 and 3 prove a statement of the form "for every x there is a U". They define no function of x. Picks are made in step 2 (n of them, inside the argument for one x) and in step 6 (FC2 takes one finite subfamily for each of the m sets). The compactness of Y is used in step 2 and inside A.1; the compactness of X in step 5 only.

Subset form. Let K ⊆ X and L ⊆ Y be compact subsets and 𝒲 a family of open subsets of X × Y that covers K × L. With x ranging over K, with L for Y, and with A.1 in its form for L, steps 1 to 6 show that K × L is finitely covered.

Uses: the definitions of a topology, of a continuous map, of the product topology and of a compact space; the continuity of the slice inclusion; A.1; (R), (O), FC1, FC2. No choice principle, no contradiction.

### A.3 Proof A′ (the tube lemma inlined)

Only steps 1 to 3 of A.2 change. They are replaced by the following.

1′. Fix x ∈ X. Let 𝒱ₓ be the set of all open V ⊆ Y for which there is an open U ∋ x with U × V finitely covered.

2′. 𝒱ₓ covers Y. For y ∈ Y the point (x, y) lies in some W ∈ 𝒲. W is open, so there are open U ∋ x and V ∋ y with U × V ⊆ W. Then U × V is finitely covered, by {W}, and V ∈ 𝒱ₓ.

3′. Y is compact, so V₁, …, Vₙ ∈ 𝒱ₓ cover Y. Pick open Uₖ ∋ x with Uₖ × Vₖ finitely covered and put U = U₁ ∩ ⋯ ∩ Uₙ. Then U is open, x ∈ U, and U × Y ⊆ (U₁ × V₁) ∪ ⋯ ∪ (Uₙ × Vₙ), which is finitely covered (FC2). So U × Y is finitely covered (FC1).

Steps 4 to 6 stand. What changes: A.1 is not cited, because its six steps are carried inline with "finitely covered" in place of "inside N"; the sections W[x] are not needed; and the compactness of Y is used once for each x where A.2 uses it twice.

Uses: as A.2, without A.1, step 1 and the slice inclusion.

### A.4 The tube property and the closed projection

Proposition 2.3 (for every pair of spaces, the tube property holds if and only if the projection is closed) is stated and proved in section 2.3.

### A.5 The closed projection, proved directly (B0, which is S8)

Let Y be a compact space, X a space and C ⊆ X × Y closed. Claim: π_X(C) is closed in X. By (O) it is enough to show that every x₀ ∈ X ∖ π_X(C) has an open U ∋ x₀ with U ∩ π_X(C) = ∅.

1. Let x₀ ∉ π_X(C). Then (x₀, y) ∉ C for every y ∈ Y; otherwise x₀ = π_X(x₀, y) ∈ π_X(C).
2. Let 𝒱 be the set of all open V ⊆ Y for which there is an open U ∋ x₀ with (U × V) ∩ C = ∅.
3. 𝒱 covers Y. For y ∈ Y the point (x₀, y) lies in the open set (X × Y) ∖ C, so there are open U ∋ x₀ and V ∋ y with U × V ⊆ (X × Y) ∖ C.
4. Y is compact, so V₁, …, Vₙ ∈ 𝒱 cover Y. Pick open Uₖ ∋ x₀ with (Uₖ × Vₖ) ∩ C = ∅ and put U = U₁ ∩ ⋯ ∩ Uₙ, which is open and contains x₀ (F).
5. U × Y ⊆ (U₁ × V₁) ∪ ⋯ ∪ (Uₙ × Vₙ) by (R). So (U × Y) ∩ C = ∅.
6. U ∩ π_X(C) = ∅: if x ∈ U and (x, y) ∈ C, then (x, y) ∈ (U × Y) ∩ C. ∎

Steps 2 to 5 are A.1 with N = (X × Y) ∖ C. By Proposition 2.3, B0 could instead be deduced from A.1. Empty case: if Y = ∅ then C = ∅, and the steps hold with n = 0 and U = X.

Uses: the definitions of a closed set, a closed map, the product topology and a compact space; (R), (F), (O). No choice principle. Closed sets are handled through their complements.

### A.6 The preimage lemma (PL) and proof B1

**PL.** Let f : E → B be a closed map, not assumed continuous, such that every fibre f⁻¹({b}) is a compact subset of E. Let K ⊆ B be a compact subset. Claim: f⁻¹(K) is a compact subset of E.

Let 𝒰 be a family of open subsets of E that covers f⁻¹(K). "Finitely covered" refers to 𝒰.

1. Let 𝒱 be the set of all open V ⊆ B such that f⁻¹(V) is finitely covered.
2. 𝒱 covers K. Let b ∈ K. The fibre f⁻¹({b}) lies in f⁻¹(K), so 𝒰 covers it. It is compact, so there is a finite 𝒰_b ⊆ 𝒰 with f⁻¹({b}) ⊆ W, where W = ⋃𝒰_b is open. Put V = B ∖ f(E ∖ W).
   - V is open, because E ∖ W is closed and f is a closed map.
   - b ∈ V. Otherwise b = f(e) with e ∉ W; but e ∈ f⁻¹({b}) ⊆ W.
   - f⁻¹(V) ⊆ W. If f(e) ∈ V then f(e) ∉ f(E ∖ W), so e ∈ W.

   So f⁻¹(V) is finitely covered, by 𝒰_b. Hence V ∈ 𝒱 and b ∈ V.
3. K is compact, so there are V₁, …, V_m ∈ 𝒱 with K ⊆ V₁ ∪ ⋯ ∪ V_m.
4. f⁻¹(K) ⊆ f⁻¹(V₁) ∪ ⋯ ∪ f⁻¹(V_m), which is finitely covered (FC2). So f⁻¹(K) is finitely covered (FC1). ∎

Empty cases. An empty fibre gives 𝒰_b = ∅, W = ∅ and V = B ∖ f(E), which contains b. K = ∅ gives m = 0. The continuity of f is used nowhere `[M-here; critic-checked]`.

**Proof B1 of S4.** Let X and Y be compact spaces.

1. π_X : X × Y → X is a closed map (A.5).
2. Each fibre π_X⁻¹({x}) = {x} × Y is a compact subset of X × Y. Steps 1 and 2 of A.2 show this, running for the slice inclusion the argument that a continuous image of a compact space is compact: they use only that 𝒲 is a family of open subsets of X × Y that covers the slice.
3. X is a compact subset of X.
4. By PL, π_X⁻¹(X) = X × Y is a compact subset of X × Y, that is, a compact space. ∎

With a compact subset K ⊆ X in step 3, the same four steps show that K × Y is compact.

Uses: the definitions of A.5, and of a compact subset, an image and a preimage; A.5; PL; steps 1 and 2 of A.2. No choice principle.

### A.7 The converse (S9) and proof B2

**S9.** Let Y be a space such that π_T : T × Y → T is a closed map for every space T. Claim: Y is compact.

Let 𝒰 be an open cover of Y and let ℬ be the set of all unions of finite subfamilies of 𝒰. Then ∅ ∈ ℬ, 𝒰 ⊆ ℬ, every member of ℬ is an open subset of Y, and the union of two members of ℬ is in ℬ. The claim is that Y ∈ ℬ. Suppose that Y ∉ ℬ.

1. The test space. Let ∞ be an object that is not an element of Y, and put T = Y ∪ {∞}. Call O ⊆ T open if ∞ ∉ O, or if Y ∖ B ⊆ O for some B ∈ ℬ.
2. This is a topology on T.
   - ∅ is open, because ∞ ∉ ∅. T is open, because Y ∖ ∅ ⊆ T and ∅ ∈ ℬ.
   - Unions. If some member of a family of open sets contains Y ∖ B with B ∈ ℬ, so does the union. Otherwise no member contains ∞, and neither does the union.
   - Intersections of two. If ∞ ∉ O₁ or ∞ ∉ O₂ then ∞ ∉ O₁ ∩ O₂. Otherwise both contain ∞, so Y ∖ B₁ ⊆ O₁ and Y ∖ B₂ ⊆ O₂ for some B₁, B₂ ∈ ℬ. Then Y ∖ (B₁ ∪ B₂) ⊆ O₁ ∩ O₂, and B₁ ∪ B₂ ∈ ℬ.
3. Every open O ∋ ∞ meets Y. Indeed O ⊇ Y ∖ B for some B ∈ ℬ, and Y ∖ B ≠ ∅ because B ⊆ Y and B ≠ Y (as Y ∉ ℬ).
4. Let Δ = {(y, y) : y ∈ Y} ⊆ T × Y and let C be the closure of Δ in T × Y. By hypothesis π_T(C) is closed in T. It contains π_T(Δ) = Y. If ∞ ∉ π_T(C), then T ∖ π_T(C) is an open set that contains ∞ and misses Y, against step 3. So (∞, y₀) ∈ C for some y₀ ∈ Y.
5. 𝒰 covers Y, so y₀ ∈ U₀ for some U₀ ∈ 𝒰. The set O₀ = (Y ∖ U₀) ∪ {∞} is open in T: take B = U₀ ∈ ℬ. So O₀ × U₀ is an open set of T × Y that contains (∞, y₀), a point of the closure of Δ. By (Cl) some (y, y) lies in O₀ × U₀. Then y ∈ O₀ and y ≠ ∞, so y ∉ U₀; and y ∈ U₀. This is a contradiction. ∎

Notes. T is the set Y with one point added, not a one-point space; every subset of Y is open in T. The hypothesis is used for this one space T. No choice is made. The proof is by contradiction. If Y = ∅ then ℬ = {∅} contains Y at once. The construction follows the nLab pages "tube lemma" and "closed-projection characterization of compactness" (read in full), rewritten for covers: the neighbourhoods of ∞ come from the closed sets Y ∖ B, which have the finite intersection property `[M-here; critic-checked]` `[M-text: nLab]`. The Stacks project's proof uses a different test space.

**Proof B2 of S4.** Let X and Y be compact spaces and Z any space.

1. The map α : Z × (X × Y) → (Z × X) × Y, (z, (x, y)) ↦ ((z, x), y), is a bijection. A subset of its domain is open exactly when around each of its points it contains a set O × (U × V) with O, U, V open: an open set of X × Y contains an open rectangle around each of its points, and an open rectangle is open (O). In the same way a subset of the codomain is open exactly when around each of its points it contains a set (O × U) × V. α carries O × (U × V) onto (O × U) × V. So α maps open sets onto open sets and, being a bijection, closed sets onto closed sets.
2. The projection p : (Z × X) × Y → Z × X is closed, by A.5 with base Z × X and compact fibre Y.
3. The projection q : Z × X → Z is closed, by A.5 with base Z and compact fibre X.
4. The projection π_Z : Z × (X × Y) → Z equals q ∘ p ∘ α. A composite of closed maps is closed, so π_Z is closed.
5. Z was arbitrary. By S9, applied to the space X × Y, X × Y is compact. ∎

B2 never handles a cover of X × Y. It uses A.5 twice, over base spaces that are arbitrary, where A.2 uses A.1 over the one base X.

Uses: the definitions of A.5, the closure of a set, and the axioms of a topology (to check T); A.5; S9; step 1; (Cl). No choice principle. S9 is proved by contradiction.

### A.8 Proof C (ultrafilters)

Definitions. A *filter* on a set S is a set ℱ of subsets of S such that S ∈ ℱ; if A, B ∈ ℱ then A ∩ B ∈ ℱ; and if A ∈ ℱ and A ⊆ B ⊆ S then B ∈ ℱ. It is *proper* if ∅ ∉ ℱ. An *ultrafilter* on S is a proper filter 𝒰 such that for every A ⊆ S either A ∈ 𝒰 or S ∖ A ∈ 𝒰. A filter on a space *converges to* x if it contains every open set that contains x. The *image* of a filter ℱ on S under a function g : S → T is g∗ℱ = {B ⊆ T : g⁻¹(B) ∈ ℱ}.

**C1 (the image of an ultrafilter is an ultrafilter).** Let 𝒰 be an ultrafilter on S and g : S → T any function. Then g∗𝒰 is an ultrafilter on T.

1. g∗𝒰 is a filter: g⁻¹(T) = S ∈ 𝒰; g⁻¹(B ∩ B′) = g⁻¹(B) ∩ g⁻¹(B′); and B ⊆ B′ gives g⁻¹(B) ⊆ g⁻¹(B′).
2. It is proper: g⁻¹(∅) = ∅ ∉ 𝒰.
3. For B ⊆ T, g⁻¹(T ∖ B) = S ∖ g⁻¹(B). One of g⁻¹(B) and S ∖ g⁻¹(B) is in 𝒰, so B or T ∖ B is in g∗𝒰. ∎

**C2 (compact ⇒ every ultrafilter converges).** Let X be compact and 𝒰 an ultrafilter on X. Then 𝒰 converges to some point.

1. Suppose not. Then every x ∈ X lies in an open set that is not in 𝒰.
2. So the set 𝒪 of all open sets that are not in 𝒰 covers X.
3. X is compact, so U₁, …, Uₙ ∈ 𝒪 cover X.
4. Each X ∖ Uₖ is in 𝒰, because Uₖ is not and 𝒰 is an ultrafilter. So their intersection is in 𝒰; for n = 0 the intersection is X.
5. That intersection is X ∖ (U₁ ∪ ⋯ ∪ Uₙ) = ∅. This contradicts ∅ ∉ 𝒰. ∎

No choice is made. On the empty space there is no proper filter, and the statement claims nothing.

**C3 (every ultrafilter converges ⇒ compact).** Let X be a space on which every ultrafilter converges. Then X is compact.

1. Suppose 𝒲 is an open cover of X with no finite subcover. Let ℱ be the set of all A ⊆ X that contain X ∖ (W₁ ∪ ⋯ ∪ Wₙ) for some n ≥ 0 and some W₁, …, Wₙ ∈ 𝒲.
2. ℱ is a filter. X ∈ ℱ (take n = 0). A superset of a member is a member. If A ⊇ X ∖ G and A′ ⊇ X ∖ G′, with G and G′ unions of finitely many members of 𝒲, then A ∩ A′ ⊇ X ∖ (G ∪ G′).
3. ℱ is proper: ∅ ∈ ℱ would say that finitely many members of 𝒲 cover X.
4. **By the ultrafilter lemma** there is an ultrafilter 𝒰 ⊇ ℱ.
5. By hypothesis 𝒰 converges to some x. Take W ∈ 𝒲 with x ∈ W. Then W ∈ 𝒰, by convergence, and X ∖ W ∈ ℱ ⊆ 𝒰.
6. So ∅ = W ∩ (X ∖ W) ∈ 𝒰. This contradicts ∅ ∉ 𝒰. ∎

**C4 (convergence in the product is coordinatewise; the direction needed).** Let ℱ be a filter on X × Y such that (π_X)∗ℱ converges to x and (π_Y)∗ℱ converges to y. Then ℱ converges to (x, y).

1. Let W be open with (x, y) ∈ W. Take open U ∋ x and V ∋ y with U × V ⊆ W.
2. U ∈ (π_X)∗ℱ, by convergence; that is, π_X⁻¹(U) = U × Y ∈ ℱ. Likewise X × V ∈ ℱ.
3. So U × V = (U × Y) ∩ (X × V) ∈ ℱ by (R), and W ⊇ U × V is in ℱ. ∎

**The ultrafilter lemma.** Every proper filter on a set is contained in an ultrafilter. It is not proved here. The usual proof applies Zorn's lemma to the proper filters that contain the given one; Mathlib's proof also rests on Zorn's lemma `[M-formal: Ultrafilter.exists_le]`.

**Proof C of S4.** Let X and Y be compact spaces.

1. Let 𝒰 be an ultrafilter on the set X × Y.
2. (π_X)∗𝒰 is an ultrafilter on X (C1). It converges to some x ∈ X (C2).
3. (π_Y)∗𝒰 is an ultrafilter on Y (C1). It converges to some y ∈ Y (C2).
4. 𝒰 converges to (x, y) (C4).
5. So every ultrafilter on X × Y converges. By C3, X × Y is compact. ∎

Where the ultrafilter lemma enters. Only inside C3, which is called once, in step 5, for the space X × Y. Steps 2 and 3 take one limit each: two instantiations and no choice. C2, the direction used on the factors, needs no choice. C2 with C3 is the equivalence "compact ⇔ every ultrafilter converges" `[M-here; critic-checked]` `[M-formal: isCompact_iff_ultrafilter_le_nhds]`. The proof uses no tube, no closed map and no continuity of the projections.

Uses: the definitions of a filter, a proper filter, an ultrafilter, the image of a filter and convergence; the product topology; a compact space; C1 to C4. Principle: the ultrafilter lemma, in C3. C2 and C3 are proved by contradiction.

### A.9 From two factors to n (S5)

Definition. For an integer n ≥ 0 and spaces X₁, …, Xₙ, the product X₁ × ⋯ × Xₙ is the set of n-tuples (x₁, …, xₙ) with xᵢ ∈ Xᵢ. A subset is open if around each of its points it contains a box U₁ × ⋯ × Uₙ with each Uᵢ open in Xᵢ. This is a topology, because the intersection of two boxes is a box. For n = 0 there is exactly one 0-tuple.

Let P(n) be the statement: for all compact spaces X₁, …, Xₙ, the product X₁ × ⋯ × Xₙ is compact.

1. P(0). The product is a one-point space {∗}. An open cover of it has a member that contains ∗. That member is {∗}, and it alone is a finite subcover.
2. Let n ≥ 1, assume P(n−1), and let X₁, …, Xₙ be compact. By P(n−1) the space X′ = X₁ × ⋯ × Xₙ₋₁ is compact.
3. X′ × Xₙ, a product of two compact spaces, is compact by S4 (A.2).
4. Define φ : X′ × Xₙ → X₁ × ⋯ × Xₙ by φ((x₁, …, xₙ₋₁), t) = (x₁, …, xₙ₋₁, t). It is onto.
5. φ is continuous. Let W be open in the n-fold product and φ(x′, t) ∈ W. Some box U₁ × ⋯ × Uₙ ⊆ W contains φ(x′, t). The set G = U₁ × ⋯ × Uₙ₋₁ is open in X′, being a box around each of its points. So G × Uₙ is an open rectangle that contains (x′, t), and φ(G × Uₙ) = U₁ × ⋯ × Uₙ ⊆ W. Hence φ⁻¹(W) is open (O).
6. A continuous image of a compact space is compact. Let g : K → L be continuous and onto, K compact, and 𝒰 an open cover of L. The sets g⁻¹(U) with U ∈ 𝒰 form an open cover of K. Pick U₁, …, U_r ∈ 𝒰 with g⁻¹(U₁) ∪ ⋯ ∪ g⁻¹(U_r) = K. Then U₁ ∪ ⋯ ∪ U_r ⊇ g(K) = L.
7. By steps 3 to 6 the n-fold product is compact. So P(n) holds, and by induction P(n) holds for every n ≥ 0. ∎

Remarks. The case n = 1 is covered: step 3 then applies S4 to the one-point space of 0-tuples and X₁. The map φ is a homeomorphism, and the proof does not use that. Step 3 applies S4 to X′, which is not one of the given spaces, so S4 is needed for arbitrary compact spaces. Proof C reaches n factors with no induction: take the images of the ultrafilter under the n projections, take n limits, and note that a box U₁ × ⋯ × Uₙ is the intersection of the n sets πᵢ⁻¹(Uᵢ), each of which is in the ultrafilter.

Uses: the definitions of the n-fold product and of a continuous map; S4; steps 5 and 6. Principle: induction on n, for a statement about all n-tuples of compact spaces at once.

## Appendix B. The worked example, the lesson rule and the worked counterexample

**(a) pf-product-2-a run on a cover of ex-unit-square.** Needs: pf-product-2-a with pf-tube; "[0, 1] is compact"; the open sets of [0, 1]. Steps follow the unit of 3.1 and are named in words.

*The cover.* X = Y = [0, 1]. For 0 < c ≤ 1 let

    G_c = ((c/2, 3c/2) ∩ [0, 1]) × [0, 2/3),
    J_c = ((2c/3, 4c/3) ∩ [0, 1]) × (1/3, 1],

and let M = [0, 1/10) × [0, 1]. 𝒲 consists of M and every G_c and J_c, all open rectangles. It covers: a point with x = 0 lies in M; one with x > 0 lies in G_x if y < 2/3 and in J_x if y > 1/3.

*Slice.* For x > 0 the slice {x} × Y lies in W_x = G_x ∪ J_x; for x = 0, in W_0 = M. (Found by inspection; in general compactness of Y promises finitely many.)

*Tube.* Let x > 0 and run pf-tube with N = W_x. Below height 2/3, G_x is an open rectangle around (x, y) inside N; above 1/3, J_x is one. Their sides cover Y. Since x/2 < 2x/3 and 4x/3 < 3x/2, their bases intersect in U_x = (2x/3, 4x/3) ∩ [0, 1], and U_x × Y ⊆ W_x. Also U_0 = [0, 1/10).

*Bases cover.* x ∈ U_x for every x.

*Finitely many.* X is compact. Here U_0 and U_x for x = 7/50, 27/100, 1/2, 19/20 suffice:

    [0, 1/10), (7/75, 14/75), (9/50, 9/25), (1/3, 2/3), (19/30, 1].

Each begins before the one before it ends: 7/75 < 1/10, 9/50 < 14/75, 1/3 < 9/25, 19/30 < 2/3. The last reaches 1 because 4/3 · 19/20 > 1.

*Collect.* Nine members cover the square: M, and G_c and J_c for the four c. Test: (3/10, 9/10) lies in J_c for c = 27/100.

*What to see.*

1. The room on each side of the slice at x is x/3, with no positive lower bound on (0, 1]. Remove 0 from X and M from 𝒲: the G_c and J_c cover (0, 1] × [0, 1], and a finite part with least index c₀ misses every x ≤ c₀/2. The tube at 0 is what the compactness of X supplies.
2. The width is not a property of x. At x = 1/20 these choices give U_x = (1/30, 1/15); the slice also lies in M, whose tube has base [0, 1/10). The stored proof takes every open U with U × Y finitely covered.

*Check.* The comparisons above are the whole verification. The critic checked the designer's decimals `[M-here, second agent]`; the fractions and the remark at x = 1/20 are one agent's, re-derived at reconciliation.

**(b) The lesson rule.** The designer's rules, renumbered L0 to L8.

- L0, reach. A piece (explanation, proof, worked example, example in one use) is in reach when everything on its list of needs is held. The designer's threshold of confidence, never set, gives way to the status "held" (R19).
- L1, gate. A lesson is offered only if the statement is readable and a proof is within reach (H15, read as R13).
- L2, proof. With a target, the proof in reach on the route to it; otherwise the one whose list adds least to the statement's. No tie-break.
- L3, explanation. Among explanations in reach linked to the chosen proof, one that uses something the learner holds beyond the statement's needs; failing that, the one that adds nothing.
- L4, the gap. A "not obvious" piece linked to the chosen proof goes before the explanation; if none is linked, one goes after the proof.
- L5, worked example. One worked example of the chosen proof on a space in reach, then its faded stages.
- L6, examples. One instance that shows the proof's key step, and one failure of something the proof uses, each in reach in that use.
- L7, the rest. Other explanations in reach are listed after the proof; those out of reach by title, with what is missing.
- L8, return. A learner who holds a proof gets no lesson; a "new view" is offered when a new proof or explanation comes into reach.

**(c) pf-tube run on ex-hyperbola.** Rewritten here for the cut's open set by one agent and re-derived at reconciliation `[M-here]`; the designer's text, checked by the critic, used −1 < xy < 1.

Let X = Y = ℝ, x₀ = 0, H = {(x, y) : xy = 1} and N = (ℝ × ℝ) ∖ H. N is open and contains {0} × ℝ.

- Steps 1 and 2 hold: 𝒱, the set of open V with U × V ⊆ N for some open U ∋ 0, covers ℝ. At height y take V = (y − 1, y + 1) and U = (−r, r), r = 1/(|y| + 1); then |xy′| < 1 on U × V.
- **Step 3 fails.** Every V ∈ 𝒱 is bounded: if U × V ⊆ N and (−δ, δ) ⊆ U, a height y′ ∈ V with |y′| > 1/δ would put (1/y′, y′) ∈ H in U × V. Finitely many bounded sets do not cover ℝ. Nor is there any tube: (−δ, δ) × ℝ contains (δ/2, 2/δ) ∈ H.
- Pushed on with every rectangle of step 2, step 5 intersects every (−r, r) and gets {0}, not open.

## Appendix C. Twelve sample items

Items 1 to 7 are rule-checked, by equality with the key where no check is stated; 8 is formal, 9 to 11 are judged, 12 is self-assessed.

**Item 1.** *Form:* select all. *Stem:* (a) X, Y compact ⇒ X × Y compact. (b) X × Y compact ⇒ X, Y compact. (c) X × Y compact, X and Y non-empty ⇒ X, Y compact. *Key:* a, c; (b) fails for ℝ × ∅ (R8). *Reach:* def-compact, def-product-2; for (c), thm-continuous-image and, outside the cut, continuity of projections. *Evidence:* thm-product-2 against its converse.

**Item 2.** *Form:* select all. *Stem:* "(xₙ, yₙ) is a sequence in X × Y. X is compact, so (xₙ) has a convergent subsequence; Y is compact, so (yₙ) has a further one; so X × Y is compact." (a) Its first step holds for every compact space X. (b) For metric spaces it can be completed to a proof, using "compact ⇔ sequentially compact, for metric spaces" and "the maximum metric gives the product topology". (c) With "sequentially compact" for "compact" throughout, its extractions are those of the stored proof of thm-seq-product-2. *Key:* b, c. *Checked:* equality, on (b) and (c) only: (a) is claim-compact-sequentially-compact, whose refutation by ex-cantor-cube R16 bars. *Reach:* def-compact, def-sequentially-compact; outside the cut, the two theorems. *Evidence:* thm-product-2 told apart from thm-seq-product-2.

**Item 3.** *Form:* tag each step. *Stem:* pf-product-2-a is shown in its six stored steps. Tag each "X compact", "Y compact" or "neither"; say how often, for one x, the compactness of Y is used. *Key:* neither, Y, Y, neither, X, neither; twice. *Checked:* equality; step 3 counts a use inside thm-tube, one reading of "uses" (Q15). *Reach:* pf-product-2-a. *Evidence:* pf-product-2-a followed.

**Item 4.** *Form:* first line that does not follow. *Stem:* "Claim: π_X is closed for all X, Y. L1 Let C be closed, x₀ ∉ π_X(C). L2 Each y has open U_y ∋ x₀, V_y ∋ y with (U_y × V_y) ∩ C = ∅. L3 U = ⋂ U_y, over all y, is open and contains x₀. L4 U × Y misses C. L5 So U ∩ π_X(C) = ∅." (i) Which line? (ii) Repair by assuming [Y compact | X compact | Y Hausdorff]? *Key:* L3 (for C = ex-hyperbola and x₀ = 0, each U_y with y ≠ 0 omits 1/y, so U = {0}); the first. *Reach:* def-product-2, def-closed-map, ex-hyperbola. *Evidence:* thm-closed-projection, why each hypothesis; ex-hyperbola.

**Item 5.** *Form:* change one thing and predict. *Stem:* proof A, not shown, has four stages: (S) cover one slice by finitely many members of 𝒲; (T) widen their union to a tube; (F) take finitely many tubes whose bases cover X; (A) assemble. Which stage fails first (i) if only Y is compact, (ii) if only X is? *Key:* F; S. *Reach:* pf-product-2-a. *Evidence:* pf-product-2-a adapted.

**Item 6.** *Form:* classification. *Stem:* each claim is made for every compact space K; answer "follows by tq-local-to-uniform" or "false". (a) f : K → ℝ bounded near each point ⇒ f bounded. (b) Every f : K → ℝ is bounded. (c) f : K → K continuous and injective near each point ⇒ f injective. *Key:* follows; false (1/x on (0, 1], 0 at 0); false (z ↦ z² on the circle). *Reach:* def-compact, tq-local-to-uniform. *Evidence:* tq-local-to-uniform, where it fails.

**Item 7.** *Form:* enter a formula. *Stem:* N is the complement of H = {xy = 1} in ℝ × ℝ, an open set containing {0} × ℝ. For δ > 0 enter, as formulas in δ, a point of (−δ, δ) × ℝ outside N. *Key:* any (x, y) with |x| < δ and xy = 1, such as (δ/2, 2/δ). *Checked:* evaluation at sampled δ, within a tolerance (Q76). *Reach:* def-product-2, ex-hyperbola, thm-tube as a statement. *Evidence:* ex-hyperbola as a non-instance of thm-tube.

**Item 8.** *Form:* fill a hole in a formal skeleton. *Stem:* a Lean skeleton of pf-tube with steps 1 to 4 done; supply the three goals left. *Key:* none stored. *Checked:* the kernel, the library's own tube lemma removed; never compiled. *Reach:* pf-tube; outside the cut, Lean and Mathlib's set lemmas. *Evidence:* the formal goal was closed.

**Item 9.** *Form:* prove a named statement. *Stem:* prove thm-product-2; thm-tube may be cited. *Key:* five criteria: each slice finitely covered, with a reason; thm-tube applied to W_x; the U_x cover X; finitely many suffice, X being compact; a finite union of finite families is finite. *Checked:* by the learner against the criteria (R18). *Reach:* def-compact, def-product-2, thm-tube. *Evidence:* pf-product-2-a produced.

**Item 10.** *Form:* prove an unseen statement, nothing named. *Stem:* K compact and F closed in a metric space, K ∩ F = ∅. Prove that some δ > 0 has d(x, y) ≥ δ for all x ∈ K, y ∈ F. *Key:* any valid proof, its route recorded: a finite subcover and a minimum of radii; the minimum of d(x, F); or sequences. *Checked:* as item 9. *Reach:* def-compact; background: metric spaces. *Evidence:* by the first route, tq-local-to-uniform selected unprompted; otherwise nothing about it (Q88).

**Item 11.** *Form:* translate. *Stem:* (i) From thm-tube deduce thm-closed-projection. (ii) Assume only that π_X is closed; deduce the tube property. *Key:* (i) apply thm-tube to N = (X × Y) ∖ C; (ii) take U = X ∖ π_X((X × Y) ∖ N). *Checked:* as item 9. *Reach:* thm-tube, def-closed-map. *Evidence:* the bridge from thm-tube to thm-closed-projection, carried out when told.

**Item 12.** *Form:* recall, then compare. *Stem:* write thm-tube from memory, reveal it, and tick each of its five parts found in your text. *Key:* five ticks. *Checked:* by the learner. *Reach:* thm-tube. *Evidence:* a report, set later against rule-checked answers (Q90).

## Appendix D. The technique unit as a learner would read it

The page as the run's learner meets it after the first lesson (R12, R21); mathematics checked here `[M-here, one agent; re-derived at reconciliation]`.

**tq-local-to-uniform** · technique · Local to uniform by a finite subcover (working name) · draft

*Cue.* You want one object that works at every point of a compact set K; each point has one that works on an open set around it.

*Slots.* Property: what "w is valid at a" means. Witness at each point: for each x ∈ K, an open U ∋ x and a w valid at every point of U ∩ K. Combine step: an operation c with c(w, w′) and c(w′, w) valid at a whenever w is. Default: a witness for K = ∅.

*Outline.* (1) Fix the outer quantifiers; the goal is one w valid at every point of K. (2) Find the witness at an arbitrary x ∈ K. (3) Let 𝒪 be the set of open U such that some w is valid at every point of U ∩ K; 𝒪 covers K, and nothing has been chosen. (4) By compactness U₁, …, Uₙ ∈ 𝒪 cover K, n ≥ 0; pick wᵢ for each Uᵢ. (5) Combine the wᵢ two at a time into v; if n = 0, v is the default. (6) Each a ∈ K lies in some Uᵢ, so wᵢ, and hence v, is valid at a. A proof that stops at (4) is not finished.

| witnesses | combine | infinitely many fail |
|---|---|---|
| positive reals | min | inf{1/n} = 0 |
| bounds, indices | max | {1, 2, 3, …} is unbounded |
| open sets around a point | ∩ | ⋂(−1/n, 1/n) = {0}, not open |
| finite families | ∪ | the union can be infinite |

*Met so far.* In pf-tube, K = Y; an open U ∋ x₀ is valid at y if U × {y} ⊆ N; a rectangle U × V ⊆ N around (x₀, y) gives a witness valid on V; ∩; default X. In pf-product-2-a, K = X; a finite part of 𝒲 is valid at x if it covers {x} × Y; the part whose union is W_x is valid on U_x; ∪; default ∅.

*Where it fails.* Valid at the point only: on [0, 1], f(x) = 1/x for x > 0 and f(0) = 0 has no bound near 0 and is unbounded (step 2 fails). No combine step: z ↦ z² on the unit circle is injective near each point, not injective. K not compact (ex-hyperbola): the complement of xy = 1 contains {0} × ℝ and no U × ℝ with U open around 0, since U holds some ε > 0 and (ε, 1/ε) lies on the curve (step 4 fails). Not local: "f has a fixed point".

*Not to be confused with* tq-sequence-contradiction, which needs sequential compactness, ends in a contradiction at a limit point and builds no witness.

*Also a theorem.* A property of subsets of K that holds of ∅, passes to subsets and to unions of two, and holds of U ∩ K for some open U around each point of K, holds of K.

*Must know.* def-compact; "for each x some w" against "some w for every x".

## Appendix E. One sitting in full

*Opening screen.*

    Today
    1. Two recalls
    2. New: a product of two compact spaces is compact, with the tube lemma; first proof
    3. Items on what you have read
    Or choose: [within reach]  [your targets]  [the library]

No minutes appear (R15). "Within reach" opens a list of titles (Q157).

*Recalls.* (1) "W = {(x, y) ∈ ℝ × ℝ : x < y}. Give open intervals U ∋ 0 and V ∋ 1 with U × V ⊆ W." The learner enters U = (−1/2, 1/2) and V = (1/2, 3/2); the rule checks 0 ∈ U, 1 ∈ V and sup U ≤ inf V. (2) "From the cover {(1/n, 1) : n ≥ 2} of (0, 1) keep n = 2, 5, 9. Name a point left uncovered." The learner enters 1/10; the rule checks 0 < x ≤ 1/9. Both items are designer D2's; the keys were checked here and again at reconciliation `[M-here]`.

*Override 1.* The learner presses "prove it myself first". One line appears once: "Recommended first: the lesson; it opens with a task on the same question." Then a blank page. The learner writes: "Take metrics on X and Y and the maximum metric on X × Y. Let (xₙ, yₙ) be a sequence. X is compact, so a subsequence of (xₙ) converges; along it a further subsequence of (yₙ) converges. So X × Y is sequentially compact, hence compact." Every line holds for metric spaces, so it proves a narrower statement (sample β of 3.6). After "done" the system shows:

    A product of two compact spaces is compact. A product of two sequentially
    compact spaces is sequentially compact. Both are true. Extracting subsequences
    proves the second, and the first only where the two properties agree.
    "Every compact space is sequentially compact": false; witness beyond reach
    (it needs products of infinitely many spaces).
    Queued for your next sitting: one item on this.

*Override 2.* The closing list ends: "Tomorrow: the item queued this morning; then an outline of the proof from a blank page." The learner opens "Coordinate by coordinate", which is pf-product-2-c whole (3.4). One line stands above the text: "Not within reach. Missing: def-filter, def-ultrafilter, thm-ultrafilter-coordinates, thm-compact-iff-ultrafilters. This proof assumes the ultrafilter lemma; the theorem does not need it." No item follows.

*The record at the end.*

    def-product-2, def-compact: held (recalled today)
    pf-product-2-a: follow, adapt, produce: seen once
    ex-hyperbola, non-instance of thm-tube: carry out when told: seen once
    thm-tube: state: reported
    pf-tube, tq-local-to-uniform: none
    log: override, lesson → own proof of thm-product-2; text stored, unjudged
    log: override, end of plan → pf-product-2-c, read while out of reach
    queued: item 2

## Appendix F. Examples and their uses

Roles: the connection types of 3.2, plus mechanism (why a proof step works or fails; the candidate for "illuminates", Q35).

| example | uses: what it serves, in which role | what must be known, by use | checked how |
|---|---|---|---|
| Closed box in ℝⁿ (thm-closed-box; ex-unit-square is n = 2) | (1) thm-product-2: instance. (2) thm-heine-borel: instance, as a lemma. (3) Extreme value theorem on a box: instance | (1) "[a, b] is compact"; Euclidean topology as product topology; subspaces. (2) Adds: closed subsets of compact spaces are compact. (3) Adds thm-continuous-image | Three proofs, one through thm-product-n, one through the product theorem for sequential compactness [M-here] |
| ex-finite-times-compact (a family) | (1) thm-product-2: instance, checked without it. (2) Finite unions of compact sets are compact: instance. (3) pf-tube on K × F: mechanism (a finite intersection) | (1) thm-slice-continuous, thm-continuous-image. (2) def-compact. (3) def-product-2 | [M-here] |
| Cantor space {0, 1}^ℕ | (1) Tychonoff, countable case: instance, direct proof. (2) "Products of discrete spaces are discrete": refutes. (3) Bisection: mechanism | (1, 2) Infinite product topology. (3) Recursion on ℕ | [M-here], choice-free |
| ex-cantor-cube, {0, 1}^𝒫(ℕ) | (1) claim-compact-sequentially-compact: refutes. (2) "Products of sequentially compact spaces are sequentially compact": refutes. (3) The same for metrisability: refutes | (1) Tychonoff, infinitely many factors. (2) Coordinatewise convergence only. (3) First countability | (2, 3) [M-here, re-checked]; compactness [M-formal: Function.compactSpace]; beyond reach (R16) |
| Two infinite cofinite spaces | (1) thm-product-2: instance without separation. (2) "Products of cofinite topologies are cofinite": refutes. (3) Hausdorff ⇔ closed diagonal: instance, negative side. (4) "Compact subsets are closed": non-instance, Hausdorff dropped | (1) Cofinite topology. (2) Closed sets, preimages. (3) Closed sets of X × Y. (4) thm-continuous-image | [M-here]; designer D1 re-derived (1) and (4) |
| ex-hyperbola | (1) thm-tube: non-instance, Y = ℝ. (2) thm-closed-projection: non-instance; instance once cut to ℝ × [0, 1]. (3) Compact and disjoint closed sets lie apart: non-instance. (4) Closed graph, compact target ⇒ continuous: non-instance. (5) Continuous on compact ⇒ uniformly: non-instance (graph of 1/x) | (1, 2) def-product-2; continuity of multiplication; "[0, 1] is compact" for the instance. (3) Metric of ℝ². (4) Graphs. (5) ε–δ only | [M-here]; (1, 2) re-derived by designers D1 and D6; (3) to (5) outside the cut |
| Intervals (−1/n, 1/n), with ℝ × ℕ | (1) def-topological-space: non-instance (infinitely many open sets). (2) thm-tube: non-instance, Y = ℕ; mechanism of pf-tube's last step. (3) thm-closed-projection: non-instance, via {(1/n, n)}. (4) Box topology: the diagonal map is not continuous | (1) Open sets of ℝ. (2) A discrete factor. (3) Limit points. (4) Box topology | [M-here] |
| ℕ discrete × a two-point space with two open sets | (1) Tells apart limit point compactness and countable compactness. (2) "Non-empty factors inherit P": refutes. (3) "Continuous images keep P": refutes | (1) Limit points. (2, 3) Projections | [M-here]; [M-text: Wikipedia, "Limit point compact", read in full] |
| ex-sorgenfrey-line, with its square | (1) claim-lindelof-product: refutes. (2) "Normal × normal is normal": refutes. (3) The same for paracompactness: refutes | (1) Lindelöf property; second countability of ℝ. (2) Density of ℚ²; Cantor's theorem. (3) Paracompact Hausdorff ⇒ normal | (1) [M-here, re-checked]. (2) [M-formal: Counterexample.SorgenfreyLine.not_normalSpace_prod]. (3) [M-here, 3.10]; [M-formal: NormalSpace.of_paracompactSpace_r1Space] |
| Terasaka's space (or Novák's pair) in βℕ | Refutes the two-factor claim for countable compactness, pseudocompactness, limit point compactness | βℕ; closures of countable sets; transfinite recursion of length 2^𝔠 | Existence [M-text: Terasaka 1952; Novák not read]; failure given the witness [M-here, re-checked] |
| ω₁ and ω₁ + 1 | (1) "Normal × compact Hausdorff is normal": refutes. (2) Tells apart sequential compactness and compactness. (3) (ω₁ + 1) × [0, 1]: instance with a non-metrisable factor | Countable ordinals; order topology; countable sets of them are bounded | (1) [M-formal: Counterexample.Omega1Space.not_normalSpace_Iio_prod_Iic_omega_one]. (2) [M-here, by the source check, re-derived; M-text: Wikipedia]. (3) Compactness [M-formal: unnamed instance, Counterexamples/Omega1Space.lean]; non-metrisability [M-unverified] |
| ℝ^ℕ and ℕ^ℕ | (1) Local compactness under countable products: refutes. (2) σ-compactness likewise. (3) Metrisability under countable products: instance | (1) Infinite product topology; thm-continuous-image. (2) A diagonal argument. (3) A metric on a countable product | (1, 2) [M-here, re-checked]. (3) [M-formal: PiCountable.metricSpace] |

## Appendix G. Errors found and corrected in this session's own material
The agents who wrote the sections of this report also checked the material they were given: the fact-gathering notes, the six designs and one another's drafts. Each listed the errors it found and corrected. The lists are printed here as written, grouped by section. They are the evidence for finding F12, and a sample of the errors that agent-written mathematics and design contain before review. The objections of the second agents and their answers are in section 7.

**Section 2 (the mathematics)**

- The digest of the gathering notes, and designer D5, describe the test space in the converse as "one-point". It is the set Y with one point added (already on the corrections sheet; stated correctly here).
- The brief for this section described the verdict "B1 is A step for step" as checked by one critic. The critic's list of checked arguments names PL, the converse, the bridge of section 2.3 and the ultrafilter equivalence, and not the translation. Section 2.4 states the status found: one author, one designer's re-check, one re-derivation here.
- The session's notes group A′ with A as one idea and also state the third sameness test as "each hypothesis is used the same number of times". The two do not agree: A′ uses the compactness of Y once for each point and A twice. Section 2.4 says so.
- The draft called the attributions of S7 and S9 "from memory" (the checks found them at second hand, Wallace's name in Wikipedia), Proposition 2.3 the session's own (PlanetMath has it), and cited Definition 5.17.2 alone for meaning (c), whose "separated" is Definition 5.4.1 ("finite type" is for schemes only).
- The draft carried the ultrafilter lemma's need for choice as `[M-unverified]` (now Herrlich 1997), gave `IsCompact.prod` nine tactic lines (eight calls on nine lines) and skipped two lemmas before `elim_nhds_subcover`.
- The draft's outline of proof A had five steps and no slice lemma; it now follows Appendix A's six.
- The retired node for the definition of compactness says that Mathlib defines compactness by "every ultrafilter converges". In the pinned source the definition is by cluster points of proper filters, and the ultrafilter form is a theorem (`isCompact_iff_ultrafilter_le_nhds`). The gathering notes had caught this; it is recorded here because section 2.6 depends on it.

**Sections 3.1 to 3.3 (the cut)**

- Designers D2 and D5: the list for proof B2 omits the homeomorphism Z × (X × Y) → (Z × X) × Y that its first step uses; D2's also omits the closed map and its two consequences. Here pf-product-2-b2 cites thm-rebracketing and def-closed-map.
- Designer D5: the list for proof A names the tube lemma only. Its first steps, that each slice is finitely covered, need the continuity of slice inclusions or one of two longer routes, and none is listed. Here pf-product-2-a cites thm-slice-continuous.
- The gathering notes and several designers call A′ "proof A with the tube lemma inlined". It is not a substitution: A′ drops A's first step and uses the compactness of Y once at each point, not twice. The label is kept and the difference is stated in 3.2.
- The gathering notes group A′ with A without running their own four tests on the pair. Run here, tests 2 and 3 separate them.
- Designer D1 says its identifiers carry no kind, yet its proofs, techniques, examples and refuted claims carry a kind prefix; its definitions and theorems do not, so the critic's "every identifier" is too strong. Here every identifier carries a prefix (assumed; Q11).
- Designer D6's Learner 1 holds "[0, 1] is compact"; designer D2's learner (b), the same kind of learner, has no record of it. The run imports the holding openly.
- The draft of 3.2 put thm-tube at proof A's second step; Appendix A, the stored text, cites the slice lemma at step 1 and thm-tube at step 3. 3.2 now follows it.
- The draft said pf-closed-box-sequences cites "neither product theorem". Its background, Bolzano–Weierstrass in ℝⁿ, is the product theorem for sequential compactness (source check); it avoids only the theorem for compactness.
- The draft carried "the ultrafilter lemma needs a choice principle" and the cube's compactness as [M-unverified]; the first is now sourced (Herrlich 1997), the second is stated in the pinned Mathlib.

**Section 3.4 (explanations)**

- Designer D6 uses "shadow" for the projection of a set and, in another piece, for the pushforward of an ultrafilter. Here the words are "projection" and "pushforward", as in the cut.
- Designer D6 assumes concrete cases first for a learner going up, yet its lesson rule gives that learner the statement, the picture and the general proof before the worked example. Its concrete-first order also places the worked example before the proof that the worked example lists as a need.
- Designer D6's lesson for its first learner gives proof A′ and then a worked example and a counterexample that need proof A and the tube lemma with its proof (found by the critic). The run reads pf-product-2-a, which supplies both; the mismatch then falls on the picture and the witness explanation, which tell A′.
- The draft recorded a seam: Appendix A proved at step 1, inline, that sections of open sets are open, where 3.1 cited thm-slice-continuous. Appendix A now cites the slice lemma at step 1 and thm-tube at step 3, as 3.2 does; this section names the steps in words.
- The draft carried the cube's compactness as `[M-unverified]`; it is stated in the pinned Mathlib, as 3.2 says.
- Designer D6 cited productive failure for "find the gap" before a proof, and fading against unaided study; the source checks found methods invented before instruction, and fading compared with example–problem pairs.

**Sections 3.5 and 3.6 (exercises and measurement)**

- Designer D3 numbers its items Q01 to Q38, which collides with the ids of the open questions. The twelve printed items are renumbered 1 to 12.
- D3's item on where the technique applies was framed "K is a compact space", under which its four keys of "false" are wrong when K is, say, a one-point space. Item 6 is framed "for every compact space K".
- D3's item on the sequence sketch keyed as true that the sketch, with "sequentially compact" throughout, "is a proof for all spaces". Item 2 says only that its extractions are those of the stored proof.
- D3 leaves out of scoring a key that rests on a fact beyond the learner's reach, but did not apply this to the same item, two of whose options are false only because some compact space is not sequentially compact. Item 2 keeps one such option, unscored under R16.
- D3's items on the steps of proof A number five steps, as the gathering notes do. The proof stored in Appendix A has six. Item 3's key was re-derived for the six.
- The draft recorded a seam: section 3.2 put thm-tube at proof A's second step, and Appendix A cited nothing at step 1. Both now cite the slice lemma at step 1 and thm-tube at step 3; item 3 follows them.
- The draft gave D4's first non-instance as 1/x on (0, 1], dropping f(0) = 0; without it the domain is not compact and 1/x is bounded near each of its points.
- Designers D3 and D2 cited interleaving studies for measuring selection and a meta-analysis for widening gaps; the source checks found studies of learning, not measurement, and support for spacing only.
- D3 says "about fifteen" unseen instances of the technique are in the gathering note on the technique, but the entries it lists number thirteen. With six from the note on examples the total is nineteen, so "about twenty" stands.
- Designer D4 says of its practice plan that each filling of witness and combine step is used in two contexts before it changes; the filling with ∪ is used in one. The text here says "most".

**Section 3.7 (the technique)**

- The draft of finding F5 (section 4) said two of the technique's four formulations are theorems of the formal library; F5 now says three. Three forms have declarations in the pinned Mathlib: local to finite (`IsCompact.elim_nhds_subcover`, which the draft's count left out), the checklist (`IsCompact.induction_on`) and the filter form (`IsCompact.mem_nhdsSet_prod_of_forall`), the last a formulation of the technique only by one agent's unchecked translation. Only the combine-step form has none.
- Merged question Q70 says, where it arose, that two withdrawn decoys "turned out to be instances" of the technique. That is designer D3's reading; designer D4 files one under another method and one under a relative (3.7, the boundary).
- Designer D4 calls the ten rows it added to the enumeration "logical packaging". By its own classification five are packaging and five are uses of a definition or statement (unfold a definition, set algebra, check openness point by point, verify axioms, specialise a lemma). Its totals, seven packaging and thirteen uses, are right.
- Designer D4's task for the defining move keys "closed map; compact fibres" as read off proof A and calls the key mechanically checked. Proof A never uses that π_X is closed; the key depends on the proof variant (also in the corrections sheet).
- The draft said Mathlib "says why" it states the one-sided form of Heine–Cantor; its docstring says only that the form is stronger than uniform continuity on the set (source read at the pin).

**Section 3.8 (routes)**

- Designer D2's route by subdivision for learner (d) prices "compactness in metric form", a unit its own cut does not contain (D2 lists it elsewhere as missing). The critic named only the route priced for learner (c).
- Designer D2 counts the product of two sequentially compact spaces as within reach of learner (b) on entry, with metric needs only, while stating it for spaces. The cut's thm-seq-product-2, for all spaces, needs def-sequentially-compact in its general form; only its metric case is within reach, as 3.1 says.
- Designer D2 cited a meta-analysis for recall at widening gaps; the source check found support for spacing, not for widening gaps.
- The draft's row (a) read as if pf-product-2-a-inline cited thm-tube; it cites no lemma (3.1), and pf-tube unlocks at the same moment.

**Section 3.9 (making)**

- The gathering note on the formal library says in one place that ten anchors are strictly stronger than the taught statement and in another eight; with disjoint classes the figure is seven, because the class field `isCompact_Icc` is also counted among the four non-theorems. There are 24 anchor entries naming 23 declarations, not "23 anchors" (already found by the session's check of the Mathlib sources; printed corrected here).
- "The twelve nodes on the route to this theorem": six are the theorem's node or its prerequisites and six are neighbours.
- Designer D5 calls the formal match of the converse (thm-converse-km) "weaker than the text" because its test spaces lie in one universe. For a converse, fewer test spaces make a weaker hypothesis; on the reading that the text's test spaces include those in Y's universe, the composite is not weaker, and Mathlib needs only one test space. The match differs in formulation `[M-here, single agent]`.
- Designer D5 says Mathlib proves the Lebesgue number lemma by hand, without citing a formal counterpart of the technique; the proof read in the gathering notes takes its finite subcover by `IsCompact.elim_nhds_subcover'`. The example is dropped here.
- Designer D5's warning that the hypothesis "finite" of the n-factor theorem has no counterexample asks for an object that does not exist: the statement holds for every family of compact spaces. A rule asking a counterexample for each hypothesis needs an exception for hypotheses the truth does not need.
- Designer D5 writes that adding a proof "can never lengthen the cheapest route", so that "shorter" is trivially monotone; this holds only while units and hours are fixed, since a new proof can re-cut units, and the text above says so.
- Finding F9 (section 4) said a second agent re-opened the wiki pages for all seven errors; the session's source check of other libraries re-opened those for three (the ProofWiki statement and step, the nLab hypothesis) and found them still there, and did not re-check the ProofWiki link; the other four rest on one agent.
- The draft said π-Base "cannot state a property of a product of two spaces"; that source check found it can hold a particular product (the Sorgenfrey plane) as a space, and cannot state that a property passes to products.
- The draft said Tau Ceti does not hold the theorem; the session's check of the Mathlib sources established that only for the 23 of its 49,848 Lean files searched.
- The draft gave the Stacks project's licence as "GFDL 1.2"; the site names no version, and only its COPYING file is version 1.2.
- The draft said the seven errors surfaced only by redoing the mathematics; three of them were found by following a link or a pointer or by reading the wikitext.

**Section 3.10 (examples)**

- The gathering notes' summary and the digest overstate when sequential compactness fails under products: the witness has continuum many factors and shows no more. Here the cell reads "no", with the witness; the draft's "least number not checked here" (corrections sheet, A2) is replaced by the source check's second-hand answer, 𝔥, and 𝔰 for powers of {0, 1}.
- The gathering notes' column for a compact factor answers "no" for sequential compactness and "not applicable" for metrisability, connectedness and the Hausdorff property, although all four fail for the same reason: the compact factor need not have the property. Here all four read "no", with that reason.
- The gathering notes and the draft of section 3.2 carried the compactness of {0, 1}^𝒫(ℕ) at second hand [M-unverified]. The pinned Mathlib states Tychonoff's theorem for any family of spaces (isCompact_pi_infinite, with the instances Pi.compactSpace and Function.compactSpace; source read, not compiled). The witness stays beyond the run's learner.
- "Novák–Terasaka pair": Terasaka (1952, read in full by the source check) builds one space R with R × R not countably compact; Novák was not read. Existence moves from [M-unverified] to [M-text: Terasaka 1952].
- The draft tagged Tychonoff's need for choice [M-unverified] (now Herrlich 1997) and the Counterexamples library as Mathlib (a separate library).
- The draft's cells omitted that local and σ-compactness fail only for suitable factors (ℝ^ℕ, ℕ^ℕ), and metrisability only with uncountably many T₁ factors of two or more points.

**sec8-sources.md**

- Sections 3.2 and 3.4 tag compactness of {0, 1}^𝒫(ℕ) [M-unverified]; it follows from [M-formal: Pi.compactSpace].
- Sections 2.2 and 3.3 (the ultrafilter lemma needs choice) and 3.10 (so does Tychonoff's theorem) tag [M-unverified]; both are [M-text: Herrlich 1997].
- Section 3.10 tags "ω₁ is sequentially compact, not compact" [M-unverified]; Wikipedia's "First uncountable ordinal", read in full, states it.
- "The Novák–Terasaka pair" (section 3.10): Terasaka gives one space; Novák is unread.
- The record dates the Tricki to 2009; Gowers says the end of 2008.
- The draft of this section listed the nLab page "Tychonoff theorem" as read in full; the gathering note and both checks that opened it read it in part.
- The draft of this section gave the chapters of Skycak's draft read as 2, 4, 13, 17, 29–30; the check of the learning-science claims also read chapters 5 and 18.
- The draft of this section left without † four statuses that a check raised to read in full: the nLab pages on the closed-projection characterisation and on proper maps, and the Stacks project's pages on tags and about the project.

**Appendix A (the proofs)**

- No step of A.1, A.2, A.3, A.5, PL, B1, S9, B2, C1 to C4, proof C or the induction failed on re-derivation.
- The draft's step 1 of A.2 proved inline that the sections of an open set are open and cited nothing, while sections 3.1 to 3.3 have pf-product-2-a cite thm-slice-continuous there. Step 1 now cites the continuity of the slice inclusion, as the notes do, and keeps its one-line proof; the tube lemma stays at step 3, the technique at steps 4 to 6.
- One step is argued differently from the session's notes, by choice and not to repair an error. Step 4 of A.7 gets ∞ ∈ π_T(C) from step 3 and the definition of an open set, where the notes pass through the closure of Y.
