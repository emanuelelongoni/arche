# Case study: a finite product of compact spaces is compact

## Summary for the owner

**What was done.** Agents designed the teaching of one theorem with what is known today, along one chain: one cut of the library and one learner, from record to review. Fourteen parts of a whole design were not attempted. The attempt logged 165 decisions that could not be made; on 14 of them much else hangs, and the design passed each only by assuming an answer. No learner or mathematician took part; nothing was compiled.

**Findings, and what each means for Archē.**

1. *The formal library does not check what is taught* (F1; H10, P4, P8). Mathlib proves the theorem by ultrafilters, and the anchor check confirms only that a name exists. "Machine-checked" must say what is checked; taught proofs need Archē's own Lean to be checked.
2. *The tube lemma and the closed projection are one statement* (F2; H6, H9). Whether the repository's two proofs are one idea turns on how "proper" is defined: "same idea" needs a stated test.
3. *"One thing of exactly one kind" did not survive one theorem* (F3; H4, P5). Formulations, false statements and logical principles had no settled place. The data model cannot be fixed from H4 and P5 as written.
4. *Prerequisites belong to proofs* (F4; H5, H15). Under the run's reach rule, "a proof within reach" decided nothing. Unlocking needs a precise rule, and equivalences make cycles.
5. *No argued rule says where techniques stop* (F5; H3). The technique has no standard name and is also a theorem. H3 needs three rulings.
6. *Part of H1 could not be measured without a judge* (F6; H1, H22): what a result illuminates, and unprompted choices. Unseen instances of a technique are a finite supply that teaching and measurement both spend.
7. *A proof typed in free prose cannot be checked without a live judge* (F7; H20, P3). Whether judged sittings exist, and any judge is reliable, is open.
8. *Hours, importance and build order rest on unsourced hours and unfixed units* (F8; P7, P9). Routes of statements and proofs never ask for techniques.
9. *Outside libraries disagree; none read holds this technique as a unit* (F9; H11). H11's formal fallback is not neutral.
10. *Six of thirteen neighbouring properties fail for two factors* (F10; H1, H4). The library needs false statements and their witnesses.
11. *Every explanation of why the theorem holds was one proof's idea* (F11; H5, P5). Computed lessons need a shared vocabulary.
12. *Agents erred checkably at every stage, not in the stored proofs* (F12; H8, P4). What human review covers must be chosen.
13. *Most of the learning science leaned on was not about proofs* (F13; H16, H22, H23). Seven of twenty-five claims rest on short-proof studies; none studied mature adults as learners. The reports on fields A and B start from that list.

**Held up here:** H5 and P1. Only P5 broke as written; most need sharpening (section 6).

**Confidence.** High on the standard mathematics and on what the pinned Mathlib holds, and that H4, P5 and H15 are under-specified on this theorem. Medium on the anchor counts, the wiki faults and single-agent proofs (8.7). Nothing about how people learn is established.

**What stays unknown.** Whether this generalises beyond one theorem; anything about real learners; how reliably a written proof can be judged.

**Ideas not considered before.**
- Equivalences make prerequisite cycles, so reach needs a per-learner rule of well-foundedness.
- A "refuted claim" kind, and a status for statements independent of the usual axioms.
- A technique stored as a theorem with a use pattern, as Mathlib holds this one.
- A database of proofs built from "standard moves", announced elsewhere in 2025, as a source of techniques.

## Contents

1. What this report is, and how to read it
2. The mathematics the design rests on
3. The attempted design, end to end (3.1 the cut; 3.2 connections; 3.3 what a learner must know, the learner and the assumptions of the run; 3.4 explanations and worked examples; 3.5 exercises; 3.6 measuring understanding; 3.7 the technique and the regress; 3.8 routes and one sitting; 3.9 making, checking and keeping the library; 3.10 examples and near neighbours)
4. Findings F1 to F13
5. The decisions that could not be made (5.2 to 5.13 by theme; 5.14 indexes by field, and lists the questions needing only an owner ruling or a prototype)
6. What the attempt says about each hypothesis
7. Objections of the second agents, and answers
8. Sources and what was read
9. How this report was made, and its limits

Appendices: A the proofs in full; B the worked example, the lesson rule and the worked counterexample; C twelve sample items; D the technique unit; E one sitting in full; F examples and their uses; G errors found and corrected in this session's own material.

## 1. What this report is, and how to read it

### 1.1 What it is

This is the first case study of the research wave. It is a naive attempt, with only what is known today, to design the complete teaching of one theorem in Archē: a finite product of compact spaces is compact. The attempt was made by agents. No learner took part, no mathematician read it, and no Lean was compiled.

The point of the attempt is its failures. Its product is section 5: every decision met that could not be made, written as a question, with the research fields that might answer it. Section 3 is the design that was attempted, carried along one chain, for one cut of the library and one learner, from the library record to a lesson, to practice, to measurement and to review. Fourteen parts of a whole design were not attempted; section 3 lists them. The decisions they hide are in section 5 only where another part of the design met them, so section 5 is not every decision there is. Section 4 gives the findings. Section 6 gives a verdict on each hypothesis of the vision statement. Section 7 prints the objections of the second agents who attacked the report, with the answers.

Nothing in section 3 is a recommendation. Where the design needed a choice that nobody could justify, the choice is marked "assumed" with the number of the question it leaves open.

### 1.2 Labels

- **H1–H27** are the hypotheses of the vision statement (`docs/vision/vision-statement.md`), by its numbers.
- **P1–P9** are the nine proposals that the vision statement lists as not yet ruled on, in its order: P1 no points, streaks or leaderboards; P2 the profile is drawn from ordinary work after the entrance examination; P3 AI is spent when a unit is made, not when a learner acts; P4 three visible content states; P5 a unit is one thing of exactly one kind, with explanations, worked examples and exercises attached and the lesson computed; P6 every connection carries a reason that can be checked, and the library can say "no connection is known"; P7 estimated hours choose routes and judge the library, and stay out of the daily view; P8 alternative formalised proofs live in Archē's own Lean project; P9 gaps on learners' routes set the build order. The vision statement does not number these proposals. The numbers are this report's own, in the order of its list as read on 29 November 2026, so match a P by the text given here, not by its number alone.
- **A–P** are the research fields of the vision statement, by its letters.
- **Q01, Q02, …** are the questions of section 5.
- **D1–D6** are the six designers of section 3, each an agent working blind to the others: D1 units, D2 routes, D3 measurement, D4 technique, D5 making, D6 explanations.

### 1.3 How evidence is graded

Each claim that a sceptical reader might question carries a tag.

For mathematics:

- `[M-formal: Name]`: stated or proved in the pinned Mathlib under that name. The source was read at the pinned commit; nothing was compiled.
- `[M-text: Author]`: found in a textbook or reference. Section 8 says how much of it was read.
- `[M-here]`: proved in this session. Section 7 says which of these a second agent attacked.
- `[M-unverified]`: carried at second hand.

In the four kinds of evidence that the vision statement names, `[M-formal]` is an observation of a text: what the pinned library states, read at its commit; that the statement is proved rests on the library's own build, which this session did not repeat. `[M-text]` is expert testimony. `[M-here]` is this report's own inference. `[M-unverified]` is testimony at second hand. None of them studied people. Logic is classical throughout, as in Mathlib (assumed; Q151); section 2.1 states the convention, and the table in 2.2 notes where a proof uses excluded middle.

For everything else, by kind of evidence:

- `[C]` controlled study, `[O]` observation, `[T]` expert testimony, `[I]` this report's own inference or a design assumption. With `[C]` and `[O]` the tag says who was studied: school pupils, undergraduates or mathematicians.
- `[O; documents read, no people studied]`: an observation of texts, such as libraries, catalogues, sources or this session's own error log. A bare `[O]` with no population means the same.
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

Conventions. A space is a topological space; no separation axiom is assumed. Compact means that every open cover has a finite subcover; it does not include Hausdorff. The empty space is a space and is compact. A subset K ⊆ X is compact if every family of open subsets of X that covers K has a finite subfamily that covers K. A subset of X × Y is open if around each of its points it contains an open rectangle U × V. A closed map sends closed sets to closed sets and is not assumed continuous. Three of these are choices nobody could justify: compactness by covers (assumed; Q02), the product topology by rectangles (assumed; Q150), and the space form with two factors as the head statement (assumed; Q03). Logic is classical, as in Mathlib (assumed; Q151). Excluded middle is not counted as a logical principle; the table in section 2.2 notes after a semicolon where a proof uses it, through complements or by contradiction.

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

S4 (space form), S5, S6, S8, S9 and PL are proved in Appendix A `[M-here]`. S6 is the case A = {x₀}, B = Y of S7, which no proof below uses `[M-formal: generalized_tube_lemma]`. The two forms of S4 are equivalent given two standard facts not proved in this report: a subset is compact exactly when it is a compact space in the subspace topology, and the subspace topology on K × L is the product of the subspace topologies. Wikipedia calls the tube lemma itself "Wallace's theorem"; Xu (2022, read in part) calls S7 "Wallace's Lemma", citing Engelking, Theorem 3.2.10 (not read); Mathlib does not use the name. S8 is credited to Kuratowski (1931) and S9 to Mrówka (1959) by papers that cite them, neither read.

"Proper map" has at least three inequivalent meanings in the sources read. S10 fixes the first (assumed; Q10).

- (a) S10. For continuous f it is equivalent to "closed, with compact fibres" `[M-text: Stacks project, Theorem 5.17.5]` `[M-formal: isProperMap_iff_isClosedMap_and_compact_fibers]`. The Stacks project and Mathlib call it Bourbaki's definition; Bourbaki was not read.
- (b) f is continuous and f⁻¹(K) is compact for every compact K. This is strictly weaker. Meaning (a) gives (b), by the equivalence just cited and PL. For an uncountable well-ordered set X, say ω₁, with a point p, the identity from discrete X to X with open sets "those that miss p or have countable complement" satisfies (b) and is not closed `[M-here; example from the nLab page "proper map"]`. With X well-ordered, the proof that every compact subset for the second topology is finite needs no choice principle.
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
- B2 goes through the converse: (1) for any space Z, the projection Z × (X × Y) → Z is the re-bracketing bijection onto (Z × X) × Y, which carries closed sets onto closed sets (A.7 step 1; that it is a homeomorphism is not used), followed by the projections to Z × X and to Z; (2) both projections are closed by B0, with fibres Y and X; (3) so Z × (X × Y) → Z is closed for every Z; (4) by S9, X × Y is compact. The proof of S9 turns a cover with no finite subcover into a test space T, the set Y with one point added, and a closed subset of T × Y whose projection is not closed.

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
| B1 | a closed map with compact fibres pulls compact sets back to compact sets | as A, and closed set, closed map, compact subset, image and preimage | S8 (B0), PL, compactness of slices | none; complements, in PL (A.6 step 2) | space form; also K × Y for compact K ⊆ X |
| B2 | compactness is closedness of all projections, and closed maps compose | as A without continuous map, and closed set, closed map, closure, the axioms of a topology (for the test space), a product of three spaces | S8 for arbitrary base spaces, twice; S9; the re-bracketing bijection is a closed map (A.7 step 1) | none; S9 by contradiction | space form only |
| C | every ultrafilter converges; convergence in a product is coordinatewise | filter, ultrafilter, image of a filter, convergence of a filter; product topology; compact space by covers | C1, C2, C3, C4 | ultrafilter lemma (in C3); C2 and C3 by contradiction | space form; the subset form by the same steps `[M-formal: IsCompact.prod]` |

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
| A, B1 | holds | holds classically, by Proposition 2.3, which passes through complements; A takes none (Q151) | holds | nearly | one idea, two packagings |
| A, B2 | fails: S9 has no counterpart in A | fails: S9, re-bracketing | fails: B0 is used twice, over arbitrary bases | fails: B2 composes | one key lemma, two architectures |
| A, C | fails | fails: ultrafilter lemma | fails: C is symmetric in X and Y | fails: C needs no induction on the theorem | different |

For A against B1, read PL with f = π_X and K = X. Covering the fibre by finitely many members with union W is steps 1 and 2 of A. The set V = X ∖ π_X((X × Y) ∖ W) is F(W) in the notation of section 2.3, the largest set U with U × Y ⊆ W. That it is open is B0, which is S6 by Proposition 2.3. So this is step 3 of A, with "the largest tube" for "some tube". The rest of PL is steps 4 to 6 of A `[M-here]`.

Three cautions. The tests are this session's own, and field D was not surveyed. The verdict "B1 is A step for step" rests on one author's translation, re-checked once by one designer (D1) and re-derived here; the critic's list of checked arguments does not name it. And read strictly, test 3 separates A from its own variant A′ (the compactness of Y twice for each point, against once), so the tests do not say what a variant is `[I]` (Q12, Q13).

### 2.5 From two factors to n

The n-fold product is the set of n-tuples; a subset is open if around each of its points it contains a box U₁ × ⋯ × Uₙ of open sets. Let P(n) say that every product of n compact spaces is compact.

- P(0): the product is a one-point space, and a cover of it has the whole space as a member.
- P(n−1) ⇒ P(n) for n ≥ 1: X′ = X₁ × ⋯ × Xₙ₋₁ is compact by P(n−1); X′ × Xₙ is compact by S4; the map φ : X′ × Xₙ → X₁ × ⋯ × Xₙ that appends the last coordinate is continuous and onto; a continuous image of a compact space is compact.

So the induction needs four things `[M-here]`: the n-fold product defined, including n = 0; the map φ, for which a continuous surjection is enough (φ is a homeomorphism, and that is not used); "a continuous image of a compact space is compact"; and S4 for arbitrary compact spaces, since X′ is not one of the given factors. The case n = 1 is the step from P(0), with S4 applied to a one-point space and X₁. If the finite product is defined instead as an iterated product of two, S5 needs no φ, and φ returns when ℝⁿ, a set of n-tuples, is to be a product (Q150).

Proof C needs no induction on the theorem: take the images of the ultrafilter under the n projections, take n limits, and use that a box is an intersection of n preimages `[M-here]`. The induction on n moves into two standard facts: picking the n limits, one in each factor, which ZF allows by induction on n with no choice principle; and the closure of a filter under intersections of n sets. A and B1 reach n factors only by repetition. B2 moves the induction into "a composite of n closed maps is closed", with re-bracketing maps still needed.

### 2.6 What the pinned Mathlib holds

Paths are under `Mathlib/Topology/`; numbers are lines at the pinned commit; after its first mention a file is named by its last component. Each row was confirmed by opening the file `[M-formal: the declaration named in the row]`.

| Taught statement | Mathlib declaration | Relation | How Mathlib proves it |
|---|---|---|---|
| Compact, by open covers (definition) | `IsCompact`, `CompactSpace` (`Defs/Filter.lean` 294, 301) | different notion: every proper filter containing s has a cluster point in s; a property of a subset of an ambient space | it is a definition |
| The same, as a theorem | `isCompact_iff_finite_subcover` (`Compactness/Compact.lean` 387) | same as the cover definition of a compact subset; the index type lies in the universe of X | ⇒ `IsCompact.elim_finite_subcover` (208), from `elim_directed_cover` (188), from `induction_on`; ⇐ `isCompact_of_finite_subcover` (359), by contraposition with `choose`. No ultrafilter is named |
| Product topology, by open rectangles (definition) | `instTopologicalSpaceProd` (`Constructions/SumProd.lean` 51) | different notion: the infimum of the topologies induced by the two projections | it is a definition; the description by rectangles is the theorem `isOpen_prod_iff` (445) |
| Compact ⇔ every ultrafilter converges (C2 with C3) | `isCompact_iff_ultrafilter_le_nhds` (137) | same, in subset form | by `Filter.forall_neBot_le_iff`, which rests on the ultrafilter lemma `Ultrafilter.exists_le`. Those two are in `Mathlib/Order/Filter/Ultrafilter/Defs.lean` (293, 357) |
| S4, subset form | `IsCompact.prod` (1073) | same | proof C in nine source lines holding eight tactic calls: rewrite by `isCompact_iff_ultrafilter_le_nhds'`, map the ultrafilter along both projections, finish with `nhds_prod_eq` and `le_inf` |
| S4, space form | unnamed instance `CompactSpace (X × Y)` (1098) | same | `isCompact_univ.prod isCompact_univ` |
| S5 | no induction from two factors. `isCompact_pi_infinite` (1163), `isCompact_univ_pi` (1174), `Pi.compactSpace` (1177) | stronger: the product theorem for an arbitrary index type; the product is a space of functions, not of tuples | proof C with one image per coordinate and `choose` to pick the limits |
| S6 | no declaration of this shape. Nearest: `IsCompact.eventually_forall_of_forall_eventually` (461) | different formulation ("for all x near x₀"), from which S6 follows | from `IsCompact.prod_nhdsSet_eq_biSup` (417), which rests on `induction_on` |
| S7 | `generalized_tube_lemma` (748) | same as S7; stronger than S6 | `IsCompact.nhdsSet_prod_eq` (707), from `nhdsSet_prod_eq_biSup` (412), from `mem_nhdsSet_prod_of_forall` (402), from `induction_on`. No finite subcover appears and no ultrafilter is named |
| S8 | `isClosedMap_fst_of_compactSpace` (`Maps/Proper/Basic.lean` 332), `isClosedMap_snd_of_compactSpace` (337) | same | a proper map is closed; `isProperMap_fst_of_compactSpace` (322) is a homeomorphism composed with `isProperMap_id.prodMap (isProperMap_const ())`; `IsProperMap.prodMap` (162) is proof C for maps. Not derived from the tube lemma. A relation form of S8, `IsClosed.relPreimage_of_isCompact` (`UniformSpace/Compact.lean` 199), is derived from the "near x₀" form of the tube lemma |
| S9 | no single declaration. `isProperMap_iff_universally_closed` (`Maps/Proper/UniversallyClosed.lean` 98) with `isProperMap_const_iff` (`Basic.lean` 306) | different formulation: stated for maps, needs a bridge, and test spaces lie in the universe of the space whose compactness is concluded (Y in S9) | one test space, the ultrafilters on that space (`isProperMap_iff_isClosedMap_ultrafilter`, 70), and the closure of the set of pairs (y, principal ultrafilter at y) |
| PL | `IsProperMap.isCompact_preimage` (`Basic.lean` 210) | weaker: its hypothesis `IsProperMap` includes continuity | ultrafilters, through `isCompact_iff_ultrafilter_le_nhds` |
| Proper map, meaning (a) | `IsProperMap` (`Basic.lean` 77); `isProperMap_iff_isClosedMap_and_compact_fibers` (225); `isProperMap_iff_universally_closed` | the definition is a fourth, equivalent formulation: continuous, and every cluster point of the image of a filter is the image of a cluster point. Meaning (b) is proved equivalent only for a Hausdorff, compactly coherent codomain: `isProperMap_iff_isCompact_preimage` (`Maps/Proper/CompactlyGenerated.lean` 29) | (225): ⇒ by `isCompact_preimage`; ⇐ by filters and closures, with no ultrafilter named |
| The technique as a checklist: a property that holds of ∅, passes to subsets, survives the union of two sets and holds near each point of a compact set holds of the set | `IsCompact.induction_on` (`Compact.lean` 77) | no taught statement matches it; it is equivalent to compactness `[M-here]` | from the filter definition: `Filter.comk`, then `compl_mem_sets_of_nhdsWithin` (65) and `compl_mem_sets` (57) |
| The technique in its plainest form: a neighbourhood given at each point of a compact set; finitely many of them cover | `IsCompact.elim_nhds_subcover` (237) | same | from `elim_finite_subcover` applied to interiors, through two intermediate lemmas |

Three things follow. Mathlib's order is the reverse of a textbook's: the filter definition, then `induction_on`, then finite subcovers. None of A, B1 and B2 is in the pinned Mathlib as a proof of the product theorem: a search of the pinned tree by the session's gatherer, repeated in part here, finds one theorem and one instance, and the instance is a corollary of the theorem; a proof under an unrelated name would escape the search. And Mathlib reaches S8, as stated here, by the argument of proof C, not by tubes.

### 2.7 What the retired nodes claimed, set against this

The retired node for the theorem offered two routes, the tube lemma and universal closedness, and one anchor, `IsCompact.prod`, which Mathlib proves by neither. The retired tube-lemma node stated S6 and was anchored to `generalized_tube_lemma`, which is S7: a stronger statement, proved with no finite subcover in sight. The lesson note of the third node said that proving the projection closed "is a tube-lemma argument in disguise", and that "what the nPOV buys is the packaging". The first claim is right for B0, by Proposition 2.3, and so for B1 and B2, which both prove their projections closed by B0. The second depends on which formulation of meaning (a) is the definition (Q10). With S10's formulation, universal closedness, the theorem node's second route ("a composite of proper maps") is B2 with the factors exchanged, whose last step is S9, which the third node asked the learner only to state. With "closed, with compact fibres", it is B1 with the factors exchanged, the composite step being PL. Last, the 27 November record called the Lebesgue number lemma and uniform continuity the second and third contexts of the technique in the tube lemma; the retired nodes prove uniform continuity "by contradiction with subsequences", and they meet the Lebesgue number lemma only inside a proof that starts from sequential compactness, where a finite subcover is the thing to be proved `[I]`.

## 3. The attempted design, end to end

This section carries one cut of the library, and one learner, from the library's record to a lesson, to practice, to measurement and to review. It answers the list in the ticket for this report (issue 11 of the project's issue tracker, "First case study: a finite product of compact spaces is compact"), which asks for "the statements, proofs, techniques and examples involved; how they connect; what a learner must know to read each; the explanations, worked examples and exercise types; and how understanding of the theorem and of its techniques would be measured", and for the hard cases to be faced directly, "including how to teach related techniques in separate units without rabbit holes or infinite regress". The answers come in this order:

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

**What the design does not cover.** "End to end" here means along one chain: one cut, one learner, one lesson, one sitting. A completeness critic listed seventeen parts of a whole design that no designer wrote. This report wrote naive versions of three: the lesson for the n-factor theorem (3.4), a descent from a target through the library (3.8), and the single chain itself. Fourteen remain unwritten, and the decisions they hide are not in section 5 unless some other part of the design met them:

- a lesson for a definition, and for an example as a unit, beyond the sketches in 3.4;
- explanations of how one would come to find the theorem, and of what it is for;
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
| thm-closed-projection | theorem + proof | For compact Y, every projection X × Y → X is closed. | def-compact, def-product-2, def-closed-map. Folded proof: thm-tube, then thm-tube-iff-closed-projection (A.1 with Proposition 2.3); not B0 of Appendix A (A.5), which cites no theorem |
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
| pf-closed-box-sequences | proof | Bolzano–Weierstrass, then the metric equivalence; does not pass through the theorem for compactness. Its background may hide thm-seq-product-2: proved coordinate by coordinate, Bolzano–Weierstrass in ℝⁿ applies it n − 1 times; proved by bisection, it applies no product theorem. Background has no units, so which proof it has is not fixed (R4). | cites def-sequentially-compact; background: the Bolzano–Weierstrass theorem in ℝⁿ; outside the cut: "in a metric space, compact and sequentially compact agree" |
| tq-local-to-uniform | technique | Local to uniform by a finite subcover: finitely many local witnesses, combined. | def-compact; background: the order of quantifiers |
| tq-sequence-contradiction | technique | Suppose no uniform witness; extract a convergent subsequence of counterexamples; contradict at the limit. | def-sequentially-compact; background: sequences in metric spaces |
| ex-unit-square | example | The square [0, 1] × [0, 1] in ℝ². | background: ℝ² (the object only; each use in 3.2 has its own needs) |
| ex-hyperbola | example | The hyperbola xy = 1, a closed subset of ℝ × ℝ. | def-product-2; background: ℝ, continuity of multiplication |
| ex-sorgenfrey-line | example | The Sorgenfrey line: ℝ with the intervals [a, b) as a basis. | def-topological-space; background: ℝ |
| ex-cantor-cube | example | {0, 1}^𝒫(ℕ): the product of continuum many two-point discrete spaces. | outside the cut: the product topology for infinitely many factors |
| ex-finite-times-compact | example | F × K with F finite discrete and K compact (a family). | def-compact, def-product-2 |
| claim-lindelof-product | refuted claim (assumed; Q07) | False: "the product of two Lindelöf spaces is Lindelöf". | def-product-2; outside the cut: the Lindelöf property |
| claim-compact-sequentially-compact | refuted claim (assumed; Q07) | False: "every compact space is sequentially compact". | def-compact, def-sequentially-compact |

The cut has 46 units. Their mathematics is from the gathering notes, each proof checked by its one author [M-here]; the completeness critic re-checked the bridge, the preimage lemma, the converse and the ultrafilter equivalence [M-here, second agent]. The lists of needs were rebuilt here from those proofs, for the three proofs of thm-closed-box from outlines, and checked by no second agent (Q125). The pinned Mathlib states the subset form and proves it as in proof C [M-formal: IsCompact.prod].

**Background the cut does not hold.** Beneath the cut lies a layer with no units (assumed; Q05): logic; sets, functions and the identities for rectangles; finite sets and induction; the real numbers; real sequences; metric spaces, ℝⁿ among them; and, for this learner, sequential compactness of metric spaces and the Bolzano–Weierstrass theorem in ℝⁿ. Proofs cite it in words, so nothing in it can be checked, taught or recorded. Four of its notions are metric cases of units in the cut, and nothing says what the special case gives towards the general one (Q115). Eight further needs are units a library would hold and this cut does not (Q153).

**Where the cut failed.**

- *The rule and its breaches.* Designer D1 applied it and reached 83 units. This cut reaches 46 by folding, and a fold hides or invents a need: with def-compact one unit, the table cannot show that B1 alone needs compact subsets; with thm-rebracketing one unit, B2 seems to need def-product-n; with the proof through thm-tube folded into thm-closed-projection, B1 and B2 seem to need thm-tube (Q04, Q06). B2 also inherits def-continuous-map, because the shift of brackets is stated as a homeomorphism, in thm-rebracketing and in def-closed-map's second consequence, where B2 uses only that it maps closed sets onto closed sets (Q152).
- *Boundaries follow the proofs chosen.* thm-slice-continuous is a unit because proof A takes the slice by continuity; written through a homeomorphism of {x} × Y with Y, the unit would be another lemma (Q11).
- *Four counts.* 83, 40, 38 and 40 differ because a lemma and its proof are two units for D1 and one for D2; because the floor of general topology is inside D2's cut, outside D5's and absent from D3's; and because proofs, neighbours and techniques (five, one, seven and three units) were admitted by eye (Q122, Q18).
- *Boundary by eye (Q110).* The lower edge sits where this learner's holdings end; another learner would move it.
- *Cycles (Q111).* The bridge gives thm-closed-projection from thm-tube and the reverse; thm-closed-box is stored as a special case of thm-heine-borel, whose folded proof cites thm-closed-box. Nothing says which derivations count.
- *Generality (Q115).* The learner holds open sets, continuity, products and sequential compactness for metric spaces; the cut holds each once, for all spaces.
- *Kinds.* A false statement (Q07) and a logical principle (Q09) fitted H4's kinds only through a choice H4 does not make (a negated theorem; a theorem whose dependence on choice is recorded), or needed a kind of their own; the run gave each a kind (R5, R7). A theorem with one hypothesis dropped got no unit.
- *Examples (Q08).* ex-unit-square needs nothing as a set and "[0, 1] is compact" as an instance of thm-product-2; ex-cantor-cube cannot be read inside the cut.
- *"Proper" (Q10).* No unit cites def-proper-map: B2 is stored without the word. With it, the argument is B2 under the ruling used, B1 with the factors exchanged under "closed with compact fibres", and circular under "preimages of compact sets are compact".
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
| pf-product-2-b2 | tells apart | pf-product-2-a | One shared lemma, up to the bridge; B2's own steps handle no cover of X × Y; the proof of thm-converse-km, which B2 cites, turns one into the test space. |
| pf-product-2-c | cites | thm-compact-iff-ultrafilters | "Only if" for X and for Y; "if" for X × Y, the one use of prin-ultrafilter-lemma. |
| pf-product-2-c | tells apart | pf-product-2-a | No step translates; C treats X and Y alike and assumes a principle the theorem does not need. |
| thm-tube | same statement by a bridge (assumed; Q34) | thm-closed-projection | thm-tube-iff-closed-projection, applied to each X: complements only, no compactness. |
| thm-product-2 | special case of (assumed; Q34) | thm-product-n | n = 2, reading ordered pairs as 2-tuples. |
| pf-product-n-induction | cites | thm-product-2 | Applied to X₁ × ⋯ × Xₙ₋₁ and Xₙ, so it needs the theorem for arbitrary compact spaces. |
| pf-product-n-induction | cites | thm-rebracketing | Uses only that the map adding a factor is continuous and onto. |
| pf-closed-box-product | cites | thm-product-n | Second step: the product of the n subspaces [aᵢ, bᵢ] is compact. |
| pf-closed-box-sequences | proves | thm-closed-box | Cites neither product theorem for compactness: the box is sequentially compact, hence compact as a metric space. Its background, Bolzano–Weierstrass in ℝⁿ, applies thm-seq-product-2 n − 1 times to closed intervals if proved coordinate by coordinate, and no product theorem if proved by bisection; which proof it has is not fixed (R4). |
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
| pf-product-2-b1 | — | def-continuous-map, def-closed-map, thm-slice-continuous, thm-continuous-image, thm-preimage, thm-closed-projection and, through its folded proof, thm-tube and thm-tube-iff-closed-projection | none; complements, through thm-preimage and the bridge |
| pf-product-2-b2 | — | def-closed-map, thm-closed-projection (with thm-tube and thm-tube-iff-closed-projection), thm-converse-km (its proof pf-converse-km adds nothing), thm-rebracketing; def-product-n, only because that unit states two facts; def-continuous-map, only because the shift of brackets is stated as a homeomorphism (in thm-rebracketing and in def-closed-map's second consequence), where A.7 uses an open bijection | none; by contradiction, through thm-converse-km; complements, through the bridge |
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
| pf-closed-box-sequences | — | def-sequentially-compact; background: the Bolzano–Weierstrass theorem in ℝⁿ, which applies thm-seq-product-2 n − 1 times if proved coordinate by coordinate, none if proved by bisection; outside the cut: "in a metric space, compact and sequentially compact agree" | not examined in the notes |

Two folds set the lists of B1 and B2 (Q04, Q06). The cut stores thm-closed-projection with the proof through thm-tube and the bridge; Appendix A proves it directly (B0, A.5), and its B1 and B2 cite B0, so with B0 folded neither list holds thm-tube or the bridge. And thm-rebracketing brings def-product-n into B2's list; the shift of brackets, stated as a homeomorphism there and in def-closed-map's second consequence, brings def-continuous-map. Counting definitions and theorems, not the proofs of cited theorems: A needs 3 and C 4; B1 and B2 need 8 each as the cut folds them, and 6 each with B0; with B0, and the shift of brackets a unit of its own that states only that it carries closed sets onto closed sets (so that B2 cites def-closed-map only for composites), B2 needs 4: def-closed-map, thm-closed-projection, thm-converse-km and that unit. Which of B1 and B2 needs less turns on the folds.

The rows for the three proofs of thm-closed-box, and the folded proof of thm-heine-borel, were rebuilt from outlines in the gathering notes: Appendix A prints none of them, and no second agent checked them. The descent of 3.8 and the routes, necessity and build order of 3.9 rest on these rows.

The table bears out H5 on this cut: the five proofs of thm-product-2 have five different lists, and the three proofs of thm-closed-box share no unit beyond its statement, though all three rest on the completeness of ℝ, which has no unit in the cut (R4). It empties the second clause of H15: pf-product-2-a-inline needs nothing beyond the statement, and so does a proof by contradiction through a "bad point", reconstructed in the notes, found in no source read, and outside the cut. So the theorem unlocks the moment its statement can be read (Q44). "Must know" was taken as in R13: every definition listed is held and every theorem listed has a proof within reach; techniques and principles are not counted (assumed; Q37). The principle prin-ultrafilter-lemma cannot be proved in ZF and is strictly weaker than the axiom of choice [M-text: Herrlich 1997]; the consistency proofs were not read.

### The learner and the assumptions of the run

One learner is carried through the report: designer D2's learner (b), who has come up through analysis. Two snapshots are fixed, since no designer's record covers both; they are fixtures of the run, not design choices.

- **At entry.** Taken as held, with no entries because background has no units: logic, sets, induction, the real numbers, real sequences, metric spaces (open sets, continuity by preimages, the product metric) and the Bolzano–Weierstrass theorem in ℝⁿ. Held in metric form only: def-sequentially-compact and the metric cases of def-topological-space, def-continuous-map and def-product-2 (Q115). No evidence on any other unit. thm-seq-product-2 is within reach for metric spaces and unproved.
- **Missing between this learner and the theorem.** To read the statement: def-topological-space, def-product-2, def-compact. For the first proof (R17), by R13: also def-continuous-map; thm-slice-continuous and thm-tube need only a proof within reach. The run has thm-slice-continuous held beforehand, which is the snapshot's choice and not the rule's; thm-tube and pf-tube are met inside the lesson.
- **On the day of the first lesson.** The four definitions and thm-slice-continuous have the status "held" (R19) for stating and using them, from work four to nine days old (designer D2's sitting starts so). One holding is imported from designer D6's nearby learner and absent from D2's record: "[0, 1] is compact", outside the cut, without which ex-unit-square is no instance of the theorem (assumed; Q05, Q153). No other unit has evidence; nothing is on trust.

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
- R21. The technique goes by its working name, "local to uniform by a finite subcover", with the four slots of the table below (assumed; Q30, Q124, Q162).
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
| The two-projections attempt (not obvious) | Keep finitely many members of 𝒲 whose projections cover X, and likewise for Y. In the unit square, [0, 2/3) × [0, 2/3) and (1/3, 1] × (1/3, 1] pass and miss (1/10, 9/10). A check follows: an argument that remains valid with "countable" for "finite" would prove claim-lindelof-product, which is false; a proof has a line where finiteness is spent. | a failed argument and a check | thm-product-2 |

Each explanation of why the theorem is true is the idea of one proof; none explains the theorem apart from a proof (Q58) `[I]`. Two tell one proof, and two are a proof's whole text. For P5 three things follow. "Attached to units" fails: the witness explanation belongs to a connection, and a worked example to a pair of a proof and an example (Q61). Each explanation needs at least what its proof needs, so choosing one is not apart from choosing a proof (Q59). Under R9 the picture is attached to pf-product-2-a-inline, so for pf-product-2-a, which this learner reads (R17), the explanation rule finds nothing; to serve both variants the picture would attach to the idea, which is not a unit (Q17, Q64).

**The lesson for the run's learner.** The designer's lesson rule (L0 to L8, appendix material) was run by hand for this learner on the day of the first lesson.

| step | what the learner meets | chosen by | guess |
|---|---|---|---|
| 1 | The statement of thm-product-2 | L1: the statement is readable and pf-product-2-a is within reach | rests on R13 (Q37) |
| 2 | The slice attempt, set as a task: "find the gap". It ends on the question that thm-tube answers | L4: a piece linked to the chosen proof, here through thm-tube, goes before the explanation | guess: before the proof, and as a task (Q56) |
| 3 | The picture, with its figure | L3 finds nothing linked to pf-product-2-a; the picture is taken across the "variant of" connection | guess (Q64, Q17); that it precedes the proof (Q140) |
| 4 | thm-tube, then pf-tube | no rule; R17 | guess: inside this lesson, and before the proof that cites it (Q44, Q112, Q139, Q140) |
| 5 | pf-product-2-a in full | R17, against L2 | guess (Q44) |
| 6 | The worked example on ex-unit-square, then its faded stages | L5 | guess: a proof read minutes before counts as held (Q154); the order of fading (Q74). The last two stages are self-compared, so the profile ends at "seen once" for the proof (R18, R19) |
| 7 | pf-tube run on ex-hyperbola | L6: one failure of something the proof uses | guess: one failure, and this one (Q134) |
| 8 | ex-finite-times-compact, as K × F: the tube is an intersection over the points of F | L6: one instance in which the key step is visible | guess: this is the "illuminates" connection that 3.2 could not record (Q35) |
| 9 | The technique named, with its four slots; the witness explanation, now in reach | R12, R21; L7 | guess: named after two contexts (Q26); reach recomputed inside the lesson (Q154) |
| 10 | A closing list: the two-projections attempt; "subsequences do not prove this theorem: false, witness beyond reach"; the titles of the two other explanations, with what is missing | L7; R15, R16; the line on subsequences by no rule | guess: what is listed, and when neighbours are met (Q40, Q43, Q114) |

L2 alone chooses pf-product-2-a-inline, which adds nothing to the statement's needs; R17 overrides it (assumed; Q44). That moves the seam and does not remove it: with the inline variant the worked example and the hyperbola piece need a proof and a lemma the lesson never supplies, and with pf-product-2-a the picture and the witness explanation tell the other variant (Q64, Q124). The order leans on two claims, that a failed attempt before a proof helps and that a worked example with fading helps `[assumed; source located, abstract only and read in part; studied mostly school pupils on school concepts, and pupils and undergraduates on short procedures; field A]`; those studies had learners invent methods before instruction, not find a gap in a shown argument, and compared fading with example–problem pairs, with gains in near transfer only.

**The worked example, its fading and the counterexample.** The worked example runs pf-product-2-a on an infinite cover 𝒲 of ex-unit-square: for each c with 0 < c ≤ 1, a lower and an upper rectangle with bases around c, G_c and J_c, and one strip M along the edge x = 0 (exact sets in the appendix material). The run produces a tube base U_x for each slice, four points whose tubes with M cover the square, so nine members of 𝒲. Without the point 0 and M no finite part covers: the compactness of X at work. The critic checked the designer's numbers, recomputed here in exact arithmetic `[M-here, second agent]`.

The faded sequence has five stages, as designer D6 wrote them; the first two use the strip [0, 1/20) × [0, 1] where this cover has M. They are not printed here and were not re-checked. Three give less each time (the last two steps removed; three bands and no steps; discs for rectangles) and, by the designer's account, can be checked by rule, the first by interval arithmetic. Two ask for the general proof and, under R18, can only be compared with the stored one (Q74).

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
- *No worked example for B2 or C (Q61).* pf-product-2-b2's own steps handle no cover (one is handled only inside pf-converse-km); pf-product-2-c ends by contradiction through prin-ultrafilter-lemma. Neither computes a finite subcover, and no substitute was written.
- *Pieces do not compose (Q124).* The designer wrote "blobs", "choice", "merge" and "shadow" (in two senses) where the run has 𝒲, witness, combine step and pushforward, and two pieces follow the variant the lesson does not use. This section had to rename three sets.
- *Concrete and abstract (Q55).* The designer assumed concrete first for a learner going up `[assumed; source located, abstract only to read in part; studied children on equivalence problems and undergraduates on a three-element group; fields O, A]`, where the studies read conflict; the rule gives that learner the general proof first, and a worked example cannot precede a proof it needs. Nor does the square need the idea: two proofs in the cut reach boxes without it.
- *Unasked on the page (Q57).* H3 wants technique links shown unasked and H19 a quiet page; the design put links and limits behind closed lines, which may not count as shown.
- *Prose no machine can check (Q63).* A limit can be checked; a gloss cannot. One arose unsourced in passing: that proofs A and C spend finiteness alike.

### 3.5 Exercises and practice

Designer D3 wrote thirty-eight items, then sorted them into twenty-five forms in four tiers, by what it takes to check an answer. Twelve are printed in the appendix of sample items (item 8 only as a description), numbered 1 to 12 and re-cut to the units of 3.1, their keys re-derived here by one agent and again at reconciliation [M-here]. Five forms have no item.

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

**What is recorded.** For each attempt: item and variant; kind of sitting; cues (units named in the stem or opened earlier, hints taken); whether item, family and statement are met for the first time; the learner's prediction; the raw answer, kept so that entries can be recomputed when a unit is split; the method of check; a verdict for each option or criterion; the time taken, stored and unused (Q91). An entry belongs to a target (a unit or a connection) in one facet (R19). D3's facets (assumed; Q142, and Q79 for the grain):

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

**Evidence of connections.** Three levels were set (assumed; Q142, Q33): recognise, carry out when told, use unprompted. For the bridge between thm-tube and thm-closed-projection the first has matching items (one object refutes both statements once compactness is dropped) and the second has item 11. An item meant for the third (enter a closed set whose projection is not closed, beside an open set with no tube) proved to be cued. The best candidate left is judged: for Y compact and f : X → Y with closed graph, prove f continuous. Either statement gives a proof [M-here, critic-checked]; it shows the connection only if the learner writes in the language of the statement their profile lacks, which needs a judge who names the route and a learner caught holding one end. For pf-product-2-b1 as a variant of pf-product-2-a there is one matching item. Recognition and translation on request can be measured; seeing unprompted could not (Q32).

**Stated confidence (H22).** D3 took confidence to be the estimated chance of success today on an item from a stated reference class (same target and facet, not met before, no cue), truthful if entries stated near a value succeed at about that rate (Q77). A statement completed exactly from menus earns near-certainty about choosing from menus; beside the unit's name it is untrue. For a proof passed by a judge the estimate turns on how often the judge passes a flawed proof, which no study found measures for learners' proofs (8.5), and on a prior nobody can defend. For unprompted selection the class is small and each member is spent once, so the estimate never sharpens. Calibration, moreover, tests the profile against Archē's own next item: nothing outside can show it false (Q108). And it needs data pooled over learners who are few for each entry, which may never exist (Q109). The run shows words (R20): honest, and uncheckable.

**Review against un-learning.** For a proof meant to be rebuilt, not recited, D3's test is an outline with one step expanded, no time limit; D2 protects the ability to regenerate it within a set time, after one unaided reproduction (Q82, Q83). R18 can score neither. On supply, reviewing every target at widening gaps for a decade asked for roughly ten times as many events as D3 found distinct items for, on assumed figures, if a review may not repeat an item, as D3 assumed (Q163). Review must then come from later work that uses the units; whether using a theorem keeps its proof is unknown (Q78); the design's source is Math Academy's account of implicit repetition [assumed; source located, read in part; studied no one: the maker's testimony on mostly procedural mathematics, with no evaluation; fields L, F].

**Judging a typed proof.** Three samples answer item 9.

| sample | the text, in short | what the run can do (R18) | what breaks |
|---|---|---|---|
| α: correct | The slice is compact as a continuous image of Y; finitely many members cover it; thm-tube gives U_x; "do this for every x"; X is compact; assemble | The learner ticks the five criteria. Entry: produce, seen once | Nothing checks the ticks. The first step cites thm-continuous-image, which the stored proof does not, so which stored proof is this (Q97)? "For every x" picks infinitely many sets; R23 lets it pass, on no stated norm (Q116) |
| β: correct, proves less | Takes metrics on X and Y and the maximum metric on X × Y; extracts twice; returns to compactness. Every line is true for metric spaces | A rule on words ("metric", "subsequence") queues item 2. Entry from the text: none | The criteria describe proof A, so a valid proof in another form matches none (Q94). Nothing says what a proof of a narrower claim writes (Q89). Item 2 is unscored where it matters (R16) |
| γ: one error | As α to the slice; open U_y × V_y ⊆ W_x around each (x, y); U_x = ⋂ U_y over all y ∈ Y; U_x × Y ⊆ W_x, which is true; "the U_x cover X and X is compact, so finitely many cover X" | The learner believes a tube was built and ticks as for α. If they tag their own steps truly, a rule sees the compactness of Y used for the slice only and queues item 4 | U_x need not be open: for X = Y = [0, 1] and 𝒲 = {X × Y}, taking U_y = (x − 1/n, x + 1/n) ∩ X when y = 1/n and U_y = X otherwise gives U_x = {x} [M-here; re-derived at reconciliation]. Every sentence before the last is true. The net rests on self-tagging [I] |

Under R18 the verdict is always "unjudged". D3's design called a live judge: two passes that must agree with each other and with the criteria, otherwise "unjudged", with rule-checked follow-ups writing the entry. That breaks P3 in an ordinary sitting (Q93), leaves a correct proof in an unforeseen form unrecognised (Q94) and gives the learner no recourse (Q126). No norm says which omissions are gaps (Q116). Recognising a technique fares no better: of designer D4's three typed proofs of the statement of item 10, the one that stops at "by the usual compactness argument" holds every cue phrase of the complete one (Q95, Q28). The one reliable judge today, a proof assistant, needs learners who write Lean (Q127).

**The entrance examination and P2.** D3's script for this cluster (a self-report, four rule-checked items, one judged proof) reaches few entries, nearly all at the level of recognition; on assumed figures a whole library leaves far less time for a cluster, so most entries must be inferred along connections by rules nobody has measured (Q85). Under P2 an entry left open stays open until ordinary work touches it, which for a learner who knows the cluster may be never. A probe chosen to fill it is an examination by another name (Q78).

**Where it failed.**

- *No judge, so no "held" (Q93).* Under R18 every typed proof is unjudged, and under R19 "produce" stays at "seen once" for ever: the facet that H1's first sense and H20 name is the one the run cannot fill.
- *α and γ leave the same record;* β leaves none.
- *The rule for "held" (Q79).* Nothing supports "two". "Independent" is undefined inside a family of variants. "Uncued" has no meaning for an item that displays the proof, and after a lesson that names its units no success is uncued (Q86).
- *Words missing.* No status says "shown" (Q144) and none holds a false belief (Q119). Refuted claims, the principle and the ten folded units have no facet list (Q142 names four kinds only; Q07, Q09); D3 and D4 list different facets for a technique (Q142).
- *Nothing outside.* The profile is tested only against Archē's own items (Q108), on pooled data that may never exist (Q109).
- *Blame and fading.* A failed item with several targets has no rule for which entry falls (Q87); "stale" has no rate (Q84); "forgotten" has no test R18 can score (Q82).

### 3.7 The technique as a unit of its own, and the regress

This section runs designer D4's technique unit on the cut of 3.1.

**The unit as designed.** The working name is "local to uniform by a finite subcover" (invented; R21). The cue: one object is wanted at every point of a compact set, and each point has one that serves on an open set around it. Its slots, in the run's words, are property, witness at each point, combine step and default (the designer wrote six). The outline takes all open sets that carry a witness, so that nothing is chosen, then a finite subcover, then combines. A table shows why infinitely many witnesses cannot be merged. Four failures and five relatives follow. The cut's must-know list is def-compact and the order of quantifiers. The designer put an instance first, assuming the schema cannot be read cold `[assumed; source located, abstract only to read in part; studied children on equivalence problems and undergraduates on a three-element group; fields O, A]`, where the studies read conflict.

**Four formulations, and the technique as a theorem.** The gatherer proved three forms equivalent to one another and to compactness `[M-here, one agent]`: local to finite; with a combine step (the unit's body); a checklist (a property of subsets that holds of ∅, passes to subsets and to unions of two, and holds near each point, holds of the compact set). It also wrote out a translation to a fourth, filter form, a tube lemma whose second factor carries any filter, and asked for a second reader; none checked it. The first and third are declarations of the pinned Mathlib `[M-formal: IsCompact.elim_nhds_subcover; IsCompact.induction_on]`, and so is the filter form `[M-formal: IsCompact.mem_nhdsSet_prod_of_forall]`, a formulation of the technique only through that unchecked translation. Mathlib calls the checklist an induction principle, and picks among the three by no evident rule: it proves K·V ⊆ U in a topological group, an instance of the tube lemma, by the checklist `[M-formal: compact_open_separated_mul_right]`. That the tube lemma for filters is the technique's general form is one agent's inference, carried at second hand and unproved here `[M-unverified]`; designer D1 hung a typed connection on it.

So the technique is also a statement, against P5's one kind per unit (Q19). D4 counts citing `IsCompact.induction_on` as using it and citing the tube lemma as not; D5 names two other declarations as its formal counterparts. H5 gives a theorem many proofs but a technique no slot for formulations (Q20); the designer made them sections of one unit.

**Introducing proofs, and "where else" (H3).** The designer's first meeting was "a locally bounded function on a compact space is bounded", the smallest full instance. The cut holds no unit for it; the run meets the technique in pf-tube and pf-product-2-a and names it at the end of that lesson (R11, R12, R17). Under H14 any proof may be a first meeting, so the designer stored every instance with its slots filled (Q26).

The panel is a function of the proofs held, computed from their tags. Beside pf-product-2-a its contents on the cut are pf-tube and the proof's own last three steps, pf-product-2-a-inline (within reach for this learner) and the folded proof of thm-preimage (one definition away) `[I]`: nothing beyond this theorem and its lemmas. D4 shows such entries by title; the run shows unstudied ones as counts, after the attempt (assumed; Q69). The 27 November record named the Lebesgue number lemma and uniform continuity as further contexts. The retired nodes prove Heine–Cantor "by contradiction with subsequences", and meet the Lebesgue number lemma only inside a proof from sequential compactness, where a finite subcover is what is to be proved `[I]`. So the panel shows no context in analysis, or lists statements with no proof by the technique held (Q24), as D4 did given a reviewed outline and D2 without one. By the designer's tags proof C uses the technique only inside the "only if" half of thm-compact-iff-ultrafilters, and B2 only through thm-closed-projection; R11 tags neither (Q15).

**The regress.** The designer listed the moves made in proofs A, B and C and found thirty-three (fifteen from the note on proofs, eight more from the note on the technique, ten its own; re-checked by the critic). Read so that every move is a technique, proof A alone carries about twenty tags (the designer's count). A rule of five tests decides which move gets a unit.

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

The designer's chain rule: a technique's must-know list holds statements, definitions and techniques earlier in a fixed order without cycles; a relative is a card of at most four lines, never queued; opening it is the learner's act, logged and not followed up; a lesson holds at most one technique unit. Tried on two learners, it stopped the system pulling but not one learner, who went on from card to relative to its relatives; for the other, who lacked sequential compactness, the card was locked, leaving H1's third leg unmet. The order is, in the designer's words, an editorial act; Q111 asks the like for statements, and Q161 for techniques. The cap has no reason, and by the designer's tags pf-product-2-a uses two techniques (Q139).

**The second technique, and moves for definitions and conjectures.** tq-sequence-contradiction supposes no uniform witness, picks a counterexample for each n and contradicts at the limit of a subsequence. "No uniform witness, so a point near which none works" is the contrapositive of the combine-step form, and Mathlib proves the checklist form by it, with a filter for the sequence `[M-formal: IsCompact.induction_on]`. But the sequence technique needs sequential compactness, cannot prove the tube lemma in general spaces and builds no witness. H6 has no test for one technique or two (Q21), and no statement of the cut has a proof by each to show side by side.

For H7 the designer wrote a defining move (read off what the proof used, and name it) and a conjecturing move (change one word, ask what survives). The defining task keys "closed map; compact fibres" for what proof A uses of π_X; but pf-product-2-a cites thm-tube and never uses that π_X is closed, so the key depends on the proof variant and is not mechanically checkable. Both are practised without a judge only by recognition (Q27).

**Recognising the technique in a typed proof (H20).** The designer typed three proofs that a compact set and a disjoint closed set in a metric space lie at positive distance: proof 1 runs every step; proof 2 stops at the finite subcover and ends "by the usual compactness argument"; proof 3 argues by sequences.

| way to recognise | live AI at use | tells proof 2 from proof 1 |
|---|---|---|
| cue phrases matched to tagged library proofs | no | no: proof 2 has every cue of proof 1 |
| a live model fills a fixed tag form | yes, against R18, and against P3 in an ordinary sitting | perhaps; no study of such a gap was found (8.5) |
| the learner picks the technique and names the slots | no | only if the learner names the combine step, which is what proof 2 lacks |
| formal entry, tags read from the lemmas cited | no | the gap fails to check, but the lemma cited does not fix the technique |

The designer let a model propose and the learner confirm; under R18 the model is excluded, and no other way both catches proof 2's gap and names the technique (Q95). The designer accepted a collapsed step only with witness and combine named, and one that is only read is evidence of nothing (Q28). "Leans on" needs free-choice events of unknown frequency (Q29).

**Where it failed.**

- *The boundary.* "A continuous function on a compact space attains its supremum" is an instance for D3, which withdrew it as a decoy, and a problem for another method for D4, which lists attaining a minimum among the sequence technique's relatives. "Decreasing non-empty closed sets in a compact space have a common point" is the technique for D3 and the finite intersection property, a relative, for D4. No source read fixes the boundary (Q21, Q70).
- *Where it is tagged, and when named.* D1 tags two places, D5 four proofs, D4 five places, the run four proofs (R11) (Q25). D4 names it at first meeting, D6 after one earlier proof, D2 and the run after two contexts (Q26).
- *Choosing the property (Q23).* No formulation holds the step that takes thought. For Heine–Cantor, uniform continuity on a set fails the union clause on a general space: x ↦ x² is uniformly continuous on {n : n ≥ 1} and on {n + 1/n : n ≥ 1}, n an integer, and not on their union `[M-here, second agent]`. On a compact space, for continuous f, the clause holds as a consequence of the theorem, so citing it to prove the theorem is circular. A one-sided version passes at the price of a halving `[M-here, one agent]`, and Mathlib states that version, calling it stronger than uniform continuity on the set `[M-formal: IsCompact.uniformContinuousAt_of_continuousAt]`. The designer made it a facet of the technique, practised by withholding the property; nothing records whether the learner can do it.
- *Units the cut lacks.* The unit's introducing proof, most of its failure examples, and all its relatives but one (Q155).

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

*The learner who wants Heine–Borel.* Three statements share the name; the run pinned the cover form (R2; Q50). Designer D6's rule takes the proof on the route to the target: here one that never meets the theorem (Q44). pf-closed-box-subdivision needs def-compact and background; pf-closed-box-product needs nine units more, thm-product-2 and a proof of it among them, and three facts outside the cut. On the cut, with the shortest lists as cost, the cheapest route passes round the theorem, which a planner minimising cost never teaches this learner (Q45, Q106). Nor can the run say whether a route meets the date: it shows no hours (R15), and a date is where P7 cannot hold (Q51, Q46).

*Debts.* D2 recorded three. Under the run's rules the bridge for learner (c) is cited unread with nothing written, the Euclidean topology for (d) lies outside the cut (Q153), and Zorn's lemma is a principle with no debt (R7). H15 keeps trust for computational, notation-heavy results; the run's one candidate is not a unit (Q39).

**From the target down.** *Written for this report, not attacked.* No designer built such study (Q112). Learner (d) opens thm-heine-borel. Its statement needs def-compact, which opens def-topological-space, and ℝⁿ as a metric space, which has no unit: the first gap the descent cannot open (R4, Q05). In its proof, "only if" rests on a fact outside the cut, and "if" cites thm-closed-box and one more outside fact, named only in words (Q153). At thm-closed-box it must choose among three proofs. Through pf-closed-box-subdivision it ends four levels below the target. Through pf-closed-box-product it runs down thm-product-n, pf-product-n-induction, thm-product-2, pf-product-2-a, thm-tube, pf-tube and def-product-2 to def-topological-space, ten levels, with six more units opened beside the chain. It stops being decidable at three places: which proof to descend through (Q44, Q45); whether a gap with no unit stops the descent (Q05); and what is recorded for a proof read above lemmas not yet read (Q112). Under R15 the descent leaves the profile as it found it.

**One sitting.** The run's learner on the day of the first lesson (3.1): the lesson of 3.4, items of 3.5 placed by hand (assumed; Q138), ending in the profile of 3.6 with two overrides logged. Minutes are seed guesses. The first override follows D2's sitting; the second departs from it, as D2's needed hints and units the cut lacks.

| min (seed guess) | the learner | the system shows | checked with no live AI by | written to the profile |
|---|---|---|---|---|
| 0–5 | Enters U ∋ 0, V ∋ 1 with U × V ⊆ {x < y}; names a point missed by three members of a cover | The plan: two recalls, the lesson on thm-product-2, items. No minutes | Interval rules | def-product-2, def-compact: held, as before |
| 5 | **Override 1.** Chooses to prove thm-product-2 unaided | One line, once: "Recommended first: the lesson" (assumed; Q51) | none | override logged (assumed; Q51) |
| 5–27 | Writes a sequence argument through metrics on X and Y; presses "done" | A blank page and no help (assumed; Q118). Then the connection "thm-product-2 tells apart thm-seq-product-2" with its reason, and "every compact space is sequentially compact: false; witness beyond reach" (R16; on error only, assumed; Q114) | Nothing judges the text (R18). A rule on the words "metric" and "subsequence" queues item 2 | text stored; no entry (Q89, Q93); nothing for what was shown (Q144) |
| 27–40 | Returns to the plan; finds the gap in the slice attempt; reads the picture | The slice attempt as a task; the picture | The line chosen, against the stored one | none: attached pieces have no entries (R19) |
| 40–58 | Reads thm-tube, pf-tube and pf-product-2-a, then does items 3 and 5 (assumed; Q117) | The three units; two items | Equality with keys | pf-product-2-a: follow, adapt: seen once |
| 58–75 | Works the cover of ex-unit-square and five faded stages | The worked example; the stages | Three stages by the designer's rules, not re-checked (3.4); two self-compared (R18) | stored; pf-product-2-a stays "seen once" |
| 75–86 | Runs pf-tube on ex-hyperbola; does item 7; reads K × F | ex-hyperbola; ex-finite-times-compact | Item 7 by evaluation at sampled δ (Q76) | ex-hyperbola, non-instance of thm-tube: carry out when told: seen once |
| 86–92 | Reads the technique's name and slots | tq-local-to-uniform, after two contexts (R12, R21); the witness explanation (3.4) | none | tq-local-to-uniform: none (Q144) |
| 92–110 | Types a proof of thm-product-2 (item 9); writes thm-tube from memory (item 12) | Five criteria; then the stored statement | Self-comparison | pf-product-2-a: produce: seen once. thm-tube: state: reported |
| 110–113 | Reads the closing list | The two-projections attempt; the line on subsequences; two titles out of reach with what is missing (R15); tomorrow: item 2 first | none | none |
| 113–121 | **Override 2.** Opens pf-product-2-c, out of reach, and reads it | The text under "not within reach", with what is missing and the principle declared (R14, R7) | none | a log line, "read while out of reach"; no entry (R15) |

Nothing new is held (3.6): every success came inside the lesson that named its units. The "find the gap" task was set after the learner's own naive attempt of another kind; nothing recomputed it (Q56).

**Finding it for oneself (H18).** The run has no rule for recommending what to find (Q52). The lesson offered one discovery, the gap in the slice attempt, which ends on the question thm-tube answers. D2's rule (prerequisites held, a gap of one move, a check a machine can make) would add thm-tube as the missing lemma, and whether "Y compact" can be dropped, checked on ex-hyperbola. Without a judge, "found" means a hint level (the run has none; Q118), a checked instance or a self-comparison; none certifies an argument (Q93).

*The spoiler (Q130).* The plan named thm-product-2 by its statement before anything could be found; the lesson states thm-tube before the proof that needs it; the closing list states results not yet met. D2 set this learner "the statement as a conjecture" to find while its own opening screen listed it. Proofs could be found, statements never; hiding them needs neutral labels, which H3's "where else" panels defeat (Q69).

**The day after (H17).** D2 split thickening from extending by whether the target statement is held. Under R19 nothing is held after the first sitting, so all work the next day extends. With "met" for "held", thickening is an outline from a blank page, item 2 and pf-product-2-a-inline. The cut's one use of thm-product-2, pf-product-n-induction, needs a new statement and three new units, and the bridge from thm-tube to thm-closed-projection waits on def-closed-map: whatever thickens by a connection also extends (Q53).

**The long life of the theorem (H13, H23).** D2 planned recalls at widening gaps in changing forms (3.6) `[assumed; source located, read in part and in full; studied mostly young adults and undergraduates on verbal material; field A]`, though the meta-analysis supports spacing, not widening gaps; and later regeneration from the statement and the technique instead of recitation `[assumed, not read; field A]`. D2's protected set admits a proof after one unaided reproduction following a delay, and under R18 a typed proof never passes "seen once", so this proof never enters it and H23's first duty has no object here (Q82, Q83). As the profile grows, R13 brings B1 within reach with def-closed-map, B2 with def-product-n as well, and C with filters and ultrafilters, so the theorem gains proofs for years; nothing says when each is offered or whether reading it thickens (Q54, Q53).

**What a lock does, as assumed.** A lock withholds recommendation and forbids nothing (R14). Units out of reach appear by title with what is missing, no hours; reading one is logged and moves no entry (R15). A refutation with its witness out of reach shows as "false; witness beyond reach" and enters no answer key (R16). Designers differed: counts first, or titles by default; "told, not shown" recorded, or nothing (Q38, Q40). Under R14, "unlocked" means only "may be recommended". The second override shows three gaps. "What is missing" has no set depth: two units directly and four in all for pf-product-2-c, four and seven for pf-product-2-b2 (five with B0 folded, 3.3), proofs of cited theorems not counted; the run's screen showed all (Q40). A need outside the cut has only words (Q153). And the log records a proof read above four unread units, neither a status nor a debt (Q39, Q144).

**Where it failed.**

- *H15 (Q44, Q37, Q39).* A proof needing nothing beyond its statement emptied the second clause; R17 set the first proof against the cost ordering. R13 tells learner (c) they cannot read a theorem they can prove (Q115), and has no place for a debt.
- *Uncomputable rows.* Needs outside the cut leave the reach of thm-heine-borel, and learner (d)'s row, partial (Q153); with no rule for old evidence, learner (e)'s row cannot be computed (Q84).
- *Orderings without hours (Q45, Q46, Q51).* No ordering of routes holds without a cost for each proof text. On seed guesses fewest hours gives the novice A′ or an unreviewed proof and sends the learner with a target round the theorem; a date cannot be served at all.
- *From the target down (Q112).* The descent met three undecidable points.
- *The sitting (Q93, Q144).* The only unaided work wrote nothing and nothing new was held. A stuck learner had no help (Q118); the plan was not recomputed after an override (Q138).
- *Spoilers, thickening, protection (Q130, Q53, Q82, Q83).* A titled statement cannot be found; under R19 nothing was there to thicken; the proof never entered the protected set.

### 3.9 Making, checking and keeping the library

This runs designer D5's design on the cut of 3.1. Agents wrote every unit and nobody reviewed any: all 46 are draft (assumed; Q136, Q100, Q101).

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

**Review by one person.** D5 assumed that agents write everything, from facts notes, and that one person reviews on "a small daily budget" (the repository's words). The reviewer sees statement matches, house rulings (R2, R3, R8), the form of thm-tube, sameness verdicts (R9) and technique units; never proof prose, reasons, example roles, explanations or exercises, which learners read most. Designers D2, D3, D4 and D6 relied on a person outside that list: D2 never chooses an unreviewed proof first (Q42), and the others need item variants and their keys (Q71), step tags (Q25) and unsourced glosses (Q63) reviewed. D1 has one reviewer accept each translation between proofs (Q12), a sameness verdict inside the list. The run adds the reasons of 3.2 and the must-know lists of 3.3, which nothing checks for omissions (Q125). None was budgeted (Q100). Two choices were never made: that agents write everything (Q136), and that one reviewer can judge any unit at any level, though H11's sources reach the Stacks project and Kerodon (Q137). One person's time is bounded and H4's library is not, so the reviewed share falls as it grows `[I]`.

**Simpler proofs (H8), importance (H11), unity (H9).** Target n factors; D5's six measures, then the cut's:

| measure | order, simplest first |
|---|---|
| minutes from a start knowing no filters (seed guesses) | A; C with the ultrafilter lemma as a principle; B1; B2; C with the lemma proved |
| minutes from a start knowing filters and the lemma (seed guesses) | C, A, B1, B2 |
| steps of the main argument, recounted on Appendix A for two factors (D5 put C first, counting none of C's lemmas) | main argument alone: B1 (4), C (5), A (6). Lemmas cited: A two (the slice lemma, A.1); B1 two (A.5, PL) and two steps of A; C four (C1 to C4) and the ultrafilter lemma |
| logical strength | A = B1 = B2, then C |
| formal length | C (read), then A and B1 (guessed) |
| reach beyond the theorem | C, B2, A |
| must-know list of 3.3, for a learner who can read the statement; proofs of cited theorems not counted | A′ (empty), A (3), C (4 and a principle), B1 and B2 (8 each). With B0 folded, B1 and B2 (6 each); with B0 and the shift of brackets as an open bijection, B2 (4) before B1 (6) |

D5's six gave four orders, A first by two and C by four (Q47); recounted on Appendix A, steps put B1 or A first, not C. The minutes are seeds, and D5's flip with the start rested on a direct ultrafilter proof for n factors, which the cut lacks (Q122). On the cut the order depends on holdings: A before C for a learner who can read the statement, a tie for learner (c) of 3.8 `[I]`. Nor is "shorter" automatic: A′ re-cuts its route's units.

For the goal thm-closed-box, D5's three formulas give, on the cut `[I, computed here, unchecked]`:

| formula | thm-product-2 | thm-tube | tq-local-to-uniform |
|---|---|---|---|
| necessity: share of the seven routes that contain it | 5 of 7 | 3 of 7 as the cut folds thm-closed-projection, 1 of 7 with B0 folded (3.3); one more if A′'s inlined argument counts (Q16) | 0: routes hold statements and proofs only |
| hours saved by its presence | no hours in the run (Q46); 0 on D5's seeds | the same | 0 |
| used-by: proofs that cite it | 1 | 2; 1 with B0 folded | 0 by citation; 4 if R11's tags count |

On routes a technique scores zero (Q48). Drop the two proofs of thm-closed-box that bypass the theorem and its necessity is 5 of 5: a computed canon moves with every proof added.

D5 sorted fourteen links, most into other areas:

| class | links | what the class could not hold |
|---|---|---|
| connection between statements | 7 | two (a spectrum's quasi-compactness; the compactness theorem of logic) connect at def-compact and have "no connection is known" at thm-product-2 (Q36) |
| connection true of one proof and false of another | 3 (separating compact sets in a Hausdorff space; Lindelöf × compact; uniform continuity and the Lebesgue number) | a link that ends on a proof |
| analogy with a dictionary | 2 (proper morphisms of schemes; a computational reading of compactness), both carried from memory `[M-unverified]` | entries that fail (one, for schemes), with nobody named to check them |
| resemblance | 1 ("compact sets behave like finite sets") | a slogan stated by Tao and by Escardó, each in his own words, and at second hand by Hewitt; it predicts falsely |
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

They disagree on the "same" result at twelve places, among them the meanings of "compact" and "proper", space or subset, two factors or n, and four tube lemmas; R2, R3, R8 and the cut's point-form thm-tube take sides on six. One agent, redoing the mathematics and following links, found seven faults (four mathematical errors, two misleading passages, one stale pointer) `[O]`, each check written out `[M-here, single agent]`; on 30 November a second agent found the ProofWiki statement and step and the nLab hypothesis still there `[O]`:

| source | fault | refuted by, or how found | what would catch it |
|---|---|---|---|
| ProofWiki | the theorem as "if and only if" without "non-empty" | ∅ × ℝ, by the site's own convention | a formal statement, if the text matches it (Q99) |
| ProofWiki | a step misstates an inclusion | redoing the step | a step-aligned formal proof |
| ProofWiki | a prerequisite link to a page lacking the fact | following the link | a citation audit |
| Topospaces | "compact implies sequentially compact", stored as a relation | ex-cantor-cube | a formal statement |
| nLab | a hypothesis on the wrong factor | the hyperbola inside [0, 1] × ℝ | a formal statement |
| nLab | a pointer to notes that now hold another proof | following the pointer | nothing; it does not arise in text written fresh |
| Wikipedia | a sentence left from a withdrawn proof, deriving the theorem from a restatement of itself | reading the wikitext | the same |

"In Archē's own words" (Q105) needs a ruling at each disagreement (Q10) and writers who see facts notes, not sources; short statements still overlap, and pf-converse-km keeps the structure of an nLab proof. Archē's licence, deciding what share-alike and GFDL text may be adapted, is undecided. The formal half of the fallback (Mathlib, Tau Ceti) brings the filter definition, the subset form, proof C alone and no technique unit, reversing R2, R3, R10 and R17; the free books the owner selects may pull the other way, and which governs is a ruling (Q104). H11's list omits ProofWiki and π-Base, the only sources read holding proofs or examples as units.

**Build order (P9).** Gaps on routes demand only units on a chosen route, and routes hold statements and proofs: no technique, example or refuted claim lies on one. With the shortest lists as cost, learner (b)'s route to thm-product-2 ends in pf-product-2-a-inline and learner (d)'s to thm-heine-borel in pf-closed-box-subdivision (3.8): 8 of 46 units demanded, never thm-tube, B1, B2, C or the converse `[I, computed here, unchecked]`. Counting a gap needs a stub for the missing unit (Q153) and hours for unwritten ones (Q46; Q106).

What must exist before a theorem is offered was set three ways (Q121). Under designer D2's standard (a proof, a counterexample per hypothesis, a neighbour told apart) thm-product-2 would not be offered: it has five proofs and two such neighbours, but the cut records no non-instance for either hypothesis (X × ℝ would serve). D5's warning that "finite" in thm-product-n lacks a counterexample can never clear: the statement holds for any family of compact spaces `[M-formal: isCompact_pi_infinite]`. Nothing says when a theorem has enough proofs (Q122): the notes list fourteen, designers kept four to seven by eye, the cut five, and sameness verdicts grow with the pairs: ten for five proofs, ninety-one for fourteen. The notes' three reconstructed proofs, in no source read and checked only by their author, lie outside the cut, yet on seed guesses one is the cheapest unlock; a learner's proof matching no stored proof has no way in (Q123; Q42).

**Identity and change.** The run's identifiers are readable with a kind prefix (assumed; Q11); designer D1 assumed frozen readable identifiers, D5 opaque ones with tombstones. The cut's folds are splits waiting: def-compact (spaces, subsets), thm-rebracketing and thm-ultrafilter-coordinates (two facts each), thm-compact-iff-ultrafilters (only its "if" half assumes the lemma), and ten theorem units holding their proof. Unfolding one, or promoting a move to a technique (3.7), changes the kind, so a kind prefix cannot be permanent. Edges are re-pointed by reading the citing step, confirmed by audit only where a proof is formalised. R19 keeps one status word per unit and facet; nothing records whether learner (b)'s evidence for def-compact concerned spaces or subsets, so a split copies "held" to both or drops it. Tagged events (designers D4, D5) can be recomputed only for splits the tags foresaw. A correction of meaning voids evidence whose key changed and raises what the learner is told (Q92).

**Where it failed.**

- *"Verified" (Q99, Q102).* At best the statement is proved by a proof the learner never sees; nothing checks the taught proof against its text.
- *Lean and review (Q103, Q100, Q136, Q137).* The plan is a sketch; every design leaned on a reviewer whose time and competence nobody counted; who writes was never decided.
- *H8, H11, H9 (Q47, Q48, Q34, Q110).* "Simpler" depends on holdings; importance has three answers and gives the technique zero on routes; cross-area links leave a one-theorem cut.
- *Sources (Q104, Q105).* Twelve disagreements need rulings; seven faults (four mathematical errors, two misleading passages, one stale pointer) surfaced by redoing the mathematics, following links and reading the wikitext.
- *Offering (Q106, Q121).* Route gaps never ask for techniques, examples or second proofs; D2's standard withholds the theorem.
- *Identity (Q11).* The folds are splits waiting; per-unit status cannot follow them.

### 3.10 Examples and near neighbours

**Examples as units.** The run takes an example unit to be the object, each use a connection with its own check and needs (R6; Q08); the object in one role, and the family (ex-finite-times-compact; the powers of {0, 1}), stay open. The gathering recorded thirty examples and sixty-seven rows of use. One agent checked all but three, some in part; Terasaka's space in βℕ [M-text: Terasaka 1952], a Dowker space and the Michael line [M-unverified] rest on citation. Twelve serve three or more uses. In ten of those twelve, what must be known changes with the use: ex-cantor-cube needs coordinatewise convergence for one refutation and Tychonoff's theorem for another. The check too: ex-unit-square is an instance of thm-product-2 only given "[0, 1] is compact".

The hubs (Appendix F): ex-hyperbola, against thm-tube, thm-closed-projection and three outside statements; the intervals (−1/n, 1/n), the bare mechanism of those failures; the powers of {0, 1}, four questions; two cofinite spaces, no separation axiom; ex-sorgenfrey-line, three neighbours; ω₁ × (ω₁ + 1), normality against a compact factor.

**Near neighbours (H1's third leg).** Each row puts another property in place of "compact"; no definition carries a separation axiom (R8; Q10). "One factor compact": does X × K have it whenever X does and K is compact? A one-point space has every property here, so a failure for two factors extends to more by one-point factors ("no (pad)", same status). [M-here]: proved by the gathering agent; "re-checked": re-derived here by a second agent; "3.10": first argued here, re-derived once at reconciliation. "no": can fail. Mathlib: pinned source, read, not compiled; Counterexample names lie in its separate Counterexamples library, beyond the anchor check.

| property | product of two | countable product | arbitrary product | one factor compact | witness or reason | status |
|---|---|---|---|---|---|---|
| Compactness | yes | yes | yes | yes | Two: thm-product-2. Countable and arbitrary: Tychonoff's theorem. One factor compact: thm-product-2 again. | two: [M-formal: IsCompact.prod]; countable, arbitrary: [M-formal: isCompact_pi_infinite]; over ZF the arbitrary case is equivalent to the axiom of choice: [M-text: Herrlich 1997]; the countable case implies countable choice, by an argument after Kelley on countably many factors Aₙ ∪ {∞} with open sets ∅, {∞} and the whole [M-here, one agent]; that countable choice is not provable in ZF was not read |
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

**What outside sources could not express.** π-Base (read in part by the gathering agent) holds spaces, properties, and theorems about one space. X × Y can be a space there, not the product of X and Y, so the torus's compactness is asserted by hand. Product behaviour is free text on 59 of 251 property pages (pattern search), and none of the six properties failing for two factors records the failure. Nine of the thirty examples are not spaces (subsets, maps, covers, functions). A pattern search of the pinned Mathlib found no product statement for the Lindelöf property or countable compactness, and no definition of pseudocompactness or of limit point compactness; the limit-point property appears only as a consequence of compactness and of countable compactness, and in T₁ spaces as a characterisation of the latter [M-formal: Set.Infinite.exists_accPt_of_subset_isCompact; IsCountablyCompact.exists_accPt_of_infinite; isCountablyCompact_iff_infinite_subset_has_accPt]; its Counterexamples library's refutations are negated theorems, none on the Lindelöf property.

**Where it failed.**

- *One example (Q08).* A fact several uses share ("H is closed"; "the Sorgenfrey line is Lindelöf") has no home under R6 (Q157). The closed box is an example in the gathering and a theorem in the cut.
- *False statements (Q07).* Up to thirty-two refuted claims for one theorem; for normality two witnesses, two checks, one inside a negation.
- *Trust (Q43).* Nine cells rest on a witness this learner cannot check and the library has not verified.
- *Definitions (Q10).* One cell flips with the definition of local compactness; a book with a separation axiom in "paracompact", "pseudocompact" or "normal" prints another table.
- *Sources.* Neither π-Base nor the pinned Mathlib can hold the table as data, or a cell whose status is unknown (Q129).

## 4. Findings

Each finding says what was found, on what evidence and of what grade, which hypotheses it bears on, what it means for Archē, and how much confidence is held. The objections raised against each finding by the second agents, and the answers, are in section 7 under the same number.

All thirteen rest on one theorem. None is known to generalise.

### F1. The formal library does not check what is taught

**Found.** The pinned Mathlib defines compactness by filters, not open covers, and proves the product theorem (`IsCompact.prod`) by ultrafilters. Neither proof the repository teaches was found there. Its tube lemma (`generalized_tube_lemma`) is a stronger statement than the one taught, and its two closed-projection lemmas come from the theory of proper maps, not from a tube argument (a relation form elsewhere does use the tube-lemma family). The repository's anchor check confirms only that a name exists. The retired node for the theorem and eleven nodes around it (five of its prerequisites and six neighbours) carry 24 anchor entries. Of these, 4 are not theorems (a definition, a class, an instance, a class field), 7 are more general than the clause they stand for, 1 gives only one direction of a taught equivalence, 6 are a different formulation that needs a bridge, and 6 say the same as the taught clause. The other 23 prerequisites of the node were not examined.

**Evidence.** The Mathlib source at the pinned commit, read in part by one agent and re-read at every declaration used by a second; nothing compiled `[M-formal]`. The 24 comparisons are judgements, made by one agent and redone by a second who had seen the first's table; they differ on one entry `[I]`.

**Bears on.** H10, P4, P8; also H5, H11.

**Means for Archē.** "Checked against Lean" is not one claim. For a statement it can mean that a formal statement exists, that it matches the sentence shown to the learner, or that it is proved. For a proof it can mean that the statement is proved somehow, or that this proof is. Today only the weakest of these is checked, and the link between the learner's sentence and the formal statement is checked by nothing. If Archē teaches proofs that the upstream libraries do not hold, it needs its own formal proofs (P8). Whether these state theorems with Mathlib's definition and its existing bridge `isCompact_iff_finite_subcover`, or with a cover definition of Archē's own, is open (Q103).

**Confidence.** High on what Mathlib holds. Medium on the anchor counts. The size of the work to formalise the taught proofs is unknown: nothing was compiled.

**Leaves.** Q99, Q101, Q102, Q103, Q107.

### F2. The tube lemma and the closed projection are one statement; whether the repository's two proofs are one idea turns on how "proper" is defined

**Found.** For every pair of spaces X and Y, the tube lemma holds for the pair if and only if the projection X × Y → X is a closed map. The proof is two lines by complements and uses no compactness (section 2.3). So "by the tube lemma" and "by closed projections" start from the same fact in two vocabularies. One way of finishing the closed-projection proof (B1, through the preimage lemma) translates into the tube-lemma proof step for step, if passing to complements counts as adding nothing (Q151); the translation is one author's, re-checked once (section 2.4). The other way (B2, through the converse, with a test space) shares that key lemma and adds an idea. The repository's second route, "a composite of proper maps", is B2 when "proper" is defined as universal closedness, as the run assumed; B1 with the factors exchanged under the equivalent definition "closed, with compact fibres"; and circular under the weaker meaning "compact preimages of compact sets" (sections 2.1, 2.7; Q10). A third idea, ultrafilters, is the one the formal library uses; the repository did not hold it.

**Evidence.** The equivalence was proved in this session and checked by a second agent `[M-here]`; it is also stated and proved in exactly this form on PlanetMath ("equivalent formulation of the tube lemma", read in full) `[M-text]`. "Same idea" was judged by four tests made up in this session, applied by one agent, re-read once by one designer and re-derived for section 2 `[I]`. That no agreed test of sameness exists is also the view of a mathematician who asked the question in public (Gowers 2007, read in full) `[T]`; Escardó states the per-pair equivalence as a lemma (2009 preprint, read in full) `[M-text]`.

**Bears on.** H6, H9, H5; P5, P6.

**Means for Archē.** Whether two proofs are one idea is not visible from their names or their lemmas. It needs a stated test, someone to apply it, and a record of the verdict. Unity (H9) was not settled: the two statements are one fact, and under the run's rule R1 (one unit per citable formulation; assumed; Q01) they became two units and a bridge; whether H9 wants one unit or two is open.

**Confidence.** High on the mathematics. Medium on the sameness verdicts, "step for step" included: the tests are this report's own.

**Leaves.** Q01, Q10, Q12, Q14, Q17, Q151.

### F3. "One thing of exactly one kind" (P5) did not survive one theorem, and H4's four kinds held the hard cases only through choices it does not make

**Found.** Four designers reached 83, 40, 38 and 40 units. Only one of them was set to cut units; the other three cuts served routes, measurement and making (section 1.2). The cuts differ in scope (the floor of general topology is inside one, outside another and absent from a third) as well as in grain (a lemma and its proof as two units, or, against P5, as one), so the counts show only that neither H4 nor P5 fixes scope or grain (section 3.1). The rule "a unit is one thing of exactly one kind" (P5) gave no answer in at least seven places: two formulations of one statement; one concept with several equivalent definitions; a technique whose exact form is a theorem; a tempting false statement; a logical principle such as the ultrafilter lemma; the "idea" above several proofs; and an example, whose prerequisites depend on what it is used for. Unit boundaries followed the proofs chosen: a two-line lemma is a unit only because one proof takes that route. Explanations, worked examples and exercises did not attach cleanly to single units: three of the four explanations attached to one proof unit each, and the one told for A′ did not serve A, the proof the learner read; the fourth attached to a connection; a worked example belonged to a pair of a proof and an example; and an exercise gave evidence about several units at once.

**Evidence.** Six design attempts made blind to one another, and a critic's comparison of them `[I]`.

**Bears on.** H4, P5; also H1, H9, H17.

**Means for Archē.** The data model cannot be fixed from H4 and P5 as written. The same pressure appeared for every kind: something above (a statement, an idea, a technique, an object) and several things below (formulations, variants, forms, uses), with prerequisites and learners' records wanting to attach below and names and connections above. Whether that two-level shape is the answer is itself open.

**Confidence.** High that H4 and P5 are under-specified. Low on what should replace them.

**Leaves.** Q01–Q11, Q17, Q19, Q33, Q58, Q61, Q110, Q115, Q120.

### F4. Prerequisites belong to proofs, and under the run's reach rule "a proof within reach" decided nothing here

**Found.** H5 held: the closed box in ℝⁿ has three proofs with three different lists of what must be known, and only one passes through the theorem. It went further: lists differ between variants of one proof and between formulations of one statement. But a stored proof of the two-factor theorem (A′), and a reconstructed one outside the cut, need no definition or theorem beyond those the statement itself needs. Under the run's rule R13, which sets one bar for the definitions a statement names and those a proof cites and counts no technique (assumed; Q37), H15's second clause, "at least one proof is within reach", decided nothing: once the statement can be read, the theorem is unlocked. A rule that asks more of a proof's citations, as designer D2's does as written ("proved" against "can state"; D2 itself read it otherwise), or one that counts the technique A′ spends, would make the clause decide something. What a learner met first was then decided by how lemmas had been factored and by which proof was reviewed. No two designers computed "within reach" by the same rule. Because equivalences are proved in both directions, the prerequisite structure has cycles between alternative proofs, and no designer applied a rule that keeps a learner's record well founded. Candidate rules exist, such as reach as a least fixed point from what is held, or a record grounded in dated events (Q111); which to adopt is open.

**Evidence.** The must-know lists of section 3.3, rebuilt by one agent from the proofs of appendix A and checked by no second agent (Q125); the critic found three of designer D2's lists wrong `[I]`. The designers' three rules for reach `[I]`.

**Bears on.** H5, H15, H14; P6.

**Means for Archē.** Unlocking needs a precise predicate before anything can be built on it: which form of each definition, whether cited lemmas need proofs in reach, whether a technique counts, at what strength of evidence. The library also needs a rule of well-foundedness for an and/or structure, which the retired validator (a cycle is an error) does not give. Nor does anything check that a list of needs is complete (Q125): P6's checkable reasons cover the needs listed, not those missing.

**Confidence.** High that A′ cites no definition or theorem beyond those its statement names: section 2.2's table, whose proofs a second agent re-derived. Medium on the rest: it holds under R13, and the lists are one agent's, unchecked. Whether proofs that add nothing to the statement's needs are common elsewhere is unknown.

**Leaves.** Q13, Q37, Q38, Q39, Q44, Q111, Q121, Q125.

### F5. The technique can be written as a unit, but no argued rule says where techniques stop

**Found.** The technique of the tube-lemma proof (turn a choice made at each point into finitely many choices that work everywhere) could be written as a unit with a cue, slots, an outline and a list of failures. Six things then went wrong. It has no standard name, and no catalogue or library read holds it as a unit; the one catalogue of techniques read, the Tricki (it stopped growing in 2010; read as its static snapshot of August 2020), has no article on it. A project announced in 2025 to build a database of proofs generated by "standard moves" was found late and read only in its announcement; whether it will hold such techniques is not known `[T]`. It has four formulations: three proved equivalent by one agent, and a fourth reached by a translation nobody checked. Three have declarations in the formal library (one only through that translation), so it is also a statement, and how a technique unit relates to a statement unit is open (Q19). "Where else it appears" (H3) turned out to depend on which proofs the library holds: of the two results named as its other contexts, the retired nodes prove one by subsequences and meet the other only inside a proof from sequential compactness, so in the repository the technique lives in one corner of one course. The designers disagreed about its boundary: that decreasing non-empty closed sets in a compact space have a common point was the technique for one designer and the finite intersection property, a relative, for another (Q21). A second result, that a continuous function on a compact space attains its supremum, was an instance for one and under the sequence technique for the other; whether that is a dispute about the boundary or two readings of different proofs, which H3's tying of techniques to proofs allows, was not settled `[I]`. And no argued rule stopped the regress. One designer listed the moves made in three proofs of the theorem and found thirty-three; a rule with five tests kept three of them as units, and a rule by frequency kept sixteen. The five tests stop the regress downwards, but nobody argued for them and nobody measured their cost (a beginner's real gaps get no page); the rule by frequency does not stop it; and nothing bounds it upwards, among families above a technique, or sideways, among relatives beside it. The step that takes thought, choosing the property to which the technique is applied, is in none of the formulations.

**Evidence.** One designer's enumeration and rule, compared with four other cuts by a critic `[I]`; this session's search of catalogues and libraries, with read-status in section 8.4 `[I]`; the formal statements `[M-formal]`.

**Bears on.** H3, H4, H1, H7; P5.

**Means for Archē.** H3 cannot be built without three rulings it does not make: a test for when a move earns a unit, a test for when two techniques are one, and a decision whether the library may list a context for which it holds no proof by that technique. The ticket's hard case, teaching related techniques in separate units without rabbit holes, was met only by rules of thumb (at most one technique unit in a lesson; a fixed order among techniques), none of them argued.

**Confidence.** High on the name, the catalogues read, the formal statements and the retired nodes; "no catalogue" is dated to November 2026 and to the sources read. Medium on the regress and on the four formulations: each rests on one agent's work.

**Leaves.** Q18–Q31, Q15, Q16, Q113, Q161, Q162.

### F6. "Illuminates" got no checked item beyond logical use, and with no live judge prose proofs and unprompted choices could not be scored

**Found.** Rule-checked items could be written in each of H1's three senses: stating, using and following the theorem and its proofs, and telling it from its neighbours. Producing a proof (except in Lean), carrying out the technique, and choosing it or seeing a connection unprompted had judged items only, which with no live AI (R18) get no verdict and reach "seen once" at most (F7); the connection item also needs a learner who holds one end only (Q32). "Illuminates" is undefined in H1, and every item found for it tested logical use or asked the learner (Q35). Unseen instances of the technique number about twenty, each can be spent once, and H3's panel would name them unless it follows the attempt, as the run assumed (Q69). Three decoys written by hand were found wrong, two of them "does not apply" keys wrong only on one designer's reading of where the technique ends, so such a key needs a proof (Q70). Designer D3 defined "stated confidence" (H22) as the chance of success on an unseen, uncued item of a stated reference class (Q77); it turns on how often the judge errs and, for unprompted selection, on classes too small to sharpen it. No designer named a criterion outside Archē's own items that could show a profile false (Q108). On D3's assumed figures, review asked for about ten times as many events as there are distinct items: a shortage only if a review may not repeat an item, as D3 assumed (Q163).

**Evidence.** One designer's thirty-eight items and measurement model, with keys re-checked by a critic `[I]`. The claims about memory and testing that the model leans on stay assumptions `[assumed; sources located, read in full, in part or as abstracts; studied mostly undergraduates and young adults on verbal recall, prose and algebra; fields A, G]`.

**Bears on.** H1, H3, H17, H22, H23; P2, P3.

**Means for Archē.** The aim says progress is judged by the understanding itself. On this theorem only part of H1 could be turned into anything observable without a judge, and the part that could not is arguably the part closest to what separates understanding from competence `[I]`. Unseen instances of a technique are a scarce supply that teaching and measurement both spend.

**Confidence.** Medium. The gaps are real for this design; a better designer might fill some of them.

**Leaves.** Q32, Q35, Q68–Q71, Q77–Q92, Q108, Q109, Q119, Q163.

### F7. A proof typed in free prose cannot be checked without a live judge, which P3 keeps out of an ordinary sitting

**Found.** Every design that asked the learner to write a proof either called a live judge or fell back on prepared questions and self-comparison, recorded as weak evidence. With no live AI the system could not tell a complete prose proof from one that says "by the usual compactness argument", nor a proof of the theorem from a valid proof of less. A proof typed in Lean can be checked with no AI, and a formal check is the one judge that is reliable today. But it does not say which proof was used, a library lemma can close the goal, and it requires the learner to write Lean. The design narrows the first two limits by removing named lemmas (3.5) and by auditing the constants a proof cites (3.9); neither was compiled or tried, and the cost of writing Lean remains (Q127). A second agent pointed to checkers of proofs written in a controlled language close to prose (section 7); none was read for this report, so whether such entry could serve is open (Q127, Q96). Hints were not designed (Q118). Help for a learner stuck at a point nobody foresaw can only be written in advance or given live, so it meets the same limit `[I]`.

**Evidence.** Four designs and three sample proofs `[I]`. How reliable an AI judge of written proofs is was not established here. A check of recent studies (section 8.5) found none that tests the case the designs feared, a proof whose every sentence is true but one inference invalid. The related studies, mostly of competition proofs written by models, found judges erring both ways: lenient in some, and harsher than human graders in one undergraduate course. In the other study of undergraduates, on induction proofs, classifiers trained on model embeddings, not a model reading the proof, matched the researchers' labels slightly more often than experienced human graders did `[O; mostly machine-written proofs; undergraduates in two]`. Undergraduates themselves judged clearly flawed proofs valid about half the time, and mathematicians split on one elementary proof `[O; undergraduates, mathematicians]`.

**Bears on.** H20, P3; also H18, H22, H25.

**Means for Archē.** P3 is a proposal not yet ruled on, with less standing than H20, and it speaks of an ordinary sitting; H25 already charges at cost for AI that costs money. So the vision leaves room for a paid, judged sitting outside ordinary ones, and whether entering a proof belongs to an ordinary sitting is open (Q93). What binds is the judge: for free prose H20 needs one, and whether any judge is reliable enough is unknown (Q93, Q160). P3 adds a limit on where and when AI is spent. The owner has already marked "how written proofs can be judged reliably" as a critical design question; this case gives it three concrete samples and the questions around it: the standard of rigour a proof is held to, what happens when the judge is unsure, and what recourse a learner has.

**Confidence.** High that a proof in free prose cannot be checked here without a live judge or a person. Unknown whether any judge is reliable enough for this library's proofs. Nothing here says how to resolve the tension with P3.

**Leaves.** Q93–Q98, Q28, Q116, Q118, Q126, Q127, Q160, Q165.

### F8. Hours, importance and build order rest on unsourced hours, unfixed units and routes that leave out techniques

**Found.** No estimate of study time was measured or calibrated: the retired minutes are an author's guesses, set in the older model only beside lecture counts. Two designers read the same seed figures as different things: one multiplied them by three, taking hours to run to a first unaided reproduction, and the other added them as they stood (Q46). For one stretch of ground, one designer's guesses for the parts, made by analogy, did not sum to the retired guess for the whole; whether a sum of hours moves with the cut or only with the guesser, nothing here separates. On one designer's seed guesses the order of the proofs by cost flipped with the starting point, through a direct ultrafilter proof for n factors that the cut lacks (Q122); on the cut, by must-know lists, A comes before C for a learner who can read the statement and ties with it for learner (c) of 3.8. On designer D2's seed guesses, fewest hours sends a beginner through a proof by contradiction that was reconstructed in this session, checked only by its author and found in no source read (Q42). On the cut, it sends the learner who wants Heine–Borel in ℝⁿ round the theorem, by subdivision, which may be the usual route to that goal (the textbooks were not read, 8.3), so whether this is a fault turns on what a route should value (Q45). Of three formulas for "importance relative to a goal" (H11), two ranked thm-product-2 and thm-tube in opposite orders as the cut folds thm-closed-projection (with B0 folded, one ties them), and the third had no data; a technique scored zero under each unless its tags count as uses. Under the run's routes, which hold statements and proofs only and count no technique (3.9; reach as in R13), a build order driven only by gaps on learners' routes (P9) never asked for a second proof, a technique or an example; what a route contains is open (Q37, Q106).

**Evidence.** Two designers' route computations on invented seeds, and the must-know lists of 3.3 `[I]`. The findings are about orderings and structure, not the figures.

**Bears on.** P7, P9, H8, H11, H16; also H2, H15, H17.

**Means for Archē.** Anything computed from the network (routes, importance, what to build next, whether a new proof made a route shorter) inherits the open decisions about what a unit is, what hours measure and what a route contains. If shortest is not to mean best, the measure has to value what a route leaves behind (Q45), as H17's thickening and H2's depth would ask. If the things H3 and H5 care about are to be built, something other than gaps on routes of statements and proofs must ask for them.

**Confidence.** Medium that orderings depend on holdings, on what hours are taken to measure and on what routes contain. The size of any instability is unknown: every figure is a seed guess.

**Leaves.** Q37, Q42, Q45–Q51, Q106, Q109, Q122.

### F9. Outside libraries do not agree on the unit; none read holds this technique as a unit or states a reason for a prerequisite

**Found.** The sources read cut this theorem differently. Of the twelve compared in 3.9, Mathlib, Tau Ceti, the Stacks project, Kerodon and the nLab are on H11's list; ProofWiki, Wikipedia, Topospaces and π-Base are not; three free books may or may not count as the open textbooks H11 names. Of the rest of H11's list, no programme syllabus and no Groupprops page was read, and textbooks in leading series were cited from memory (8.3). The two-factor theorem is a thing of its own in only a few of the sources. No source read holds this technique as a unit, and only the Tricki holds any technique as one. Statement and proof are held apart in one source only, and only where it has several proofs. Prerequisites are recorded in four ways that do not match, and none states a reason; a link placed at the step that uses a fact, as on ProofWiki, locates the use and comes closest. On the "same" result the sources disagree in a dozen places (whether compact includes Hausdorff, which tube lemma, which "proper"). Redoing the mathematics and following links found seven faults in wiki pages read around this theorem: four mathematical errors (two on ProofWiki, one on Topospaces, one on the nLab), two misleading passages (a ProofWiki link to a page lacking the fact; a Wikipedia sentence left from a withdrawn proof) and one stale pointer (on the nLab). Two of the seven are in a source H11 names. The properties database can hold a particular product as a space but cannot state that a property passes to products. Licences differ, and one book forbids reproduction.

**Evidence.** Pages and files of about a dozen sources read by one agent, several only in part. A second agent re-opened the pages for three of the seven faults and found them still there; the other four rest on one agent `[O; documents read, no people studied]`. Section 8.4 gives what was read.

**Bears on.** H11, H10, H3, H5, H9.

**Means for Archē.** The human material read is messy at the points the vision cares about, and the two sources read that hold proofs or examples as units, ProofWiki and π-Base, are not on H11's list (3.9). The fallback of H11 is not neutral either. Its formal half, Mathlib and Tau Ceti, defaults to the filter definition, the subset form of the theorem and the ultrafilter proof, unless overridden, as the run's Lean plan does with a cover definition and a bridge (assumed; Q103). The free books the owner selects may pull the other way; which governs is a ruling (Q104). "In Archē's own words" forces a house ruling at every disagreement, and each ruling meets the meanings a learner brings from elsewhere.

**Confidence.** Medium to high for the sources read; they are a sample, and H11's own list was read only in part.

**Leaves.** Q10, Q104, Q105, Q123.

### F10. Six of the thirteen neighbours tried fail for two factors, and the technique explains five rescues by a compact factor

**Found.** Compactness is preserved by products. Of thirteen properties put in its place, seven are preserved by a product of two (sequential compactness, two forms of local compactness, σ-compactness, metrisability, connectedness, the Hausdorff property) and six are not: countable compactness, the Lindelöf property, pseudocompactness, paracompactness, normality and limit point compactness. For five of the six the product is saved when one factor is compact, by the tube lemma or the pattern of its proof, so the technique organises those five rescues; it does not explain why the six fail, whose witnesses differ. Normality is the exception. So telling the theorem apart from its near neighbours (H1) needs true and false statements beside it, and a rule for which neighbours belong (Q113); the rows are one agent's list. H4 can hold a refutation as a theorem, its negation, proved by the counterexample, as the pinned Mathlib's Counterexamples library does; whether the false sentence a learner meets needs a kind of its own, as the run assumed (R5), is open (Q07). Some counterexamples are far out of a learner's reach. One status, "independent of the usual axioms", arose once, for a product of uncountably many factors far from this theorem, and rests on sources read only in part; it fits no field that anyone designed, and a pair of theorems under named extra axioms is one alternative (Q129). Of thirty examples recorded, twelve serve three or more uses, and for ten of those what must be known depends on the use.

**Evidence.** The table of section 3.10, each cell proved here or tied to a source with its status `[M-here]`, `[M-text]`, `[M-unverified]` as marked there.

**Bears on.** H1, H4, H5, H7; P4, P6.

**Means for Archē.** The third leg of H1 needs true and false neighbours, the witnesses of the false ones, and a rule for which neighbours belong. Examples behave like hubs with several faces, not like single units.

**Confidence.** High on the standard facts. Lower on the cells marked unverified. The share of true and false neighbours is a property of one agent's list (Q113).

**Leaves.** Q07, Q08, Q43, Q113, Q114, Q129.

### F11. Every explanation of why the theorem is true was the idea of one proof, and pieces written apart did not make one lesson

**Found.** Four explanations of why the theorem is true were written, all by one designer; each turned out to be the idea of one proof, and two are a proof's whole text, so the result is close to how they were written. Explanations of other kinds occurred: the two pieces on why the theorem is not obvious are failed arguments, and the slogan "compact sets behave like finite sets" is a resemblance, which predicts false statements about the theorem's neighbours. Explanations of how one would come to find the theorem, or of what it is for, were not written (section 3). A worked example could be written for the cover proof on an explicit cover of the unit square. The proofs by the converse and by ultrafilters compute no finite subcover, so no worked example of that kind fits them; one of another kind, such as projecting a concrete closed set in steps for B2, was not attempted (Q61). The naive argument that fails and the counterexample that teaches were also relative to the proof chosen. A rule for computing the lesson could be written and run by hand, but could not be completed: it needed a preference among explanations, a rule for which proof and how many, and something to give a learner who returns, and none exists. The six design files, written blind to one another with no shared sheet of notation, used four vocabularies for the technique and did not read as one text; that much was to be expected. But one designer's own pieces also clashed: "shadow" meant two things, and its lesson put a worked example that runs the tube lemma after a proof that never names it (3.4). Whether pieces written under one sheet would compose was not tested.

**Evidence.** One designer's texts and lesson rule; the critic's reading of all six files `[I]`. The claims about worked examples, fading and failed attempts that the lesson leans on stay assumptions `[assumed; sources located, read in part or as abstracts; studied school pupils and undergraduates on short procedures and school concepts; fields A, B, O]`.

**Bears on.** H5, H6, H19; P3, P5.

**Means for Archē.** "Each idea has many explanations" may reduce, for theorems, to "each theorem has many proofs, each with a telling". A lesson computed by selecting independent pieces needs a contract of vocabulary and notation, or it needs rewriting for each combination. An explanation's limits can be recorded as pairs of a false belief and a counterexample, and those can be checked; its gloss cannot.

**Confidence.** Medium that the four explanations of why the theorem is true were each one proof's idea: one designer wrote all four, and two are whole proofs. Low that explanations of theorems reduce to proofs in general: another designer, or another kind of explanation, might not. Low to medium that independent pieces do not compose: the files were blind by design, though one designer's own pieces clashed.

**Leaves.** Q54–Q66, Q117, Q124.

### F12. Agents made checkable errors at every stage, none in the stored proofs, and human review is scarce

**Found.** This session is itself a small sample of agent-written mathematics. The gather notes and designs contained slips that a second reading caught: three decoys found wrong, two of them on one designer's reading of where the technique ends, wrong must-know lists, a refutation paired with the wrong witness, a mis-described test space, an overstated claim about sequential compactness, and two of three "no connection is known" entries that were wrong. No step of the proofs in Appendix A failed on re-derivation: the errors lay in claims, keys, lists, labels and attributions around the proofs. No human baseline was taken; the faults F9 found in wikis lie on the same ground but are not a comparable count. Three proofs were reconstructed here and found in no source read; the standard textbooks were not read (8.3), so they may be standard. On seed guesses one of them is the cheapest way to unlock the theorem. Each design quietly relied on a person reviewing something (proofs, translations between them, statement matches, item variants, step tags, glosses), and none budgeted it (Q100). On the earlier model's premise of one reviewer with a small daily budget, which designer D5 took from the repository and the vision does not state, that is far more than one person can give; and any reviewer's time is bounded while H4's library is not `[I]`. The slips above were caught by second agents, not by a person; whether such readings can carry the review of some kinds of content is open (Q164). "Agents write everything" was assumed by the designer of making and logged by nobody.

**Evidence.** This session's own error log (Appendix G) and the objections accepted in section 7 `[O; agents' written work, no people studied]`; a small sample. The scarcity of human review is inference from bounded time and from the earlier model's premise `[I]`.

**Bears on.** H8, H10; P3, P4.

**Means for Archē.** "Who or what produced a proof does not matter" holds only if something checks it. Here the proofs held up under a second agent's re-derivation; for most other kinds of content (explanations, techniques, exercise keys, must-know lists) nothing mechanical checks them, and that is where the errors were. What "reviewed by a human" covers has to be chosen, because it cannot cover everything, and whether a second agent's reading may stand in for part of it is open.

**Confidence.** Medium to high that the pattern is real; the rates are unknown, for agents and for people.

**Leaves.** Q63, Q71, Q99, Q100, Q123, Q125, Q136, Q137, Q164.

### F13. Most of the learning science the design leaned on was not about proofs

**Found.** The designers leaned on claims about how people learn, all written from memory. Two agents then located and read sources for twenty-five of them (section 8.5); two more are listed there with none read. Of the twenty-five, seven rest on studies of proofs: undergraduates reading short proofs with or without self-explanation training or a structured format, validating proofs (beside mathematicians), writing them in a first course, reordering proof lines, answering comprehension tests on them, or having them judged by a model, where the proofs were mostly written by models for competition problems and were undergraduates' in two studies. The other eighteen rest on school pupils, undergraduates working on something other than proofs, or a single adult, working on word lists, prose, facts, procedures, school concepts or a throwing task, or on reviews and makers' accounts that name no population studied. No study read concerned mathematically mature adults as learners, topology, or proofs longer than about a dozen lines; the three that included mathematicians studied how they read and judge short proofs, or interviewed them to build a model of comprehension. Several sources say less than the design took from them. The spacing meta-analysis supports spacing, not widening gaps. Fading was compared with example–problem pairs, not with unaided solving, and helped near transfer only. The varied-practice study was of children throwing. Knowledge tracing was built for rules of a programming language and assumes no forgetting. The one adaptive placement system read reports its accuracy on procedural items only. Where proofs were studied, two formats tested against plain text did not beat it overall. Structured proofs helped readers recognise a summary (reliably for one of two proofs) and gave no reliable gain on justification, transfer or examples; proofs with line-by-line audio-visual commentary matched plain text at once and were retained worse after two weeks. A short generic training in explaining each line to oneself improved comprehension of the same plain-text proofs against a control group.

**Evidence.** The two checks of section 8.5, each source graded there by kind and by who was studied; read-status ranges from read in full to abstract only `[O on the literature, sampled, not surveyed]`.

**Bears on.** H16, H20, H22, H23; P2, P5; fields A, B, G, H.

**Means for Archē.** Every rule of the design that comes from memory research (review at widening gaps, fading, interleaving, the order of a lesson, a learner model) is borrowed from other learners and other material. It may transfer; nothing read shows that it does. The reports on fields A and B can start from this list, and from the few proof studies, whose results did not always favour the formats the designers proposed.

**Confidence.** High that the mismatch of population and material holds for the sources read. Low on whether the conclusions transfer: that is the open question.

**Leaves.** Q41, Q55, Q67, Q78, Q82, Q84, Q158, Q159, Q160.

## 5. The decisions that could not be made

### 5.1 How the list was made, and how to read it

This list is the product of the case study. The later reports of the wave carry it.

It was built in six layers.

1. The six designers each logged the decisions they could not make while designing (135 entries).
2. One agent merged those into 107 questions, recording where designers had assumed different answers.
3. A completeness critic read all six designs and wrote 23 questions that nobody had logged.
4. A further agent went through four more sources: the 57 undecidable points listed at the end of the five fact-gathering notes, 24 choices the critic found a designer had made silently, 15 contradictions between designs, and the 17 parts of the design the critic found nobody had covered. It kept as new questions only those that no existing question would decide (19 more).
5. The writers of this report added the decisions they met while carrying one learner through the design.
6. After the second agents' attack (section 7), the writers added the decisions the objections showed missing, merged duplicates into the earlier entry, reworded the few questions whose wording asserted a seed figure or more than was found, and added "Designers differed" lines from the critic's list of contradictions where the fourth layer had marked a contradiction covered without carrying the split into the entry. Section 7 gives each change.

Every question was then checked by a script: it must end in a question mark, name at least one research field and at least one way to settle it, and use only hypothesis numbers that exist. The script printed the list below from those records. Agents shortened the "arose" lines and the options; the questions were left as written except for the revisions of the sixth layer.

Each entry gives:

- the question;
- its weight: *blocks the design* (much of the rest of the design depends on the answer, so that a design written without it is arbitrary at its base or cannot be evaluated; section 3 got past each such question only by assuming an answer or by leaving the part it governs empty: no confidence stated, no proof judged, no unit reviewed, among others), *changes the design*, or *detail*;
- where it arose;
- the options the designers saw, each with its main cost;
- where designers had assumed different answers, how they differed;
- the hypotheses it bears on;
- the fields that might answer it;
- how it could be settled: by research, by a prototype, by a ruling of the owner, or by a named sequence of these.

The weights and the fields are the judgement of the agent that wrote each entry `[I]`. Apart from a few raised at revision, on an objection or by a merge, the weights were set when each entry was written and were not re-graded against the run: section 3 also assumed answers to many questions weighted lower (3.3), so a weight is an estimate of how much hangs on the answer, not a test the run applied. A question listed under a field is one that field's report might help to answer. Most questions name more than one field; where several are named, none is expected to settle the question alone.

The owner marked two design questions critical for the first round: how written proofs can be judged reliably, and how to make effective exercises at every level. They are not fields, so the index by field does not route questions to them. Their questions are in the main those of 5.11 (written proofs) and 5.9 (exercises and practice), with Q90 on self-comparison of a typed proof for the first, and Q43, Q86 and Q87 on what an item's key may rest on and what an item measures for the second `[I]`.

There are 165 questions; 14 of them block the design. Section 5.14 gives an index by field, then lists the questions that need only a ruling by the owner and those that need a prototype.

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

- *Changes the design.* Arose: The induction from two factors to n needed different steps under each product model; Mathlib uses an infimum topology and function spaces; most designs used rectangles, unlogged. Its two-factor half overlaps Q02 (which characterisation heads a concept), its n-factor half Q03 (which form heads a theorem).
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

**Q157.** Where does a proved property of one example live when several uses cite it ('H is closed'; 'the Sorgenfrey line is Lindelöf'; 'ω₁ + 1 is compact'): inside the example unit, repeated in each use's check, as a theorem unit whose subject is the example, or as a property record from which checks and tables are computed?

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
- Designers differed: The units designer linked the tube lemma and the technique by a connection; the technique designer counted citing IsCompact.induction_on as using the technique and citing the tube lemma as not; the making designer named two other declarations as its formal counterparts.
- Bears on H3, H4, H10, P5, P8. Fields: C, D, E, J. Could be settled by: research, then prototype, then owner ruling.

**Q20.** Is a technique with several equivalent formulations (local-to-finite with a combine step, a checklist, a filter form) one unit with sections, several units, or a unit with a 'formulations' slot parallel to 'proofs of a theorem'?

- *Changes the design.* Arose: When the technique unit, written as a witness near each point, a finite subcover and a combine step, also needed a short form and a checklist form.
- Options: (a) One unit, witness form as body, others as sections: three vocabularies; two forms are also statements; (b) Two units, 'reduce to a finite subcover' and 'then combine': the first merely applies a definition; (c) A new slot, 'formulations of a technique': a new relation and reach computation the vision lacks; (d) No technique unit, only the theorem IsCompact.induction_on: hides the witness and the cover.
- Bears on H3, H4, H5, P5. Fields: B, D, E. Could be settled by: research, then owner ruling.

**Q21.** By what test are two techniques one technique? Concretely: is the sequence-and-contradiction argument the cover technique in another packaging, or a different technique?

- *Changes the design.* Arose: When a second technique unit, the sequence-and-contradiction argument, was written beside the cover technique, with a record linking them; the missing boundary also produced two exercise decoys that one designer withdrew as wrong.
- Options: (a) Two units linked as relatives: if they are one idea the library invents a boundary; (b) One unit, two packagings: different prerequisites and reach; 'knows the technique' may mean half of it; (c) A family page above two units: a further level in the library (Q22).
- Designers differed: Attaining a supremum is an instance of the cover technique for the measurement designer and a problem for another method for the technique designer; decreasing closed sets with a common point are the technique for the first and the finite intersection property, a relative, for the second.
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
- Designers differed: The technique designer allowed such a context only where a reviewed outline exists; the routes designer showed a learner four analysis contexts with no proof held.
- Bears on H3, H5, H8, H18, P6, P9. Fields: E, K. Could be settled by: owner ruling.

**Q25.** Who or what tags library proofs step by step with the moves they make, in what vocabulary, and how is agreement between taggers tested?

- *Changes the design.* Arose: When the technique designer's step-by-step tags of the proofs differed from two earlier taggings of the same proofs, and the count of units changed with the tagger.
- Options: (a) AI tags when the unit is made, a person reviews: no agreed vocabulary; disagreement rate unknown; (b) Tags from formal proofs: Mathlib's proof is rarely the one taught; (c) Tag units only, not steps: loses what record migration (Q11) and proof recognition (Q95) need.
- Designers differed: The units designer tagged two places, not the preimage lemma; the making designer four proofs; the technique designer five places, the preimage lemma among them; the run four proofs (R11).
- Bears on H3, H10, P3, P4, P6. Fields: E, H, K, M. Could be settled by: prototype.

**Q26.** Must every proof that uses a technique be able to serve as a learner's first meeting with it, or does the system route through designated introductions?

- *Changes the design.* Arose: When a learner with no record of the finite-subcover technique opened the proof that the projection X × Y → X is closed for compact Y.
- Options: (a) Every proof stored expanded and slot-annotated, introductions only recommended: authoring cost on every proof; (b) Introductions are prerequisites of proofs using the technique: constrains H14; a technique routes like a statement; (c) Offer the technique unit after two meetings: an arbitrary threshold; the first meeting passes unnamed.
- Designers differed: The technique designer named the technique at first meeting, beside the steps of whatever proof was opened; the explanations designer after it had been met in one earlier proof; the routes designer, and the run (R12), after two contexts.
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

**Q155.** Are a technique's failure examples, relatives and introducing proofs units that its page links to, each with its own needs, reach and place in the learner's record, or text inside the technique unit?

- *Changes the design.* Arose: One design linked its technique to an introducing proof, four failure examples and five relatives; the run held two as units and the rest as unidentified text.
- Options: (a) Linked units with own needs: telling apart computable; seven or eight more units for one technique; (b) Text inside the technique unit: cheap; nothing records telling apart, and shared objects are rewritten everywhere; (c) Failure examples as example units, relatives as unrecorded cards: two regimes, only one reaching the profile.
- Bears on H1, H3, H4, P5, P6. Fields: D, E, G. Could be settled by: prototype, then owner ruling.

**Q161.** May a technique's must-know list name other techniques, and is the order among techniques drafted by an editor, computed from the proofs tagged with them, or not kept at all?

- *Changes the design.* Arose: Designer D4's chain rule puts statements, definitions and earlier techniques before a technique, in a fixed order without cycles that the designer calls an editorial act; Q111 asks the like for statements only, and the run counts no technique in reach (R13).
- Options: (a) No order among techniques; a technique lists statements and definitions only: no drafted canon; nothing places combining finitely many witnesses before a technique that rests on it, and reach ignores techniques; (b) Techniques may list techniques, in an order an editor drafts (the designer's rule): learners are routed through earlier techniques; a drafted order is a canon by another name, against H11; (c) An order computed from tagged proofs, one technique before another when proofs tagged with the second also use the first: no editor; it rests on tags that differ by tagger (Q25), and cycles need a rule (Q111); (d) Earlier techniques as advice on a route, never as gates: study in any order (H14) is kept; reach has nothing to compute.
- Bears on H3, H11, H14, H15. Fields: B, C, D, E, J. Could be settled by: research, then owner ruling.

**Q162.** What does a technique unit hold (a cue, named slots, an outline, failures, relatives), how many slots has it, and are the slots fixed for the technique or set at each use?

- *Changes the design.* Arose: Designer D4 wrote six slots for the technique and the run kept four (R21); the record of 27 November proposed a cue, an outline of steps, relatives, where it fails and common pairings. Q30 and Q124 ask only the name and the words, Q19 whether the unit is authored or computed, and Q155 how failures and relatives are linked.
- Options: (a) One schema for every technique, such as the run's four slots with cue, outline and failures: pages compare and tags share a vocabulary (Q25); the designer needed six slots here, and other techniques may need others; (b) A schema written with each technique: each fits; no two technique pages compare, and a learner's naming of the slots has no common test; (c) Slots read off a formal counterpart, as the four hypotheses of IsCompact.induction_on: checkable; only for techniques with a formal statement (Q19); (d) No fixed fields, prose only: cheap; nothing to tag proof steps against, and nothing to measure the naming of slots by.
- Bears on H3, H4, P5. Fields: B, C, E, J. Could be settled by: prototype, then owner ruling.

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
- Options: (a) Syntactic (drop one hypothesis or change one word): mechanical; an explosion, most members unconfusable; (b) Empirical (what learners in fact confuse): needs learner data that may never exist (Q109); (c) From sources (what textbooks set beside the theorem): the source survey found sources thin, sometimes wrong; (d) Author's or agent's judgement with an adversarial pass: what the designers did; four different sets for the theorem; (e) A fixed quota (one neighbour per hypothesis and key word): complete by fiat.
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
- Options: (a) Logical prerequisites only: clean, and may send novices up a wall; (b) Soft prerequisites (examples first): the owner rejected abstraction after several instances as a gate (27 November record); as advice it needs evidence; (c) The profile carries a measure of proof experience: nobody knows how to state it.
- Bears on H12, H14, H16. Fields: B, O, P. Could be settled by: research.

**Q42.** Does content state gate reach: may a proof that is still draft, or reconstructed and unreviewed, be the proof that unlocks a theorem, or the first proof a learner is given?

- *Changes the design.* Arose: When one learner's cheapest route ended in a reconstructed, unreviewed proof by contradiction, and content state became the first tie-break between proofs.
- Options: (a) Any state may unlock and be chosen: a learner's first proof may be unchecked by anybody; (b) Unreviewed proofs may unlock but are never chosen first: a rule without evidence; (c) Only checked or reviewed proofs unlock: with the reviewer's budget of Q100, little unlocks.
- Bears on H8, H15, P4. Fields: H, K. Could be settled by: owner ruling.

**Q43.** What is done with a fact about a near neighbour (usually a refutation) whose only known witness is out of the learner's reach or unverified in the library: stated on trust, hidden, or shown in a third state? And may an exercise key rest on it?

- *Changes the design.* Arose: When refutations of near neighbours (countably compact products; compact against sequentially compact) rested on witnesses only cited or beyond reach, yet exercise keys and lessons used them.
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

**Q156.** What does a learner see of what is within their reach: every unit by title, units grouped under the statement they serve, the computed plan only with the rest on request, or a count?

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
- Designers differed: The routes designer multiplied the retired minutes by three, taking hours to run to a first unaided reproduction; the making designer added the same seed figures as they stood.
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

**Q53.** What separates thickening from extending when a use of a theorem needs new units, and is the 'recommended band' of H17 a share of time or a coverage rule?

- *Changes the design.* Arose: When the day after a first proof was planned: on the cuts drawn, every use of the theorem needed new units, and for one learner the extension (Tychonoff) was nearer than thickening.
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
- Options: (a) Before, as a task: time, and the wrong argument may be what is remembered [assumed, no source located; fields A, B]; (b) After: the learner never feels the difficulty; (c) The learner's standing choice (H18): a choice made before knowing what it means.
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
- Options: (a) Together at first meeting: sharpest contrast; the false statement may be what is remembered [assumed, no source located; fields A, B]; (b) Apart, after the theorem is reproduced once: a false belief may stand unchallenged for weeks; (c) On error only: economical; a learner who never errs aloud never meets the contrast.
- Designers differed: The routes designer showed a neighbour only after the learner's error; the explanations designer together, behind a closed line; the technique designer together for techniques. None logged it for statements.
- Bears on H1, H16, H17, H23. Fields: A, B, F, L. Could be settled by: research, then prototype.

**Q117.** What is the default work on a proof the first time it is met (read with prompts to explain each step; complete a faded version; rebuild from an outline; attempt before reading), in what order, and which of these must have happened before the profile moves from 'read' to 'produced'?

- *Changes the design.* Arose: When three designs each assumed a different sequence of work on a first-met proof, and the hours, lesson rule and recall schedule each presupposed one.
- Options: (a) Read, then reproduce after a delay: simple, close to private study; reading may be passive [assumed, not read; field A]; (b) Read with self-explanation prompts at each step: one paper of three experiments with undergraduates reading short number-theory proofs, read in part (8.5); unjudged answers; (c) Worked example with fading: the evidence the designers recalled concerns procedures, not proofs; (d) Attempt first, then read: time; the wrong argument may stick [assumed, no source located; fields A, B]; (e) The learner's standing choice: no default to plan hours with.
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

**Q158.** By default, is a proof shown as linear text, as a level-by-level outline, or as both with one chosen first?

- *Changes the design.* Arose: When the design proposed proofs laid out as outlines that open level by level, and the one controlled test of structured proofs found a gain only in recognising a summary.
- Options: (a) Linear text only: the global structure stays implicit unless a summary is attached; (b) Linear text with a summary at the head: a summary to write and keep true to each variant; (c) An outline that opens level by level: untested in this form; readers reported jumping around; (d) Both, the learner choosing: two texts to keep consistent; the choice becomes a profile signal.
- Bears on H6, H19, P5. Fields: B, K, M. Could be settled by: research, then prototype.

**Q159.** Does a proof carry commentary written for it (line-by-line explanations, highlighted links), or does the learner get only generic prompts to explain each line to themselves, or both, and in what order?

- *Changes the design.* Arose: When the sources were read: generic self-explanation training helped undergraduates read proofs, while proof-specific audio-visual commentary gave the same comprehension and worse retention.
- Options: (a) Generic prompts only: a weak reader may be left stuck with no help; (b) Commentary from the start: the retention loss observed once; authoring for every proof; (c) Commentary only after the learner's own attempt to explain: a gate to design and judge; (d) Both, the learner's choice: learners rate the comfortable option above its effect (Roy et al. 2017, Fuller et al. 2011; 8.5).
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

- *Changes the design.* Arose: When two decoys written as cases where the technique does not apply (attaining the supremum; decreasing closed sets) turned out to be instances of it on the measurement designer's reading.
- Options: (a) Decoys are false claims only, classed by the failing hypothesis: sibling techniques go untested; (b) Expert review of every decoy: no source read gives an agreed boundary; (c) Drop the applicability form: no cost recorded.
- Designers differed: The measurement designer read both as instances of the technique; the technique designer filed attaining a supremum under another method and decreasing closed sets under the finite intersection property, a relative.
- Bears on H3, H10, P4. Fields: C, D, G. Could be settled by: research, then owner ruling.

**Q71.** Can generated or hand-made variants of an exercise item, and their keys, be trusted, and by what check?

- *Changes the design.* Arose: When exercise items were multiplied by generators and by hand-made tables, and three of the designer's own decoys proved wrong.
- Options: (a) Template families resting on one proved key lemma: small coverage; (b) AI-written variants checked in Lean: most keys here are not formal statements; (c) AI-written variants reviewed by a person: reviewer minutes nobody budgeted (Q100), and a reviewer's command of the material nobody checked (Q137); (d) No variants: no cost recorded.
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

- *Detail.* Arose: When the worked example of the tube proof on the unit square was faded in five stages after the full worked example, from reading it to proving the theorem with nothing given.
- Options: (a) Remove the last steps first: unknown for proofs; the evidence the designer recalled concerns procedures; (b) Remove the first steps first: the learner starts without the set-up; equally unknown; (c) Fade support and generality together or apart: together confounds them, apart doubles the material; (d) Treat the faded stages as exercises: the sequence then needs the exercise model.
- Bears on H16, P5. Fields: A, B, G. Could be settled by: prototype.

**Q75.** What is the key of an ordering item when the proof's dependency order is not fixed until small choices are made?

- *Detail.* Arose: When ordering items were written, the one made being linear, while the tube proof's slice step has three routes and so no fixed dependency order.
- Options: (a) Fix one route per item: correct orders along other routes are marked wrong; (b) Accept every linear extension of every route: authoring cost.
- Bears on H5, H6. Fields: E, G. Could be settled by: prototype.

**Q76.** How is a typed formula or set checked without a judge?

- *Detail.* Arose: When items asked for a typed formula or set, such as a closed subset of the plane whose projection is not closed, to be checked by rule.
- Options: (a) Numerical sampling: passes answers that are wrong off the sample; (b) Computer algebra: fails on unusual but correct forms; (c) Menus of templates: falls back to recognition.
- Bears on H19, H22, P3. Fields: G, K. Could be settled by: prototype.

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
- Bears on H13, H17, H22, H23, P2. Fields: A, F, G, L. Could be settled by: research, then owner ruling, then prototype.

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

**Q85.** How large is the entrance examination, and how is a profile filled for the clusters it cannot reach?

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

**Q90.** May a self-assessed item move a profile entry beyond 'reported'?

- *Changes the design.* Arose: When two self-checked items (write the tube lemma from memory and tick; say why the theorem holds in one sentence) and a prediction field were written. The run let the first write 'reported' and, under R18, a self-compared proof reach 'seen once' (assumed).
- Options: (a) Never: then there is little reason to record it; (b) Only to measure how well the learner's judgement matches checked results: no cost recorded; (c) As weak evidence: rewards the feeling of understanding.
- Designers differed: The measurement designer let self-assessment write only 'reported', one of its words for not knowing, and otherwise measure only the learner's calibration; the routes and explanations designers recorded self-comparison with a stored proof as low-confidence evidence (Q93).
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
- Options: (a) Knowledge only (H22 as written): two learners with the same holdings always get the same lesson; (b) Declared preferences ('pictures first'): cheap, respects H19; people misjudge what helps them (8.5, 'Self-judgement poor'); (c) Observed preferences from free choices: few events; following a preference narrows where H20 wants to widen; (d) A measured cognitive profile: nothing known to the designers supports it, and it invites labelling.
- Bears on H5, H16, H19, H20, H22. Fields: C, G, O, P. Could be settled by: research, then owner ruling.

**Q142.** Which facets of knowing does the profile distinguish for each kind of unit (statement, proof, technique, example), and are they derived from H1's three senses or set kind by kind?

- *Changes the design.* Arose: Two designs each gave four facets of knowing a technique, and one of the four differs, so their profiles cannot be compared cell for cell.
- Options: (a) One facet list for all kinds, from H1's three senses: uniform; ill-fitting for techniques and examples; (b) A list per kind, fixed by the library: fits each kind; four vocabularies to justify; (c) Facets read off the item forms: nothing to rule; the profile means whatever items exist.
- Bears on H1, H3, H17, H22. Fields: B, D, G. Could be settled by: research, then prototype.

**Q143.** Is the way an answer was judged (by rule, by formal check, by a model, by the learner) a recorded dimension of evidence with its own words, kept apart from the content states of P4?

- *Detail.* Arose: One design wrote 'machine-checked' on a learner's automatically marked answer, the words P4 uses for a state of content.
- Options: (a) A separate, named scale for how answers were judged: clear; one more vocabulary on the screen; (b) Reuse the content-state words: familiar; one phrase then means two different guarantees; (c) Record it but never show it: no clutter; the learner cannot weigh the profile's evidence.
- Bears on H22, P4. Fields: G, K. Could be settled by: owner ruling.

**Q144.** Is anything recorded when a learner reads an explanation, works a worked example, or is shown or told something (a technique named at the end of a lesson; a claim shown as 'false; witness beyond reach'; a list of where else a technique appears), given that P5 keeps progress on units only and later choices depend on what has been shown; and if so, as a status in the profile or as a log kept apart from it?

- *Changes the design.* Arose: One design kept no progress on explanations, yet a learner's profile recorded one as read, and one explanation's prerequisites needed a record that a pattern had been met. In the run (whose question on what a learner has been shown was merged here at revision), after the first lesson the technique had been met in two contexts and named, yet each facet read 'none', and whether later items are cued depends on such events.
- Options: (a) Nothing recorded: P5 as written; cue levels cannot be computed, and the same explanation or claim may be shown twice; (b) An exposure log kept apart from the profile, not evidence of knowing: selection and cueing can use it; a second record to keep and explain; (c) A status word in the profile ('read', 'shown'): one record; having been shown stands beside knowing on one scale, and reading may be taken for knowing.
- Bears on H3, H5, H17, H22, P2, P5. Fields: A, G, K. Could be settled by: prototype, then owner ruling.

**Q145.** How does the profile represent what a learner has met outside Archē (books, courses, uploaded notes), and can any item be treated as unseen by a learner who has studied elsewhere?

- *Changes the design.* Arose: Items meant to test unprompted choice assumed the system knows an instance is new to the learner; one such instance is a textbook exercise.
- Options: (a) Treat every instance as possibly seen: honest; evidence of unprompted choice is never clean; (b) Ask the learner each time: cheap; self-report, and the asking is itself a cue; (c) Use only instances written for Archē: likely new; a supply to author and to trust; (d) Read uploads as a list of things met: some coverage; needs AI at upload.
- Bears on H20, H21, H22, P2. Fields: G, H. Could be settled by: research, then prototype.

**Q163.** May a review of a unit repeat an item the learner has already answered, and how much does a repeated success count towards keeping the unit 'held'?

- *Changes the design.* Arose: Designer D3 set review demand on an assumed schedule against the distinct items of the cluster and concluded that review cannot be supplied unit by unit; the count assumes that a review may not repeat an item, which neither Q78 nor Q68 asks. The retrieval study read in full (Roediger and Karpicke 2006) re-tested one passage three times.
- Options: (a) Only items not met before: a success cannot be memory of the answer; on assumed figures review demand far exceeds the distinct items (Q78); (b) The same item again at widening gaps: supply is no limit; a success may show recall of the answer, not of the mathematics, and 'uncued' (R19) loses its meaning; (c) Variants from a template family with one proved key: more supply; a family has one idea, and hand-made variants here were wrong three times (Q71); (d) Review only through later work that uses the unit: no items spent; unproven for proofs and for choosing a technique (Q78).
- Bears on H13, H22, H23, P2. Fields: A, G. Could be settled by: research, then prototype.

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

**Q160.** Which way should a judge of typed proofs be tuned to err, and how is its error measured on this library's proofs, given that published judges have erred both ways?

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
- Designers differed: The making designer's reviewer sees only statement matches, rulings, sameness judgements and technique units; four other designs rely on a person reviewing proofs, item variants, step tags or unsourced glosses.
- Bears on H8, H10, P4. Fields: H, K, L. Could be settled by: owner ruling, then research.

**Q101.** Is a visible content state (P4) a property of a unit or of each separate claim about it, and what can 'machine-checked' mean for kinds that are not formal statements: a technique, an explanation, an example in one use?

- *Changes the design.* Arose: When 'machine-checked' was found to mean eight different things by kind of unit, and never to cover a technique or an explanation as a whole.
- Options: (a) One state per unit, set by its weakest claim: nearly everything stays draft; (b) One state per claim: a panel of badges on every unit; (c) One word with a different meaning per kind: the word misleads the learner; (d) Prose 'machine-checked' when claims map to checked steps and limits to counterexamples: glosses fall outside; (e) 'Machine-checked' means nothing for prose or a technique: P4 is two-valued for those kinds.
- Designers differed: The making designer held that an explanation or technique never reaches 'machine-checked' whole, showing badges per claim; the explanations designer gave a whole explanation the state, glosses excepted.
- Bears on H3, H10, P4. Fields: E, H, K, M. Could be settled by: research, then owner ruling, then prototype.

**Q102.** What does 'machine-checked' mean for a proof unit when the formal library proves the statement by another idea? Can a formal proof be tied step by step to the text a learner reads, and for which proofs is that worth its cost?

- *Changes the design.* Arose: When searches of the pinned Mathlib by name and conclusion found the theorem proved only by ultrafilters (a proof under another name would escape them), while the library also holds the tube proof and the closed-map proof for learners to read.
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

- *Changes the design.* Arose: When drafted statements overlapped sources nearly word for word, one proof kept the structure of an nLab proof, and the sources' licences differed. The licence half is law, which the vision statement puts out of scope for now; no field below can answer it, and it needs an owner ruling with legal advice.
- Options: (a) Clean room, writer sees only a facts note: another pass; a kept structure is still derived; (b) A share-alike licence for Archē: binds all later use, though wiki text may then be adapted; a legal question, out of scope for now; (c) Ideas only from reserved books: paraphrase checked by nobody.
- Bears on H11. Fields: K. Could be settled by: owner ruling.

**Q106.** What sets the order in which the library is built, when gaps on learners' routes (P9), if routes hold only statements and proofs, never demand second proofs, techniques or examples, and can bypass the theorem itself?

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

- *Detail.* Arose: One source keeps a permanent tag and a history per result, yet when the Stacks project reworded Definition 5.12.1 in 2021, after a reader's comment, from 'a finite refinement' to 'a finite subcover', Lemma 5.12.15 and Theorem 5.14.4, which use it, kept the old words; the two are equivalent, so nothing is wrong [O; one agent's reading of the site].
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

**Q164.** May a second agent's reading stand in for a person's review for some kinds of content, and if so, for which kinds, and what does the content state then claim?

- *Changes the design.* Arose: Finding F12 and Appendix G: in this session second agents, not a person, caught the slips in the notes, designs and drafts, while every stored proof survived re-derivation. P4 and designer D5's review plan name only a person; Q100 and Q137 ask what human review covers, not whether an agent's reading may carry part of it. Section 9.3 warns that second agents share the writers' blind spots.
- Options: (a) Human review only, as P4 words it: honest about who looked; the reviewed share falls as the library grows (3.9); (b) A second agent's reading as a state of its own, below human review: scales; shares the writer's blind spots, and P4 gains a fourth state; (c) Agent reading for the kinds a person rarely reads (reasons, must-know lists, item keys), human review for statements and proofs: matches where the errors here lay; needs catch rates measured by kind; (d) Agent reading only as a filter before human review: saves reviewer time; the state still claims a person looked, and what the filter passed unread is unrecorded.
- Bears on H8, H10, P3, P4. Fields: E, H, K. Could be settled by: research, then prototype, then owner ruling.

**Q165.** What may AI cost per unit authored and per learner act under H25 and P3, and how is that cost estimated before anyone uses the system?

- *Changes the design.* Arose: The designers invented token costs to make their designs run (1.5). The making designer costed authoring only and fixed two explanations and five exercises per unit without logging the choice; nobody estimated the cost of one judged proof or one tagged submission, on which Q93 and Q95 turn. Q60 and Q120 ask how many explanations and exercises a unit needs, not what the library may spend.
- Options: (a) No budget, make what each unit needs and count the cost afterwards: nothing to size the library or a learner's charge with before use; (b) A fixed allowance per unit authored, like the making designer's two explanations and five exercises: plannable; the number is nobody's argued choice; (c) Spending at use, charged at cost (H25): typed proofs can be judged (H20); an ordinary sitting is no longer free of live AI, against P3; (d) No spending at use (P3): every typed proof stays unjudged (F7).
- Bears on H8, H20, H25, P3. Fields: H, K. Could be settled by: research, then prototype, then owner ruling.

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
| A (47) | Q04, Q07, Q26, Q28, **Q32**, **Q44**, Q45, Q52, Q53, Q54, Q55, Q56, Q59, Q61, Q66, Q67, Q68, Q69, Q74, **Q77**, **Q78**, Q79, Q82, Q83, Q84, Q86, Q90, Q91, Q92, **Q108**, Q112, Q113, Q114, Q117, Q118, Q119, Q134, Q138, Q139, Q140, Q144, Q146, Q147, Q149, Q154, Q159, Q163 |
| B (70) | **Q01**, Q02, Q03, Q04, Q05, Q07, Q09, Q10, Q14, **Q18**, Q20, Q21, Q22, Q23, Q26, Q27, Q28, Q30, Q31, **Q32**, Q35, **Q37**, Q39, Q40, Q41, Q43, **Q44**, Q45, Q52, Q55, Q56, Q59, Q61, Q63, Q66, Q67, Q69, Q72, Q73, Q74, Q80, Q82, Q84, Q89, **Q108**, Q112, Q113, Q114, Q115, Q116, Q117, Q118, Q119, Q121, Q124, Q127, Q130, Q132, Q134, Q139, Q140, Q141, Q142, Q146, Q150, Q158, Q159, Q160, Q161, Q162 |
| C (38) | **Q01**, Q02, Q03, Q10, Q12, **Q18**, Q19, Q21, Q22, Q23, Q27, Q29, Q30, Q34, Q35, Q39, Q48, Q49, Q52, Q58, Q59, Q60, Q63, Q70, Q80, Q82, **Q108**, Q113, Q116, Q122, Q123, Q128, Q132, Q141, Q148, Q152, Q161, Q162 |
| D (42) | **Q01**, Q02, Q07, Q08, Q09, Q12, Q14, Q15, Q16, Q17, Q19, Q20, Q21, Q22, **Q32**, Q34, Q35, Q36, **Q44**, Q47, Q58, Q60, Q62, Q63, Q64, Q65, Q70, Q80, Q97, **Q108**, Q111, Q113, Q116, Q122, Q129, Q141, Q142, Q151, Q152, Q155, Q157, Q161 |
| E (62) | **Q01**, Q02, Q03, Q04, Q06, Q07, Q08, Q09, Q10, Q11, Q12, Q13, Q15, Q16, Q17, Q19, Q20, Q24, Q25, Q30, Q33, Q34, Q36, Q43, Q47, Q48, Q49, Q50, Q58, Q62, Q64, Q75, Q98, **Q99**, Q101, Q102, Q103, Q104, Q107, Q110, Q111, Q115, Q120, Q122, Q123, Q124, Q125, Q127, Q129, Q131, Q132, Q133, Q135, Q150, Q151, Q152, Q153, Q155, Q157, Q161, Q162, Q164 |
| F (38) | Q04, Q05, **Q18**, Q26, Q31, **Q37**, **Q38**, Q40, **Q44**, Q45, Q46, Q48, Q49, Q50, Q51, Q53, Q54, Q57, Q60, **Q78**, Q79, Q85, Q104, Q106, Q109, Q110, Q112, Q114, Q121, Q130, Q138, Q139, Q148, Q149, Q153, Q154, Q156, Q157 |
| G (75) | Q05, Q07, Q08, Q11, **Q18**, Q23, Q27, Q28, Q29, **Q32**, Q33, Q34, Q35, **Q37**, Q39, Q40, Q43, **Q44**, Q46, Q47, Q52, Q53, Q61, Q68, Q69, Q70, Q71, Q72, Q73, Q74, Q75, Q76, **Q77**, **Q78**, Q79, Q80, Q81, Q82, Q83, Q84, Q85, Q86, Q87, Q88, Q89, Q90, Q91, Q92, **Q93**, **Q94**, **Q95**, Q98, **Q108**, Q109, Q111, Q113, Q115, Q116, Q117, Q119, Q120, Q125, Q126, Q128, Q142, Q143, Q144, Q145, Q147, Q149, Q154, Q155, Q159, Q160, Q163 |
| H (26) | Q25, Q42, Q50, Q62, Q63, Q65, Q71, **Q93**, **Q94**, **Q95**, Q96, Q97, **Q99**, **Q100**, Q101, Q116, Q118, Q123, Q126, Q127, Q136, Q137, Q145, Q160, Q164, Q165 |
| I (19) | Q29, Q31, **Q38**, Q40, Q51, Q54, Q56, Q57, Q80, Q81, Q90, Q91, Q92, Q112, Q118, Q126, Q130, Q138, Q156 |
| J (10) | **Q18**, Q19, Q22, Q23, Q29, Q67, Q68, Q88, Q161, Q162 |
| K (44) | Q06, Q11, Q13, Q24, Q25, Q42, Q66, Q71, Q76, **Q93**, **Q95**, Q96, Q98, **Q99**, **Q100**, Q101, Q102, Q103, Q104, Q105, Q106, Q107, Q110, Q118, Q120, Q121, Q122, Q123, Q124, Q125, Q126, Q127, Q131, Q133, Q135, Q136, Q137, Q143, Q144, Q148, Q153, Q158, Q164, Q165 |
| L (9) | Q46, **Q78**, **Q100**, Q106, Q109, Q114, Q121, Q136, Q137 |
| M (10) | Q13, Q25, Q62, Q63, **Q99**, Q101, Q102, Q124, Q125, Q158 |
| N (1) | Q27 |
| O (11) | Q03, Q08, Q26, Q41, Q55, Q66, Q67, Q115, Q128, Q134, Q146 |
| P (9) | Q29, Q41, Q46, Q55, Q59, Q67, Q109, Q128, Q140 |

**Needing only a ruling by the owner (15):** Q09, Q10, Q24, Q30, Q36, Q38, Q39, Q42, Q43, Q50, Q64, Q105, Q129, Q137, Q143.

**Needing a prototype, alone or with something else (98):** Q03, Q06, Q08, Q11, Q13, Q15, Q18, Q19, Q25, Q26, Q27, Q28, Q31, Q32, Q33, Q37, Q40, Q44, Q46, Q47, Q48, Q51, Q52, Q55, Q56, Q57, Q59, Q62, Q63, Q65, Q66, Q67, Q69, Q71, Q72, Q73, Q74, Q75, Q76, Q77, Q78, Q79, Q83, Q84, Q85, Q93, Q94, Q96, Q98, Q99, Q101, Q102, Q103, Q104, Q106, Q107, Q108, Q110, Q111, Q112, Q114, Q117, Q119, Q121, Q123, Q124, Q125, Q126, Q130, Q131, Q133, Q134, Q135, Q136, Q138, Q139, Q140, Q142, Q144, Q145, Q146, Q147, Q148, Q149, Q150, Q152, Q153, Q154, Q155, Q156, Q157, Q158, Q159, Q160, Q162, Q163, Q164, Q165.

## 6. What the attempt says about each hypothesis

The verdicts below say what happened when the hypothesis was applied, as written, to this one theorem by designers who could not ask anyone. They are not verdicts on whether a hypothesis is true. Every verdict is this report's own inference from one case [I]. The question numbers point into section 5.

Six verdicts are used, and no others.

- *Held up*: applied as written; nothing in the case went against it.
- *Needs sharpening*: a term or parameter it leaves undefined had to be chosen before it could be applied; the sentence can stand once that term is defined. The row names the term and, where the run chose it, the assumption of the run (R1–R23, section 3.3).
- *Broke as written*: some words of the sentence would have to change, not only be defined, for it to fit this case. The row names the words. It does not mean the idea behind the sentence is wrong.
- *In conflict with* another hypothesis or proposal: each can be applied alone, not both together, on the reading the row states.
- *Touched only*: the case exercised it in passing or not at all; nothing follows.
- *Out of scope*.

A row may give one verdict for each clause, or add a conflict to another verdict.

| | Verdict | What happened on this theorem | Questions |
|---|---|---|---|
| H1 | Needs sharpening ("illuminates"; which neighbours) | The first sense had rule-checked items up to following and rebuilding a proof; producing one had judged items only, apart from a formal item that needs Lean; with no live AI judged items get no verdict and reach "seen once" at most (R18). In the second, logical use had items; "illuminates" had none, and seeing a connection unprompted none that was neither cued nor judged. A reason for "illuminates" can be checked in its mathematical half when the link is a reinterpretation proved by a bridge, the older schema's sense; what a learner comes to see by it cannot. The third sense needs refutations, as negated theorems or as a kind of their own, beside true neighbours: seven of the thirteen tried survive for two factors. No rule says which neighbours belong. | Q32, Q35, Q07, Q113 |
| H2 | Touched only | Depth and breadth inside one cluster existed only by convention. No design showed breadth becoming depth, and nobody could say what the "point" is. | Q53, Q110 |
| H3 | Needs sharpening ("technique"; "where else") | A technique unit could be written. "Every proof shows where else its techniques appear" could be applied only after choosing which moves are techniques (R10, R11); the panel beside proof A then held nothing beyond this theorem and its lemmas, since what "appears elsewhere" depends on which proofs the library holds. Read as every move, proof A alone carries about twenty tags (designer D4). Showing the contexts in advance spends the instances that measurement needs. The ranking "just below theorems" was never put to a trade-off. | Q18, Q19, Q24, Q68, Q69 |
| H4 | Needs sharpening ("small"; where the hard cases go) | "Small" has no rule: four designers' cuts, differing in scope as well as grain, gave 83, 40, 38 and 40 units. The four kinds held the hard cases only by choices H4 does not make: a refutation as a negated theorem or a kind of its own (R5); the ultrafilter lemma as a theorem, as in the pinned Mathlib, with its dependence on choice recorded somewhere, or as a kind of its own (R7); the use of an example as a connection (R6), though connections carry text and needs and are no kind in H4; an idea as a grouping of proofs (R9). A technique that is also a theorem breaks P5's "exactly one kind", not H4. "Organic clusters" was not tested. | Q01–Q11, Q33, Q110, Q120 |
| H5 | Held up, and goes further (many proofs, each with its prerequisites); needs sharpening ("explanation"; "within reach") | Prerequisites belong to proofs, not theorems: shown by the closed box, whose three proofs need different things. They also differ between variants of one proof, between formulations of one statement and between uses of one example. Nothing checks that a list is complete. "Each idea many explanations" was not shown: every explanation of why the theorem is true was one proof's idea (F11). "A learner sees those within reach" needs a rule for reach (the run's R13) and for what is shown. | Q13, Q08, Q37, Q58, Q125, Q111, Q156 |
| H6 | Needs sharpening ("same idea") | Idea and packaging do separate. But grouping needs a stated test of "same idea" and someone to apply it (the run's R9); packaging differs in more than H6's three logical forms; one proof changes its idea with the definition of "proper"; one proof has two tellings that are not logical packagings. | Q12, Q14, Q17, Q58 |
| H7 | Touched only | Two moves (a defining move and a conjecturing move) could be written as units. Their steps are vague, their practice needs false neighbours in the library, and judging a learner's own definition needs a judge. | Q27, Q52, Q129 |
| H8 | Needs sharpening ("simpler", "shorter") | Mostly the measuring half was tested. Designer D5's six measures of "simpler" gave four orders; recounted on Appendix A, steps put B1 or A first, not C; "shorter" needs hours that have no source; a new proof can re-cut units. Agents reconstructed three proofs found in no source read (the standard textbooks were not read); on seed guesses one would be the cheapest unlock, none was reviewed, and nothing says what admits a new proof. Nothing tested a contribution to research. | Q47, Q42, Q122, Q123 |
| H9 | Needs sharpening (what showing unity takes) | A true unity was found (the tube lemma and the closed projection are one statement) and was still cut into two units and a bridge, under the run's R1. Unity came out as a bridge with a cost, not a yes or no. An unvetted unity claim arose beside it; only checking tells them apart. | Q01, Q12, Q34, Q63 |
| H10 | Needs sharpening ("checked against Lean") | "Checked against Lean" must say which claim is checked. For this theorem the upstream library proves the statement by a proof the repository did not teach, from a definition it did not teach, and the retired check confirms only that a name exists. Nothing was compiled in this attempt. | Q99, Q101, Q102, Q103 |
| H11 | Needs sharpening (the fallback; "importance") | The formal half of the fallback (Mathlib, Tau Ceti) defaults to the filter definition, the subset form and the ultrafilter proof; the free books the owner selects may pull the other way, and which governs needs a ruling. Of three formulas for importance relative to a goal, two ranked the same units in opposite orders as the cut folds thm-closed-projection, and the third had no data. Writing in Archē's own words forces a house ruling wherever sources disagree. No programme syllabus or Groupprops page was read, and textbooks in leading series were cited from memory. | Q48, Q104, Q105, Q10 |
| H12 | Touched only | The units beneath the cluster (logic, sets, induction, the real numbers) were left as an undefined background by every designer and by the run (R4). Nobody designed the first weeks of a learner at the stated starting point. | Q05, Q41 |
| H13 | Touched only | No course structure was tried. Nothing in the cluster reached a state that could be called complete, but under R18 and R19 a typed proof never passes "seen once", so that shows nothing about H13. Hours need an endpoint (P7) and a dated target (H21) sets one; both sit uneasily with "nothing is ever completed". "The lesson on a theorem" is not one event for a learner who returns. | Q46, Q54, Q83 |
| H14 | Needs sharpening ("from a target down"; what a lock does) | Arrival from three directions gave three lessons. No designer built study from a target down; a naive descent written for this report, not attacked separately, met three points it could not decide (which proof to descend through; whether a gap with no unit stops it; what is recorded for a proof read above unread lemmas) and left the profile unchanged (R15). "Any unit at any time" collides with locking unless a lock forbids nothing, as the run assumed (R14). | Q112, Q44, Q45, Q05, Q38, Q26 |
| H15 | Needs sharpening ("fully intelligible"; "within reach") | Under the run's rule (R13), which counts no technique or background, a stored proof (A′) and a reconstructed one outside the cut need nothing beyond the statement, so "at least one proof within reach" decided nothing here; a rule that asks more of a proof's citations, or counts the technique A′ uses, would make it decide. "The statement" is a family of forms. No two designers computed reach with the same rule. The debts that made sense were a bridge theorem and a logical principle, not computational results. | Q37, Q44, Q39, Q09, Q121 |
| H16 | Touched only | No curriculum was computed; designer D2's one rule used introductory sources as a stand-in for programme syllabuses, none of which was read. Math Academy's principles were not applied; their published account was read in part afterwards (section 8.5). | Q49, Q114 |
| H17 | Needs sharpening ("progress on connections"; thickening) | Progress on a connection could be recorded for recognising it and for using it when told, not for seeing it unprompted. To hold progress, connections had to carry text and prerequisites of their own. Under R19 nothing was held after the first sitting, so all next-day work extended, and whatever thickens by a connection also extends: thickening and extending are not disjoint. The unprompted level stays empty under R18. | Q32, Q33, Q53 |
| H18 | Needs sharpening ("found") | Recommending what to find is possible; knowing what was found is not, without a judge (R18). Titles, lists and panels announce the results a learner is meant to find. | Q52, Q130 |
| H19 | Needs sharpening ("out of the way") | Free choice could be written into the described sitting (two overrides); no sitting was run. It sits uneasily with showing technique links unasked, with hiding instances for measurement, and with every way tried of writing mathematics back. Whether the hours are spent inside Archē was not tested. | Q57, Q69, Q96 |
| H20 | In conflict with P3, for proofs in free prose, if entering one belongs to an ordinary sitting; needs sharpening (the standard of rigour) | With no live AI in a sitting (R18), the system could not check a proof typed in prose, nor tell a complete proof from one that names "the usual argument". P3 is unruled and speaks of an ordinary sitting, and H25 charges at cost for AI, so a paid, judged sitting is left open; with a live judge, reliability is unknown. A proof typed in Lean can be checked with no AI, but the check says the statement is proved, not by which proof, and needs a learner who writes Lean. The standard a proof is checked against was never stated. Recognising techniques failed without a model on three typed proofs; showing other approaches was not tried. | Q93, Q94, Q95, Q98, Q116, Q127 |
| H21 | Touched only; in conflict with P7, for dated targets | One dated target was computed; the date forces hours into view, while the run shows none (R15), so it could not say whether a route meets the date. No upload was worked through. | Q50, Q51 |
| H22 | Needs sharpening ("faithful"; "stated confidence") | A profile entry needed several facets and several marks. "Stated confidence" has no meaning without a reference class and a judge's error rate. Nothing outside Archē's own items could show a profile to be false. | Q77, Q79, Q80, Q108, Q119 |
| H23 | Needs sharpening ("un-learning") | Only the first duty was tried, and under R18 and designer D2's rule for the protected set it had no object here: a typed proof never passes "seen once", so the proof never entered the protected set. "Forgotten" has no defined event for a proof meant to be rebuilt, not recited. On assumed figures, review asked for far more items than exist, if a review may not repeat an item. The engine was never written as a rule. | Q78, Q82, Q83, Q84, Q163 |
| H24 | Touched only | A profile made of status words is not obviously something two learners can match on. | Q81 |
| H25 | Touched only | If judging a proof costs money, the learner who does not pay has a thinner profile. No cost of one judged proof was estimated. | Q93, Q165 |
| H26 | Out of scope | | |
| H27 | Touched only ("at full depth"); out of scope (sibling platforms, sync) | One theorem at full depth brought a folded cut of 46 units, the questions of section 5, a table of 56 cells on neighbours, choice principles and a question independent of the usual axioms. | |
| P1 | Held up | No design needed points or comparison. But a truthful profile shown to its owner can act as a scoreboard, and estimating anything from other learners' data may be a comparison. | Q81, Q109 |
| P2 | Needs sharpening ("ordinary work") | Material the learner already knows never shows up in ordinary work. Review probes chosen for what they reveal are an examination by another name. | Q78, Q85, Q86 |
| P3 | In conflict with H20, for proofs in free prose, if entering one belongs to an ordinary sitting | Reading, rule-checked items and prepared questions need no live AI. Judging a proof typed in prose, and recognising its techniques, did; a formal check needs none but needs a learner who writes Lean. Help for a stuck learner was not designed. P3 speaks of an ordinary sitting and H25 charges at cost for AI, so whether a paid, judged sitting is an exception is open. | Q93, Q95, Q118, Q127 |
| P4 | Needs sharpening (what a state is a state of) | As one state per unit it misleads: "machine-checked" was eight different claims by designer D5's count (3.9 carries seven of its kinds onto the cut), never covers a technique or an explanation as a whole, and for a proof unit means nothing when the formal library proves the statement another way. A state per claim would keep three states and change what they attach to. "Reviewed" is out of reach for most content with one reviewer, as the earlier model and designer D5 assumed; the vision fixes no number. | Q99, Q100, Q101, Q102 |
| P5 | Broke as written ("exactly one kind"; "attached to units") | "One thing" is undefined for two formulations of one statement. "Exactly one kind" fails for a technique that is a theorem. Explanations attach to proofs or connections, worked examples to pairs, exercises to several units. A lesson could not be computed without preferences that do not exist, and pieces written apart, with no shared notation, did not read as one text. | Q01, Q19, Q58, Q61, Q120, Q124 |
| P6 | Needs sharpening ("can be checked"; "no connection is known") | Every connection of the cut could be given a reason; none was checked by machine, and six of the ten types need their own form of reason. For "illuminates" only the mathematical half of a reason can be checked. "No connection is known" needs a scope and a date: two of three candidate entries for it were wrong. | Q33, Q34, Q35, Q36, Q125 |
| P7 | Needs sharpening (what hours measure); in conflict with H21 for dated targets | Hours were estimated as seed guesses and used to choose routes; none has a measured source, and designers took them to measure different things, a first lesson or a first unaided reproduction. A dated target forces them into the learner's view. | Q45, Q46, Q51 |
| P8 | Touched only | The two taught proofs and the cover definition were found in no upstream formal library searched: Mathlib by name and conclusion, Tau Ceti in 23 of its 49,848 Lean files. Mathlib holds the cover form as a theorem. Nothing was compiled, P8's reason (upstream libraries keep one proof per result) was not tested further, and contributing proofs upstream, which H10 allows, was not weighed. What was found points P8's way. | Q102, Q103, Q107 |
| P9 | Needs sharpening (what a route contains) | Under the run's routes, which hold statements and proofs and count no technique (reach as in R13), gaps never asked for a second proof, a technique or an example, and could pass round the theorem itself. A reach rule that counted the techniques a proof uses would demand the technique; second proofs and examples would need another rule, such as H17's thickening. Gaps did expose missing units. | Q106, Q37, Q121 |

## 7. Objections of the second agents, and answers

### 7.1 How the attack was run

Seven second agents read the assembled report as first committed, each with one brief, and tried to show it wrong, overstated or unsupported. They could read every working file of the session, and several opened the sources themselves. Their briefs were:

- mathematics of section 2 and Appendix A (11 objections, ids MP-1 to MP-11);
- mathematics inside the design (sections 3.1 to 3.10, Appendices B to F) (22 objections, ids MD-1 to MD-22);
- findings F1 to F6 (35 objections, ids FA-1 to FA-35);
- findings F7 to F13 and the verdicts of section 6 (54 objections, ids FB-1 to FB-54);
- sources, read-status and grades (18 objections, ids SO-1 to SO-18);
- the list of decisions (section 5) (39 objections, ids QU-1 to QU-39);
- the acceptance criteria, the summary and privacy (34 objections, ids CR-1 to CR-34).

They raised 213 objections: 1 fatal to the claim, 67 needs correction, 52 needs qualification, 93 minor. Each was answered by the agent that revised that part of the report, or, for the summary and section 9, by the session; the session read every answer. 181 were accepted, 30 accepted in part and 2 rejected. Every accepted objection changed the text, in a few cases in a file held by another reviser or by the session; the tables below give each objection in short, the response and what was done. A further agent then re-checked every passage of mathematics that the revision changed, and another checked the findings, verdicts and answers against one another (7.9).

The one objection graded fatal (FA-1) was right: the repository's second route is not the proof that is one idea with the first, under the meaning of "proper" its node names. Finding F2 was rewritten.

### 7.2 Objections to the findings

**Section 4 as a whole.**

| id | kind, weight | objection | response | answer |
|---|---|---|---|---|
| FA-35 | inconsistent, minor | Section 4 says 'all twelve' and the contents 'F1 to F12', but there are thirteen findings. | accepted | Section 4's introduction now says 'All thirteen'. The contents file already reads 'Findings F1 to F13'. |
| FB-34 | criterion not met, needs correction | The count is wrong, and no attack brief names F13, so the criterion that every finding was attacked is not met for F13. | accepted in part | Count fixed; the contents already say F1 to F13. F13 was attacked: the findingsB batch holds four objections on it (SO-1, SO-3, SO-15, CR-7). |

**Finding F1.**

| id | kind, weight | objection | response | answer |
|---|---|---|---|---|
| FA-5 | unsupported, needs qualification | 'Probably its own cover-form definition' prejudges Q103; Mathlib already holds the bridge isCompact_iff_finite_subcover. | accepted | Replaced: whether Archē's formal proofs use Mathlib's definition with its bridge isCompact_iff_finite_subcover (section 2.6) or a cover definition of Archē's own is open (Q103). |

**Finding F2.**

| id | kind, weight | objection | response | answer |
|---|---|---|---|---|
| FA-1 | wrong, fatal to the claim | The repository's second route is proof B2, which adds the converse S9, so F2's heading ('one idea; the second idea lies elsewhere') is false. | accepted in part | Right under universal closedness, the run's definition: the route is then B2, which adds an idea. Under 'closed, with compact fibres' it is B1, one idea with A (section 2.7). F2's title and Found now say which holds when. |
| FA-3 | overstated, needs qualification | F2 states as fact that B1 is the tube-lemma proof step for step, though 2.4 rests this on one translation, loosely read tests and complements, an open question. | accepted | Found now says B1 translates step for step only if passing to complements adds nothing (Q151), on one author's translation re-checked once; Confidence puts 'step for step' under Medium. |
| FA-4 | unsupported, needs qualification | The split of one fact into two units and a bridge follows from the assumed rule R1, not from the attempt; presenting it as a result is circular. | accepted | Means now says that under R1 (assumed; Q01) the one fact became two units and a bridge, and that whether H9 wants one unit or two is open. |
| CR-3 | inconsistent, needs correction | F2's title contradicts its body and sections 2.4 and 2.7: the repository's second route is B2, which adds an idea; a shared lemma is not one idea. | accepted in part | Title and Found rewritten: B2 shares the key lemma and adds an idea; the route is B2 or B1 depending on how 'proper' is defined (2.7). Section 6's H6 and H9 rows are another file; flagged. |

**Finding F3.**

| id | kind, weight | objection | response | answer |
|---|---|---|---|---|
| FA-6 | wrong, needs correction | The four unit counts do not cover the same ground: they differ in scope, three were by-products of other tasks, and one designer's fold breaks P5. | accepted | F3 now says only one designer was set to cut units (1.2) and that the cuts differ in scope and grain (3.1), so the counts show only that neither H4 nor P5 fixes either. No common-scope count exists without invention. |
| FA-7 | overstated, needs correction | Explanations did attach to single proof units; what failed was serving a proof's variants, and one explanation attached to a connection. | accepted | Per 3.4, three of four explanations attach to one proof unit each; the picture, told for A′, did not serve A; the fourth attaches to a connection. F3 now says this. |
| CR-11 | inconsistent, needs correction | The four counts are not of the same ground; 3.1 explains them partly by scope, so the spread overstates how much the unit rule varies. | accepted | F3 now says the cuts differ in task (1.2), scope and grain (3.1), so the counts show only that neither H4 nor P5 fixes scope or grain. No like-for-like count exists without invention. Summary and section 6 flagged. |

**Finding F4.**

| id | kind, weight | objection | response | answer |
|---|---|---|---|---|
| FA-10 | overstated, needs qualification | 'The second clause decided nothing' follows from the assumed predicate R13, not from H15; D2's rule, or counting techniques, would make it decide something. | accepted in part | Tied to R13 (Q37) in title, Found and Confidence. D2's rule as written asks 'proved' of a proof's citations, though D2 itself concluded reach comes with the statement; the Found says both. Confidence: High on A′'s needs, Medium otherwise. |
| FA-12 | wrong, needs correction | Grading the must-know lists [M-here] presents one agent's unchecked judgement as mathematics; the critic found other designers' lists wrong. | accepted | Evidence now says the lists were rebuilt by one agent and checked by no second (Q125), notes the critic found three of D2's lists wrong, and grades them [I]; High confidence now rests on section 2.2's re-derived proofs. |
| FA-13 | overstated, needs qualification | A rule keeping records well founded is known (least fixed point; knowledge-state accessibility), so the gap is a design omission, not an unstated rule. | accepted in part | Now 'no designer applied' such a rule, and candidates are named from Q111's options; which to adopt stays open (Q111). That reading fields F or G would have avoided it is not shown; the knowledge-space source is not in section 8.5. |
| FA-15 | unsupported, minor | F4 lists P6 and P7 under 'Bears on' but says nothing about either. | accepted | P7 dropped. P6 kept, with a sentence in Means: nothing checks that a list of needs is complete (Q125), and P6's reasons cover only the needs listed. Section 6's P7 row does not cite F4. |

**Finding F5.**

| id | kind, weight | objection | response | answer |
|---|---|---|---|---|
| FA-16 | overstated, needs qualification | 'Four equivalent formulations' overstates one agent's proofs and an unchecked translation; a statement unit linked to a technique unit would satisfy P5. | accepted in part | First part accepted: three forms proved equivalent by one agent, a fourth by an unchecked translation. Second rejected: two units for one fact is Q19's option (a), with stated costs, and Q19 is open; F5 now cites it. |
| FA-17 | overstated, needs qualification | The supremum case is about which proof each designer read, which H3 allows; only the finite-intersection case is a real dispute about the boundary. | accepted in part | F5 now rests the boundary dispute on the finite-intersection case (Q21) and says the supremum case may be two readings of different proofs, unsettled [I]. The objector's own proof by the technique was not added unchecked. |
| FA-18 | overstated, needs qualification | 'Only decree stops the regress' is unfalsifiable; the five tests do stop it downwards at an unmeasured cost and are merely unargued. | accepted | F5 now says no argued rule stopped the regress: the five tests stop it downwards, unargued and at an unmeasured cost; the frequency rule does not (3.7); nothing bounds it upwards or sideways. Title changed to match. |
| FA-20 | wrong, minor | 'Frozen since 2010' conflates two facts: the Tricki stopped growing around 2010 and survives as a static snapshot of August 2020. | accepted | Per the testimony check (TE4), now reads: 'it stopped growing in 2010; read as its static snapshot of August 2020'. |
| FA-22 | wrong, minor | Tagging the reading of catalogues [O] lends it the grade of an observational study, though nobody was studied. | accepted | Retagged as this session's search of documents, with read-status in section 8.4, grade [I]. The same bare [O] in F9 is outside this batch's part of the file. |
| FA-23 | overstated, needs qualification | 'H3 cannot be built as written' is stronger than the evidence, which shows H3 under-specified for want of rulings. | accepted | Means now reads: H3 cannot be built without three rulings it does not make, followed by the three. |

**Finding F6.**

| id | kind, weight | objection | response | answer |
|---|---|---|---|---|
| FA-24 | wrong, needs correction | Both gaps named lie inside H1's second sense; the first and third senses got items, so 'two of three senses' is wrong. | accepted | Title and Found rewritten: rule-checked items exist in all three senses; 'illuminates' got no item beyond logical use; with no live judge, judged-only work (proofs, unprompted choices) cannot be scored. |
| FA-26 | wrong, needs correction | Items for unprompted seeing exist (closed-graph item, item 10); they are judged, like producing a proof, so the gap is the judge (F7), not H1. | accepted in part | Found now applies R18 alike to producing, carrying out and unprompted choice: judged-only, unscored (F7). Not fully: the connection item also needs a learner holding one end only (3.6, Q32), a limit beyond the judge. |
| FA-27 | overstated, needs qualification | An 'illuminates' item exists (self-report); H1 leaves 'illuminates' undefined, and readings such as special case or reinterpretation allow items. | accepted in part | Found now says 'illuminates' is undefined in H1 and every item found tested logical use or asked the learner (Q35). The proposed sorting item was never written, so 'easy to write' is not adopted. |
| FA-28 | overstated, needs qualification | D3 did define stated confidence, and no outside criterion was tried, so 'nothing outside could show a profile false' is unsupported. | accepted | Found now gives D3's definition (Q77), says the estimate turns on judge error and small classes, and says that no designer named a criterion outside Archē's items (Q108). |
| FA-30 | unsupported, needs correction | The tenfold ratio is arithmetic on invented figures and assumes each review needs a new item, though retrieval practice re-tests the same material. | accepted in part | Ratio kept, labelled 'on assumed figures' as the corrections sheet allows. Its premise is now stated: a shortage only if a review may not repeat an item, as D3 assumed. New open decision Q163 added. |
| FA-31 | overstated, needs qualification | The run avoided the clash with H3 by showing contexts after the attempt (Q69); what remains is the ordinary exposure problem of any item bank. | accepted | Found now says each instance can be spent once and H3's panel would name them unless it follows the attempt, as the run assumed (Q69). |
| FA-32 | unsupported, needs qualification | 'The part that separates understanding from competence' is an untagged philosophical claim with no source. | accepted | Softened to 'arguably the part closest to what separates understanding from competence' and tagged [I]; 'without a judge' added, so producing a proof falls in the same part. |
| FA-33 | overstated, minor | The wrong decoys are designer errors that belong under F12, not evidence that a sense of understanding cannot be measured. | accepted in part | F6 now states only the consequence 3.5 draws: two of the three were 'does not apply' keys, so such a key needs a proof (Q70). They stay in F6 as evidence about keys; F12 is outside this batch. |
| FA-34 | unsupported, minor | F6 lists P1 under 'Bears on' but nothing in it concerns points or leaderboards. | accepted | P1 dropped from F6's 'Bears on'. Section 6's P1 row does not cite F6. |
| CR-5 | wrong, needs correction | F6's title contradicts its body, the grid in 3.5 and section 6: both gaps named lie in H1's second sense. | accepted | Title now: 'Illuminates' got no checked item beyond logical use, and with no live judge prose proofs and unprompted choices could not be scored. Found and Means agree with it. |

**Finding F7.**

| id | kind, weight | objection | response | answer |
|---|---|---|---|---|
| FB-1 | overstated, needs qualification | F7's heading is false as worded: a proof typed in Lean can be checked with no AI, and controlled-language checkers exist; only free prose needs a live judge. | accepted | Heading and text now restrict the claim to free prose and say a Lean proof is checked with no AI. Controlled-language checkers are noted as raised in section 7 and not read here; their place is left to Q127 and Q96. |
| FB-2 | inconsistent, needs correction | The design already mitigates two of the formal check's three limits (lemma removal in 3.5, citation audit in 3.9); only the cost of writing Lean remains. | accepted in part | F7 now says lemma removal and a citation audit narrow those two limits, and that the cost of Lean remains (Q127). Not accepted that only one limit remains: neither mitigation was compiled or tried. |
| FB-3 | unsupported, needs qualification | 'Sharpest conflict' compares with nothing; P3 is unruled, with less standing, and P3's 'ordinary sitting' with H25 leaves room for a paid, judged sitting. | accepted | 'Sharpest' dropped. F7 now says P3 is unruled, with less standing, and speaks of an ordinary sitting, and that H25 leaves room for a paid, judged sitting; whether entering a proof is ordinary stays open under Q93, which already asks it. |
| FB-4 | overstated, needs qualification | The binding constraint is a judge's reliability, not P3; high confidence should attach only to free-prose checking needing a judge of unknown reliability. | accepted | F7's Means and Confidence reframed: what binds is the judge (Q93, Q160); P3 adds where AI may be spent. Confidence is high that free prose needs a live judge or a person, and reliability is marked unknown. |
| FB-5 | inconsistent, minor | F7 tags the model-judging studies 'one study of undergraduates'; section 8.5 and the source check say undergraduates in two. | accepted | Tag changed to 'undergraduates in two', and the second study (Zhao and others 2024) added, noting that its graders were classifiers trained on model embeddings, not a model reading the proof. |
| FB-6 | unsupported, minor | The sentence on help for a stuck learner sounds like a result, but hints were never designed and the sentence is close to a tautology. | accepted | F7 now says hints were not designed (Q118) and marks the rest as inference [I]: help at a point nobody foresaw can only be written in advance or given live. |
| SO-4 | inconsistent, needs qualification | F7 tags 'one study of undergraduates' and leaves out Zhao and others 2024, whose trained graders beat most human graders on induction proofs. | accepted | F7 now tags 'undergraduates in two' and reports Zhao and others 2024: classifiers on model embeddings, not a model reading the proof, matched the researchers' labels slightly more often than experienced human graders. Zhao stays in 8.5's row. |

**Finding F8.**

| id | kind, weight | objection | response | answer |
|---|---|---|---|---|
| FB-8 | wrong, needs correction | The factor of three is D2's explicit ×3 rule on different endpoints, and 25 against 75 minutes is two hands' guesses; both are seed ratios printed as findings. | accepted | Both ratios removed. F8 now says the designers took hours to measure different things (one multiplied by three for a first unaided reproduction; Q46) and that guesses for parts and whole came from different hands, so cut and guesser are not separated. |
| FB-9 | inconsistent, needs qualification | F8 prints sizes and then says their size is unknown; the structural claim about sums over units rests only on two hands' guesses. | accepted | The figures are gone (FB-8). Confidence now reads: medium that orderings depend on holdings, on what hours measure and on what routes contain; the size of any instability unknown, every figure being a seed guess. |
| FB-10 | inconsistent, needs correction | On the run's cut there is no flip: 3.9 says A comes before C or ties, by holdings; the flip rests on a proof the cut lacks. | accepted | F8 now says the flip occurred on one designer's seed guesses, through a direct ultrafilter proof for n factors that the cut lacks (Q122), and that on the cut A comes before C or ties with it, by holdings. |
| FB-11 | overstated, needs correction | The bad-point route holds only on D2's seeds; every unit is unreviewed; the Heine–Borel bypass is a standard route, so calling it an instability is a value judgement. | accepted | F8 now says 'on designer D2's seed guesses' and 'checked only by its author and found in no source read' (Q42), and treats the Heine–Borel bypass as possibly the usual route (textbooks unread), its fault depending on what a route should value (Q45). |
| FB-12 | overstated, needs qualification | 'P9 never asks for a second proof, technique or example' follows from the run's routes of statements and proofs and from R13, not from P9. | accepted | F8 now says this held under the run's routes, which hold statements and proofs and count no technique (3.9; R13), and that what a route contains is open (Q37, Q106). The P9 row says the same. |
| FB-13 | overstated, minor | Only two importance formulas discriminate, ordering units oppositely; the third had no data; the technique's zero follows from counting citations only. | accepted | F8 and the H11 row now say two formulas ranked thm-product-2 and thm-tube oppositely as the cut folds thm-closed-projection (F8 adds that with B0 folded one ties them), the third had no data, and a technique scores zero unless its tags count. |
| FB-14 | overstated, minor | 'No estimate of study time has a source' is too strong: the earlier model held minute estimates and set them against lecture counts, a crude external reference. | accepted in part | F8 now says no estimate was measured or calibrated, and that the retired minutes are an author's guesses, set in the older model only beside lecture counts. A lecture count stays a check, not a source of the estimate. |
| FB-15 | overstated, needs qualification | The summary gives one cause, unfixed units, for all of F8; the body shows others: unsourced hours, the learner's holdings, and routes that leave out techniques. | accepted | F8's heading and Means now name three causes: unsourced hours, units not fixed, and routes holding statements and proofs only. The summary line lies outside this batch's files and is passed to the orchestrator. |
| FB-16 | missing, minor | F8's point that a route must value what it leaves behind is H17's thickening and H2's depth, yet F8 does not list them under 'Bears on'. | accepted | H2 and H17 added to F8's 'Bears on', and its Means now names H17's thickening and H2's depth. |

**Finding F9.**

| id | kind, weight | objection | response | answer |
|---|---|---|---|---|
| FB-17 | wrong, needs correction | F9 says 'the sources named in H11', but several sources compared are outside H11 and several H11 sources (syllabi, Groupprops, textbooks in series) were not read. | accepted | F9 now says 'the sources read', names which of the twelve in 3.9 are on H11's list and which are not, and says no syllabus or Groupprops page was read and textbooks in leading series were cited from memory. |
| FB-18 | overstated, needs correction | The summary drops 'misleading passages'; one of the seven is a stale link, one is not on this theorem's page, and most lie outside H11's sources. | accepted | F9 now splits the seven into four mathematical errors, two misleading passages and one stale pointer, says two are in a source H11 names, and says 'pages read around this theorem'. The summary line is passed to the orchestrator. |
| FB-19 | overstated, needs qualification | H11's fallback includes free books; only its formal half brings filters, subsets and ultrafilters, and using Mathlib as a source does not fix what is taught. | accepted | F9 now says the formal half defaults to filters, subsets and ultrafilters unless overridden, as the run's Lean plan does (Q103); free books may pull the other way; which governs is a ruling (Q104). The 3.9 'no technique' claim is flagged. |
| FB-20 | overstated, minor | ProofWiki's links at each step name the specific use of a fact, close to a reason and to per-proof prerequisites; 'nowhere with reasons' and 'none holds what H5 needs' overstate. | accepted in part | F9 now says no source states a reason, and that a link at the step using a fact, as on ProofWiki, locates the use and comes closest; the heading drops H5. A located link is still not a stated reason. |
| CR-28 | criterion not met, minor | Bare [O] tags on readings of documents (F5, F9, 3.9) name no population, and the M-tags are not mapped to the four kinds of evidence the criterion names. | accepted | F9's tag now reads '[O; documents read, no people studied]', and F12's names agents' written work. F5, 3.9 and a mapping of M-tags in 1.3 lie outside this batch's files and are passed to the orchestrator. |

**Finding F10.**

| id | kind, weight | objection | response | answer |
|---|---|---|---|---|
| FB-21 | wrong, needs correction | Section 3.10 contradicts 'mostly false': of thirteen two-factor neighbours seven are preserved and six fail, and the list is one agent's. | accepted | F10's heading and text now say six of thirteen fail for two factors and seven survive, that telling the theorem apart needs true and false neighbours and a rule for the list (Q113), and that the share belongs to one agent's list. |
| FB-23 | overstated, needs qualification | The technique explains the five rescues by a compact factor, not why the failures fail, nor normality, nor the properties that survive. | accepted | Heading and text now say the technique organises the five rescues and does not explain why the six fail. The claim about survivors was not added: two of the seven cite the theorem, whose proof uses the technique. |
| FB-24 | overstated, needs correction | 'A false statement has no kind in H4' is wrong: a refutation can be stored as a negated theorem proved by its counterexample, as Mathlib's Counterexamples library does. | accepted | F10 now says H4 can hold a refutation as a negated theorem, as the Counterexamples library does, and that whether the false sentence needs a kind of its own, as the run assumed (R5), is open (Q07). The H4 row agrees. |
| FB-25 | overstated, minor | The independence status arose in one cell, on uncountably many factors, sourced at second hand, and could be stored as conditional theorems; F10 and the summary overplay it. | accepted | F10 now says the status arose once, for a product of uncountably many factors far from this theorem, on sources read only in part, and names a pair of theorems under named extra axioms as one alternative (Q129). |

**Finding F11.**

| id | kind, weight | objection | response | answer |
|---|---|---|---|---|
| FB-26 | overstated, needs correction | 'Every explanation' is too wide: two were whole proofs, the not-obvious pieces and the finite-sets slogan are other kinds, and explanations of motive were never written. | accepted | F11's heading and text are now restricted to explanations of why the theorem is true, all by one designer, two of them whole proofs. The not-obvious pieces and the slogan are named as other kinds; explanations of finding or purpose were not written. |
| FB-27 | inconsistent, needs correction | 'Have no such example' confuses unwritten with impossible: these worked examples are listed as unwritten, and one for B2 is easy to write. | accepted | F11 now says B2 and C compute no finite subcover, so no worked example of that kind fits them, and one of another kind (projecting a closed set in steps, for B2) was not attempted (Q61). The ultrafilter claim was not added: unchecked here. |
| FB-28 | overstated, needs qualification | Blind design with no shared notation guaranteed non-composition; design files are not lesson pieces; 'four' counts one designer twice; the style guide and glossary are partial contracts. | accepted in part | F11 now calls the blind files' divergence expected and composition under one sheet untested. The count stands: four vocabularies, two of them one designer's, whose own pieces also clashed (3.4). The retired style guide fixes no notation; the summary line is flagged. |
| FB-29 | overstated, minor | One designer, four texts, two of them whole proofs, and counter-instances in the report itself fit low confidence, not medium. | accepted | Confidence split: medium that the four were each one proof's idea; low that explanations of theorems reduce to proofs in general; low to medium that independent pieces do not compose. |

**Finding F12.**

| id | kind, weight | objection | response | answer |
|---|---|---|---|---|
| FB-30 | missing, needs qualification | F12 omits that every proof in Appendix A survived re-derivation; the errors lay in artefacts and metadata, and no human baseline was taken. | accepted | F12 now says no step of the Appendix A proofs failed on re-derivation, that the errors lay in claims, keys, lists, labels and attributions, and that no human baseline was taken; the heading adds 'none in the stored proofs'. |
| FB-31 | unsupported, needs correction | 'One person with a small daily budget' is the earlier model's premise, no review was budgeted, and second agents caught the errors; human and agent review must be separated. | accepted | F12 marks the one-reviewer scarcity as the earlier model's premise [I], keeps the bounded-time point, says second agents caught the slips, and logs a new question on whether agent readings may carry some review (Q164). |
| FB-32 | unsupported, minor | F12 cites section 7 as evidence, but section 7 is still empty. | accepted in part | Evidence now cites Appendix G and 'the objections accepted in section 7', which says what part adds to the log. Section 7 is written in this revision round, so the citation resolves in the assembled report. |
| FB-33 | overstated, minor | 'Found in no source read' carries little weight because the standard textbooks were not read; the reconstructed proofs may be standard. | accepted | F12 now adds that the standard textbooks were not read (8.3), so the three reconstructed proofs may be standard. The H8 row says the same. |

**Finding F13.**

| id | kind, weight | objection | response | answer |
|---|---|---|---|---|
| SO-1 | wrong, needs correction | F13's 'no study read concerned mathematically mature adults' contradicts 8.5: Inglis and others 2013, Inglis and Alcock 2012 and Mejía-Ramos 2012 studied mathematicians. | accepted | F13 now says no study concerned mathematically mature adults as learners, and that the three studies including mathematicians examined how they read and judge short proofs, or interviewed them to build a model of comprehension. |
| SO-3 | overstated, needs correction | Structured proofs did beat plain text at recognising a summary (one of two proofs, significant), and Hodds and others compared training with a control activity, not plain text. | accepted | F13 now says structured proofs helped recognise a summary (reliably for one of two proofs) with no reliable gain elsewhere, e-Proofs matched plain text and were retained worse, and self-explanation training beat a control group on the same proofs. |
| SO-15 | overstated, minor | F13's account of the eighteen ignores rows resting on reviews and testimony with no stated population, and the proof rows include model judging of mostly machine-written olympiad proofs. | accepted | F13 now adds 'or on reviews and makers' accounts that name no population studied', and says the model-judging row's proofs were mostly written by models for competition problems, and undergraduates' in two studies. |
| CR-7 | wrong, needs correction | F13's 'no study read concerned mathematically mature adults' contradicts 8.5, which grades Inglis and others 2013 and Mejía-Ramos and others 2012 as studying mathematicians. | accepted | As for SO-1: F13 now says 'as learners' and names what the three studies that included mathematicians examined. |

### 7.3 Objections to the summary

| id | kind, weight | objection | response | answer |
|---|---|---|---|---|
| FA-2 | wrong, needs correction | The summary says the repository's two proofs are one idea; the repository's second route is B2, which adds the converse. | accepted | Right. Item 2 now says the two lemmas are one statement and that whether the repository's two proofs are one idea turns on how "proper" is defined, as revised F2 says. |
| FA-8 | wrong, needs correction | "Techniques had no place" is false: H4 lists techniques, and the cut holds two technique units. | accepted | Right. Item 3 now names formulations, false statements and logical principles only; the technique that is also a theorem is left to F3 and F5. |
| FA-9 | inconsistent, needs correction | The summary's "medium on the structural findings" contradicts the findings that state high confidence. | accepted | Right. The summary now says high that H4, P5 and H15 are under-specified on this theorem, medium on counts and single-agent proofs, matching F3, F4 and F12. |
| FA-11 | overstated, needs qualification | "A stored proof needs nothing beyond the statement" drops the run's reach rule R13, on which it depends. | accepted | Right. Item 4 now says "under the run's reach rule", as revised F4 does. |
| FA-14 | wrong, needs correction | And/or prerequisites were already in the retired schema as choice groups; only the cycles are new. | accepted | Right. The idea now reads: equivalences make prerequisite cycles, so reach needs a per-learner rule of well-foundedness. |
| FA-19 | inconsistent, needs correction | "Only decree stopped the regress" says it was stopped; section 3.7 says no rule stopped it upwards or sideways. | accepted | Right. Item 5 now takes F5's heading, "No argued rule says where techniques stop". |
| FA-21 | inconsistent, needs correction | "None read holds this technique" contradicts the summary's own remark that Mathlib holds it as theorems. | accepted | Right. Item 9 now says "as a unit"; the ideas list keeps "as Mathlib holds this one" as a theorem. |
| FA-25 | wrong, needs correction | "Two of H1's senses" is wrong: both gaps lie in H1's second sense. | accepted | Right. Item 6 now says "part of H1", naming what a result illuminates and unprompted choices, as revised F6 does. |
| FA-29 | wrong, needs correction | "Stated confidence has no reference" is false: designer D3 defined a reference class. | accepted | Right. The sentence was dropped from the summary; F6 says what confidence rests on (an unmeasured judge error and small classes). |
| FB-7 | criterion not met, needs correction | The summary drops F7's "today" and "free prose", and gives no consequence for several findings. | accepted | Right. Item 7 now takes F7's revised heading (free prose) and says what is open; every item now ends with a consequence. |
| FB-22 | wrong, needs correction | "The theorem's neighbours are false statements" is false: seven of thirteen neighbours hold for two factors. | accepted | Right. Item 10 now says six of thirteen neighbouring properties fail for two factors. |
| SO-2 | wrong, needs correction | "None on mature adults" is false: mathematicians were studied as judges; and seven of twenty-five is not "almost never". | accepted | Right. Item 13 says "most ... was not about proofs" and "none studied mature adults as learners"; F13's heading was changed to match. |
| QU-2 | overstated, needs correction | "14 block any design" is too strong: the run wrote a design past all fourteen by assuming answers. | accepted | Right. The summary now says much else hangs on them and the design passed each only by assuming an answer; 5.1's definition was revised to match. |
| QU-39 | inconsistent, minor | The contents line says F1 to F12, and section 4 says "all twelve"; there are thirteen findings. | accepted | Right. Both now say thirteen. |
| CR-2 | wrong, needs correction | The summary's "two proofs are one idea" contradicts 2.4, 2.7 and the retired node. | accepted | Right; same as FA-2. Item 2 rewritten. |
| CR-4 | wrong, needs correction | "Two of H1's senses" is wrong; both gaps are inside the second sense. | accepted | Right; same as FA-25. |
| CR-6 | wrong, needs correction | "None on mature adults" contradicts 8.5, which grades two studies of mathematicians. | accepted | Right; same as SO-2. |
| CR-8 | overstated, needs qualification | "High on the mathematics and the libraries ... attacked" overstates: library facts are medium, some proofs single-agent, section 7 was empty. | accepted | Right. Confidence now separates the standard mathematics and Mathlib (high) from anchor counts, wiki faults and single-agent proofs (medium); section 7 is now filled. |
| CR-9 | criterion not met, needs correction | Most summary items state a finding without what it means for Archē. | accepted | Right. Every item now ends with one clause of consequence taken from the finding's "Means for Archē". |
| CR-10 | wrong, needs correction | "Techniques had no place" is false; H4 names techniques. | accepted | Right; same as FA-8. |
| CR-12 | overstated, needs correction | Seven of thirteen neighbours are true for two factors. | accepted | Right; same as FB-22. |
| CR-13 | inconsistent, needs correction | "None read holds this technique" contradicts the ideas line on Mathlib. | accepted | Right; same as FA-21. |
| CR-14 | overstated, needs qualification | "Seven errors in wiki pages on this theorem" overstates: some are misleading passages or a stale link, near the theorem, and only three were confirmed. | accepted in part | Right on the facts (F9 now counts seven faults, four of them errors, three confirmed by a second agent). To stay within a page the count was dropped from the summary rather than qualified there. |
| CR-15 | inconsistent, needs correction | "Only decree stopped the regress" misstates 3.7, which says nothing bounds it upwards or sideways. | accepted | Right; same as FA-19. |
| CR-16 | overstated, needs qualification | The summary drops "today" and reads P3 more strictly than its text, which concerns ordinary sittings. | accepted | Right. Item 7 now concerns free prose and leaves open whether judged sittings exist, as revised F7 does. |
| CR-17 | overstated, needs qualification | "A stored proof needs nothing" reads as general; it holds here, under R13 and R9. | accepted | Right; same as FA-11. |
| CR-19 | inconsistent, needs correction | "14 block any design" contradicts section 3, which designed past them by assumption. | accepted | Right; same as QU-2. |
| CR-23 | missing, needs qualification | The summary names only breakages; H5, P1 and others held up, and H5 is listed under "broke". | accepted | Right. Item 4 no longer lists H5 under a breakage, and a line names what held up and points to section 6. |
| CR-24 | inconsistent, minor | "Medium on the structural findings" contradicts findings held at high. | accepted | Right; same as FA-9. |
| CR-25 | overstated, needs qualification | The and/or idea is not new; the 27 November record and the retired schema had it. | accepted | Right; same as FA-14. Only the cycles are listed as new. |
| CR-30 | criterion not met, minor | The contents block sits inside the summary, making it longer than a page. | accepted | Right. The contents are now a section of their own; the summary body is about 600 words. |
| CR-31 | overstated, minor | "The taught proofs need Archē's own Lean" is unconditional; F1 makes it conditional and the search was by name. | accepted | Accepted: the item now reads "taught proofs need Archē's own Lean to be checked"; F1 keeps the name-search caveat. |

### 7.4 Objections to the mathematics

| id | kind, weight | objection | response | answer |
|---|---|---|---|---|
| MP-1 | unsupported, minor | Wikipedia gives "Wallace's theorem" to the tube lemma itself, not to S7; the source naming the two-set form is Xu (2022), citing Engelking. Appendix G repeats the slip. | accepted | Right: the wikitext names the tube lemma; Xu's Lemma 4.10 calls the two-set form "Wallace's Lemma", citing Engelking 3.2.10. Section 2.1 now gives each name its own source; the Appendix G line is corrected. |
| MP-2 | overstated, needs qualification | "Proof C needs no induction" overstates: for variable n, picking n limits and closing a filter under n-fold intersections are proved by induction on n. | accepted | Right; the source said "no induction on the theorem". Now worded so, adding that the induction on n moves into picking the n limits (ZF, no choice principle) and n-fold filter intersections. Changed in 2.5, the 2.4 reach cell and A.9. |
| MP-3 | wrong, needs correction | The node's note concerns proving the projection closed, which B2 also does by B0; and whether the node's route is B2 or B1 depends on how "proper" is formulated. | accepted | Right on both. 2.7 now says the claim holds for B0, B1 and B2, and that the "packaging" claim depends on the formulation of meaning (a) (Q10): universal closedness (S10, the convention) gives B2, needing S9; closed with compact fibres gives B1. |
| MP-4 | inconsistent, minor | The B2 row says B2 needs continuous maps for a re-bracketing homeomorphism, but A.7 uses only that the re-bracketing bijection maps closed sets onto closed sets. | accepted | Right: A.7 step 1 proves the map open and bijective, hence closed; continuity is unused. The row now reads "as A without continuous map" and cites the closed bijection. In 3.1, the cut's B2 is said to inherit def-continuous-map from thm-rebracketing's homeomorphism statement (Q152). |
| MP-5 | wrong, needs qualification | "B2 never handles a cover of X × Y" is false: B2 applies S9 to X × Y, and S9's proof starts from an open cover of that space. | accepted | Right. A.7 now says B2's own steps never handle a cover of X × Y, and one is handled only inside S9. The 2.4 verdict rests on "S9 has no counterpart in A", not on this sentence, and stands. |
| MP-6 | overstated, needs qualification | Test 2 counts principles; B1 and Proposition 2.3 use excluded middle through complements and A does not, so "holds" for A against B1 needs qualifying or a stated classical convention. | accepted | Accepted, keeping the classical convention. 2.1 now says logic is classical (assumed; Q151) and excluded middle is not counted, the 2.2 table noting complements or contradiction. The 2.4 cell now reads "holds classically", noting complements in Proposition 2.3 and none in A. |
| MP-7 | wrong, minor | UniformSpace/Compact.lean is among the saved Mathlib files, identical to the checkout, so the S8 row's "not among the saved files" is false. | accepted | Right: cmp shows the saved copy identical. The clause is deleted; no read status is added, as the gatherer says full and the check lines 196-209. The same false clause on Ultrafilter/Defs.lean, saved later and identical, is deleted too. |
| MP-8 | inconsistent, minor | The logic column records B2's proof by contradiction but omits that C2 and C3, used by proof C, are proved by contradiction. | accepted | Right. The C cell now reads "ultrafilter lemma (in C3); C2 and C3 by contradiction", matching A.8 and the convention now stated in 2.1. |
| MP-9 | inconsistent, minor | In the S9 row, "the universe of X" uses Mathlib's name for the space whose compactness is concluded, which is Y in the report's S9. | accepted | Right. The cell now says "the universe of the space whose compactness is concluded (Y in S9)". The next cell's "ultrafilters on X" and pairs (x, ...) are renamed to match. |
| MP-10 | missing, minor | The example's proof that compact subsets are finite needs a countably infinite subset of an infinite set, a choice principle; in ZF an amorphous X breaks it. | accepted | Right. Re-derived: in a well-ordered set the first ω elements of an infinite subset give a countably infinite subset with no choice. The example now takes X uncountable and well-ordered, say ω₁, and says why. |

### 7.5 Objections to the design

| id | kind, weight | objection | response | answer |
|---|---|---|---|---|
| MD-1 | inconsistent, needs correction | The 3.3 row gives B1 thm-tube and the bridge through an unprinted folded proof of thm-closed-projection; Appendix A and 2.2 have B1 cite the direct proof B0. | accepted | Right. 3.1 now names the cut's folded proof (A.1 with Proposition 2.3) and says it is not B0. A new 3.3 paragraph gives both counts, B1 8 as folded and 6 with B0, and says the order of B1 and B2 turns on the folds. |
| MD-2 | inconsistent, needs correction | B2's list also takes thm-tube and the bridge from the fold, and def-continuous-map only because the shift is stated as a homeomorphism; A.7 needs about five units. | accepted | Right. The B2 row now marks def-product-n and def-continuous-map as artefacts of thm-rebracketing (A.7 uses an open bijection) and says pf-converse-km adds nothing. Counting no proofs of cited theorems: 8 as folded, 6 with B0, 4 with B0 and no artefacts. |
| MD-3 | inconsistent, needs correction | 3.9's counts B1 (8) and B2 (9) inherit the fold artefacts and count pf-converse-km but not pf-tube; on Appendix A the order of B1 and B2 reverses. | accepted | Right. One rule now: proofs of cited theorems are not counted. The row reads A′ 0, A 3, C 4, B1 and B2 8 each; 6 each with B0; with B0 and the shift as an open bijection, B2 4 before B1 6. |
| MD-4 | inconsistent, needs qualification | thm-tube's necessity (3 of 7), its used-by count (2) and 3.8's 'four and seven' for B2 depend on the unprinted fold; with A.5 they fall. | accepted | Right. 3.9 gives 3 of 7 as folded, 1 of 7 with B0, one more if A′ counts; used-by 2, or 1 with B0. 3.8 gives seven, or five with B0: proofs of cited theorems are not counted, so pf-converse-km is excluded, hence not six. |
| MD-5 | overstated, needs qualification | 3.1 says Bolzano–Weierstrass in ℝⁿ applies thm-seq-product-2 n − 1 times; that is true only of the coordinatewise proof, since bisection uses no product theorem. | accepted | Right; the source check itself says the subdivision route uses neither product theorem. The 3.1 row now says the coordinatewise proof applies it n − 1 times, a bisection proof none, and that background has no units, so the proof is not fixed (R4). |
| MD-6 | overstated, needs qualification | The 3.2 reason repeats the overstatement: it holds of one proof of the background theorem, so as a stored reason on the connection it cannot be checked. | accepted | Right. The reason now adds 'if proved coordinate by coordinate, and no product theorem if proved by bisection; which proof it has is not fixed (R4)'. |
| MD-7 | overstated, needs qualification | The 3.3 must-know list repeats the Bolzano–Weierstrass overstatement, naming a need that depends on an unstated choice of proof for a background fact. | accepted | Right. The list now reads 'applies thm-seq-product-2 n − 1 times if proved coordinate by coordinate, none if proved by bisection'. The line in 3.1's Errors found, printed as Appendix G, is qualified the same way. |
| MD-8 | overstated, minor | Appendix F says one closed-box proof goes through the product theorem for sequential compactness; that holds only for a coordinatewise proof of Bolzano–Weierstrass. | accepted | Right. The cell now reads 'one through Bolzano–Weierstrass, which its coordinatewise proof derives from the product theorem for sequential compactness'. Appendix G's stronger line is corrected in 3.1's Errors found. |
| MD-9 | unsupported, needs qualification | Appendix A prints none of the closed-box proofs or the folded Heine–Borel proof, so their 3.3 rows cannot be checked, yet 3.8 and 3.9 compute from them. | accepted | Right. 3.3 now says these rows were rebuilt from outlines in the gathering notes, are not printed in Appendix A and were checked by no second agent, and that 3.8's descent and 3.9's routes, necessity and build order rest on them. 3.1 agrees. |
| MD-10 | overstated, needs qualification | That the three closed-box proofs share no unit is an artefact of R4: they share the completeness of ℝ, which has no unit, so it is not evidence for H5. | accepted | Right. The sentence now adds 'though all three rest on the completeness of ℝ, which has no unit in the cut (R4)'. The five different lists of thm-product-2 still bear out H5. |
| MD-11 | overstated, minor | The learner-facing line 'it needs products of infinitely many spaces' can be read of every witness; βℕ refutes the claim with no product. | accepted | Right; the stored witness needs infinite products, others need not. The screen text now reads '(the library's witness needs products of infinitely many spaces)'. |
| MD-12 | inconsistent, needs qualification | Item 4 (ii) asks for a 'repair'; with Y compact line L3 still does not follow, so a learner answering 'none' would be marked wrong by rule. | accepted | Right. (ii) now asks 'Which added hypothesis makes the claim true'. The key 'Y compact' is then unique: the hyperbola refutes 'Y Hausdorff', and the hyperbola cut to [0, 1] × ℝ refutes 'X compact'. |
| MD-13 | unsupported, minor | 3.9's 'steps of the main argument: C; A after one lemma; B1 after two' is D5's, on a five-step A; Appendix A gives B1 4, C 5, A 6. | accepted | Right. The row is recounted on Appendix A for two factors: main argument B1 (4), C (5), A (6); lemmas cited A two, B1 two and two steps of A, C four and the ultrafilter lemma. D5's error is logged in Errors found. |
| MD-14 | overstated, minor | 'An argument that still reads as correct with countable for finite is wrong' is too broad: proof A breaks only at (F), which a learner may read past. | accepted | Right. Now: 'an argument that remains valid with "countable" for "finite" would prove claim-lindelof-product, which is false; a proof has a line where finiteness is spent'. |
| MD-15 | missing, minor | The countable case of Tychonoff for arbitrary compact spaces is not a ZF theorem either: Kelley's argument on countably many factors yields countable choice. | accepted | Right; re-derived here. The status cell adds that the countable case implies countable choice, by an argument after Kelley on factors Aₙ ∪ {∞} [M-here, one agent], and that the unprovability of countable choice in ZF was not read. |
| MD-16 | overstated, minor | Saying the search found no limit point compactness misleads: at the pin it appears through accumulation points, characterising countable compactness in T₁ spaces. | accepted | Right, and compact sets have such a lemma too. The sentence now says Mathlib has no definition of it, and that the property appears as a consequence of compactness and countable compactness, citing three declarations read at the pin. |
| MD-17 | unsupported, minor | The five faded stages and their interval-arithmetic checks are not printed, so the claim that they can be rule-checked cannot be verified from the report. | accepted | Right. 3.4 now says the stages are designer D6's, the first two on a strip [0, 1/20) instead of M, not printed and not re-checked, and rule-checkable only on the designer's account. 3.8's sitting row now says the same. |
| MD-18 | unsupported, minor | Item 8's Lean skeleton is not printed, has no key and was never compiled, yet it is counted among the twelve items and in the formal tier. | accepted in part | In part. The skeleton exists in designer D3's text, uncompiled, so the item is not empty. Item 8 now says it is D3's and not printed, and describes what it does; 3.5 says item 8 is printed only as a description. |
| MD-19 | inconsistent, minor | The 'Cycles' sentence on Heine–Borel describes a chain, not a cycle; the cycle is thm-closed-box as a special case of thm-heine-borel, whose proof cites it. | accepted | Right. The sentence now reads 'thm-closed-box is stored as a special case of thm-heine-borel, whose folded proof cites thm-closed-box'. |
| MD-20 | overstated, minor | 'The tube at 0 is what the compactness of X supplies' credits compactness with the wrong object: the tube comes from M; compactness makes finitely many tubes suffice. | accepted | Right. The sentence now reads 'Because 0 is a point of X, 𝒲 must cover the slice at 0, and here only M does; its tube absorbs every narrow tube near 0'. |
| MD-21 | overstated, minor | For continuous f on compact K, uniform continuity passes to unions of subsets by Heine–Cantor itself; what fails is a direct proof of the union clause. | accepted | Right. Now: 'the union clause cannot be verified for uniform continuity on a set without the theorem itself'. |
| MD-22 | unsupported, minor | Item 7's tolerance may accept (δ, 1/δ), which lies on the boundary /x/ = δ; the item does not say which condition carries the tolerance. | accepted | Right. The check now reads '/x/ < δ strictly and xy = 1 within a tolerance (Q76); the likeliest wrong answer, (δ, 1/δ), must fail'. |
| SO-12 | inconsistent, minor | The regeneration claim in 3.8 is tagged [assumed, not read; field A], but section 8.5 has no row for it, breaking the legend's promise in 1.3. | accepted | Right. The tag in 3.8 is correct; a row was missing from 8.5. It was added after the revision round, giving the claim with no source read, and F13's count now says two claims are listed with none read. |
| SO-14 | unsupported, minor | 'A slogan most sources teach' is a count nobody made; section 8.6 ties the slogan to Tao, Escardó and, at second hand, Hewitt. | accepted | Right. The cell now reads 'a slogan stated by Tao and by Escardó, each in his own words, and at second hand by Hewitt'; 'own words' because the testimony check found Tao writes 'similar to finite sets'. |
| QU-13 | missing, needs correction | No question asks whether techniques may require techniques and whether their order is editorial, computed or absent; Q111 covers statements only. | accepted | Right. Added Q161: may a technique's must-know list name techniques, and is their order drafted by an editor, computed from tagged proofs, or not kept. 3.7 cites it; citing it in F5 is outside this batch. |
| QU-14 | wrong, minor | The imported holding of '[0, 1] is compact' cites Q41, on non-logical prerequisites, which does not ask it; Q153 and Q05 are nearer. | accepted in part | In part. Q41 was wrong; it now cites Q05 and Q153. Q05 asks how the layer without units is recorded; Q153's options decide whether a need with no unit can carry a holding. No new question: the two carry both halves. |
| QU-15 | wrong, minor | The guess that the picture precedes the proof cites Q117, on the default first work on a proof; Q140 is the question on where an explanation goes. | accepted | Right. Step 3 now cites Q140. |
| QU-16 | inconsistent, minor | Step 7 says no cited question asks how many examples serve one role and which comes first; Q134 asks exactly that. | accepted | Right. Step 7 now reads 'guess: one failure, and this one (Q134)'. |
| QU-17 | wrong, minor | Step 4's guess, the lemma inside the lesson and before the citing proof, cites Q44 and Q112, which do not ask it; Q139 and Q140 are nearer. | accepted in part | In part. Added Q139 (Q139) and Q140. Q44 (one proof or several in a lesson) and Q112 (a proof read above an unread lemma) each cover part, so they stay. Adding the lemma's order to Q140's options is outside this batch. |
| QU-23 | missing, minor | 'Agents wrote every unit and nobody reviewed any' cites only Q101; the assumptions are also Q136 (who writes) and Q100 (review budget). | accepted | Right. Now '(assumed; Q136, Q100, Q101)', Q136 printing as Q136. |
| QU-24 | wrong, minor | D3's facet table cites Q79, on the grain of an entry, but Q142 is the question on which facets each kind of unit has. | accepted | Right. Now '(assumed; Q142, and Q79 for the grain)'. |
| QU-25 | missing, minor | No question covers facets for refuted claims, principles or connections, whose three levels 3.6 set; Q142 names four kinds only. | accepted in part | In part. Both sentences now cite Q142, with Q07 and Q09 for refuted claims and the principle, and Q33 for connections. Widening Q142's wording, in the fold list, is outside this batch; no near-duplicate question was added. |
| QU-35 | missing, minor | R21 also fixes what a technique unit holds (slots, cue, outline, failures); Q30 and Q124 cover only its name and words, and no question asks the schema. | accepted | Right. Added Q162: what a technique unit holds, how many slots it has, and whether slots are fixed per technique or set at each use. R21 cites it. |
| CR-27 | missing, minor | The report cites "the ticket" without identifying it or quoting its list. | accepted | Right. Section 3's introduction now names the ticket (issue 11 of the project's tracker) and quotes its list and its hard case. |
| CR-32 | inconsistent, minor | 'Seven errors surfaced only by redoing the mathematics and following links' contradicts the table above, where one was found by reading the wikitext. | accepted | Right. Now 'seven errors surfaced by redoing the mathematics, following links and reading the wikitext'. |

### 7.6 Objections to the verdicts

| id | kind, weight | objection | response | answer |
|---|---|---|---|---|
| FB-35 | inconsistent, needs correction | Only 'broke as written' is defined, its definition also fits 'needs sharpening' rows, and nine other verdicts are undefined, so the vision's stopping test cannot be applied. | accepted | Section 6 now defines six verdicts and uses no others. 'Needs sharpening': the sentence stands once a named term is defined; 'broke as written': words must change. Every row was regraded and names its term or words and the run's assumptions. |
| FB-36 | inconsistent, needs correction | The H1 row says only 'illuminates' failed; 3.5 and 3.6 say producing stops at following and rebuilding under R18; F6 said two senses failed: three accounts. | accepted | H1 row rewritten to match 3.5 and the revised F6: first sense up to following and rebuilding (producing judged only, R18); second, logical use yes, 'illuminates' and unprompted connection no; third yes. The summary's 'two of H1's senses' is flagged. |
| FB-37 | overstated, needs qualification | 'Needs false statements as things' is not shown: seven of thirteen neighbours are true, refutations fit as negated theorems, and the earlier schema's 'illuminates' as reinterpretation gives checkable reasons. | accepted | H1 row now says the third sense needs refutations, as negated theorems or a kind of their own, beside true neighbours (seven of thirteen survive), and that only the mathematical half of a reinterpretation link can be checked (Q35). |
| FB-38 | wrong, needs correction | H3's 'where else' clause was applied in 3.7 under R10 and R11; 'about twenty moves' assumes every move is a technique; that is needs sharpening, not broke. | accepted | H3 regraded 'Needs sharpening': the clause applied once moves were chosen as techniques (R10, R11), and the panel then held nothing beyond this theorem; 'about twenty tags' is attributed to designer D4's reading that every move is one. |
| FB-39 | wrong, needs correction | H4's failures are misattributed: technique-as-theorem breaks P5; the ultrafilter lemma is a theorem; example uses are connections; ideas are H6's groupings; refutations are negated theorems. | accepted | H4 regraded 'Needs sharpening' ('small'; where hard cases go). The row says each hard case fit only by a choice H4 does not make (R5, R6, R7, R9) and that technique-as-theorem breaks P5. 3.1's 'kinds H4 lacks' is flagged. |
| FB-40 | inconsistent, needs correction | The H5 row reports only the first clause; 'each idea many explanations' was not shown (F11) and 'within reach' is undefined (F4). | accepted | H5 now has a verdict per clause: held up and goes further for many proofs with their prerequisites; needs sharpening for 'explanation' (F11, Q58) and 'within reach' (R13, Q37, Q156). |
| FB-41 | inconsistent, needs correction | The H8 row says nothing tested finding a new proof, yet the session reconstructed three proofs absent from the sources read, one cheapest on seeds. | accepted | H8 row now says agents reconstructed three proofs found in no source read (textbooks unread), one cheapest on seed guesses, none reviewed, and nothing says what admits a new proof (Q122, Q123, Q42). Only a contribution to research went untested. |
| FB-42 | unsupported, needs correction | 'Held up' for H13 rests on nothing reaching 'held', an artefact of R18 and R19, and the row's own tensions call for sharpening. | accepted | H13 regraded 'Touched only': no course structure was tried, and the absence of completion follows from R18 and R19. The row names the tension with P7's hours and H21's dates. |
| FB-43 | inconsistent, needs correction | The H14 row says target-down study was not designed, but 3.8 holds a descent written for this report that met three undecidable points. | accepted | H14 row now says no designer built it, and that a naive descent written for this report, not attacked separately, met three points it could not decide (Q44, Q45, Q05, Q112) and left the profile unchanged (R15). |
| FB-44 | overstated, needs qualification | H15's empty clause comes from R13, which counts no technique or background; a rule counting techniques would not empty it, so 'broke as written' is unjustified. | accepted | H15 regraded 'Needs sharpening': the row says the clause decided nothing under R13, and that a rule asking more of a proof's citations or counting A′'s technique would make it decide (Q37), as the revised F4 says. |
| FB-45 | overstated, minor | No sitting was run, so 'free choice worked in the sitting' claims an outcome for a description. | accepted | H19 row now says free choice could be written into the described sitting (two overrides) and that no sitting was run. |
| FB-46 | overstated, needs correction | H20's failure depends on unruled P3; H25 allows a paid judge of unknown reliability; 'against P3' is a conflict; what remains is no standard of rigour. | accepted | H20 now reads: in conflict with P3 for proofs in free prose, if entering one belongs to an ordinary sitting (H25, Q93); needs sharpening for the standard of rigour. Technique recognition failed without a model; other approaches were untried. |
| FB-47 | overstated, needs correction | Judging a typed proof needs live AI only for free prose; help was never designed; P3's 'ordinary sitting' and H25 allow an exception; 'broke against H20' is a conflict. | accepted | P3 regraded as a conflict with H20 for free prose, conditional on Q93. The row says a formal check needs no AI but needs Lean (Q127), help was not designed (Q118), and P3 with H25 leaves a paid sitting open. |
| FB-48 | unsupported, needs qualification | 'One reviewer' is the earlier model's premise, not the vision's or a finding; P4's verdict should rest on 'machine-checked' covering eight different claims. | accepted | P4 row now says 'with one reviewer, as the earlier model and designer D5 assumed; the vision fixes no number'. Under the new scale P4 is 'needs sharpening' (what a state is a state of; Q101), resting on the eight claims. |
| FB-49 | inconsistent, needs correction | 'Held up' for P6 contradicts the H1 row on 'illuminates' and is generous: no reason was machine-checked and 'no connection is known' erred two times in three. | accepted | P6 regraded 'Needs sharpening': reasons written for every connection, none machine-checked, six types needing their own form, only half of an 'illuminates' reason checkable, and two of three 'no connection' entries wrong. |
| FB-50 | overstated, needs qualification | Estimates were made and used, so P7 still applies; cut-dependence rests on two hands' guesses; the date clash is with H21; 'broke for lack of hours' is undefined. | accepted | P7 regraded 'Needs sharpening (what hours measure); in conflict with H21 for dated targets'. The cut-dependence claim is gone; the row says seed estimates were used and designers took them to measure different things (Q46). |
| FB-51 | overstated, needs qualification | 'Held up' for P8 rests on thin evidence: nothing compiled, 23 Tau Ceti files searched, the cover form is a Mathlib theorem, the rationale untested, upstream contribution ignored. | accepted | P8 regraded 'Touched only'. The row states the search scope (Mathlib by name and conclusion; 23 of 49,848 Tau Ceti files), that Mathlib holds the cover form as a theorem, nothing was compiled, and upstream contribution (H10) was not weighed. |
| FB-52 | overstated, needs qualification | P9's 'never' follows from the run's routes of statements and proofs and from R13; the finding concerns one definition of a route, not P9. | accepted | P9 regraded 'Needs sharpening (what a route contains)': the row says the result held under routes of statements and proofs with reach as in R13, and that counting techniques, or thickening, would change it (Q37, Q106). |
| FB-53 | overstated, needs qualification | The H11 row names free books in the fallback and then ignores them; only its formal half defaults to filters, subsets and ultrafilters. | accepted | H11 row now says the formal half (Mathlib, Tau Ceti) defaults to filters, subsets and ultrafilters, that the owner's free books may pull the other way, and that which governs needs a ruling (Q104). |
| FB-54 | overstated, minor | H27's 'full depth' is in scope: the case shows what full depth costs for one theorem; only sibling platforms and sync are out of scope. | accepted | H27 split: 'touched only' for full depth, with what it brought here (a folded cut of 46 units, section 5's questions, 56 neighbour cells, choice principles, an independent question); out of scope for sibling platforms and sync. |
| CR-20 | inconsistent, needs correction | The H14 verdict denies the target-down mode was designed, though 3.8 holds a descent written for this report; 9.3 also calls that descent a sitting. | accepted | H14 now reports the descent and its three undecided points (Q44, Q45, Q05, Q112). Section 9 is outside this batch: the assembled draft of 9.3 still says 'a sitting', so the fix is passed to the orchestrator. |

### 7.7 Objections to the list of decisions

| id | kind, weight | objection | response | answer |
|---|---|---|---|---|
| SO-5 | inconsistent, minor | Q117 option (b) calls the self-explanation evidence one undergraduate study, recalled not read, though 8.5 records Hodds et al. 2014 as read in part, all three experiments. | accepted | Right. The source check read all three experiments in the accepted manuscript. Option (b) now reads: one paper of three experiments with undergraduates reading short number-theory proofs, read in part (8.5). |
| SO-13 | unsupported, minor | Option costs in section 5 make learning claims without tags or pointers: a wrong argument remembered (Q56, Q114), reading passive (Q117), misjudging what helps (Q128, Q159 (then numbered Q160)). | accepted | Right. Tagged Q56 (a), Q114 (a) and Q117 (d) [assumed, no source located; fields A, B]; Q117 (a) [assumed, not read; field A]. Pointed Q128 (b) to 8.5, and Q159 (d) to Roy et al. 2017 and Fuller et al. 2011. |
| QU-1 | inconsistent, needs correction | The top weight is defined as no end-to-end design being writable until answered, yet section 3 wrote one, assuming six blocking answers and leaving eight open. | accepted in part | Right. 5.1 now defines it: much of the design depends on the answer, and section 3 passed each only by assuming one or leaving its part empty. Not re-graded, for want of a test; Q79, Q136 and Q153 keep their weights, and 5.1 says so. |
| QU-3 | missing, needs correction | Q26 has no Designers differed line, though 3.7 and the critic record a three-way split on when the technique is named. | accepted | Right; the fourth layer marked the critic's contradiction covered without carrying it. Added: the technique designer names it at first meeting, the explanations designer after one earlier proof, the routes designer and the run (R12) after two contexts. |
| QU-4 | missing, minor | Q25 has no Designers differed line, though 3.7 records how the taggings split: two places, four proofs, five places, the run's four proofs. | accepted | Right. Added the split from the critic's contradiction and 3.7: the units designer tagged two places, not the preimage lemma; the making designer four proofs; the technique designer five places, the preimage lemma among them; the run four proofs (R11). |
| QU-5 | missing, minor | Q24 has no Designers differed line, though two designs took opposite sides on listing contexts with no proof held, and only the owner is to rule. | accepted | Right. Added: the technique designer allowed such a context only where a reviewed outline exists; the routes designer showed a learner four analysis contexts with no proof held. The owner now sees both positions. |
| QU-6 | missing, minor | Q19 has no Designers differed line, though designers disagreed on which declarations count as the technique, which decides every uses-technique edge. | accepted | Right. Added the three positions: the units designer linked the tube lemma to the technique by a connection; the technique designer counted citing IsCompact.induction_on as use and citing the tube lemma as not; the making designer named two other declarations. |
| QU-7 | missing, minor | Q21 has no Designers differed line, though the measurement and technique designers drew the technique's boundary differently on the same two statements. | accepted | Right. Added the split on attaining a supremum and on decreasing closed sets. The arose line no longer calls the two decoys wrong outright: it says one designer withdrew them as wrong. |
| QU-8 | missing, minor | Q70 omits the observed split between two designers behind 'no agreed boundary', so it reads as a hypothetical worry. | accepted | Right. Added the split, as for Q21. The arose line now says the decoys were instances on the measurement designer's reading, a slip that 3.7's error list had already named. |
| QU-9 | missing, minor | Q46 has no Designers differed line, though one designer multiplied the seed minutes by three and another added them as they stood. | accepted in part | Added: the routes designer multiplied the retired minutes by three, to a first unaided reproduction; the making designer added them as they stood. The split of one 25-minute figure is left out: it is seed arithmetic, which the report does not print. |
| QU-10 | inconsistent, minor | the entry then printed as Q155 (what a learner was shown) duplicates Q144 (what is recorded on reading an explanation): same three options, different weights and routes. | accepted | Right. Merged into Q144, which now covers reading and being shown or told. It takes the later entry's weight (cueing depends on it), route (prototype, then owner ruling), H3 and field A. Printed numbers after Q154 fell by one; numbers quoted by the skeptics above Q154 refer to the old numbering. |
| QU-11 | wrong, minor | Q76 should name fields G (exercise design) and E, and bear on P3, H22 and H20 rather than H19. | accepted in part | Added G, since checking typed answers is exercise design, and P3 and H22: no live judge, and what the check writes. Kept H19, since typed entry is interface. Not added: E, which does not cover computer algebra, and H20, which concerns entered proofs. |
| QU-12 | inconsistent, needs correction | Q105 bundles the own-words pipeline with the content licence, a question of law that the vision statement puts out of scope and no field can answer. | accepted in part | Right that the licence is law. Restored the merged record's out-of-scope note, which shortening dropped: owner ruling with legal advice, no field can answer it. Not split, since a licence entry would need a field and the licence is one option for the pipeline. |
| QU-18 | inconsistent, minor | Q78 omits field L, though 3.6 tags the implicit-repetition claim it cites 'fields L, F'. | accepted | Right. L added to Q78. The L row of 5.14 is computed from the entries and now lists it. |
| QU-19 | missing, needs qualification | No question asks what AI spending per unit authored and per learner act is admissible under H25 and P3, though one design fixed part of it silently. | accepted | Right; no existing question asks it. Added Q165: what AI may cost per unit authored and per learner act under H25 and P3, and how that is estimated before use. Four options; fields H and K. No seed figure is printed. |
| QU-20 | overstated, minor | Q85 states the seed figure 'well under a minute per cluster' as a premise of the question itself. | accepted | Right. The question now asks how large the entrance examination is, and how a profile is filled for the clusters it cannot reach. The seed figure stays in the arose line, marked as assumed. 5.1 says such rewordings were made. |
| QU-21 | overstated, minor | Q102 says Mathlib proves the theorem 'by ultrafilters only'; 3.9 says only that searches by name and conclusion found no other proof. | accepted | Right. The arose line now reads: searches of the pinned Mathlib by name and conclusion found the theorem proved only by ultrafilters (a proof under another name would escape them), as 3.9 says. |
| QU-22 | unsupported, minor | Q71 option (c) cites seven errors in fifty human-written pages: a figure given nowhere else, without its caveat, and bearing on authorship, not review. | accepted | Right. The count came from unsampled reading of about fifty pages and passages, and bears on authorship. The cost now reads: reviewer minutes nobody budgeted (Q100), and a reviewer's command of the material nobody checked (Q137). |
| QU-26 | inconsistent, minor | Q150 overlaps Q02 (rectangles) and Q03 (the n-factor form) with no cross-reference, so rectangles may be ruled on twice. | accepted | Right that they overlap with no cross-reference. Q150's arose line now says its two-factor half overlaps Q02 and its n-factor half Q03. Not folded into Q02, which asks about the characterisations of a concept, not the construction of a product. |
| QU-27 | overstated, minor | Q98 asks what a passing Lean item evidences, which 3.5 already answers; the open decision, how to constrain formal items, is left implicit. | rejected | 3.5 states what the check shows. The question asks what the profile may credit on a pass, which is undecided. Option (a) credits the statement only; (b) and (c) are the restricted environment and term audit proposed. The decision is explicit in the options. |
| QU-28 | overstated, minor | Q53's 'every use of a theorem needs new units' generalises from the cut's single use of the theorem. | accepted | Right. The question now says 'when a use of a theorem needs new units', and the arose line says 'on the cuts drawn, every use of the theorem needed new units'. |
| QU-29 | inconsistent, minor | Q90 is answered by the run, since item 12 writes 'reported'; its conflict line misstates one designer; the open part is moving beyond 'reported'; Detail understates it. | accepted in part | The run assumed an answer and did not settle it (R18 cites Q90). The rest accepted: the question asks about moving beyond 'reported'; that designer let self-assessment write only 'reported'; the weight is now changes the design, since R18's 'seen once' rests on it. |
| QU-30 | overstated, minor | Q43 is weighted Detail though R16, item 2's key, nine cells of the neighbours table and finding F10 depend on it. | accepted | Right. R16 rests on it, and it decides whether exercise keys and lessons may use witnesses beyond reach. Weight raised to changes the design; 5.1 notes the weights raised at revision. |
| QU-31 | inconsistent, minor | 5.1 says no field is expected to settle any question alone, yet Q76, Q87 and Q105 each name one field. | accepted in part | Right as worded. The sentence now reads: most questions name more than one field; where several are named, none is expected to settle the question alone. Q76 gains G (QU-11). No field was invented for Q87 or Q105. |
| QU-32 | inconsistent, minor | Q113 option (d) says 'five different sets' while the entry's conflict line and 3.2 give four. | accepted | Right; nothing read identifies a fifth set. Option (d) now says 'four different sets for the theorem', matching the conflict line and 3.2. |
| QU-33 | inconsistent, minor | Q74 says the worked example was faded in six stages; 3.4 and 3.8 say five. | accepted | Right. The designer's sequence runs F0 to F5, where F0 is the full example, read. The arose line now says 'faded in five stages after the full worked example'. |
| QU-34 | unsupported, minor | Q135's claim that one source changed a tag's wording while its dependants did not follow carries no name, date or evidence grade. | accepted | Right. The arose line now names it: the Stacks project reworded Definition 5.12.1 in 2021, from 'a finite refinement' to 'a finite subcover'; Lemma 5.12.15 and Theorem 5.14.4 kept the old words; the two are equivalent. Tagged [O], one agent's reading. |
| QU-36 | inconsistent, minor | Q41 option (b) rests on an owner ruling that is not cited; if it stands, Q41 should be narrowed to advice versus profile. | accepted in part | Cited the 27 November record in option (b). Not narrowed: the record rejects only 'abstraction after several instances' as a gate. Whether a measure of proof experience may gate, the question's other example, is not ruled. |
| QU-37 | missing, minor | 5.14 routes questions only by field, so the two design questions the owner marked critical are not told which questions are theirs. | accepted in part | Right that nothing routed them. 5.1 now names the two design questions and points to 5.11 and 5.9, with Q90, Q43, Q86 and Q87 from other themes. Rows in 5.14 need a change to the build script, left to the orchestrator. |
| QU-38 | overstated, minor | The contents line says 5.14 indexes by how each question could be settled, but it lists only owner-only and prototype questions. | accepted | Right. 5.1 describes 5.14 exactly, but the contents line overstated. The session changed the contents line to "5.14 indexes by field, and lists the questions needing only an owner ruling or a prototype". |

### 7.8 Objections to sources, conventions and method

| id | kind, weight | objection | response | answer |
|---|---|---|---|---|
| MP-11 | inconsistent, minor | Dan Ma's post is printed 'read in full', though the source check read it only in part because its formulas are images; the report hides the downgrade. | rejected | Rule 8.1 keeps the fuller reading when notes and check differ. The gathering note correctly quotes the post's counterexample, y < 1//x/, found only in the formulas' image alt text, so the formulas were legible to it. The status stands. |
| SO-6 | inconsistent, minor | Mynard's read-status omits Lemma 25 and its remark, the passage behind the one-compact-factor cells of 3.10, and 'Used for' omits that use. | accepted | Right; the check read Lemma 25 and the remark after it. The 8.3 row now lists the abstract, the opening of Section 2, Corollaries 5–7, Lemma 25 and its remark, and adds the one-compact-factor use for Mynard. |
| SO-7 | overstated, needs qualification | The Tall–Vinner row states 'typical pictures mislead' unqualified; the paper concerns concept images, and the link to typical examples is the authors' untested conjecture. | accepted | Right, as the learning-science check also says. The row now reads 'Typical examples mislead: conjectured, not tested (concept images, not pictures alone)', on limits and continuity, by questionnaire. |
| SO-8 | unsupported, minor | Fyfe 2014's population comes from Fyfe–Nathan 2018, absent from section 8; the review is graded C while Kalyuga's review is T; Kaminski's population is second hand. | accepted | Right. Fyfe 2014 is now T, a review naming no population in its abstract. Fyfe–Nathan 2018 (read in part, postprint) is added as the source of the fading populations. Kaminski's population is marked second hand, also in 8.7. |
| SO-9 | overstated, minor | The Skycak row's 'school to early-university procedures' hides its claimed graph to university and two proof-based courses; the status names whole chapters, not the pages read. | accepted | Right, per the check. The row now says: the maker's account of a graph from grade 4 to university, mostly procedural, claiming two proof-based courses that nothing read describes. The status lists the pages read. |
| SO-10 | criterion not met, minor | Several 8.5 rows give fewer read-statuses than sources, so the status of each source cannot be read off. | accepted | Right. Every 8.5 row with several sources now names each source once against its own status, taken from the two learning-science checks; 8.1 states the convention. |
| SO-11 | criterion not met, minor | Bare [O] tags in 3.9, F5 and F9 name no population, against 1.3's rule; they observe texts, not people. | accepted | Right. Section 1.3 now defines '[O: documents read; no people studied]' for observations of texts and of this session's error log, and says a bare [O] means the same. Relabelling the tags in sections 3.9 and 4 is left to those files. |
| SO-16 | inconsistent, minor | 8.5 says none of its rows is a finding and all are design assumptions, yet F7 and F13 use these sources as graded evidence. | accepted | Right. The 8.5 lead now says none is a finding about how people learn, each row is a claim the design leaned on from memory, and F7 and F13 also use some of the sources as graded evidence. |
| SO-17 | missing, minor | 8.5 links versions of record, but several were read as preprints, manuscripts or online-first versions, and 8.1 never says a status may refer to another copy. | accepted | Right. 8.1 now says a status refers to the copy read and names it. Marked: Hodds, Inglis–Alcock and Cepeda (manuscripts); Inglis 2013, Mejía-Ramos 2012 and Cosyn (preprints); Rohrer 2015 (online-first); Fyfe–Nathan (postprint). Renkl 2000 is labelled the report. |
| SO-18 | overstated, minor | Gowers 2007's 'Used for' label, 'sameness of proofs has no test', overstates a post that calls the question hard and asks readers for examples. | accepted | Right; F2's 'no agreed test' is the defensible wording. The 8.6 label now reads 'sameness of proofs hard to define; no agreed test'; the status already says the comments were not read. |
| CR-1 | criterion not met, needs correction | Section 7 is empty while the report says in seven places that the attack happened and is answered. | accepted | Right; the first commit preceded the attack by design. Section 7 now prints every objection with its answer, keyed by finding and target. |
| CR-18 | criterion not met, needs qualification | 1.1 and the summary say section 5 lists every decision that could not be made, yet fourteen of seventeen parts of an end-to-end design were not attempted. | accepted | Right. 1.1 now says section 5 lists every decision met along one chain, for one cut and one learner, and that fourteen parts, listed in section 3's introduction, were not attempted. The summary is outside this batch and is flagged. |
| CR-21 | inconsistent, minor | The contents list says 'Findings F1 to F12' and section 4 says 'All twelve', but there are thirteen findings. | accepted | Right. The contents line now reads "F1 to F13" and section 4's introduction "All thirteen"; both were corrected by the session after the attack. |
| CR-22 | criterion not met, needs qualification | Section 9.4's "therefore" reads as if the own-branch criterion were met. | accepted | Right. 9.4 now says plainly that the criterion is not met as worded, why, and that the own-name branch can be pushed on the owner's word. |
| CR-26 | unsupported, needs correction | 8.5 shares one status per unstated source group and some rows have fewer statuses than groups; F2 uses 'read', not one of the five defined words. | accepted | Right. 8.5 now gives every source its own named status, and 8.1 states the convention. F2's '(2009 preprint, read)' should say 'read in full', as 8.3 does; that line is in section 4, so the orchestrator is asked. |
| CR-29 | criterion not met, minor | The vision statement does not number its proposals, so P1–P9 is this report's own numbering, and a synthesis collecting by number may gather the wrong findings. | accepted in part | Right that the numbers are this report's own: 1.2 now says so, dates the list read, and asks readers to match a P by its text. Numbering the proposals in the vision statement or index belongs to the orchestrating session; flagged. |
| CR-33 | privacy, minor | Mentioning the usage limit and the exact start time touches the account; the owner may not want them public. | accepted | Accepted in substance: the exact start time is removed. The usage limit stays, without account details, because the vision statement asks the first reports to show what a report costs. |
| CR-34 | missing, minor | 9.1 presents the run as uniform, but the orchestrating session changed model after the restart. | accepted | Right. 9.1 now says, without naming any model, that after the restart the session and every agent ran on a different model, and which sections were written on each. |

### 7.9 Re-checks after the revision

Two further agents read the report after the revisers had finished.

**Mathematics.** One re-derived every passage of mathematics that the revision had changed, comparing each section file with its copy from before the attack. It found six problems; another agent re-derived and applied each.

- The new example in 3.7 for "choosing the property" claimed that the union clause holds for uniform continuity on a set. It fails on a general space: x ↦ x² is uniformly continuous on {n : n ≥ 1} and on {n + 1/n : n ≥ 1} but not on their union. On a compact space it holds only as a consequence of the theorem being proved.
- The new remark that the table of 2.2 records every use of excluded middle placed it wrongly for B1 and B2. It is now located in step 2 of the preimage lemma; the direct closed projection (B0) needs none.
- 2.2 still called the re-bracketing map a homeomorphism after B2's needs were cut to "a bijection that carries closed sets onto closed sets". The text now says the homeomorphism is not used.
- The reading of the retired node's second route was asymmetric: under either meaning of "proper" the node's route is B1 or B2 with the factors exchanged.
- The count of B2's needs in 3.3 held only if the shift of brackets became a unit of its own; the condition is now stated.
- A sample Lean item claimed to exercise the stored tube-lemma proof, which picks finitely many sets, while its skeleton picks a rectangle at every point. Its reach now says so.

**Consistency.** The other agent checked the findings and verdicts against section 3 and against each other, sampled the revisers' claimed changes in the files, and listed stale cross-references. It found thirty-two problems. Twenty-one were applied by a further agent, one was declined with a reason (a citation of the question on study from a target down was judged still to fit), and the session applied the ten that concerned the summary, the contents, section 9 and the build. The largest was that the summary had not yet been revised at all, and contradicted F2, F3, F5, F6, F7, F9 and F10.

Neither re-check was itself attacked.

### 7.10 What the second agents tried and could not break

Each skeptic also listed what it had tried hard to break and could not. The lists are printed as returned, lightly trimmed. They are the evidence that the mathematics of Appendix A and section 2 was re-derived by a second agent and held, except where an objection above says otherwise. The `[M-here]` results of section 2 and Appendix A not named here, and those first written during the revision, were re-checked once (7.9) but not attacked.

**On the mathematics of section 2 and Appendix A (MP).**

- A.1 (S6): checked n = 0 (Y empty, U = X), the subset form with L (step 6 becomes an inclusion), every step for a hidden choice (𝒱 is defined by a property, only n picks) and for use of contradiction or complements; holds and is constructive.
- A.2 (proof A): checked that the picks in steps 2 and 6 are finite, that 𝒪 is defined by Separation with no function x ↦ U_x, the empty cases X = ∅ and Y = ∅, and the subset form with x over K and L for Y; holds.
- A.3 (A′): checked that 𝒱ₓ covers Y via {W}, the intersection of partners, and FC1/FC2; holds (the leftover 'by steps 2 and 3' in step 4 is a trivial slip).
- Proposition 2.3: re-derived both directions through F(S), checked Y = ∅ and discrete X, and the corollary with S6 and S9 as the outer arrows; holds for every pair (classically) and matches PlanetMath (MA14).
- A.5 (B0 = S8): checked steps 1–6, that steps 2–5 are A.1 with N = complement of C, and Y = ∅; holds, no choice.
- PL: checked that continuity is never used, the empty fibre (V = B ∖ f(E) is open because f(E) is closed), K = ∅, and the finite picks; holds. B1 (fibres compact via A.2 steps 1–2, PL with K = X, and K × Y for compact K): holds.
- S9 test space: checked all topology axioms (∅, T via B = ∅, arbitrary unions, binary intersections via B₁ ∪ B₂), step 3 (Y ∖ B ≠ ∅), step 4 ({∞} open would force Y ∈ ℬ), step 5 (O₀ open via U₀ ∈ ℬ, (Cl)), empty 𝒰 with non-empty Y, and Y = ∅; holds with no choice.
- B2: checked that α maps boxes onto boxes in both directions and is therefore open and, as a bijection, closed; that p and q are closed by A.5 with compact second factors; π_Z = q ∘ p ∘ α; and that S9 applies to X × Y; holds.
- C1–C4 and proof C: checked filter/proper/ultra for C1, C2 (n = 0 only when X = ∅, where there is no ultrafilter), C3 (n = 0 gives X ∈ ℱ, properness, UL used once), and C4 (no continuity of the projections used); UL enters only through C3, once; the Zorn chain is confirmed by the session's notes ML8.
- A.9 (S5): checked that the n-fold box definition is a topology, P(0) on {()}, n = 1 through the one-point X′, continuity of φ including G as an open box, the continuous image of a compact space, and induction over a formula quantifying over all spaces; holds.
- 2.1 (c) and the circularity under (b): the non-Hausdorff compact space mapped to a point is proper in sense (a) and not in (c); the circularity under (b) is correct; Kuratowski/Mrówka attributions match MA8.
- 2.2 choice paragraph and the claim that C spends a principle the theorem does not need: confirmed (A, A′, B1, B2 make only finite picks; Herrlich's Theorem 3.4 with C2 provable in ZF gives 'C3 for all spaces ⇔ UL').
- 2.6 Mathlib table: every line number checked against the saved files and checkout at 6ebcce37 (294, 301, 387, 208, 188, 359, 51, 445, 137, Defs 293 and 357, 1073, 1098, 1163, 1174, 1177, 461, 417, 412, 402, 707, 748, 322, 332, 337, 162, 199, UniversallyClosed 70 and 98, Basic 77, 210, 225, 306, CompactlyGenerated 29, 77, 65, 57, 237); all correct, as are the proof methods ('nine source lines holding eight tactic calls'; `choose` in isCompact_of_finite_subcover and isCompact_pi_infinite; ultrafilters in prodMap, isCompact_preimage and isProperMap_iff_isClosedMap_ultrafilter; T2 + CompactlyCoherent for meaning (b)).
- 2.6 'one theorem and one instance': grepped the pinned tree for `CompactSpace (.* × .*)` and `IsCompact (.*×ˢ` and found no other product-compactness theorem.
- 2.6 induction_on 'equivalent to compactness [M-here]': the argument is written out in the session's notes 3.3 and is correct.
- 2.7 factual claims about the retired nodes: confirmed in graph/nodes (two routes and the IsCompact.prod anchor; S6 anchored to generalized_tube_lemma; the lesson-note wording; Heine–Cantor 'by contradiction with subsequences'; the Lebesgue number lemma inside the converse from sequential compactness). Only the verdict on B2 is objected to.

**On the mathematics inside the design (MD).**

- Appendix B(a) unit-square worked example: every number recomputed in exact rationals (U_x endpoints for x = 7/50, 27/100, 1/2, 19/20; the four overlap inequalities; 19/15 > 1; nine members; (3/10, 9/10) in J_{27/100}; x = 1/20 gives (1/30, 1/15); room x/3; 'a finite part with least index c₀ misses every x ≤ c₀/2'). A 600 × 86 rational grid is fully covered by the nine sets.
- Appendix B(c) worked counterexample on the hyperbola: r = 1/(|y|+1) gives |xy′| < 1; every V in the family is bounded; (δ/2, 2/δ) lies on H; the intersection of the (−r, r) is {0}. All hold, as does the 3.4 summary.
- 3.2: all 30 'reasons that can be checked' re-derived against Appendix A (pf-tube's last line, slice pull-back, W_x, A′'s V-cover, the F(W) dictionary, the B2 bases, the C pushforwards, the bridge, the n = 2 case, the induction, the hyperbola's closed set and non-closed projection, the Sorgenfrey antidiagonal, the cube's fₙ, F × K as a finite union of slices). Only the Bolzano–Weierstrass clause objected to. 10 types, 6 marked, 30 rows and 46 units counted.
- 3.3 lists for thm-product-2, pf-product-2-a, pf-product-2-a-inline (nothing), pf-product-2-c, thm-product-n, pf-product-n-induction, thm-tube, pf-tube, thm-converse-km and pf-converse-km all match A.1, A.2, A.3, A.7 (S9), A.8 and A.9. Nothing missing, nothing extra. The principle column also matches.
- 3.4 truthfulness table: all eight counterexamples verified ((2,0), (0,1/2), (2,1/2); 1/x with f(0) = 0; z² on the circle; x/2 on [0,1]; hyperbola with id × (ℝ → {∗}), both closed; the cube; N = {−y < x < y} on ℝ × (0,1] forces U ⊆ {0}). The two-projections rectangles miss (1/10, 9/10).
- 3.6 samples: γ's counterexample (𝒲 = {X × Y}, U_y = (x − 1/n, x + 1/n) ∩ X at y = 1/n) gives U_x = {x}, and every earlier sentence is true. α and β are classified correctly. The closed-graph item works with the point-form tube lemma or the closed projection, with no Hausdorff hypothesis.
- 3.5 decoy 'assume C compact' is a valid repair with no separation axiom (cover the compact π_Y(C) by finitely many V_y). The critic is right.
- Appendix C keys for items 1, 2, 3, 5, 6, 9, 10 and 11, and item 4 (i). Each was re-derived: item 3's tags against A.2's six steps; item 6's witnesses; item 11's two translations.
- Appendix D technique unit: slots, outline, the four-row table, the 'met so far' fillings for pf-tube and pf-product-2-a, the four failures, and the checklist theorem together with its converse to compactness.
- 3.7 regress count against D4's table: units rows 5, 6, 9; candidates 11–14 and 16; no home 18; packaging 22–28; uses 2, 4, 7, 8, 10, 15, 17, 20, 29–33; others 1, 3, 19, 21: 33 in all. The frequency rule gives 16, of which only the technique passes the five tests. Practice plan has 13 contexts (8 instances, 3 non-instances); 2 are in the cut and 4 need cover proofs. Mathlib claims checked at the pin: compact_open_separated_mul_right by induction_on; induction_on via comk/compl_mem_sets; uniformContinuousAt_of_continuousAt is one-sided with a halving.
- 3.10 table, all 56 cells re-derived: countable diagonal with strictly increasing n_k; the cube; Novák's diagonal closed and discrete; the U_ℱ arguments for countable compactness and Lindelöf; Sorgenfrey line Lindelöf and paracompact; the Jones-type count of 2^𝔠 into 𝔠; ω₁ × (ω₁ + 1); pseudocompact g with {g < c} by the tube lemma; limit point compact × compact, both cases; ℝ^ℕ and ℕ^ℕ; ℚ ∪ {∞}; uncountable T₁ products not first countable; connectedness via cross sets; Hausdorff. Counts verified: 56 cells, 9 on Terasaka/Novák, 32 'no', 20 unpadded, 6 failing for two factors, 5 rescued. Every Mathlib and Counterexamples name cited in 3.10 and Appendix F exists at rev 6ebcce37.
- Appendix F rows: cofinite product not cofinite and its dense diagonal; the ℝ × ℕ strip and {(1/n, n)}; box-topology diagonal not continuous; ℕ × indiscrete two-point space limit point compact and not countably compact; hyperbola uses (1)–(5), including the [1, ∞) instance once cut to ℝ × [0,1].
- Appendix E recall keys: sup U ≤ inf V is necessary and sufficient for open intervals; n = 2, 5, 9 leave exactly (0, 1/9] uncovered.
- 3.8 and 3.9 arithmetic: 4 and 10 levels of descent; nine units for pf-closed-box-product (via A′); 5 of 7 routes for thm-product-2; 8 of 46 units demanded; 10 and 91 sameness pairs; 24 anchor entries = 4 + 7 + 1 + 6 + 6; 'two and four' missing units for pf-product-2-c.

**On findings F1 to F6 (FA).**

- F1: Mathlib facts. Opened the pinned tree (6ebcce37, 22 Nov 2026). IsCompact.prod (Compact.lean 1073) is the ultrafilter proof; the instance CompactSpace (X × Y) is isCompact_univ.prod; isClosedMap_fst/snd_of_compactSpace (Proper/Basic.lean 332, 337) come from isProperMap_*_of_compactSpace by prodMap and const, not from tubes; generalized_tube_lemma is S7. All confirmed.
- F1: 'The repository's anchor check confirms only that a name exists'. tools/gen_anchor_check.py writes one '#check @Name' per anchor, and its docstring says it 'only collects names'. Confirmed.
- F1: '24 anchor entries' and the classes 4/7/1/6/6. Traced to the session's notes ML11 rows 1 to 24; spot-checked isCompact_Icc (a field of CompactIccSpace, exported, Order/Compact.lean 51-55) and instTopologicalSpaceProd (a definition). The classes are defensible, and 'Medium on the anchor counts' is the right confidence.
- F1: 'the link between the learner's sentence and the formal statement is checked by nothing'. No retired node has status: reviewed (grep count 0), and the anchor check is name-only. Holds for the repository.
- F2: Proposition 2.3 (Tube(X, Y) iff Proj(X, Y) for every pair, no compactness). Re-derived step by step; correct with classical complements.
- F2: 'at least three inequivalent meanings of proper'. Checked that the identity from discrete X onto X topologised by 'misses p or co-countable' satisfies (b) (its compact sets are finite) and is not closed (X minus {p} is not closed in the target); (c) is strictly stronger via the closed diagonal. Correct.
- F2: use of Gowers 2007. The testimony check quotes 'pretty hard to answer satisfactorily'; 'no agreed test' is a fair reading.
- F2: 'the repository did not hold [the ultrafilter idea]'. Only a lesson note in ts.compact-def mentions ultrafilters; no node proves by them. Holds.
- F4: 'No two designers computed within reach by the same rule'. Found three distinct rules: D1-09 (recursive, principles declared), D2 REACH (cited units at 'proved'), D6 R0 (must-know list at confidence theta). Holds.
- F4: H5 held via the closed box's three proofs with different needs. Consistent with 3.1 and 3.3.
- F4: 'which the retired validator (a cycle is an error) does not give'. tools/validate.py resolves choice groups per viewpoint and then demands a DAG, which indeed cannot accept cycles between alternative proofs. Holds; only the 'nobody stated the rule' and 'not considered before' framings are objected to.
- F5: the Tricki has no article on the technique. Read the Tricki's article 'How to use compactness', saved by the source check: lists only subsequences, discretisation, and attaining bounds. Holds.
- F5: 'It has no standard name'. Tao's 'boost the local control to global control' (testimony TE2) is a description of a family of uses, not a name. Defensible as scoped to the sources read.
- F5: 'in the repository the technique lives in one corner of one course' and the two analysis contexts. Read ts.compact-metric-sequential and the a2 nodes; G3 counts four uses, all in section 3 of IB Topological Spaces. Holds.
- F6: 'about twenty' unseen instances. Traced to D3 line 414 (fifteen in G3 and six in G4). The count is as stated.

**On findings F7 to F13 and the verdicts (FB).**

- F7, undergraduates' validity judgements: 'about half the time' matches Inglis–Alcock 2012 (18 first-years judged the three clearly flawed proofs valid 9+11+8 = 28 of 54 times; the session's notes). 'Mathematicians split' matches Inglis et al. 2013 (27% valid, 73% invalid). The sample sizes are small but the figures are right.
- F7, AI-judge studies: the summary 'erring both ways, lenient in some and harsher than human graders in one undergraduate course' matches the session's notes (Petrov, Mahdavi lenient; Mahinpei 2026 harsher; Dekoninck near-human). I found no study of the feared pattern either.
- F10, mathematics: I re-derived the five rescues by one compact factor with no separation axiom: countable compactness (increasing unions G_n and tubes F(G_n)), Lindelöf, pseudocompactness (g(x) = max over y of |f(x,y)| continuous by a tube argument), paracompactness (locally finite refinement of tube bases, cut by finitely many members), and limit point compactness (both the case where the projection is infinite and the case where a slice holds infinitely many points). All hold. Normality failing via ω₁ × (ω₁+1) is standard. The six properties failing for two factors are correct.
- F10: 'Of thirty examples recorded, twelve serve three or more uses, and for ten of those what must be known depends on the use' matches 3.10 and Appendix F.
- F9: 'a second agent re-opening the pages for three of the seven errors' matches Appendix G. π-Base can hold a particular product but cannot state that a property passes to products (3.9, 3.10). Morris is 'all rights reserved'. Statement and proof are kept apart only in ProofWiki, per 3.9's table.
- F12: each slip listed (three wrong decoys, wrong must-know lists, the mis-described test space, the overstated claim on sequential compactness, two of three 'no connection is known' entries wrong) is in Appendix G or 3.2/3.5.
- F11: 'four vocabularies' is sourced (the session's notes), though D6 is counted twice.
- F8: 'sends the learner who wants Heine–Borel in ℝⁿ round the theorem' is mathematically right: pf-closed-box-subdivision does not use thm-product-2.
- Section 6: every question id cited in the table (Q01–Q130 as listed) exists in section 5.
- Section 6 P4: D5's count of 'eight different claims' for 'machine-checked' is in that designer's notes, in two places.
- Section 6 rows H2, H6, H7, H9, H10, H12, H16, H17, H18, H21, H22, H23, H24, H25, H26, P1, P2 and P5: checked each against 3.1–3.10 and the findings and found no contradiction (apart from the scale objection that applies to the whole table).
- Section 6 H20: the clause 'The standard a proof is checked against was never stated' is justified (Q116; R23 lets omissions pass 'on no stated norm'), so H20 does need sharpening even though 'broke' is not justified.

**On sources, read-status and grades (SO).**

- Invented citations: none found. All 38 DOIs in the report resolve on OpenAlex to the titles, authors and years cited, Doignon–Falmagne included. All 15 arXiv IDs exist with the stated titles and authors (arXiv API): Mahinpei 2026, Rodrigues 2026, Dekoninck, Mahdavi, Petrov, Zhao, Escardó, Thurston, Lipparini, Blass, Mynard, Noble, Piękosz–Wajch, Xu, Raman-Sundström. JSTOR 2309166 is Hewitt 1960, 'The Role of Compactness in Analysis', AMM (OpenAlex).
- Escardó, 'Lemma 2.4' and '27 May 2009': opened arXiv:2001.06050v1. Lemma 2.4 is the per-pair equivalence (closed projection Z×X→Z iff {z | ∀x (z,x)∈W} open), dated '27th May 2009'.
- Stacks numbers: fetched tags 005M–005R, 0CY0, 08ZU, 08ZP, 01W1. Theorem 5.17.5 (005R) gives universally closed ⇔ closed with quasi-compact fibres; Definition 5.17.2 (005O) gives Bourbaki-proper, and proper = separated + universally closed; Definition 5.4.1 is separated (diagonal closed); 01W1 adds finite type for schemes. All as cited.
- PlanetMath 'equivalent formulation of the tube lemma': fetched. (TL) ⇔ (CP) for arbitrary X, Y, with no compactness, as the report says.
- Herrlich 1997: opened the dml.cz PDF. Theorem 3.3 (Tychonoff for compact spaces ⇔ AC); Theorem 3.4 (Hausdorff case ⇔ every filter in an ultrafilter ⇔ BPI); BPI properly weaker than AC. Matches 8.3.
- Terasaka 1952: opened the Osaka scan (7 pages). An ℵ0-compact R with R×R not ℵ0-compact; its points are ultrafilters; a transfinite sequence of length ω_f with f = 2^c; footnote on Novák 1950. Matches 3.10 and 8.3.
- Attributions: opened Clementino–Tholen (introduction: Kuratowski, compact ⇒ proper; Mrówka, necessity), Noble (footnote 5: Kuratowski 1931, Bourbaki, Mrówka 1959), Xu (Lemma 4.10 'Wallace's Lemma'), Piękosz–Wajch (Remark 4.12) and Rodrigues (p. 1, Terasaka and Novák). Consistent with the S8/S9 attribution and with 8.3's read parts.
- 'Lipparini 2022' against 'arXiv:1303.0815': arXiv metadata says sections 6–7 were published in Rend. Istit. Mat. Univ. Trieste 54 (2022), which matches '§6'. Blass math/9405202 §4 opens by saying the section-1 characteristics equal c under MA.
- Pinned Mathlib (local clone): commit 6ebcce37 dated 22 Nov 2026, matching lean/lakefile.toml. Compact.lean has 1257 lines (range 985–1257 fits) and Zorn.lean 201 ('1–165 of 201'). IsCompact.prod (1073), generalized_tube_lemma (748), IsCompact.induction_on (77) and isCompact_pi_infinite (1163) all fall inside the stated read ranges. Counterexamples/Omega1Space holds not_normalSpace_Iio_prod_Iic_omega_one and SorgenfreyLine holds not_normalSpace_prod, outside Mathlib/ as stated.
- Tau Ceti (local clone): commit e159acf dated 29 Nov 2026; README 356 lines; the file listing has 49,848 .lean files.
- Thurston arXiv math/9404236: opened. Seven numbered conceptions, then '37.', and 'there is no reason for it ever to stop'.
- Tao Companion draft: opened. 'exhibit properties similar to finite sets (and in particular, they enjoy local-to-global principles)'; 'boost the local control to global control'.
- Gowers 2025: opened. Dated September 22, 2025, 'generated by standard moves'. Supports 'announced in 2025' and 'read only in its announcement'.
- Tricki: fetched the home page, 'a static snapshot of the Tricki, as it appeared in Aug 2020', matching 8.4. Gowers 2010 post exists.
- Clark (2026) and Morris (2024): opened. Clark's PDF is dated September 2026, with sections 3.11, 5.4.2 and 5.6 present. Morris reads 'Version of August 6, 2024' and 'No part of this book may be reproduced', matching 8.4's licence cell.
- Hodds et al. 2014 row: opened the accepted manuscript. Mathematics undergraduates in three randomised experiments; short proofs; 'C | undergraduates; short proofs' holds.
- Inglis–Alcock 2012 and Inglis et al. 2013, and F7's figures: opened both. Undergraduates judged the three flawed proofs valid 9, 11 and 8 of 18 times, so 'about half the time' holds. Mathematicians split 29/80 on one calculus proof, so 'split on one elementary proof' holds.
- Cepeda 2006, 'supports spacing only': opened the eScholarship manuscript. 'insufficient data to say whether they help'; 85% young adults. The row and F13 hold.
- Roy et al. 2017: opened. Same immediate score, poorer retention after two weeks (2.8 against 1.3 points). The row and F13's e-Proof half hold.
- Renkl et al. 2000 report and F13's fading sentence: opened the psycharchives PDF. The control was example–problem pairs; near transfer F(1,32) = 4.44, p < .05; far transfer not significant. Ninth-grade Hauptschule pupils. Holds.
- Skycak draft date: opened the PDF, 'updated 13 August 2026'. Holds; the scope is objected to separately.
- Abstract-only rows checked against the abstracts (OpenAlex or ERIC, opened): Kerr–Booth (64 children aged 8 and 12, throwing), Kalyuga (a review, no population), Sweller–Cooper (Experiment 1 Y9, Y11 and university; Experiments 2–5 unstated), Große–Renkl (level not stated), Durkin–Rittle-Johnson (grades 4–5, decimals), Rozenblit–Keil ('People'), Mejía-Ramos 2017 (undergraduates, three proofs). The statuses and who-columns are honest.
- Whether learning-science claims are presented as findings: the leanings in 3.4, 3.6, 3.8, F6 and F11 all carry `[assumed …]` tags with read-status and population, and F13 and the summary say nothing about learning is established. The exceptions are the untagged option costs objected to above (Q56, Q114, Q117, Q128, Q160).

**On the list of decisions (QU).**

- 5.14 by-field index: by script, every row's membership and count (A 46 ... P 9) equals the fields named in the 161 entries; no duplicates within a row; bold marks exactly the 14 entries weighted 'Blocks the design'.
- 5.14 blocking list (14), owner-ruling-only list (15) and prototype list (95): each equals the weight or settle line of the entries, by script.
- Phrasing basics: 161 entries, Q01-Q161 each exactly once; every question text ends in '?'; every entry names at least one field (all letters within A-P), a weight, existing hypothesis numbers and a way to settle.
- 5.1's claim 'did not touch the questions': every primary question text equals its source record (its stored record). The only differences are layer-5 items folded into earlier ones (five entries of the writers).
- 5.1 layer counts: 135 designer entries (19+22+30+20+23+21 in D1-D6), 107 merged, 23 critic, 19 fold, 12 layer 5 = 161.
- Field tags in section 3 '[assumed; ...; fields X]' against the fields of the questions cited beside them: all agree (Q56, Q74, Q55, Q86, Q90, Q68, Q69, Q82-Q84, Q26) except Q78 (raised).
- R1-R7, R9, R12-R20, R22, R23: the cited question does ask the decision assumed (checked one by one); mismatches found only at R21, the [0, 1] holding, D3's facets, the all-draft line and three 'guess' cells (raised).
- Q41's 'the owner rejected this as a gate' is sourced in the 27 November record (line 58), so not raised as unsupported, only as uncited.
- No personal detail of the owner appears in section 5 (searched for name and handle).

**On the acceptance criteria, the summary and privacy (CR).**

- Criterion 2, mechanics: I parsed section 5 with a script. There are 161 questions, Q01 to Q161, contiguous with no duplicates. Every one ends in '?', names at least one field, a way to settle it and only valid H/P numbers. The by-field index matches the entries, both in the count per field and in the members. The 14 blocking, 15 owner-only and 95 prototype questions match the 5.14 lists.
- Criterion 7: F1 to F13 each have a 'Bears on' line whose H and P numbers all exist; every summary item carries its F number and its hypothesis numbers.
- Criterion 9, privacy: I searched the whole file for the owner's name or login, e-mail addresses and '@', places, employers and institutions, quotations of the owner's words from the 27 November record, and model or vendor names. None found. The only AI term is the generic 'language model'. 'A small daily budget' is the repository's public CLAUDE.md wording. The 'oral-culture self-report' refers to a caveat about the assistant, not the owner. The only relayed instructions ('told to push only to research/wave-1'; 'told to read the vision statement and a sheet of corrections') are operational, not personal.
- Criterion 8, partly: commit f74d5a5 adds exactly one file (the report) and the working tree is clean. The local own-name branch and research/wave-1 point to the same commit.
- Criterion 3, structure: the summary has explicit 'Confidence', 'What stays unknown' and 'Ideas not considered before' paragraphs. Its body is 583 words, within the 500 to 600 words of a page if Contents is excluded.
- Criterion 1, partly: section 3 does carry one cut and one learner from the library record through lesson, items, measurement, technique, routes, one sitting (also Appendix E) and making and review (3.9). Each assumption is marked with an open question number. I found no unnumbered 'assumed' in section 3.
- Criterion 5, partly: section 8.5 grades each learning-science source by kind and by who was studied, and the '[assumed ...]' tags in sections 3 and 4 carry their population.
- Summary numbers I checked against the body all hold: 161 and 14 match 5.1 and 5.14; 'thirteen findings' matches section 4; 83, 40, 38 and 40 match F3 and 3.1; 25 claims with 7 on proofs matches the 25 rows of 8.5; 'six properties fail for two factors, the tube lemma rescues five' matches the 3.10 table; 'Mathlib proves the theorem by ultrafilters' matches 2.6 (IsCompact.prod).
- Summary items 7 (F8), 10 (F11) and 11 (F12) match their findings in substance; I found no overstatement beyond the omitted consequences.
- Ideas bullets 2 to 7 each have support in the body: refuted claims and statuses (Q07, Q129, 3.10); technique as theorem or use pattern (Q19, 3.7); unseen instances spent (F6, Q68, Q69); a contract of vocabulary (F11, Q124); how an answer was judged (Q143); and a database of motivated proofs, whose post does say 'generated by standard moves' (F5; 8.6 Gowers 2025, read in part).
- Summary item 1's facts (anchor check confirms only that a name exists; neither taught proof found upstream) match F1 and 3.9.

## 8. Sources and what was read

### 8.1 How to read this section

- Read-status: "read in full"; "read in part" (the part named, or for a group of files the kind of part); "abstract only"; "secondary summary only" (the summary named); "not read". An unopened textbook is "not read (cited from memory)"; search snippets are a secondary summary.
- Kind: controlled study [C], observation [O], expert testimony [T], our own inference [I]. Texts that state mathematics studied nobody.
- Who was studied: school pupils, undergraduates, mathematicians; anything else is named.
- Gathering notes read on 29 November 2026, source checks on 30 November. † marks a status raised by a check that read more; where the notes read more, theirs stands.
- In 8.5 each source has its own status. Where a row has more than one source, each status names its source.
- Where the copy read was a preprint, an author manuscript, a postprint or an online-first version, the status refers to that copy and says so. Other copies were the published article, or their version was not recorded.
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
| Clementino–Tholen, https://tholen.mathstats.yorku.ca/files/2021/01/Kuratowski_Mrowka.pdf; Mynard arXiv:1002.3122; Noble arXiv:2102.10444; Piękosz–Wajch arXiv:1402.1286; Xu arXiv:2211.15027; Rodrigues et al. arXiv:2608.08943; Gardner, https://faculty.etsu.edu/gardnerr/5357/notes/ (Munkres §§26–28, 32, 41) | introduction; abstract, opening of Section 2, Corollaries 5–7, Lemma 25 and the remark after it; §0; Remark 4.12; Lemma 4.10; pp. 1–2; statements | read in part | test space; attributions; Engelking's and Munkres's numbers; one compact factor for countable compactness, Lindelöf and pseudocompactness (Mynard) |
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

None of these is a finding of this report about how people learn. Each row is a claim the design leaned on from memory, listed so that the reports on the fields can test it. F7 and F13 also use some of the sources as graded evidence.

| Claim | Source | Kind | Who, on what | Status | Field |
|---|---|---|---|---|---|
| Worked examples then fading | [Sweller–Cooper 1985](https://doi.org/10.1207/s1532690xci0201_3); [Renkl et al. 2000](https://www.psycharchives.org/handle/20.500.11780/196) | C | pupils, undergraduates; procedures | Sweller–Cooper: abstract only; Renkl 2000 (report): read in part (Experiment 1, methods of 2) | A |
| Backward fading first | [Renkl et al. 2002](https://doi.org/10.1080/00220970209599510) | C | probably undergraduates; procedures | abstract only | A |
| Expertise reversal | [Kalyuga et al. 2003](https://doi.org/10.1207/S15326985EP3801_4) (review) | T | not stated | abstract only | A, P |
| Productive failure | [Sinha–Kapur 2021](https://doi.org/10.3929/ethz-b-000490417); [Kapur 2008](https://doi.org/10.1080/07370000802212669), [2014](https://doi.org/10.1111/cogs.12107) | C | mostly pupils; school concepts | Sinha–Kapur: read in part (not the study list); Kapur 2008, 2014: abstract only | A |
| Concrete first, or abstract better: unclear | [Fyfe et al. 2014](https://doi.org/10.1007/s10648-014-9249-3) (review); [Fyfe–Nathan 2018](https://scholarworks.iu.edu/iuswrrest/api/core/bitstreams/2c814639-f4c7-4091-a6eb-5e6e834bc546/content); [Kaminski et al. 2008](https://doi.org/10.1126/science.1154659); [Trninic et al. 2020](https://doi.org/10.1111/cogs.12851) | T; T; C; C | Fyfe 2014: not stated in the abstract; Fyfe–Nathan: children (equivalence), college students (a science simulation), in the studies it cites; Kaminski: undergraduates (a three-element group), second hand; Trninic: undergraduates not in mathematics (the same task) | Fyfe 2014: abstract only; Fyfe–Nathan: read in part (introduction, definitions, Hypotheses 1–2; postprint); Kaminski: secondary summary only (via Trninic); Trninic: read in part (to discussion 6.1) | O, A |
| Typical examples mislead: conjectured, not tested (concept images, not pictures alone) | [Tall–Vinner 1981](https://doi.org/10.1007/BF00305619) | O | undergraduates; limits and continuity, by questionnaire | read in full | B, O |
| Self-explanation aids proof reading | [Hodds et al. 2014](https://doi.org/10.5951/jresematheduc.45.1.0062) | C | undergraduates; short proofs | read in part (all three experiments; accepted manuscript) | B, A |
| Direct easier than contradiction: unclear | [Rabin–Quarfoot 2021](https://doi.org/10.1007/s40753-021-00152-x); [Leron 1985](https://doi.org/10.1007/BF00776741); [Brown 2018](https://doi.org/10.1016/j.jmathb.2016.12.010) | O; T; O | undergraduates writing proofs | Rabin–Quarfoot: read in part (review, methods, discussion); Leron 1985: secondary summary only (via Rabin–Quarfoot, Alcock–Wilkinson); Brown 2018: secondary summary only (via Rabin–Quarfoot, a search snippet) | B |
| Wrong examples remembered (no source) or helpful | [Große–Renkl 2007](https://doi.org/10.1016/j.learninstruc.2007.09.008); [Durkin–Rittle-Johnson 2012](https://doi.org/10.1016/j.learninstruc.2011.11.001) | C | level not stated (probability); pupils (decimals) | Große–Renkl, Durkin–Rittle-Johnson: abstract only | A, B |
| Outline beats prose: unclear | [Fuller et al. 2011](http://sigmaa.maa.org/rume/RUME_XIV_Proceedings_Volume_1.pdf); [Roy et al. 2017](https://doi.org/10.1007/s10649-017-9754-7); [Leron 1983](https://doi.org/10.1080/00029890.1983.11971184) | C, O | undergraduates reading proofs | Fuller: read in part (sections 1–5.2); Roy: read in full; Leron 1983: abstract only | B, M |
| Several proofs deepen | [Rittle-Johnson–Star 2007](https://doi.org/10.1037/0022-0663.99.3.561), [2009](https://doi.org/10.1037/a0014224); [Levav-Waynberg–Leikin 2012](https://doi.org/10.1016/j.jmathb.2011.11.001) | C | pupils comparing solution methods | Rittle-Johnson–Star 2007: abstract only; Rittle-Johnson–Star 2009: read in part (abstract, introduction); Levav-Waynberg–Leikin: abstract only | B, D, A |
| Widening gaps (supports spacing only) | [Cepeda et al. 2006](https://doi.org/10.1037/0033-2909.132.3.354) | C | mostly young adults; verbal recall | read in part (not tables or theory; author manuscript) | A |
| Testing beats restudy | [Roediger–Karpicke 2006](https://doi.org/10.1111/j.1467-9280.2006.01693.x) | C | undergraduates; prose | read in full | A |
| Interleaving aids choosing | [Rohrer–Taylor 2007](https://doi.org/10.1007/s11251-007-9015-8); [Rohrer et al. 2015](https://doi.org/10.1037/edu0000001) | C | undergraduates (volume formulas); pupils (slopes) | Rohrer–Taylor: read in full; Rohrer et al.: read in full (online-first version) | A, G |
| Varied practice transfers: not checked | [Kerr–Booth 1978](https://doi.org/10.1177/003151257804600201) | C | children; throwing | abstract only | A, J |
| Knowledge tracing | [Corbett–Anderson 1995](https://doi.org/10.1007/BF01099821) | O | programming students (Lisp rules) | read in part (model; not results tables) | G |
| Adaptive placement | [Doignon–Falmagne 1985](https://doi.org/10.1016/S0020-7373(85)80031-6); [Cosyn et al. 2021](https://www.mheducation.com/content/dam/mhe/research/prek-12/essa-tier-4/aleks-practical-perspective-knowledge-space-theory.pdf) | T; O (makers) | pupils, college students; procedures | Doignon–Falmagne: not read; Cosyn: read in part (sections 1–2, discussion; preprint) | G, F |
| Reordering measures construction: unclear | [Poulsen et al. 2021](https://doi.org/10.1145/3446871.3469741); [Denny et al. 2008](https://doi.org/10.1145/1404520.1404532) | O | undergraduates; proofs, programs | Poulsen: read in full; Denny: abstract only | G, B |
| Multiple choice tests comprehension: not checked | [Mejía-Ramos et al. 2012](https://doi.org/10.1007/s10649-011-9349-7), [2017](https://doi.org/10.1080/14794802.2017.1325776) | T; O | mathematicians interviewed; undergraduates, three proofs | Mejía-Ramos 2012: read in part (sections 1–3, 5; author's preprint); Mejía-Ramos 2017: abstract only | G, B |
| Validity judged poorly | [Inglis–Alcock 2012](https://doi.org/10.5951/jresematheduc.43.4.0358); [Inglis et al. 2013](https://doi.org/10.1111/tops.12019); [Selden–Selden 2003](https://doi.org/10.2307/30034698), [Weber 2010](https://doi.org/10.1080/10986065.2010.495468) | O | undergraduates, mathematicians; short proofs | Inglis–Alcock: read in part (not eye movements; author manuscript); Inglis 2013: read in full (preprint); Selden–Selden, Weber: abstract only | B, G |
| Math Academy's method | [Skycak, draft of 13 August 2026](https://www.justinmath.com/files/the-math-academy-way.pdf) | T (maker) | none; the maker's account of a graph from grade 4 to university, mostly procedural; it says two of its courses are proof-based, and nothing read describes them | read in part (contents; pp. 49–50, 69–80, 94–95, 121–122, 207–215, 247–256, 363–373, 375–381, 392, 402–403, 453–455) | L, F |
| Relearning savings | [Ebbinghaus 1885](https://psychclassics.yorku.ca/Ebbinghaus/index.htm) | C | one adult; syllables | read in part (chapters 1, 7) | A, G |
| A model judges proofs: no study of the pattern | [Mahinpei et al. 2026](https://arxiv.org/abs/2602.23635); [Dekoninck et al. 2025](https://arxiv.org/abs/2506.21621); [Mahdavi](https://arxiv.org/abs/2504.01995), [Petrov](https://arxiv.org/abs/2503.21934), [Zhao](https://arxiv.org/abs/2406.10268) | O | mostly machine-written proofs; undergraduates in two | Mahinpei: read in full; Dekoninck, Mahdavi, Petrov, Zhao: read in part (abstract, results sections) | H, G |
| Self-judgement poor | [Roediger–Karpicke 2006](https://doi.org/10.1111/j.1467-9280.2006.01693.x); [Rozenblit–Keil 2002](https://doi.org/10.1207/s15516709cog2605_1) | C | undergraduates (prose recall); people explaining devices | Roediger–Karpicke: read in full; Rozenblit–Keil: abstract only | A, G |
| Recognising overstates producing | [Sangwin–Jones 2017](https://doi.org/10.1007/s10649-016-9725-4) | C | foundation students; algebra | read in full | G, A |
| A learner fluent in a technique regenerates a proof from its statement, not by recitation | none named; the designer recalled mathematicians' own accounts | — | — | not read | A |
| Reading a proof may be passive | none named | — | — | not read | A |

### 8.6 Expert testimony

| Source | Status | Used for |
|---|---|---|
| Thurston (1994), https://arxiv.org/abs/math/9404236 | read in full | seven conceptions of the derivative, list open-ended |
| Tao, Companion draft, https://www.math.ucla.edu/~tao/preprints/compactness.pdf (page not verified) | read in full | "similar to finite sets"; "local-to-global" is not a name |
| Tao, *Compactness and Contradiction* draft, https://terrytao.wordpress.com/wp-content/uploads/2011/06/blog-book.pdf | read in part (section 4.3 opening; searches) | his phrase is the sequential argument |
| Gowers (2010), https://gowers.wordpress.com/2010/09/24/is-the-tricki-dead/ | read in part (post; some comments) | why the Tricki stalled |
| Gowers (2007), https://gowers.wordpress.com/2007/10/04/when-are-two-proofs-essentially-the-same/ | read in full † (comments not read) | sameness of proofs hard to define; no agreed test |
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
- Learning science at second hand: Kerr–Booth's beanbags; Kaminski's results and population; the populations of the fading studies (through Fyfe–Nathan); Brown's and Kapur's populations; Leron 1985; two 2026 benchmarks.

## 9. How this report was made, and its limits

### 9.1 The run

One cloud session wrote this report over 29 and 30 November 2026. The session orchestrated agents in rounds, read each round's output before starting the next, and wrote the summary, sections 1, 4 (with the help of the revision round), 6, 7 and 9 itself. Agents wrote the other sections, and the session edited them. Every agent was told to read the vision statement and a sheet of corrections, and to change nothing in the repository.

| Round | What it did | Agents | Tokens used by agents | Running time |
|---|---|---|---|---|
| 1. Gather | Mathlib at the pinned commit; the proofs; the technique; the examples; other libraries. Each note ends with the decisions it showed could not be made | 5 | 2.2 million | 100 minutes |
| 2. Design | Six designers, blind to one another (units, routes, measurement, technique, making, explanations); one agent merged their decisions; a completeness critic read all six | 8 | 2.8 million | 144 minutes |
| 3. Draft and check | One agent fixed one cut, one learner and the run's assumptions; seven drafted the sections; five checked the mathematics, the Mathlib declarations, the claims from learning science and the expert testimony against sources; one compiled the sources; three folded every remaining undecided point into the list and shortened its entries | 17, nine of them run twice | 6.8 million | about 130 minutes, in two halves five hours apart |
| 4. Integrate | Three agents reconciled every section with the source checks and with one another; one turned the writers' new decisions into list entries | 4 | 1.4 million | 42 minutes |
| 5. Attack | Seven second agents attacked the assembled report: two on the mathematics, two on the findings and verdicts, one on sources, one on the question list, one on the acceptance criteria and privacy. They raised 213 objections | 7 | 2.1 million | 64 minutes |
| 6. Revise | Six agents answered the objections in their part of the report and made the changes; one re-checked every changed passage of mathematics; one checked findings, verdicts and answers for consistency; two more applied what those two found. The session answered the objections to the summary and to this section, and read every answer | 10 | 2.9 million | 87 minutes |

Round 3 was cut in two by a usage limit. Nine of its agents stopped before they finished, and the round was resumed about five hours later. Two of the stopped agents had already written complete files, and those were kept. After the restart, the session and every agent it started ran on a different model from the one used before: rounds 1, 2 and the first half of round 3 on the first model, everything after on the second. So findings F1 to F12 were drafted on the first model and F13 on the second, all thirteen were revised on the second, and the summary, section 5.1, section 7 and this section were written on the second.

The report is assembled by a script from the section files and from structured records of the questions. The script also checks every question: it must end in a question mark, name at least one field A–P and at least one way to settle it, and cite only hypotheses that exist.

### 9.2 What this run tells the pilot

The vision statement lists four pilot questions that the first two reports settle.

- **Does the committed multi-agent setting work?** Yes, in this session. The setting took effect, and every round ran as a multi-agent workflow.
- **Does a session's first workflow launch stall for approval?** No. No launch in this session waited for approval.
- **May the orchestrating session push to the research branch?** Not tested: this was a report session, not the orchestrating one. This session did push to the research branch (9.4), and the push was not refused.
- **How many sessions can run at once?** Not tested: this was one session. Within it, two workflows ran side by side, with up to about fourteen agents at once.

Two further facts bear on the cost of a report. Agents in this one used about 18 million tokens over about nine and a half hours of running time. And a usage limit stopped the run once for about five hours; a wave of reports run at the same time would meet such a limit sooner.

### 9.3 Limits

**What was not done.** No learner took part and no mathematician read the design. Nothing was compiled: every statement about the pinned Mathlib comes from reading its source. No sitting, lesson or review was run; the one sitting in section 3.8 is a description. No claim about how people learn was established here: each is an assumption of the design, and section 8.5 says what was located and read. The designers' figures for hours, costs and confidence are seeds, not measurements.

**One theorem.** Every finding rests on one theorem in general topology, at one level. It is a theorem with several short proofs, one named technique, a closed-projection twin, and well-known neighbours. A theorem with one long proof, or a computational result, might break the design in other places.

**One chain.** The design is end to end along one chain only. Fourteen parts of a whole design were not attempted; section 3 lists them. The decisions they hide are not in section 5 unless another part of the design met them. So section 5 lists every decision met, not every decision there is.

**Agents judging agents.** The second agents who attacked this report are the same kind of agent as those who wrote it, with the same blind spots, and the answers in section 7 were written by agents and by the session. No person has checked either. Two pieces were written for this report after the design round and were not attacked separately from the rest: the lesson for the n-factor theorem (3.4) and the descent from a target (3.8).

### 9.4 Branch

The ticket asks for the report "on its own branch", and the vision statement gives each report session a branch of its own, with only the orchestrating session merging into `research/wave-1`. This session was instructed to push only to `research/wave-1`. The report was therefore pushed there, as commits that add and then revise this file and change nothing else, on top of the branch's earlier history. The criterion "on its own branch" is not met as worded. The same commits exist on a local branch of the report's own name, which can be pushed if the owner says so.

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

Uses: the definitions of a closed set, a closed map, the product topology and a compact space; (R), (F), (O). No choice principle. Closed sets are handled through their complements; no step needs excluded middle.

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

Uses: the definitions of A.5, and of a compact subset, an image and a preimage; A.5; PL; steps 1 and 2 of A.2. No choice principle. Step 2 of PL uses excluded middle, through complements.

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

B2's own steps never handle a cover of X × Y; one is handled only inside S9, which turns a cover with no finite subcover into a test space. B2 uses A.5 twice, over base spaces that are arbitrary, where A.2 uses A.1 over the one base X.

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

Remarks. The case n = 1 is covered: step 3 then applies S4 to the one-point space of 0-tuples and X₁. The map φ is a homeomorphism, and the proof does not use that. Step 3 applies S4 to X′, which is not one of the given spaces, so S4 is needed for arbitrary compact spaces. Proof C reaches n factors with no induction on the theorem: take the images of the ultrafilter under the n projections, take n limits, and note that a box U₁ × ⋯ × Uₙ is the intersection of the n sets πᵢ⁻¹(Uᵢ), each of which is in the ultrafilter. The induction on n moves into two standard facts: picking the n limits, which ZF allows by induction on n with no choice principle; and the closure of a filter under intersections of n sets.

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

1. The room on each side of the slice at x is x/3, with no positive lower bound on (0, 1]. Remove 0 from X and M from 𝒲: the G_c and J_c cover (0, 1] × [0, 1], and a finite part with least index c₀ misses every x ≤ c₀/2. Because 0 is a point of X, 𝒲 must cover the slice at 0, and here only M does; its tube absorbs every narrow tube near 0.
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

**Item 4.** *Form:* first line that does not follow. *Stem:* "Claim: π_X is closed for all X, Y. L1 Let C be closed, x₀ ∉ π_X(C). L2 Each y has open U_y ∋ x₀, V_y ∋ y with (U_y × V_y) ∩ C = ∅. L3 U = ⋂ U_y, over all y, is open and contains x₀. L4 U × Y misses C. L5 So U ∩ π_X(C) = ∅." (i) Which line? (ii) Which added hypothesis makes the claim true: [Y compact | X compact | Y Hausdorff]? *Key:* L3 (for C = ex-hyperbola and x₀ = 0, each U_y with y ≠ 0 omits 1/y, so U = {0}); the first. *Reach:* def-product-2, def-closed-map, ex-hyperbola. *Evidence:* thm-closed-projection, why each hypothesis; ex-hyperbola.

**Item 5.** *Form:* change one thing and predict. *Stem:* proof A, not shown, has four stages: (S) cover one slice by finitely many members of 𝒲; (T) widen their union to a tube; (F) take finitely many tubes whose bases cover X; (A) assemble. Which stage fails first (i) if only Y is compact, (ii) if only X is? *Key:* F; S. *Reach:* pf-product-2-a. *Evidence:* pf-product-2-a adapted.

**Item 6.** *Form:* classification. *Stem:* each claim is made for every compact space K; answer "follows by tq-local-to-uniform" or "false". (a) f : K → ℝ bounded near each point ⇒ f bounded. (b) Every f : K → ℝ is bounded. (c) f : K → K continuous and injective near each point ⇒ f injective. *Key:* follows; false (1/x on (0, 1], 0 at 0); false (z ↦ z² on the circle). *Reach:* def-compact, tq-local-to-uniform. *Evidence:* tq-local-to-uniform, where it fails.

**Item 7.** *Form:* enter a formula. *Stem:* N is the complement of H = {xy = 1} in ℝ × ℝ, an open set containing {0} × ℝ. For δ > 0 enter, as formulas in δ, a point of (−δ, δ) × ℝ outside N. *Key:* any (x, y) with |x| < δ and xy = 1, such as (δ/2, 2/δ). *Checked:* evaluation at sampled δ, |x| < δ strictly and xy = 1 within a tolerance (Q76); the likeliest wrong answer, (δ, 1/δ), must fail. *Reach:* def-product-2, ex-hyperbola, thm-tube as a statement. *Evidence:* ex-hyperbola as a non-instance of thm-tube.

**Item 8.** *Form:* fill a hole in a formal skeleton. *Stem:* designer D3's Lean skeleton for thm-tube, not printed here: it picks a rectangle at every y, takes a finite subcover and leaves three goals to supply. *Key:* none stored. *Checked:* the kernel, the library's own tube lemma removed; never compiled. *Reach:* thm-tube, by a variant of pf-tube that picks a rectangle at every y; the stored text picks finitely many sets only (R23). Outside the cut, Lean and Mathlib's set lemmas. *Evidence:* the formal goal was closed.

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

No minutes appear (R15). "Within reach" opens a list of titles (Q156).

*Recalls.* (1) "W = {(x, y) ∈ ℝ × ℝ : x < y}. Give open intervals U ∋ 0 and V ∋ 1 with U × V ⊆ W." The learner enters U = (−1/2, 1/2) and V = (1/2, 3/2); the rule checks 0 ∈ U, 1 ∈ V and sup U ≤ inf V. (2) "From the cover {(1/n, 1) : n ≥ 2} of (0, 1) keep n = 2, 5, 9. Name a point left uncovered." The learner enters 1/10; the rule checks 0 < x ≤ 1/9. Both items are designer D2's; the keys were checked here and again at reconciliation `[M-here]`.

*Override 1.* The learner presses "prove it myself first". One line appears once: "Recommended first: the lesson; it opens with a task on the same question." Then a blank page. The learner writes: "Take metrics on X and Y and the maximum metric on X × Y. Let (xₙ, yₙ) be a sequence. X is compact, so a subsequence of (xₙ) converges; along it a further subsequence of (yₙ) converges. So X × Y is sequentially compact, hence compact." Every line holds for metric spaces, so it proves a narrower statement (sample β of 3.6). After "done" the system shows:

    A product of two compact spaces is compact. A product of two sequentially
    compact spaces is sequentially compact. Both are true. Extracting subsequences
    proves the second, and the first only where the two properties agree.
    "Every compact space is sequentially compact": false; witness beyond reach
    (the library's witness needs products of infinitely many spaces).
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
| Closed box in ℝⁿ (thm-closed-box; ex-unit-square is n = 2) | (1) thm-product-2: instance. (2) thm-heine-borel: instance, as a lemma. (3) Extreme value theorem on a box: instance | (1) "[a, b] is compact"; Euclidean topology as product topology; subspaces. (2) Adds: closed subsets of compact spaces are compact. (3) Adds thm-continuous-image | Three proofs, one through thm-product-n, one through Bolzano–Weierstrass, which its coordinatewise proof derives from the product theorem for sequential compactness [M-here] |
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
- The draft called the attributions of S7 and S9 "from memory" (the checks found them at second hand, Wallace's name for S7 in a paper that cites Engelking), Proposition 2.3 the session's own (PlanetMath has it), and cited Definition 5.17.2 alone for meaning (c), whose "separated" is Definition 5.4.1 ("finite type" is for schemes only).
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
- The draft said pf-closed-box-sequences cites "neither product theorem". Its background, Bolzano–Weierstrass in ℝⁿ, proved coordinate by coordinate as in the source check, applies the product theorem for sequential compactness, and the proof then avoids only the theorem for compactness; proved by bisection, Bolzano–Weierstrass applies neither.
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
- Merged question Q70 said, where it arose, that two withdrawn decoys "turned out to be instances" of the technique. That is designer D3's reading; designer D4 files one under another method and one under a relative (3.7, the boundary). Q70 now says that this is designer D3's reading and records the split.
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
- Designer D5's measure "steps of the main argument" put proof C first by counting none of C's four lemmas, on the gathering notes' five-step A. Recounted on Appendix A, steps put B1 or A first.

**Section 3.10 (examples)**

- The gathering notes' summary and the digest overstate when sequential compactness fails under products: the witness has continuum many factors and shows no more. Here the cell reads "no", with the witness; the draft's "least number not checked here" (corrections sheet, A2) is replaced by the source check's second-hand answer, 𝔥, and 𝔰 for powers of {0, 1}.
- The gathering notes' column for a compact factor answers "no" for sequential compactness and "not applicable" for metrisability, connectedness and the Hausdorff property, although all four fail for the same reason: the compact factor need not have the property. Here all four read "no", with that reason.
- The gathering notes and the draft of section 3.2 carried the compactness of {0, 1}^𝒫(ℕ) at second hand [M-unverified]. The pinned Mathlib states Tychonoff's theorem for any family of spaces (isCompact_pi_infinite, with the instances Pi.compactSpace and Function.compactSpace; source read, not compiled). The witness stays beyond the run's learner.
- "Novák–Terasaka pair": Terasaka (1952, read in full by the source check) builds one space R with R × R not countably compact; Novák was not read. Existence moves from [M-unverified] to [M-text: Terasaka 1952].
- The draft tagged Tychonoff's need for choice [M-unverified] (now Herrlich 1997) and the Counterexamples library as Mathlib (a separate library).
- The draft's cells omitted that local and σ-compactness fail only for suitable factors (ℝ^ℕ, ℕ^ℕ), and metrisability only with uncountably many T₁ factors of two or more points.

**Section 8 (sources)**

- The drafts of sections 3.2 and 3.4 tagged compactness of {0, 1}^𝒫(ℕ) [M-unverified]; it is Tychonoff's theorem in the pinned Mathlib, and both now cite [M-formal: Function.compactSpace].
- The drafts of sections 2.2 and 3.3 (the ultrafilter lemma needs choice) and 3.10 (so does Tychonoff's theorem) tagged [M-unverified]; both claims now cite [M-text: Herrlich 1997].
- The draft of section 3.10 tagged "ω₁ is sequentially compact, not compact" [M-unverified]; Wikipedia's "First uncountable ordinal", read in full, states it, and the row now carries [M-here, by the source check, re-derived; M-text: Wikipedia].
- "The Novák–Terasaka pair" (section 3.10): Terasaka gives one space; Novák is unread.
- The record dates the Tricki to 2009; Gowers says the end of 2008.
- The draft of this section listed the nLab page "Tychonoff theorem" as read in full; the gathering note and both checks that opened it read it in part.
- The draft of this section gave the chapters of Skycak's draft read as 2, 4, 13, 17, 29–30; the check of the learning-science claims also read chapters 5 and 18.
- The draft of this section left without † four statuses that a check raised to read in full: the nLab pages on the closed-projection characterisation and on proper maps, and the Stacks project's pages on tags and about the project.

**Appendix A (the proofs)**

- No step of A.1, A.2, A.3, A.5, PL, B1, S9, B2, C1 to C4, proof C or the induction failed on re-derivation.
- The draft's step 1 of A.2 proved inline that the sections of an open set are open and cited nothing, while sections 3.1 to 3.3 have pf-product-2-a cite thm-slice-continuous there. Step 1 now cites the continuity of the slice inclusion, as the notes do, and keeps its one-line proof; the tube lemma stays at step 3, the technique at steps 4 to 6.
- One step is argued differently from the session's notes, by choice and not to repair an error. Step 4 of A.7 gets ∞ ∈ π_T(C) from step 3 and the definition of an open set, where the notes pass through the closure of Y.
