import Arche

open Module Arche.BasisExtension

variable {K V Y I J : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup Y] [Module K Y]

-- Any index type, any assignment, and the finite sum rule on every input.
example (b : Basis I K V) (w : I → Y) :
    ∃ f : V →ₗ[K] Y, (∀ i, f (b i) = w i) ∧
      ∀ v, f v = (b.repr v).sum fun i a => a • w i :=
  existsExtension b w

-- Roman I 2.4(2) and the uniqueness in 2.4(1).
example (b : Basis I K V) (f g : V →ₗ[K] Y) (h : ∀ i, f (b i) = g (b i)) : f = g :=
  agree b f g h

example (b : Basis I K V) (w : I → Y) : ∃! f : V →ₗ[K] Y, ∀ i, f (b i) = w i :=
  uniqueExtension b w

-- Change the domain basis while keeping both map and input fixed.
example (b : Basis I K V) (c : Basis J K V) (T : V →ₗ[K] Y) (v : V) :
    ((b.repr v).sum fun i a => a • T (b i)) = T v ∧
    ((c.repr v).sum fun j d => d • T (c j)) = T v :=
  sameMap b c T v

-- Internal complements. Both tagged families are the original vectors in V.
variable {U W : Submodule K V}

example (h : IsCompl U W) (b : Basis I K U) (c : Basis J K W) :
    ∃ B : Basis (I ⊕ J) K V, (∀ i, B (.inl i) = ↑(b i)) ∧ (∀ j, B (.inr j) = ↑(c j)) :=
  concatenate h b c

example (h : IsCompl U W) (b : Basis I K U) (c : Basis J K W)
    (f : U →ₗ[K] Y) (g : W →ₗ[K] Y) :
    ∃ F : V →ₗ[K] Y, F.comp U.subtype = f ∧ F.comp W.subtype = g ∧
      (∀ (u : U) (w : W), F (↑u + ↑w) = f u + g w) ∧
      ∀ G : V →ₗ[K] Y, G.comp U.subtype = f → G.comp W.subtype = g → G = F :=
  glue h b c f g

open scoped Classical in
example (b : Basis I K V) (j : I) :
    ∃ φ : V →ₗ[K] K, (∀ i, φ (b i) = if i = j then 1 else 0) ∧
      (∀ v, φ v = b.repr v j) ∧
      ∀ ψ : V →ₗ[K] K, (∀ i, ψ (b i) = if i = j then 1 else 0) → ψ = φ :=
  coefficient b j

-- A nonzero relation in a spanning triple and incompatible readings.
example :
    (∀ x y : ℚ, x • ((1, 0) : ℚ × ℚ) + y • ((0, 1) : ℚ × ℚ) = (x, y)) ∧
    ((1, 0) : ℚ × ℚ) + (0, 1) - (1, 1) = 0 ∧
    ¬ ∃ T : (ℚ × ℚ) →ₗ[ℚ] ℚ, T (1, 0) = 2 ∧ T (0, 1) = 3 ∧ T (1, 1) = 6 :=
  obstruction

example :
    ∃ T : (ℚ × ℚ) →ₗ[ℚ] ℚ, T (1, 0) = 2 ∧ T (0, 1) = 3 ∧ T (1, 1) = 5 ∧
      (∀ S : (ℚ × ℚ) →ₗ[ℚ] ℚ, S (1, 0) = 2 → S (0, 1) = 3 → S = T) ∧
      (∀ x y a b : ℚ,
        (a • ((1, 0) : ℚ × ℚ) + b • ((0, 1) : ℚ × ℚ) = (x, y) ↔ a = x ∧ b = y) ∧
        (a • ((1, 0) : ℚ × ℚ) + b • ((1, 1) : ℚ × ℚ) = (x, y) ↔ a = x - y ∧ b = y)) ∧
      (∀ x y : ℚ, T (x, y) = 2*x + 3*y ∧ T (x, y) = 2*(x-y) + 5*y) ∧
      ((1, 0) : ℚ × ℚ) + (1, 1) = (2, 1) ∧ T (2, 1) = 7 :=
  survey

#print axioms existsExtension
#print axioms agree
#print axioms sameMap
#print axioms uniqueExtension
#print axioms concatenate
#print axioms glue
#print axioms coefficient
#print axioms obstruction
#print axioms survey

-- Verify that the imported proofs retain the steps used in the reading.
open Lean in
run_cmd do
  for (decl, steps) in [
      (``existsExtension, [``Finsupp.sum_of_support_subset, ``Finsupp.support_add]),
      (``agree, [``Module.Basis.linearCombination_repr]),
      (``oneBasis, [``existsExtension, ``agree]),
      (``sameMap, [``oneBasis]),
      (``uniqueExtension, [``existsExtension, ``agree]),
      (``concatenate, [``Finset.sum_sum_eq_sum_toLeft_add_sum_toRight,
        ``Submodule.disjoint_def', ``linearIndependent_iff']),
      (``glue, [``concatenate, ``uniqueExtension, ``agree]),
      (``coefficient, [``existsExtension, ``agree, ``Finset.sum_eq_single_of_mem]),
      (``obstruction, [``map_add]),
      (``survey, [``obstruction])] do
    let .thmInfo info ← getConstInfo decl | throwError "expected a theorem"
    let deps := info.value.getUsedConstants
    for step in steps do
      unless deps.contains step do throwError "{decl} must use {step}"
    for ax in ← collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on {ax}"
