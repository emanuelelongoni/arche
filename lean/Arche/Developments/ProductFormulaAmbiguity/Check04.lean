import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.GroupTheory.Perm.Fin

set_option autoImplicit false

namespace Arche.Developments.ProductFormulaAmbiguity.Check04

/-!
Certificate for the check `dev.grp.cosets.product-formula.ambiguity.check-04`.

The reader is asked which steps of the proof of the product-formula ambiguity lemma use
closure of H or K under products or inverses. A step uses closure exactly when it is valid for
subgroups but not for arbitrary subsets; the answer is steps 1, 3 and 5. Steps 1, 3 and 5 are
proved for subgroups and refuted for subsets of `Equiv.Perm (Fin 3)`; steps 2, 4, 6 and 7 are
proved for arbitrary elements of an arbitrary group with no membership hypotheses.
-/

/-- The rotation (1 2 3) in S3. -/
abbrev c : Equiv.Perm (Fin 3) := finRotate 3

/-- Step 1 is valid for subgroups: `h⁻¹ * h' ∈ H`. -/
theorem step1_subgroup {G : Type} [Group G] (H : Subgroup G) {h h' : G}
    (hh : h ∈ H) (hh' : h' ∈ H) : h⁻¹ * h' ∈ H :=
  H.mul_mem (H.inv_mem hh) hh'

/-- Step 1 fails for subsets: closure is used. -/
theorem step1_fails_for_subsets :
    ∃ S : Set (Equiv.Perm (Fin 3)), ∃ h ∈ S, ∃ h' ∈ S, h⁻¹ * h' ∉ S := by
  refine ⟨{1, c}, c, by simp, 1, by simp, ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  decide

/-- Step 2 holds for arbitrary elements of an arbitrary group (unlocated: no closure). -/
theorem step2 {G : Type} [Group G] (h k h' k' : G) (e : h * k = h' * k') :
    k * k'⁻¹ = h⁻¹ * h' := by
  have : k = h⁻¹ * (h' * k') := by rw [← e]; group
  rw [this]; group

/-- Step 3 is valid for subgroups: `k * k'⁻¹ ∈ K`. -/
theorem step3_subgroup {G : Type} [Group G] (K : Subgroup G) {k k' : G}
    (hk : k ∈ K) (hk' : k' ∈ K) : k * k'⁻¹ ∈ K :=
  K.mul_mem hk (K.inv_mem hk')

/-- Step 3 fails for subsets: closure is used. -/
theorem step3_fails_for_subsets :
    ∃ T : Set (Equiv.Perm (Fin 3)), ∃ k ∈ T, ∃ k' ∈ T, k * k'⁻¹ ∉ T := by
  refine ⟨{1, c}, 1, by simp, c, by simp, ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  decide

/-- Step 4 holds for arbitrary elements of an arbitrary group (unlocated: no closure). -/
theorem step4 {G : Type} [Group G] (h k h' k' : G) (e : h * k = h' * k') :
    h' = h * (h⁻¹ * h') ∧ k' = (h⁻¹ * h')⁻¹ * k := by
  refine ⟨by group, ?_⟩
  have : k' = h'⁻¹ * (h * k) := by rw [e]; group
  rw [this]; group

/-- Step 5 is valid for subgroups: `h * x ∈ H` and `x⁻¹ * k ∈ K`. -/
theorem step5_subgroup {G : Type} [Group G] (H K : Subgroup G) {h k x : G}
    (hh : h ∈ H) (hk : k ∈ K) (hx : x ∈ H ⊓ K) :
    h * x ∈ H ∧ x⁻¹ * k ∈ K :=
  ⟨H.mul_mem hh hx.1, K.mul_mem (K.inv_mem hx.2) hk⟩

/-- Step 5 fails for subsets: closure is used. -/
theorem step5_fails_for_subsets :
    ∃ S T : Set (Equiv.Perm (Fin 3)), ∃ h ∈ S, ∃ k ∈ T, ∃ x ∈ S ∩ T,
      ¬ (h * x ∈ S ∧ x⁻¹ * k ∈ T) := by
  refine ⟨{1, c}, {1, c}, c, by simp, 1, by simp, c, by simp, ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_and, not_or]
  intro h
  exact absurd h (by decide)

/-- Step 6 holds for arbitrary elements of an arbitrary group (unlocated: no closure). -/
theorem step6 {G : Type} [Group G] (h x k : G) : h * x * (x⁻¹ * k) = h * k := by
  group

/-- Step 7 holds for arbitrary elements of an arbitrary group (unlocated: no closure). -/
theorem step7 {G : Type} [Group G] (h x x' : G) (e : h * x = h * x') : x = x' :=
  mul_left_cancel e

/-- The check's answer: steps 1, 3, 5 use closure (valid for subgroups, false for subsets);
steps 2, 4, 6, 7 are valid for arbitrary elements of any group. -/
theorem certificate :
    (∀ (G : Type) [Group G] (H : Subgroup G) (h h' : G), h ∈ H → h' ∈ H → h⁻¹ * h' ∈ H) ∧
    (∃ S : Set (Equiv.Perm (Fin 3)), ∃ h ∈ S, ∃ h' ∈ S, h⁻¹ * h' ∉ S) ∧
    (∀ (G : Type) [Group G] (h k h' k' : G), h * k = h' * k' → k * k'⁻¹ = h⁻¹ * h') ∧
    (∀ (G : Type) [Group G] (K : Subgroup G) (k k' : G), k ∈ K → k' ∈ K → k * k'⁻¹ ∈ K) ∧
    (∃ T : Set (Equiv.Perm (Fin 3)), ∃ k ∈ T, ∃ k' ∈ T, k * k'⁻¹ ∉ T) ∧
    (∀ (G : Type) [Group G] (h k h' k' : G), h * k = h' * k' →
      h' = h * (h⁻¹ * h') ∧ k' = (h⁻¹ * h')⁻¹ * k) ∧
    (∀ (G : Type) [Group G] (H K : Subgroup G) (h k x : G), h ∈ H → k ∈ K → x ∈ H ⊓ K →
      h * x ∈ H ∧ x⁻¹ * k ∈ K) ∧
    (∃ S T : Set (Equiv.Perm (Fin 3)), ∃ h ∈ S, ∃ k ∈ T, ∃ x ∈ S ∩ T,
      ¬ (h * x ∈ S ∧ x⁻¹ * k ∈ T)) ∧
    (∀ (G : Type) [Group G] (h x k : G), h * x * (x⁻¹ * k) = h * k) ∧
    (∀ (G : Type) [Group G] (h x x' : G), h * x = h * x' → x = x') :=
  ⟨fun _ _ H _ _ a b => step1_subgroup H a b, step1_fails_for_subsets,
   fun _ _ h k h' k' e => step2 h k h' k' e,
   fun _ _ K _ _ a b => step3_subgroup K a b, step3_fails_for_subsets,
   fun _ _ h k h' k' e => step4 h k h' k' e,
   fun _ _ H K _ _ _ a b c => step5_subgroup H K a b c, step5_fails_for_subsets,
   fun _ _ h x k => step6 h x k, fun _ _ h x x' e => step7 h x x' e⟩

end Arche.Developments.ProductFormulaAmbiguity.Check04
