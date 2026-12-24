import Mathlib
import Arche.Lessons.LinearSystems.Reduction

open Matrix Module Arche.Pivots Arche.Lessons.LinearSystems.Reduction
open scoped Classical
noncomputable section
namespace Arche.Lessons.LinearSystems.Rank
variable {K : Type*} [Field K] {m n : ℕ}
variable (A : Matrix (Fin m) (Fin n) K)
abbrev r := finrank K (LinearMap.range A.mulVecLin)
abbrev N := LinearMap.ker A.mulVecLin
variable (P : (Matrix (Fin m) (Fin m) K)ˣ)
local notation "R" => (P.val * A)

lemma freeCount (h : Reduced R) :
    (free R h).card = n - (rows R).card ∧ (rows R).card ≤ n := by
  have e : (piv R h).card = (rows R).card := by
    rw [piv, Finset.card_image_of_injective _ (distinct R h)]
    simp
  rw [free, Finset.card_compl, e, Fintype.card_fin]
  exact ⟨rfl, by simpa [e] using (piv R h).card_le_univ⟩

lemma kernelCoordinates (h : Reduced R) :
    finrank K (N A) = n - (rows R).card := by
  have eq (v : Fin n → K) : v ∈ N A ↔ R *ᵥ v = 0 := by
    simpa using same A P v 0
  let L : N A →ₗ[K] (↥(free R h) → K) :=
    { toFun := fun v => keep R h v.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have u := prescribe R h 0 (fun _ _ => rfl)
  have bij : Function.Bijective L := by
    constructor
    · intro v w e
      exact Subtype.ext ((u (L w)).unique ⟨(eq v).mp v.property,e⟩
        ⟨(eq w).mp w.property,rfl⟩)
    · intro w
      obtain ⟨v,⟨hv,hw⟩,_⟩ := u w
      exact ⟨⟨v,(eq v).mpr hv⟩,hw⟩
  let B := (Pi.basisFun K _).map (LinearEquiv.ofBijective L bij).symm
  rw [finrank_eq_card_basis B, Fintype.card_coe, (freeCount A P h).1]

/-- lin.systems.pivots-count-rank.proof -/
theorem rankSteps (h : Reduced R) :
    (rows R).card = r A ∧ finrank K (N A) = n - r A ∧ r A ≤ m ∧ r A ≤ n ∧
    (m < n → ∃ v, A *ᵥ v = 0 ∧ v ≠ 0) ∧
    (m = n → ((∀ b, ∃! v, A *ᵥ v = b) ↔ N A = ⊥)) := by
  have d := kernelCoordinates A P h
  have rn : r A + finrank K (N A) = n := by
    simpa [r,N,finrank_pi] using A.mulVecLin.finrank_range_add_finrank_ker
  have le := (freeCount A P h).2
  have lm : (rows R).card ≤ m := by simpa using (rows R).card_le_univ
  have sr : (rows R).card = r A := by omega
  refine ⟨sr, by omega, by omega, by omega, ?_, ?_⟩
  · intro lt
    by_contra! hz
    have bot : N A = ⊥ := eq_bot_iff.mpr fun v hv => (hz v hv)
    have := Submodule.finrank_eq_zero.mpr bot
    omega
  · intro sq
    constructor
    · intro all
      exact eq_bot_iff.mpr fun v hv =>
        ((all 0).unique hv (mulVec_zero _))
    · intro bot b
      have := Submodule.finrank_eq_zero.mpr bot
      have full : rows R = Finset.univ := Finset.eq_univ_of_card _
        (by rw [Fintype.card_fin]; omega)
      have empty : free R h = ∅ := Finset.card_eq_zero.mp (by rw [(freeCount A P h).1]; omega)
      have hc : compatible R (P.val *ᵥ b) := by
        intro i hi
        simp [full] at hi
      obtain ⟨v, hv, uniq⟩ := prescribe R h _ hc 0
      refine ⟨v,(same A P v b).mpr hv.1,fun u hu => uniq u ⟨(same A P u b).mp hu,?_⟩⟩
      funext j
      have hj := j.property
      simp [empty] at hj

lemma eliminate : ∃ Q : (Matrix (Fin m) (Fin m) K)ˣ, Reduced (Q.val * A) := by
  obtain ⟨_,⟨Q,rfl⟩,hr⟩ := Arche.RowRepresentatives.existence A
  exact ⟨Q,hr⟩

end Arche.Lessons.LinearSystems.Rank
