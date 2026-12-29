import Arche.Lessons.Astra.ModFirstSmallGapsAlgebra2.Relations

namespace Arche.Lessons.Astra.ModFirstSmallGapsAlgebra2.Enlarge
noncomputable section
open _root_.Set Function Module
open Arche.Lessons.Astra.ModFirstSmallGapsAlgebra2.Shared


variable {m : ℕ}

section Replacement
variable {A M ι : Type*} [Ring A] [AddCommGroup M] [Module A M] [Fintype ι]
    (s p : Fin m → A) (b : Basis (Option ι) A M)

def expanded : Fin m ⊕ ι → M :=
  Sum.elim (fun i => p i • b none) (fun j => b (some j))

theorem replace
    (right : ∀ i j, p i * s j = if i = j then 1 else 0)
    (total : ∑ i, s i * p i = 1) :
    ∃ B : Basis (Fin m ⊕ ι) A M, ∀ i, B i = expanded p b i := by
  classical
  have ind : LinearIndependent A (expanded p b) := by
    apply Fintype.linearIndependent_iff.mpr
    intro f eq
    rw [Fintype.sum_sum_type] at eq
    let a : Option ι → A := fun
      | none => ∑ i, f (.inl i) * p i
      | some j => f (.inr j)
    have z : ∑ i, a i • b i = 0 := by
      rw [Fintype.sum_option]
      simp only [a,Finset.sum_smul,mul_smul]
      exact eq
    have e := Fintype.linearIndependent_iff.mp b.linearIndependent a z
    rintro (j|j)
    · have h := congrArg (· * s j) (e none)
      change (∑ i, f (.inl i) * p i) * s j = 0 * s j at h
      simpa [Finset.sum_mul,mul_assoc,right,mul_ite] using h
    · exact e (some j)
  have gen : ⊤ ≤ Submodule.span A (Set.range (expanded p b)) := by
    rw [← b.span_eq,Submodule.span_le,Set.range_subset_iff]
    rintro (_|j)
    · have r : b none = ∑ i, s i • expanded p b (.inl i) := by
        simp only [expanded,Sum.elim_inl,← mul_smul,← Finset.sum_smul,total,one_smul]
      rw [r]
      exact Submodule.sum_mem _ (fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (show expanded p b (.inl i) ∈ Set.range (expanded p b) from ⟨.inl i,rfl⟩)))
    · exact Submodule.subset_span ⟨.inr j,rfl⟩
  exact ⟨Basis.mk ind gen,fun i => Basis.mk_apply ind gen i⟩

end Replacement

theorem enlarge (hm : 3 ≤ m) {n : ℕ} (u : HasSize m (n+1)) :
    HasSize m (n+m) := by
  obtain ⟨b⟩ := u
  let e : Fin (n+1) ≃ Option (Fin n) := Fintype.equivOfCardEq (by simp)
  obtain ⟨c,_⟩ := replace S P (b.reindex e) Relations.pi_sj (Relations.resolution hm)
  exact ⟨c.reindex (Fintype.equivOfCardEq (by simp [add_comm]))⟩

lemma all_steps (hm : 3 ≤ m) (t : ℕ) : HasSize m ((m-1)*t + 1) := by
  induction t with
  | zero =>
    simp only [mul_zero,zero_add]
    exact ⟨Basis.singleton _ _⟩
  | succ t ih =>
    rw [Nat.mul_succ,add_assoc,Nat.sub_add_cancel (by omega)]
    exact enlarge hm ih

theorem suffices_size (hm : 3 ≤ m) {n : ℕ} (hn : 1 ≤ n) (eq : n ≡ 1 [MOD m-1]) :
    HasSize m n := by
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' hn).mp eq.symm
  rw [show n = (m-1)*t+1 by omega]
  exact all_steps hm t
end
end Arche.Lessons.Astra.ModFirstSmallGapsAlgebra2.Enlarge
