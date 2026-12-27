import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.FinCases

namespace Arche.Lessons.Astra.ClaimsDevLinCanonicalChainsImpossibleRanks2.Complement

open Module Submodule

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def Splits (N : V →ₗ[K] V) (u : V) : Prop :=
  ∃ W : Submodule K V, (∀ x ∈ W, N x ∈ W) ∧ IsCompl W (K ∙ u)

/-- A vector with fourth coordinate one splits off from the first three coordinates. -/
lemma complement (f : V →ₗ[K] K) (u : V) (hu : f u = 1) :
    IsCompl (LinearMap.ker f) (K ∙ u) := by
  refine ⟨Submodule.disjoint_def.mpr ?_, codisjoint_iff.mpr (top_unique ?_)⟩
  · intro x hx h
    obtain ⟨r, rfl⟩ := mem_span_singleton.mp h
    have hr : r = 0 := by simpa [map_smul, hu] using LinearMap.mem_ker.mp hx
    rw [hr, zero_smul]
  · intro x _
    exact mem_sup.mpr ⟨x - f x • u, LinearMap.mem_ker.mpr (by simp [hu]),
      f x • u, mem_span_singleton.mpr ⟨_, rfl⟩, sub_add_cancel _ _⟩

/-- Decompose a itself. Its component in W still generates b and c under N. -/
lemma obstruction (N : V →ₗ[K] V) (a b c u : V) (ha : N a = b) (hb : N b = c)
    (hc : N c = 0) (hu : u = c ∨ u = b) (hne : u ≠ 0) : ¬ Splits N u := by
  rintro ⟨W, stable, h⟩
  obtain ⟨x, hx, y, hy, he⟩ := mem_sup.mp
    (show a ∈ W ⊔ K ∙ u by rw [h.sup_eq_top]; exact mem_top)
  obtain ⟨r, rfl⟩ := mem_span_singleton.mp hy
  have eq : N x + r • N u = b := by rw [← map_smul, ← map_add, he, ha]
  have kill : N (N u) = 0 := by rcases hu with rfl | rfl <;> simp [hb, hc]
  have eq' := congrArg N eq
  rw [map_add, map_smul, kill, smul_zero, add_zero, hb] at eq'
  have cin : c ∈ W := eq' ▸ stable _ (stable _ hx)
  have bin : b ∈ W := by
    have nu : N u ∈ W := by
      rcases hu with rfl | rfl
      · rw [hc]; exact W.zero_mem
      · rwa [hb]
    rw [← eq]
    exact W.add_mem (stable x hx) (W.smul_mem r nu)
  apply hne
  exact Submodule.disjoint_def.mp h.disjoint u
    (hu.elim (fun e => e.symm ▸ cin) (fun e => e.symm ▸ bin)) (mem_span_singleton_self u)

theorem which_line_splits_off (e : Basis (Fin 4) K V) (N : V →ₗ[K] V)
    (ha : N (e 0) = e 1) (hb : N (e 1) = e 2) (hc : N (e 2) = 0) (hd : N (e 3) = 0) :
    ¬ Splits N (e 2) ∧ Splits N (e 3) ∧ Splits N (e 2 + e 3) ∧ ¬ Splits N (e 1) := by
  have vanish : (e.coord 3).comp N = 0 := by
    apply e.ext
    intro i
    fin_cases i <;> simp [ha, hb, hc, hd, Basis.coord_apply]
  have stable : ∀ x ∈ LinearMap.ker (e.coord 3), N x ∈ LinearMap.ker (e.coord 3) := by
    intro x _
    exact LinearMap.mem_ker.mpr (DFunLike.congr_fun vanish x)
  exact ⟨obstruction N _ _ _ _ ha hb hc (.inl rfl) (e.ne_zero 2),
    ⟨_, stable, complement _ _ (by simp [Basis.coord_apply])⟩,
    ⟨_, stable, complement _ _ (by simp [Basis.coord_apply])⟩,
    obstruction N _ _ _ _ ha hb hc (.inr rfl) (e.ne_zero 1)⟩

end Arche.Lessons.Astra.ClaimsDevLinCanonicalChainsImpossibleRanks2.Complement
