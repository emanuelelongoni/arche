import Mathlib

namespace Trial

open Equiv Equiv.Perm Subgroup

abbrev S3 : Type := Perm (Fin 3)

def t : S3 := c[0, 1]
def cyc : S3 := c[0, 1, 2]

def ρFun (σ : S3) : S3 := if sign σ = 1 then 1 else t

def ρ : S3 →* S3 where
  toFun := ρFun
  map_one' := by decide
  map_mul' := by decide

lemma ρ_even {σ : S3} (h : sign σ = 1) : ρ σ = 1 := by
  simp [ρ, ρFun, h]

lemma ρ_odd {σ : S3} (h : sign σ ≠ 1) : ρ σ = t := by
  simp [ρ, ρFun, h]

lemma ρ_t : ρ t = t := by decide
lemma ρ_comp_ρ : ρ.comp ρ = ρ := by decide
lemma ρ_idem : ∀ σ : S3, ρ (ρ σ) = ρ σ := by decide

lemma ker_ρ : ρ.ker = alternatingGroup (Fin 3) := by
  ext σ
  simp [MonoidHom.mem_ker, alternatingGroup, sign_eq_one_iff]
  constructor
  · intro h
    have : ρFun σ = 1 := h
    by_cases hs : sign σ = 1
    · exact hs
    · have : t = 1 := by simpa [ρFun, hs] using this
      exact (by decide : t ≠ 1) this
  · intro h
    simp [ρ, ρFun, h]

lemma range_ρ : ρ.range = zpowers t := by
  ext σ
  constructor
  · intro h
    obtain ⟨τ, hτ⟩ := h
    have : σ = 1 ∨ σ = t := by
      have : ρFun τ = 1 ∨ ρFun τ = t := by
        by_cases hs : sign τ = 1
        · left; simp [ρFun, hs]
        · right; simp [ρFun, hs]
      simpa [← hτ, ρ] using this
    rcases this with rfl | rfl
    · exact one_mem _
    · exact mem_zpowers t
  · intro h
    have : σ = 1 ∨ σ = t := by
      have ht : orderOf t = 2 := by decide
      rw [mem_zpowers_iff_mem_range_orderOf] at h
      simpa [ht, Finset.mem_image, Finset.mem_range] using h
    rcases this with rfl | rfl
    · exact ⟨1, map_one ρ⟩
    · exact ⟨t, ρ_t⟩

lemma not_normal_hom :
    ∃ g x : S3, ρ (g * x * g⁻¹) ≠ g * ρ x * g⁻¹ :=
  ⟨cyc, t, by decide⟩

lemma range_not_normal : ¬ (zpowers t).Normal := by
  intro h
  have : cyc * t * cyc⁻¹ ∈ zpowers t := h.conj_mem t (mem_zpowers t) cyc
  have : cyc * t * cyc⁻¹ = t ∨ cyc * t * cyc⁻¹ = 1 := by
    have ht : orderOf t = 2 := by decide
    have hmem := mem_zpowers_iff_mem_range_orderOf.mp this
    simpa [ht, Finset.mem_image, Finset.mem_range] using hmem
  revert this
  decide

lemma ker_pow (k : ℕ) (hk : 1 ≤ k) : (ρ ^ k).ker = alternatingGroup (Fin 3) := by
  have hρ : ρ ^ k = ρ := by
    have : ρ.comp ρ = ρ := ρ_comp_ρ
    induction k with
    | zero => exact (Nat.not_succ_le_zero 0 hk).elim
    | succ n ih =>
      cases n with
      | zero => simp
      | succ n =>
        have : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le _)
        rw [pow_succ, ih this, ← MonoidHom.comp_mul, this]
        -- ρ * ρ = ρ.comp ρ? Need the monoid structure on End
        sorry
  rw [hρ, ker_ρ]

theorem main :
    (∀ σ : S3, (σ ∈ alternatingGroup (Fin 3) → ρ σ = 1) ∧
      (σ ∉ alternatingGroup (Fin 3) → ρ σ = t)) ∧
    ρ.ker = alternatingGroup (Fin 3) ∧
    ρ.range = zpowers t ∧
    ρ t = t ∧
    (∀ σ : S3, ρ (ρ σ) = ρ σ) ∧
    (∃ g x : S3, ρ (g * x * g⁻¹) ≠ g * ρ x * g⁻¹) ∧
    ¬ (ρ.range).Normal ∧
    (∀ k : ℕ, 1 ≤ k → (ρ ^ k).ker = alternatingGroup (Fin 3) ∧
      (ρ ^ k).range = zpowers t) ∧
    (alternatingGroup (Fin 3) : Set S3) * (zpowers t : Set S3) = Set.univ ∧
    alternatingGroup (Fin 3) ⊓ zpowers t = ⊥ ∧
    ¬ IsComplement' (alternatingGroup (Fin 3)) (zpowers t) ∨
      True := by
  sorry

end Trial
