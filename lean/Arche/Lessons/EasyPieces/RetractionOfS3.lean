import Mathlib

/-! Certificate of `grp.series.eg-retraction-of-s3`. Written in Cursor, read against the text by two Opus 5.6 readers. -/

namespace Arche.Lessons.EasyPieces.RetractionOfS3

open Equiv Equiv.Perm Subgroup
open scoped Pointwise

abbrev S3 : Type := Perm (Fin 3)

def t : S3 := c[0, 1]
def cyc : S3 := c[0, 1, 2]

def ρFun (σ : S3) : S3 := if Perm.sign σ = 1 then 1 else t

def ρ : S3 →* S3 where
  toFun := ρFun
  map_one' := by decide
  map_mul' := by decide

lemma t_sq : t ^ 2 = 1 := by decide
lemma t_ne_one : t ≠ 1 := by decide
lemma t_mul_t : t * t = 1 := by simpa [pow_two] using t_sq
lemma orderOf_t : orderOf t = 2 := orderOf_eq_prime t_sq t_ne_one

lemma ρ_on_even (σ : S3) : σ ∈ alternatingGroup (Fin 3) ↔ ρ σ = 1 := by
  rw [mem_alternatingGroup]
  constructor
  · intro h
    simp [ρ, ρFun, h]
  · intro h
    by_cases hs : Perm.sign σ = 1
    · exact hs
    · have : t = 1 := by simpa [ρ, ρFun, hs] using h
      exact (t_ne_one this).elim

lemma ρ_on_odd (σ : S3) : σ ∉ alternatingGroup (Fin 3) ↔ ρ σ = t := by
  constructor
  · intro h
    have hs : Perm.sign σ ≠ 1 := by
      intro hs
      exact h (mem_alternatingGroup.mpr hs)
    simp [ρ, ρFun, hs]
  · intro h ht
    exact t_ne_one (h.symm.trans ((ρ_on_even σ).mp ht))

lemma ρ_t : ρ t = t := by decide
lemma ρ_idem : ∀ σ : S3, ρ (ρ σ) = ρ σ := by decide

lemma ker_ρ : ρ.ker = alternatingGroup (Fin 3) := by
  ext σ
  simpa [MonoidHom.mem_ker] using (ρ_on_even σ).symm

lemma mem_zpowers_t {σ : S3} : σ ∈ zpowers t ↔ σ = 1 ∨ σ = t := by
  rw [mem_zpowers_iff_mem_range_orderOf, orderOf_t]
  constructor
  · intro h
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp h
    have : n = 0 ∨ n = 1 := by
      have : n < 2 := Finset.mem_range.mp hn
      omega
    rcases this with rfl | rfl <;> simp
  · rintro (rfl | rfl)
    · exact Finset.mem_image.mpr ⟨0, by decide, pow_zero _⟩
    · exact Finset.mem_image.mpr ⟨1, by decide, pow_one _⟩

lemma range_ρ : ρ.range = zpowers t := by
  ext σ
  constructor
  · rintro ⟨τ, hτ⟩
    have : σ = 1 ∨ σ = t := by
      by_cases hs : Perm.sign τ = 1
      · left; simpa [ρ, ρFun, hs] using hτ.symm
      · right; simpa [ρ, ρFun, hs] using hτ.symm
    exact mem_zpowers_t.mpr this
  · intro h
    rcases mem_zpowers_t.mp h with rfl | rfl
    · exact ⟨1, map_one ρ⟩
    · exact ⟨t, ρ_t⟩

lemma not_normal_hom : ρ (cyc * t * cyc⁻¹) ≠ cyc * ρ t * cyc⁻¹ := by decide

lemma range_not_normal : ¬ (ρ.range).Normal := by
  intro h
  have ht : t ∈ ρ.range := by rw [range_ρ]; exact mem_zpowers t
  have hconj : cyc * t * cyc⁻¹ ∈ ρ.range := h.conj_mem t ht cyc
  have : cyc * t * cyc⁻¹ = 1 ∨ cyc * t * cyc⁻¹ = t :=
    mem_zpowers_t.mp (by simpa [range_ρ] using hconj)
  revert this
  decide

lemma iterate_ρ (k : ℕ) (hk : 1 ≤ k) : (⇑ρ)^[k] = ⇑ρ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  induction n with
  | zero => simp
  | succ n ih =>
    funext σ
    have hn : 1 ≤ n.succ := Nat.succ_le_succ (Nat.zero_le _)
    rw [Function.iterate_succ_apply', ih hn, ρ_idem]

lemma ker_iterate (k : ℕ) (hk : 1 ≤ k) :
    {σ : S3 | ρ^[k] σ = 1} = (alternatingGroup (Fin 3) : Set S3) := by
  ext σ
  simp [iterate_ρ k hk]
  exact (ρ_on_even σ).symm

lemma range_iterate (k : ℕ) (hk : 1 ≤ k) :
    Set.range (ρ^[k]) = (zpowers t : Set S3) := by
  ext σ
  simp only [iterate_ρ k hk, Set.mem_range, SetLike.mem_coe]
  exact ⟨fun ⟨τ, hτ⟩ => range_ρ ▸ ⟨τ, hτ⟩, fun h => by
    obtain ⟨τ, hτ⟩ := (show σ ∈ ρ.range by simpa [range_ρ] using h)
    exact ⟨τ, hτ⟩⟩

lemma product_univ :
    ((alternatingGroup (Fin 3) : Set S3) * (zpowers t : Set S3)) = Set.univ := by
  ext σ
  constructor
  · intro; trivial
  · intro
    by_cases h : σ ∈ alternatingGroup (Fin 3)
    · exact ⟨σ, h, 1, one_mem _, (mul_one σ).symm⟩
    · refine ⟨σ * t, ?_, t, mem_zpowers t, ?_⟩
      · have hσ : ρ σ = t := (ρ_on_odd σ).mp h
        have : ρ (σ * t) = 1 := by
          rw [ρ.map_mul, hσ, ρ_t, t_mul_t]
        exact (ρ_on_even (σ * t)).mpr this
      · calc
          (σ * t) * t = σ * (t * t) := mul_assoc σ t t
          _ = σ * 1 := by rw [t_mul_t]
          _ = σ := mul_one _

lemma inf_bot : alternatingGroup (Fin 3) ⊓ zpowers t = ⊥ := by
  apply le_antisymm
  · intro σ h
    have hA : σ ∈ alternatingGroup (Fin 3) := h.1
    have ht : σ ∈ zpowers t := h.2
    rcases mem_zpowers_t.mp ht with rfl | rfl
    · exact one_mem _
    · have : Perm.sign t = 1 := mem_alternatingGroup.mp hA
      have : Perm.sign t ≠ 1 := by decide
      contradiction
  · exact bot_le

lemma isComplement : IsComplement' (alternatingGroup (Fin 3)) (zpowers t) :=
  isComplement'_of_disjoint_and_mul_eq_univ (disjoint_iff.mpr inf_bot) product_univ

theorem main :
    (∀ σ : S3,
      (σ ∈ alternatingGroup (Fin 3) ↔ ρ σ = 1) ∧
        (σ ∉ alternatingGroup (Fin 3) ↔ ρ σ = t)) ∧
    ρ.ker = alternatingGroup (Fin 3) ∧
    ρ.range = zpowers t ∧
    ρ t = t ∧
    (∀ σ : S3, ρ (ρ σ) = ρ σ) ∧
    ρ (cyc * t * cyc⁻¹) ≠ cyc * ρ t * cyc⁻¹ ∧
    ¬ (ρ.range).Normal ∧
    (∀ k : ℕ, 1 ≤ k →
      {σ : S3 | ρ^[k] σ = 1} = (alternatingGroup (Fin 3) : Set S3) ∧
        Set.range (ρ^[k]) = (zpowers t : Set S3)) ∧
    ((alternatingGroup (Fin 3) : Set S3) * (zpowers t : Set S3) = Set.univ) ∧
    alternatingGroup (Fin 3) ⊓ zpowers t = ⊥ ∧
    IsComplement' (alternatingGroup (Fin 3)) (zpowers t) ∧
    ¬ (zpowers t).Normal := by
  refine ⟨fun σ => ⟨ρ_on_even σ, ρ_on_odd σ⟩, ker_ρ, range_ρ, ρ_t, ρ_idem, not_normal_hom,
    range_not_normal, fun k hk => ⟨ker_iterate k hk, range_iterate k hk⟩,
    product_univ, inf_bot, isComplement, ?_⟩
  simpa [range_ρ] using range_not_normal

end Arche.Lessons.EasyPieces.RetractionOfS3
