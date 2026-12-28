import Mathlib

/-! Elements `r` of order `n ≥ 1` and `s` with `s² = 1`, `s r s = r⁻¹` in a group give a homomorphism
from `D_n`. Its values are the products `r^i` and `s r^i`; it is injective when `s ∉ ⟨r⟩`. -/

namespace Arche.Lessons.CertFour.LinEuclidean.DihedralMap

variable {G : Type*} [Group G] {n : ℕ} [NeZero n] {r s : G}

/-- `r^i` for `i` modulo `n`. -/
def rp (r : G) (i : ZMod n) : G := r ^ i.val

lemma rp_add (hr : r ^ n = 1) (i j : ZMod n) : rp r (i + j) = rp r i * rp r j := by
  rw [rp, rp, rp, ← pow_add, ZMod.val_add]
  exact (pow_eq_pow_mod _ hr).symm

lemma rp_sub' (hr : r ^ n = 1) (i j : ZMod n) : rp r (i - j) = (rp r j)⁻¹ * rp r i := by
  rw [eq_inv_mul_iff_mul_eq, ← rp_add hr, add_sub_cancel]

lemma s_rp (ss : s * s = 1) (rel : s * r * s = r⁻¹) (i : ZMod n) : s * rp r i * s = (rp r i)⁻¹ := by
  have hs : s⁻¹ = s := inv_eq_of_mul_eq_one_left ss
  have h : MulAut.conj s r = r⁻¹ := by rw [MulAut.conj_apply, hs, rel]
  have := congrArg (· ^ i.val) h
  rwa [← map_pow, MulAut.conj_apply, hs, inv_pow] at this

lemma rp_s (ss : s * s = 1) (rel : s * r * s = r⁻¹) (i : ZMod n) : rp r i * s = s * (rp r i)⁻¹ := by
  rw [← s_rp ss rel i]; simp only [← mul_assoc, ss, one_mul]

/-- The homomorphism `D_n → G`, by checking the defining relations. -/
def hom (hr : r ^ n = 1) (ss : s * s = 1) (rel : s * r * s = r⁻¹) : DihedralGroup n →* G where
  toFun
    | .r i => rp r i
    | .sr i => s * rp r i
  map_one' := by change rp r (0 : ZMod n) = 1; simp [rp]
  map_mul' := by
    rintro (i | i) (j | j)
    · exact rp_add hr i j
    · change s * rp r (j - i) = rp r i * (s * rp r j)
      rw [← mul_assoc, rp_s ss rel, rp_sub' hr, mul_assoc]
    · change s * rp r (i + j) = s * rp r i * rp r j
      rw [rp_add hr, mul_assoc]
    · change rp r (j - i) = s * rp r i * (s * rp r j)
      rw [← mul_assoc, s_rp ss rel, rp_sub' hr]

variable (hr : r ^ n = 1) (ss : s * s = 1) (rel : s * r * s = r⁻¹)

lemma hom_r (i : ZMod n) : hom hr ss rel (.r i) = r ^ i.val := rfl
lemma hom_sr (i : ZMod n) : hom hr ss rel (.sr i) = s * r ^ i.val := rfl

lemma rp_mem (i : ZMod n) : rp r i ∈ Subgroup.zpowers r := Subgroup.npow_mem_zpowers r _

/-- The normal forms `r^i`, `s r^i` are distinct. -/
lemma hom_injective (ho : orderOf r = n) (hs : s ∉ Subgroup.zpowers r) :
    Function.Injective (hom hr ss rel) := by
  rw [injective_iff_map_eq_one]
  rintro (i | i) h
  · rw [hom_r] at h
    have d : n ∣ i.val := by rw [← orderOf_dvd_iff_pow_eq_one, ho] at h; exact h
    have : i.val = 0 := Nat.eq_zero_of_dvd_of_lt d (ZMod.val_lt i)
    rw [(ZMod.val_eq_zero i).1 this]; rfl
  · refine absurd ?_ hs
    rw [hom_sr, mul_eq_one_iff_eq_inv] at h
    rw [h]; exact inv_mem (rp_mem i)

lemma range_eq : (hom hr ss rel).range = Subgroup.closure {r, s} := by
  have mr : r ∈ Subgroup.closure {r, s} := Subgroup.subset_closure (by simp)
  have ms : s ∈ Subgroup.closure {r, s} := Subgroup.subset_closure (by simp)
  apply le_antisymm
  · rintro _ ⟨i | i, rfl⟩
    · exact pow_mem mr _
    · exact mul_mem ms (pow_mem mr _)
  · rw [Subgroup.closure_le]
    rintro x (rfl | rfl)
    · refine ⟨.r (1 : ZMod n), ?_⟩
      rw [hom_r]; exact (pow_eq_pow_mod_val hr).symm
    · exact ⟨.sr 0, by simp [hom_sr]⟩
where
  pow_eq_pow_mod_val {r : G} (hr : r ^ n = 1) : r = r ^ (1 : ZMod n).val := by
    rw [ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod _ hr, pow_one]

end Arche.Lessons.CertFour.LinEuclidean.DihedralMap
