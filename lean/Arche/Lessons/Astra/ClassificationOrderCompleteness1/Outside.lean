import Mathlib
namespace Arche.Lessons.Astra.ClassificationOrderCompleteness1.Outside
open Subgroup
variable {G : Type*} [Group G]


private lemma action [Finite G] {b c : G} (hc : orderOf c = 6)
    (hn : (zpowers c).Normal) : b*c*b⁻¹ = c ∨ b*c*b⁻¹ = c⁻¹ := by
  classical
  obtain ⟨k,hk,he⟩ := Finset.mem_image.mp
    (mem_zpowers_iff_mem_range_orderOf.mp (hn.conj_mem c (mem_zpowers _) b))
  rw [Finset.mem_range,hc] at hk
  have ho : orderOf (b*c*b⁻¹) = 6 := ((MulAut.conj b).orderOf_eq c).trans hc
  rw [← he,orderOf_pow,hc] at ho
  have casesK : k = 1 ∨ k = 5 := by
    interval_cases k <;> first | decide | exact absurd ho (by decide)
  rw [← he]
  rcases casesK with rfl|rfl
  · exact Or.inl (pow_one _)
  · right
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ,show 5+1 = 6 by rfl,← hc,pow_orderOf_eq_one]

theorem cases (hG : Nat.card G = 12) {c : G} (hc : orderOf c = 6) :
    IsMulCommutative G ∨ (∃ b : G, orderOf b = 2 ∧ b * c * b⁻¹ = c⁻¹) ∨
    (∃ b : G, orderOf b = 4 ∧ b * c * b⁻¹ = c⁻¹) := by
  classical
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have hi : (zpowers c).index = 2 := by
    have h := (zpowers c).card_mul_index
    rw [Nat.card_zpowers,hc,hG] at h
    omega
  have hn := normal_of_index_eq_two hi
  obtain ⟨b,hb,_⟩ := index_eq_two_iff_exists_notMem_and.mp hi
  have hs := (zpowers c).pow_index_mem b
  rw [hi] at hs
  obtain ⟨k,hk,he⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp hs)
  rw [Finset.mem_range,hc] at hk
  rcases action (b := b) hc hn with fix|inv
  · left
    have com : Commute b c := mul_inv_eq_iff_eq_mul.mp fix
    have form (g : G) : ∃ i j : ℕ, g = c^i * b^j := by
      by_cases hg : g ∈ zpowers c
      · obtain ⟨i,_,e⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp hg)
        exact ⟨i,0,by simp [e]⟩
      · have hm : g*b⁻¹ ∈ zpowers c := (mul_mem_iff_of_index_two hi).mpr (by simp [hg,hb])
        obtain ⟨i,_,e⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp hm)
        exact ⟨i,1,by rw [e,pow_one,inv_mul_cancel_right]⟩
    refine ⟨⟨fun x y => ?_⟩⟩
    obtain ⟨i,j,rfl⟩ := form x
    obtain ⟨l,m,rfl⟩ := form y
    exact (((Commute.refl c).pow_pow i l).mul_right (com.symm.pow_pow i m)).mul_left
      ((com.pow_pow j l).mul_right ((Commute.refl b).pow_pow j m))
  · right
    have eq : c^k = (c^k)⁻¹ := calc
      c^k = (MulAut.conj b) (c^k) := by rw [he,MulAut.conj_apply]; group
      _ = (c^k)⁻¹ := by rw [map_pow, MulAut.conj_apply,inv,inv_pow]
    have hd : 6 ∣ k+k := by
      rw [← hc,orderOf_dvd_iff_pow_eq_one,pow_add]
      exact (congrArg (fun a => a * c^k) eq).trans (inv_mul_cancel _)
    have kcases : k = 0 ∨ k = 3 := by omega
    rcases kcases with rfl|rfl
    · left
      exact ⟨b,orderOf_eq_prime (he.symm.trans (pow_zero _))
        (fun h => hb (h.symm ▸ (zpowers c).one_mem)),inv⟩
    · right
      have ne : b^2 ≠ 1 := by
        intro h
        have d := orderOf_dvd_of_pow_eq_one (he.trans h)
        rw [hc] at d
        exact (by decide : ¬ 6 ∣ 3) d
      have h4 : b^4 = 1 := by
        rw [show 4 = 2+2 by rfl,pow_add,← he,← pow_add,show 3+3 = 6 by rfl,← hc,pow_orderOf_eq_one]
      have d := orderOf_dvd_of_pow_eq_one h4
      have nd := mt orderOf_dvd_iff_pow_eq_one.mp ne
      refine ⟨b,?_,inv⟩
      have := Nat.le_of_dvd (by decide) d
      interval_cases orderOf b <;> omega

end Arche.Lessons.Astra.ClassificationOrderCompleteness1.Outside
