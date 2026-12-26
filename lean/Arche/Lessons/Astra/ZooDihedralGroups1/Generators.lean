import Arche.Lessons.Next.N11Portraits.Shared

namespace Arche.Lessons.Astra.ZooDihedralGroups1.Generators

open DihedralGroup Subgroup

variable {n : ℕ}

private theorem pair (x y : DihedralGroup n) (hx : orderOf x = 2) (hy : orderOf y = 2) :
    Nonempty (closure ({x, y} : Set (DihedralGroup n)) ≃* DihedralGroup (orderOf (x * y))) := by
  let H := closure ({x, y} : Set (DihedralGroup n))
  let a : H := ⟨x, subset_closure (by simp)⟩
  let b : H := ⟨y, subset_closure (by simp)⟩
  have gen : closure ({a, b} : Set H) = ⊤ := by
    have e : ({a, b} : Set H) = H.subtype ⁻¹' ({x, y} : Set (DihedralGroup n)) := by
      ext z
      simp [Subtype.ext_iff, a, b]
    rw [e]
    exact closure_preimage_eq_top _
  have hx' : orderOf a = 2 := (orderOf_injective H.subtype Subtype.coe_injective a).symm.trans hx
  have hy' : orderOf b = 2 := (orderOf_injective H.subtype Subtype.coe_injective b).symm.trans hy
  obtain ⟨e, _⟩ := Arche.Lessons.Next.N11Portraits.Shared.two_involutions rfl hx' hy' gen
  have eq : orderOf (x * y) = orderOf (a * b) := orderOf_injective H.subtype Subtype.coe_injective (a * b)
  rw [eq]
  exact ⟨e.symm⟩

private theorem standard {H : Subgroup (DihedralGroup n)}
    (hr : r 1 ∈ H) (hs : sr 0 ∈ H) : H = ⊤ := by
  have rot (i : ZMod n) : r i ∈ H := by
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective i
    rw [← r_one_zpow]
    exact H.zpow_mem hr k
  apply eq_top_iff.mpr
  rintro (i | i) _
  · exact rot i
  · simpa only [sr_mul_r, zero_add] using H.mul_mem hs (rot i)

theorem certificate (n : ℕ) (hn : 1 ≤ n) :
    let ρ : DihedralGroup n := r 1
    let σ : DihedralGroup n := sr 0
    (IsCyclic (DihedralGroup n) ↔ n = 1) ∧
    (2 ≤ n → ∀ g : DihedralGroup n, closure {g} ≠ ⊤) ∧
    closure {ρ, σ} = ⊤ ∧ closure {σ, σ * ρ} = ⊤ ∧
    ∀ i j : ℤ,
      let d := Nat.gcd (j - i).natAbs n
      let H := closure ({σ * ρ ^ i, σ * ρ ^ j} : Set (DihedralGroup n))
      Nat.card H = 2 * n / d ∧ Nonempty (H ≃* DihedralGroup (n / d)) ∧ (H = ⊤ ↔ d = 1) := by
  intro ρ σ
  let _ : NeZero n := ⟨by omega⟩
  have cyc : IsCyclic (DihedralGroup n) ↔ n = 1 := by
    constructor
    · intro h
      obtain ⟨g, hg⟩ := h.exists_generator
      have hh := orderOf_eq_card_of_forall_mem_zpowers hg
      rw [DihedralGroup.nat_card] at hh
      cases g with
      | r i =>
        rw [orderOf_r] at hh
        have := Nat.div_le_self n (n.gcd i.val)
        omega
      | sr i => rw [orderOf_sr] at hh; omega
    · intro h
      exact isCyclic_of_orderOf_eq_card σ (by rw [DihedralGroup.nat_card]; exact (orderOf_sr _).trans (by omega))
  refine ⟨cyc, ?_, standard (subset_closure (by simp [ρ])) (subset_closure (by simp [σ])), ?_, ?_⟩
  · intro hn' g hg
    rw [← zpowers_eq_closure] at hg
    have := cyc.mp (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨g, hg⟩)
    omega
  · let H := closure ({σ, σ * ρ} : Set (DihedralGroup n))
    have h : σ ∈ H := subset_closure (by simp)
    have h' : σ * ρ ∈ H := subset_closure (by simp)
    exact standard (by simpa only [← mul_assoc, σ, sr_mul_self, one_mul] using H.mul_mem h h') h
  · intro i j
    dsimp only [ρ, σ]
    rw [r_one_zpow, r_one_zpow, sr_mul_r, sr_mul_r, zero_add, zero_add]
    obtain ⟨e⟩ := pair (sr (i : ZMod n)) (sr j) (orderOf_sr _) (orderOf_sr _)
    rw [sr_mul_sr, ← Int.cast_sub, ← r_one_zpow, orderOf_zpow, orderOf_r_one, Nat.gcd_comm] at e
    have h := Nat.card_congr e.toEquiv
    rw [DihedralGroup.nat_card, ← Nat.mul_div_assoc 2 (Nat.gcd_dvd_right _ _)] at h
    refine ⟨h, ⟨e⟩, ?_⟩
    rw [← Subgroup.card_eq_iff_eq_top, h, DihedralGroup.nat_card, Nat.div_eq_self]
    omega

end Arche.Lessons.Astra.ZooDihedralGroups1.Generators
