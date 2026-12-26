import Mathlib

namespace Arche.Lessons.Astra.ZooCyclicGroupsAndIntegers1.Integers

open AddSubgroup

theorem inclusion (m n : ℕ) :
    zmultiples (m : ℤ) ≤ zmultiples (n : ℤ) ↔ n ∣ m := by
  rw [zmultiples_le, Int.mem_zmultiples_iff, Int.natCast_dvd_natCast]

theorem classify (H : AddSubgroup ℤ) : ∃! n : ℕ, H = zmultiples (n : ℤ) := by
  classical
  suffices ∃ n : ℕ, H = zmultiples (n : ℤ) by
    obtain ⟨n, rfl⟩ := this
    exact ⟨n, rfl, fun m hm => Nat.dvd_antisymm ((inclusion n m).mp hm.le)
      ((inclusion m n).mp hm.ge)⟩
  by_cases hz : H = ⊥
  · exact ⟨0, by simp [hz]⟩
  have pos : ∃ n : ℕ, 0 < n ∧ (n : ℤ) ∈ H := by
    obtain ⟨x, hx, hx0⟩ := exists_mem_notMem_of_lt (bot_lt_iff_ne_bot.mpr hz)
    simp only [mem_bot] at hx0
    refine ⟨x.natAbs, by omega, ?_⟩
    rcases le_total 0 x with h | h
    · rwa [show (x.natAbs : ℤ) = x by omega]
    · rw [show (x.natAbs : ℤ) = -x by omega]
      exact H.neg_mem hx
  let n := Nat.find pos
  obtain ⟨hn, hmem⟩ := Nat.find_spec pos
  refine ⟨n, le_antisymm ?_ (zmultiples_le.mpr hmem)⟩
  intro x hx
  have hn' : 0 < (n : ℤ) := by exact_mod_cast hn
  have hlt := Int.emod_lt_of_pos x hn'
  have hnn := Int.emod_nonneg x hn'.ne'
  have hrem : x % (n : ℤ) ∈ H := by
    rw [Int.emod_def, mul_comm]
    apply H.sub_mem hx
    simpa using H.zsmul_mem hmem (x / (n : ℤ))
  rw [Int.mem_zmultiples_iff, Int.dvd_iff_emod_eq_zero]
  by_contra h
  have hmin : n ≤ (x % (n : ℤ)).toNat :=
    Nat.find_min' pos ⟨by omega, by rwa [Int.toNat_of_nonneg hnn]⟩
  omega

theorem certificate :
    (∀ (n : ℕ) (x : ℤ), x ∈ zmultiples (n : ℤ) ↔ ∃ k : ℤ, x = n * k) ∧
    (∀ H : AddSubgroup ℤ, ∃! n : ℕ, H = zmultiples (n : ℤ)) ∧
    (∀ m n : ℕ, zmultiples (m : ℤ) ≤ zmultiples (n : ℤ) ↔ n ∣ m) ∧
    (∀ m n : ℕ, zmultiples (m : ℤ) ⊔ zmultiples (n : ℤ) = zmultiples (m.gcd n : ℤ) ∧
      zmultiples (m : ℤ) ⊓ zmultiples (n : ℤ) = zmultiples (m.lcm n : ℤ) ∧
      ∃ a b : ℤ, a * m + b * n = m.gcd n) ∧
    (∀ n : ℕ, 0 < n → (zmultiples (n : ℤ)).index = n ∧
      Nonempty (ℤ ⧸ zmultiples (n : ℤ) ≃+ ZMod n) ∧
      ∃ e : ℤ ≃+ zmultiples (n : ℤ), ∀ a, (e a : ℤ) = n * a) ∧
    (zmultiples (0 : ℤ) = ⊥ ∧
      ∃ e : ℤ ⧸ zmultiples (0 : ℤ) ≃+ ℤ, ∀ a : ℤ, e a = a) := by
  refine ⟨fun _ _ => Int.mem_zmultiples_iff, classify, inclusion, ?_, ?_, by simp, ?_⟩
  · intro m n
    obtain ⟨g, hg, _⟩ := classify (zmultiples (m : ℤ) ⊔ zmultiples (n : ℤ))
    obtain ⟨l, hl, _⟩ := classify (zmultiples (m : ℤ) ⊓ zmultiples (n : ℤ))
    have gprop (k : ℕ) : k ∣ g ↔ k ∣ m ∧ k ∣ n := by
      rw [← inclusion, ← hg, sup_le_iff, inclusion, inclusion]
    have lprop (k : ℕ) : l ∣ k ↔ m ∣ k ∧ n ∣ k := by
      rw [← inclusion, ← hl, le_inf_iff, inclusion, inclusion]
    have eg : g = m.gcd n := Nat.dvd_antisymm
      (Nat.dvd_gcd ((gprop g).mp dvd_rfl).1 ((gprop g).mp dvd_rfl).2)
      ((gprop _).mpr ⟨Nat.gcd_dvd_left _ _, Nat.gcd_dvd_right _ _⟩)
    have el : l = m.lcm n := Nat.dvd_antisymm
      ((lprop _).mpr ⟨Nat.dvd_lcm_left _ _, Nat.dvd_lcm_right _ _⟩)
      (Nat.lcm_dvd ((lprop l).mp dvd_rfl).1 ((lprop l).mp dvd_rfl).2)
    subst g l
    refine ⟨hg, hl, ?_⟩
    have mem : (m.gcd n : ℤ) ∈ zmultiples (m : ℤ) ⊔ zmultiples (n : ℤ) := by
      rw [hg, Int.mem_zmultiples_iff]
    obtain ⟨y, hy, z, hz, he⟩ := mem_sup.mp mem
    obtain ⟨a, rfl⟩ := Int.mem_zmultiples_iff.mp hy
    obtain ⟨b, rfl⟩ := Int.mem_zmultiples_iff.mp hz
    exact ⟨a, b, by rwa [mul_comm a, mul_comm b]⟩
  · intro n hn
    let q := Int.quotientZMultiplesNatEquivZMod n
    refine ⟨by rw [AddSubgroup.index, Nat.card_congr q.toEquiv, Nat.card_zmod], ⟨q⟩, ?_⟩
    let f : ℤ →+ zmultiples (n : ℤ) :=
      { toFun := fun a => ⟨n * a, Int.mem_zmultiples_iff.mpr (dvd_mul_right _ _)⟩
        map_zero' := Subtype.ext (mul_zero _)
        map_add' := fun _ _ => Subtype.ext (mul_add _ _ _) }
    have bij : Function.Bijective f := by
      constructor
      · intro a b h
        exact mul_left_cancel₀ (show (n : ℤ) ≠ 0 by omega) (congrArg Subtype.val h)
      · rintro ⟨x,hx⟩
        obtain ⟨k, rfl⟩ := Int.mem_zmultiples_iff.mp hx
        exact ⟨k,rfl⟩
    exact ⟨AddEquiv.ofBijective f bij, fun _ => rfl⟩
  · exact ⟨(QuotientAddGroup.quotientAddEquivOfEq (show zmultiples (0 : ℤ) = ⊥ by simp)).trans
      (QuotientAddGroup.quotientBot), fun _ => rfl⟩

end Arche.Lessons.Astra.ZooCyclicGroupsAndIntegers1.Integers
