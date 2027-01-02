import Mathlib

namespace Arche.Lessons.Astra.ClaimsRingResiduesClasses2.Classes

def degrees (x y : ℝ) : Prop := ∃ k : ℤ, x - y = k * (360 : ℝ)

theorem table :
    (∀ n : ℤ, 1 ≤ n → ∀ a b c d : ℤ, n ∣ a - b → n ∣ c - d →
      n ∣ (a + c) - (b + d) ∧ n ∣ a * c - b * d) ∧
    (∀ k l : ℤ, Complex.I ^ k = Complex.I ^ l ↔ 4 ∣ k - l) ∧
    (∀ a b c d : ℝ, degrees a b → degrees c d → degrees (a + c) (b + d)) ∧
    degrees 0 360 ∧ degrees (1/2) (1/2) ∧ ¬ degrees ((1/2)*0) ((1/2)*360) := by
  refine ⟨?_, ?_, ?_, ⟨-1, by norm_num⟩, ⟨0, by norm_num⟩, ?_⟩
  · intro n _ a b c d h k
    constructor
    · rw [show a + c - (b + d) = (a - b) + (c - d) by ring]
      exact dvd_add h k
    · rw [show a*c - b*d = (a-b)*c + b*(c-d) by ring]
      exact dvd_add (dvd_mul_of_dvd_left h c) (dvd_mul_of_dvd_right k b)
  · intro k l
    simpa only [zpow_sub₀ Complex.I_ne_zero,
      div_eq_one_iff_eq (zpow_ne_zero l Complex.I_ne_zero), Nat.cast_ofNat]
      using Complex.isPrimitiveRoot_I.zpow_eq_one_iff_dvd (k-l)
  · rintro a b c d ⟨k,h⟩ ⟨l,g⟩
    exact ⟨k+l, by push_cast; linarith⟩
  · rintro ⟨k,h⟩
    rcases le_or_gt 0 k with hk | hk
    · linarith [show (0 : ℝ) ≤ k by exact_mod_cast hk]
    · linarith [show (k : ℝ) ≤ -1 by exact_mod_cast (show k ≤ -1 by omega)]

private theorem generator (I : AddSubgroup ℤ) :
    ∃ n : ℤ, 0 ≤ n ∧ ∀ x : ℤ, x ∈ I ↔ n ∣ x := by
  by_cases h : ∃ z : ℤ, 0 < z ∧ z ∈ I
  · obtain ⟨n, ⟨hn, hi⟩, least⟩ := Int.exists_least_of_bdd ⟨0, fun _ hz => hz.1.le⟩ h
    refine ⟨n, hn.le, fun x => ⟨fun hx => ?_, ?_⟩⟩
    · have he := Int.emod_add_mul_ediv x n
      have hr : x % n ∈ I := by
        rw [show x % n = x - x / n * n by linarith]
        simpa using I.sub_mem hx (I.zsmul_mem hi (x / n))
      have hz := Int.emod_nonneg x hn.ne'
      have hl := Int.emod_lt_of_pos x hn
      have heq : x % n = 0 := by
        by_contra ne
        exact (least _ ⟨lt_of_le_of_ne hz (Ne.symm ne), hr⟩).not_gt hl
      exact ⟨x / n, by linarith⟩
    · rintro ⟨k,rfl⟩
      simpa [mul_comm] using I.zsmul_mem hi k
  · refine ⟨0, le_rfl, fun x => ?_⟩
    rw [zero_dvd_iff]
    constructor
    · intro hx
      exact le_antisymm (not_lt.mp fun hp => h ⟨x,hp,hx⟩)
        (not_lt.mp fun hn => h ⟨-x,neg_pos.mpr hn,I.neg_mem hx⟩)
    · rintro rfl
      exact I.zero_mem

theorem only_these (R : ℤ → ℤ → Prop) (e : Equivalence R)
    (add : ∀ a b c d, R a b → R c d → R (a+c) (b+d)) :
    (∃! n : ℤ, 0 ≤ n ∧ ∀ a b, R a b ↔ n ∣ a-b) ∧
    (∀ a b c d, R a b → R c d → R (a*c) (b*d)) := by
  let I : AddSubgroup ℤ :=
    { carrier := {a | R a 0}
      zero_mem' := e.refl 0
      add_mem' := fun ha hb => by simpa using add _ _ _ _ ha hb
      neg_mem' := fun {a} ha => by simpa using e.symm (add _ _ _ _ ha (e.refl (-a))) }
  obtain ⟨n,hn,hI⟩ := generator I
  have iffR (a b : ℤ) : R a b ↔ n ∣ a-b := by
    rw [← hI]
    change R a b ↔ R (a-b) 0
    constructor
    · intro h
      simpa [sub_eq_add_neg] using add _ _ _ _ h (e.refl (-b))
    · intro h
      simpa using add _ _ _ _ h (e.refl b)
  constructor
  · refine ⟨n, ⟨hn, iffR⟩, ?_⟩
    rintro m ⟨hm, hmR⟩
    have same (x : ℤ) : m ∣ x ↔ n ∣ x := by
      simpa using (hmR x 0).symm.trans (iffR x 0)
    exact Int.dvd_antisymm hm hn ((same n).mpr dvd_rfl) ((same m).mp dvd_rfl)
  · intro a b c d h k
    rw [iffR, show a*c - b*d = (a-b)*c + b*(c-d) by ring]
    exact dvd_add (dvd_mul_of_dvd_left ((iffR a b).mp h) c)
      (dvd_mul_of_dvd_right ((iffR c d).mp k) b)

end Arche.Lessons.Astra.ClaimsRingResiduesClasses2.Classes
