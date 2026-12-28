import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevLinDimensionChainsTheTrail4.Deep

open Function
abbrev P := ℤ × ℤ

theorem vanish (r u : ℤ) (hr : 1 < r.natAbs) (h : ∀ k : ℕ, r^k ∣ u) : u = 0 := by
  by_contra hu
  have bound := Nat.le_of_dvd (Int.natAbs_pos.mpr hu) (Int.natAbs_dvd_natAbs.mpr (h u.natAbs))
  rw [Int.natAbs_pow] at bound
  exact (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hr _)).not_ge bound

theorem periodic (f : P → P) (hf : Injective f)
    (sm : ∀ (r : ℤ) (z : P), f (r • z) = r • f z)
    (y : P) (deep : ∀ k : ℕ, y ∈ Set.range (f^[k]))
    (r : ℤ) (hr : f y = r • y) : f (f y) = y := by
  by_cases big : 1 < r.natAbs
  · have ds (k : ℕ) : ∃ z : P, y = r^k • z := by
      obtain ⟨z,hz⟩ := deep k
      have comm : ∀ i : ℕ, ∀ w : P, f^[i] (r • w) = r • f^[i] w := by
        intro i
        induction i with
        | zero => intro w; rfl
        | succ i ih => intro w; rw [iterate_succ_apply', ih, sm, iterate_succ_apply']
      have ez : f z = r • z := by
        apply hf.iterate k
        rw [comm, ← iterate_succ_apply, iterate_succ_apply', hz, hr]
      refine ⟨z, hz.symm.trans ?_⟩
      clear hz
      induction k with
      | zero => simp
      | succ i ih => rw [iterate_succ_apply', ih, sm, ez, smul_smul, pow_succ]
    have y0 : y = 0 := by
      apply Prod.ext
      · apply vanish r _ big
        intro k
        obtain ⟨z,e⟩ := ds k
        exact ⟨z.1,by rw [e]; rfl⟩
      · apply vanish r _ big
        intro k
        obtain ⟨z,e⟩ := ds k
        exact ⟨z.2,by rw [e]; rfl⟩
    rw [hr,sm,hr,y0,smul_zero,smul_zero]
  have h0 : f 0 = 0 := by simpa using sm 0 y
  rcases (show r = 0 ∨ r = 1 ∨ r = -1 by omega) with e|e|e
  · rw [e,zero_smul] at hr
    rw [hr,h0,hf (hr.trans h0.symm)]
  · rw [hr,sm,hr,e,one_smul,one_smul]
  · rw [hr,sm,hr,e,neg_one_smul,neg_one_smul,neg_neg]

end Arche.Lessons.Astra.ClaimsDevLinDimensionChainsTheTrail4.Deep
