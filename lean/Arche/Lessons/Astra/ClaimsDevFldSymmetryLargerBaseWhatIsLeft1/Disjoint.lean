import Arche.Developments.WhatIsLeft.Claim1
import Arche.Developments.WhatIsLeft.Claim3

namespace Arche.Lessons.Astra.ClaimsDevFldSymmetryLargerBaseWhatIsLeft1.Disjoint

open IntermediateField Arche.Developments.WhatIsLeft

/-- A square in ℚ(√2) cannot be 3√2. Comparing rational parts would
force the sum of two nonnegative squares to vanish. -/
private lemma no_square (y : ℝ) (hy : y ∈ ℚ⟮(√2 : ℝ)⟯) (hs : y^2 = 3 * √2) : False := by
  let Q : IntermediateField ℚ ℝ := ⊥
  have ir : √2 ∉ Q := Claim3.notMem (by norm_num)
  have h2 : (√2 : ℝ)^2 = 2 := Real.sq_sqrt (by norm_num)
  have m2 : (√2 : ℝ)^2 ∈ Q := h2.symm ▸ ofNat_mem Q 2
  obtain ⟨u, hu, v, hv, rfl⟩ := Claim3.form Q m2 (x := y) (by simpa [Q] using hy)
  have e : (3 - 2*u*v)*√2 = u^2 + 2*v^2 := by
    linear_combination -hs + v^2 * h2
  have ne : 3 - 2*u*v ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at e
    nlinarith [sq_nonneg (u-v)]
  have hnum : u^2 + 2*v^2 ∈ Q := add_mem (pow_mem hu 2) (mul_mem (ofNat_mem Q 2) (pow_mem hv 2))
  have hden : 3 - 2*u*v ∈ Q := sub_mem (ofNat_mem Q 3) (mul_mem (mul_mem (ofNat_mem Q 2) hu) hv)
  rw [← e] at hnum
  exact ir (by simpa [ne] using div_mem hnum hden)

theorem outside (c : ℝ) (hc : 0 < c) (h4 : c^4 = 2) :
    (↑(Real.sqrt 3) : ℂ) ∉ ℚ⟮(c : ℂ), Complex.I⟯ ∧
    (↑(Real.sqrt 6) : ℂ) ∉ ℚ⟮(c : ℂ), Complex.I⟯ := by
  let K := ℚ⟮(c : ℂ), Complex.I⟯
  let F := ℚ⟮(√2 : ℝ)⟯
  have csq : c^2 = √2 := by
    apply (sq_eq_sq₀ (sq_nonneg c) (Real.sqrt_nonneg 2)).mp
    rw [← pow_mul, Real.sq_sqrt (by norm_num)]
    exact h4
  have h3 : (↑(Real.sqrt 3) : ℂ) ∉ K := by
    intro h
    have le : ℚ⟮(c : ℂ)⟯ ≤ ℚ⟮c⟯.map (Complex.ofRealAm.restrictScalars ℚ) :=
      adjoin_simple_le_iff.mpr ⟨c, mem_adjoin_simple_self ℚ c, rfl⟩
    obtain ⟨r, hr, he⟩ := le (Claim1.real_part h4 h (Complex.ofReal_im _))
    have hm : (√3 : ℝ) ∈ ℚ⟮c⟯ := Complex.ofReal_injective he ▸ hr
    have hnot : (√3 : ℝ) ∉ F := by
      have aux := Claim3.notMem_one (a := 2) (b := 3)
        (Claim3.irr (by decide)) (Claim3.irr (by decide)) (Claim3.irr_mul (by decide))
      simpa [F] using aux
    by_cases cm : c ∈ F
    · exact hnot (adjoin_simple_le_iff.mpr cm hm)
    have cs : c^2 ∈ F := csq.symm ▸ mem_adjoin_simple_self ℚ _
    have ts : (√3 : ℝ)^2 ∈ F := by rw [Real.sq_sqrt (by norm_num)]; exact ofNat_mem F 3
    rcases Claim3.descend F cs cm ts ((le_sup_right : ℚ⟮c⟯ ≤ F ⊔ ℚ⟮c⟯) hm) with a | b
    · exact hnot a
    · exact no_square _ b (by rw [mul_pow, csq, Real.sq_sqrt (by norm_num)])
  refine ⟨h3, fun h6 => h3 ?_⟩
  have cK : (c : ℂ) ∈ K := subset_adjoin ℚ _ (by simp)
  have eq : (↑(Real.sqrt 6) : ℂ) = (↑(Real.sqrt 3) : ℂ) * (c : ℂ)^2 := by
    norm_cast
    rw [csq, ← Real.sqrt_mul (by norm_num)]
    norm_num
  rw [eq] at h6
  have nz : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  simpa [nz] using div_mem h6 (pow_mem cK 2)

end Arche.Lessons.Astra.ClaimsDevFldSymmetryLargerBaseWhatIsLeft1.Disjoint
