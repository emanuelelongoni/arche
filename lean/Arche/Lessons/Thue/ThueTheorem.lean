import Arche.Lessons.Thue.TwoApproximations
import Mathlib.RingTheory.Polynomial.IntegralNormalization
import Mathlib.RingTheory.Localization.Integral
import Mathlib.FieldTheory.Minpoly.Field

/-! Thue's theorem on the approximation of algebraic numbers. -/

namespace Arche.Lessons.Thue.ThueTheorem

open Polynomial TwoApproximations

/-- An irreducible polynomial over the integers for `α` with a positive leading coefficient. -/
theorem integral_polynomial {α : ℝ} (hα : IsAlgebraic ℚ α) : ∃ g : ℤ[X], 1 ≤ g.leadingCoeff ∧
    Irreducible (g.map (algebraMap ℤ ℚ)) ∧ g.natDegree = (minpoly ℚ α).natDegree ∧
    aeval α g = 0 := by
  have hint := hα.isIntegral
  obtain ⟨b, hb, hmap⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) (minpoly ℚ α)
  set g₀ := IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ α)
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hbQ : ((b ^ 2 : ℤ) : ℚ) ≠ 0 := by exact_mod_cast pow_ne_zero 2 hb0
  have hg : (C b * g₀).map (algebraMap ℤ ℚ) = C ((b ^ 2 : ℤ) : ℚ) * minpoly ℚ α := by
    rw [Polynomial.map_mul, map_C, hmap, zsmul_eq_mul, ← C_eq_intCast, ← mul_assoc, ← C_mul]
    simp [sq]
  have hinj : Function.Injective (algebraMap ℤ ℚ) := Int.cast_injective
  refine ⟨C b * g₀, ?_, ?_, ?_, ?_⟩
  · have h1 : (((C b * g₀).leadingCoeff : ℤ) : ℚ) = ((b ^ 2 : ℤ) : ℚ) := by
      have := leadingCoeff_map_of_injective hinj (C b * g₀)
      rw [hg, leadingCoeff_mul, leadingCoeff_C, (minpoly.monic hint).leadingCoeff, mul_one] at this
      exact this.symm
    have h2 : (C b * g₀).leadingCoeff = b ^ 2 := by exact_mod_cast h1
    rw [h2]
    have : 0 < b ^ 2 := by positivity
    omega
  · rw [hg, irreducible_isUnit_mul (isUnit_C.2 hbQ.isUnit)]
    exact minpoly.irreducible hint
  · rw [← natDegree_map_eq_of_injective hinj, hg, natDegree_C_mul hbQ]
  · rw [← aeval_map_algebraMap ℚ, hg, map_mul, minpoly.aeval, mul_zero]

/-- Step 1. The polynomial `f = a ^ (d - 1) g(X / a)` has integer coefficients and the leading
coefficient one, it is irreducible, and `a α` is a zero. -/
theorem leading_coefficient_one {α : ℝ} (hα : IsAlgebraic ℚ α)
    (hd : 2 ≤ (minpoly ℚ α).natDegree) : ∃ (a : ℤ) (f : ℤ[X]), 1 ≤ a ∧
      f.natDegree = (minpoly ℚ α).natDegree ∧ IntegralPoint (a * α) f := by
  obtain ⟨g, ha, hirr, hdeg, hroot⟩ := integral_polynomial hα
  set a := g.leadingCoeff with hadef
  have haQ : (a : ℚ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
  have hg0 : g ≠ 0 := by rintro rfl; simp at hirr
  have hf : (integralNormalization g).map (algebraMap ℤ ℚ) =
      C ((a : ℚ) ^ (g.natDegree - 1)) * (g.map (algebraMap ℤ ℚ)).comp (C (a : ℚ)⁻¹ * X) := by
    ext i
    have h := congrArg (fun z : ℤ => (z : ℚ))
      (integralNormalization_coeff_mul_leadingCoeff_pow (p := g) i (by omega))
    push_cast at h
    rw [coeff_C_mul, comp_C_mul_X_coeff, coeff_map, coeff_map, inv_pow, ← mul_assoc,
      ← div_eq_mul_inv, eq_div_iff (pow_ne_zero _ haQ)]
    simpa [mul_comm] using h
  have hmon := monic_integralNormalization hg0
  refine ⟨a, integralNormalization g, ha, by simpa using hdeg, hmon, ?_, by simpa [hdeg] using hd, ?_⟩
  · rw [hmon.irreducible_iff_irreducible_map_fraction_map (K := ℚ), hf,
      irreducible_isUnit_mul (isUnit_C.2 (pow_ne_zero _ haQ).isUnit)]
    let : Invertible (a : ℚ)⁻¹ := invertibleOfNonzero (inv_ne_zero haQ)
    have := (MulEquiv.irreducible_iff (algEquivCMulXAddC (a : ℚ)⁻¹ 0)).2 hirr
    have e : algEquivCMulXAddC (a : ℚ)⁻¹ 0 (g.map (algebraMap ℤ ℚ)) =
        (g.map (algebraMap ℤ ℚ)).comp (C (a : ℚ)⁻¹ * X) := by
      rw [← add_zero (C (a : ℚ)⁻¹ * X), ← C_0]; rfl
    rwa [e] at this
  · have := integralNormalization_aeval_eq_zero (A := ℝ) hroot
      (fun x hx => by simpa using hx)
    simpa using this

/-- Only finitely many fractions with bounded denominators lie near `α`. -/
theorem finite_of_bounded (α : ℝ) (N : ℕ) : {r : ℚ | r.den ≤ N ∧ |α - r| < 1}.Finite := by
  let M : ℤ := ⌈(|α| + 1) * N⌉
  apply ((Set.finite_Icc (-M) M).prod (Set.finite_Icc 0 N)).image
    (fun z : ℤ × ℕ => (z.1 : ℚ) / z.2) |>.subset
  rintro r ⟨hr, hα⟩
  refine ⟨(r.num, r.den), ⟨?_, Nat.zero_le _, hr⟩, Rat.num_div_den r⟩
  have h1 : |(r : ℝ)| ≤ |α| + 1 := by
    have := abs_sub_abs_le_abs_sub (r : ℝ) α
    rw [abs_sub_comm] at this
    linarith
  have h2 : (r.num : ℝ) = r * r.den := by exact_mod_cast (Rat.mul_den_eq_num r).symm
  have h3 : |(r.num : ℝ)| ≤ (|α| + 1) * N := by
    rw [h2, abs_mul, Nat.abs_cast]
    have : (r.den : ℝ) ≤ N := by exact_mod_cast hr
    gcongr
  have h4 := abs_le.1 (h3.trans (Int.le_ceil _))
  constructor
  · exact_mod_cast h4.1
  · exact_mod_cast h4.2

/-- nt.thue.thue.proof, first claim. If `α` is a real algebraic number of degree `d ≥ 2` and
`ε > 0`, there are only finitely many reduced fractions `p / q` with
`|α - p / q| < 1 / q ^ (d / 2 + 1 + ε)`. -/
theorem finitely_many {α : ℝ} (hα : IsAlgebraic ℚ α) (hd : 2 ≤ (minpoly ℚ α).natDegree)
    {ε : ℝ} (hε : 0 < ε) :
    {r : ℚ | |α - r| < 1 / (r.den : ℝ) ^ (((minpoly ℚ α).natDegree : ℝ) / 2 + 1 + ε)}.Finite := by
  set d := (minpoly ℚ α).natDegree
  set κ : ℝ := (d : ℝ) / 2 + 1 + ε with hκ
  set S := {r : ℚ | |α - r| < 1 / (r.den : ℝ) ^ κ}
  obtain ⟨a, f, ha, hfd, hf⟩ := leading_coefficient_one hα hd
  have hκ0 : 0 < κ := by positivity
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  obtain ⟨Q, R, hR⟩ := two_approximations hf (κ := (d : ℝ) / 2 + 1 + ε / 2)
    (by rw [hfd]; linarith)
  -- a large denominator of an approximation to `α` is good for `a α`
  have hgood (r : ℚ) (hr : r ∈ S) (hq : (a : ℝ) ^ (2 / ε) ≤ r.den) :
      Good (a * α) ((d : ℝ) / 2 + 1 + ε / 2) r.den := by
    have hq0 : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
    have haq : (a : ℝ) ≤ (r.den : ℝ) ^ (ε / 2) := by
      have := Real.rpow_le_rpow (by positivity) hq (by positivity : 0 ≤ ε / 2)
      rwa [← Real.rpow_mul (by linarith), show 2 / ε * (ε / 2) = 1 by field_simp,
        Real.rpow_one] at this
    refine ⟨r.den_pos, a * r.num, ?_⟩
    have hrr : (r : ℝ) = r.num / r.den := Rat.cast_def r
    have e : (a : ℝ) * α - ((a * r.num : ℤ) : ℝ) / r.den = a * (α - r) := by
      rw [hrr]; push_cast; ring
    rw [e, abs_mul, abs_of_pos (by linarith)]
    calc (a : ℝ) * |α - r| < a * (1 / (r.den : ℝ) ^ κ) :=
          mul_lt_mul_of_pos_left hr (by linarith)
      _ ≤ (r.den : ℝ) ^ (ε / 2) * (1 / (r.den : ℝ) ^ κ) := by gcongr
      _ = _ := by
          rw [hκ, show (d : ℝ) / 2 + 1 + ε = ε / 2 + (d / 2 + 1 + ε / 2) by ring,
            Real.rpow_add hq0 (ε / 2)]
          field_simp
  -- so the denominators are bounded
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ r ∈ S, r.den ≤ N := by
    set N₀ := max Q ⌈(a : ℝ) ^ (2 / ε)⌉₊
    have hlarge (r : ℚ) (hq : N₀ ≤ r.den) : Q ≤ r.den ∧ (a : ℝ) ^ (2 / ε) ≤ r.den :=
      ⟨(le_max_left _ _).trans hq,
        (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hq)⟩
    by_cases hex : ∃ r₁ ∈ S, N₀ ≤ r₁.den
    · obtain ⟨r₁, hr₁, hq₁⟩ := hex
      refine ⟨max N₀ ⌈R r₁.den⌉₊, fun r hr => ?_⟩
      rcases le_total r.den N₀ with h | h
      · exact h.trans (le_max_left _ _)
      · have := hR r₁.den r.den (hgood r₁ hr₁ (hlarge r₁ hq₁).2) (hgood r hr (hlarge r h).2)
          (hlarge r₁ hq₁).1
        have h' : r.den ≤ ⌈R r₁.den⌉₊ := by exact_mod_cast this.le.trans (Nat.le_ceil _)
        exact h'.trans (le_max_right _ _)
    · push Not at hex
      exact ⟨N₀, fun r hr => (hex r hr).le⟩
  refine (finite_of_bounded α N).subset fun r hr => ⟨hN r hr, ?_⟩
  have h1 : (1 : ℝ) ≤ r.den := by exact_mod_cast r.den_pos
  have h2 : 1 / (r.den : ℝ) ^ κ ≤ 1 :=
    (div_le_one (by positivity)).2 (Real.one_le_rpow h1 hκ0.le)
  exact lt_of_lt_of_le hr h2

/-- An algebraic number of degree at least two is irrational. -/
theorem irrational {α : ℝ} (hd : 2 ≤ (minpoly ℚ α).natDegree) (r : ℚ) : α ≠ r := by
  rintro rfl
  have : minpoly ℚ ((r : ℚ) : ℝ) = X - C r := minpoly.eq_X_sub_C ℝ r
  rw [this, natDegree_X_sub_C] at hd
  omega

/-- nt.thue.thue.proof, second claim. For every `κ > d / 2 + 1` there is `c > 0` with
`|α - p / q| ≥ c / q ^ κ` for all integers `p` and `q ≥ 1`. -/
theorem lower_bound {α : ℝ} (hα : IsAlgebraic ℚ α) (hd : 2 ≤ (minpoly ℚ α).natDegree)
    {κ : ℝ} (hκ : ((minpoly ℚ α).natDegree : ℝ) / 2 + 1 < κ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (p : ℤ) (q : ℕ), 1 ≤ q → c / (q : ℝ) ^ κ ≤ |α - p / q| := by
  have hfin := finitely_many hα hd (ε := κ - ((minpoly ℚ α).natDegree / 2 + 1)) (by linarith)
  rw [add_sub_cancel] at hfin
  have hκ0 : 0 < κ := lt_trans (by positivity) hκ
  -- the smallest of the finitely many numbers and `1`
  let V : Finset ℝ := insert 1 (hfin.toFinset.image fun r : ℚ => (r.den : ℝ) ^ κ * |α - r|)
  have hV : V.Nonempty := Finset.insert_nonempty _ _
  set c := V.min' hV
  have hc1 : c ≤ 1 := V.min'_le 1 (Finset.mem_insert_self _ _)
  have hc0 : 0 < c := by
    rw [Finset.lt_min'_iff]
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact one_pos
    · obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hy
      have h1 : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
      have h2 : 0 < |α - r| := abs_pos.2 (sub_ne_zero.2 (irrational hd r))
      positivity
  -- the reduced fractions
  have hred (r : ℚ) : c / (r.den : ℝ) ^ κ ≤ |α - r| := by
    have h1 : (0 : ℝ) < (r.den : ℝ) ^ κ := Real.rpow_pos_of_pos (by exact_mod_cast r.den_pos) _
    by_cases hr : |α - r| < 1 / (r.den : ℝ) ^ κ
    · rw [div_le_iff₀' h1]
      exact V.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
        (hfin.mem_toFinset.2 hr)))
    · exact (div_le_div_of_nonneg_right hc1 h1.le).trans (not_lt.1 hr)
  -- all fractions
  refine ⟨c, hc0, fun p q hq => ?_⟩
  have hden : ((p : ℚ) / q).den ≤ q := by
    have : (((p : ℚ) / (q : ℤ)).den : ℤ) ∣ q := by
      rw [← Rat.divInt_eq_div]; exact Rat.den_dvd p q
    exact Nat.le_of_dvd hq (by exact_mod_cast this)
  have h := hred ((p : ℚ) / q)
  push_cast at h
  refine le_trans ?_ h
  have h1 : (0 : ℝ) < ((p : ℚ) / q).den := by exact_mod_cast ((p : ℚ) / q).den_pos
  have h2 : (((p : ℚ) / q).den : ℝ) ≤ q := by exact_mod_cast hden
  gcongr

/-- nt.thue.thue.proof, both claims together. -/
theorem thue {α : ℝ} (hα : IsAlgebraic ℚ α) {d : ℕ} (hdeg : (minpoly ℚ α).natDegree = d)
    (hd : 2 ≤ d) :
    (∀ ε : ℝ, 0 < ε → {r : ℚ | |α - r| < 1 / (r.den : ℝ) ^ ((d : ℝ) / 2 + 1 + ε)}.Finite) ∧
      ∀ κ : ℝ, (d : ℝ) / 2 + 1 < κ → ∃ c : ℝ, 0 < c ∧
        ∀ (p : ℤ) (q : ℕ), 1 ≤ q → c / (q : ℝ) ^ κ ≤ |α - p / q| := by
  subst hdeg
  exact ⟨fun _ => finitely_many hα hd, fun _ => lower_bound hα hd⟩

end Arche.Lessons.Thue.ThueTheorem
