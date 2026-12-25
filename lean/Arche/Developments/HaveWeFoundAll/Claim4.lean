import Mathlib

/-! Certificate for the claim `m4` of `dev.nt.whole.discriminant.have-we-found-all`: the formula for the
degree 3 and the note on the sign. -/

set_option autoImplicit false

namespace Arche.Developments.HaveWeFoundAll.Claim4

open Polynomial ComplexConjugate

/-- The formulas for the degrees 3 and 2. -/
theorem formulas :
    (∀ p q x y z : ℂ, X ^ 3 + C p * X + C q = (X - C x) * (X - C y) * (X - C z) →
      (x - y) ^ 2 * (x - z) ^ 2 * (y - z) ^ 2 = -4 * p ^ 3 - 27 * q ^ 2) ∧
    (∀ p q x y : ℂ, X ^ 2 + C p * X + C q = (X - C x) * (X - C y) →
      (x - y) ^ 2 = p ^ 2 - 4 * q) := by
  constructor
  · intro p q x y z h
    have e0 := congrArg (eval 0) h
    have e1 := congrArg (eval 1) h
    have e2 := congrArg (eval (-1)) h
    simp at e0 e1 e2
    have hz : z = -x - y := by linear_combination (e1 + e2) / 2 - e0
    have hq : q = -(x * y * z) := by linear_combination e0
    have hp : p = x * y + (x + y) * z := by linear_combination (e1 - e2) / 2
    rw [hp, hq, hz]; ring
  · intro p q x y h
    have e0 := congrArg (eval 0) h
    have e1 := congrArg (eval 1) h
    simp at e0 e1
    have hq : q = x * y := by linear_combination e0
    have hp : p = -x - y := by linear_combination e1 - e0
    rw [hp, hq]; ring

/-- If two of the numbers are conjugate and not real, and the third is real, the product of the squares
is a negative real number. -/
theorem negative {x y z : ℂ} (hy : y = conj x) (hx : x.im ≠ 0) (hz : z.im = 0) :
    ∃ r : ℝ, (x - y) ^ 2 * (x - z) ^ 2 * (y - z) ^ 2 = r ∧ r < 0 := by
  refine ⟨-(4 * x.im ^ 2 * ((x.re - z.re) ^ 2 + x.im ^ 2) ^ 2), ?_, ?_⟩
  · have h1 : (x - y) ^ 2 = ((-(4 * x.im ^ 2) : ℝ) : ℂ) := by
      rw [hy, Complex.sub_conj]; push_cast; ring_nf; rw [Complex.I_sq]; ring
    have h2 : (x - z) * (y - z) = (((x.re - z.re) ^ 2 + x.im ^ 2 : ℝ) : ℂ) := by
      have ex : x = x.re + x.im * Complex.I := (Complex.re_add_im x).symm
      have ey : y = x.re - x.im * Complex.I := by
        rw [hy]; apply Complex.ext <;> simp
      have ez : z = (z.re : ℂ) := Complex.ext rfl (by simpa using hz)
      push_cast
      linear_combination (y - z) * ex + (x.re + x.im * Complex.I - z) * ey -
        (2 * x.re - z - z.re) * ez - (x.im : ℂ) ^ 2 * Complex.I_sq
    calc _ = (x - y) ^ 2 * ((x - z) * (y - z)) ^ 2 := by ring
      _ = _ := by rw [h1, h2]; push_cast; ring
  · have : 0 < x.im ^ 2 := by positivity
    have : 0 < 4 * x.im ^ 2 * ((x.re - z.re) ^ 2 + x.im ^ 2) ^ 2 := by positivity
    linarith

/-- The sign: for three different roots of a polynomial of degree 3 with real coefficients and leading
coefficient 1 the product of the squares is a real number. It is positive if all three are real, and
otherwise negative. -/
theorem sign {f : ℝ[X]} (mon : f.Monic) (deg : f.natDegree = 3) {x y z : ℂ} (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z) (hx : aeval x f = 0) (hy : aeval y f = 0) (hz : aeval z f = 0) :
    ∃ r : ℝ, (x - y) ^ 2 * (x - z) ^ 2 * (y - z) ^ 2 = r ∧
      (0 < r ↔ x.im = 0 ∧ y.im = 0 ∧ z.im = 0) ∧ (r < 0 ↔ ¬ (x.im = 0 ∧ y.im = 0 ∧ z.im = 0)) := by
  classical
  have hf : f.map (algebraMap ℝ ℂ) ≠ 0 := (mon.map _).ne_zero
  have mem (w : ℂ) : w ∈ (f.map (algebraMap ℝ ℂ)).roots.toFinset ↔ aeval w f = 0 := by
    rw [Multiset.mem_toFinset, mem_roots hf, IsRoot, eval_map_algebraMap]
  have all : ({x, y, z} : Finset ℂ) = (f.map (algebraMap ℝ ℂ)).roots.toFinset := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> rw [mem] <;> assumption
    · rw [Finset.card_eq_three.mpr ⟨x, y, z, hxy, hxz, hyz, rfl⟩, ← deg,
        ← natDegree_map (algebraMap ℝ ℂ)]
      exact (Multiset.toFinset_card_le _).trans (card_roots' _)
  have cj {w : ℂ} (hw : aeval w f = 0) : conj w = x ∨ conj w = y ∨ conj w = z := by
    have : conj w ∈ ({x, y, z} : Finset ℂ) := by
      rw [all, mem]
      rw [aeval_conj, hw, map_zero]
    simpa using this
  have real {w : ℂ} (h : conj w = w) : w.im = 0 := Complex.conj_eq_iff_im.mp h
  have back {v w : ℂ} (h : conj v = w) : conj w = v := by rw [← h, Complex.conj_conj]
  by_cases hr : x.im = 0 ∧ y.im = 0 ∧ z.im = 0
  · obtain ⟨h1, h2, h3⟩ := hr
    have ex : x = (x.re : ℂ) := Complex.ext rfl (by simpa using h1)
    have ey : y = (y.re : ℂ) := Complex.ext rfl (by simpa using h2)
    have ez : z = (z.re : ℂ) := Complex.ext rfl (by simpa using h3)
    have pos : 0 < (x.re - y.re) ^ 2 * (x.re - z.re) ^ 2 * (y.re - z.re) ^ 2 := by
      have a : x.re - y.re ≠ 0 := fun h => hxy (by rw [ex, ey, sub_eq_zero.mp h])
      have b : x.re - z.re ≠ 0 := fun h => hxz (by rw [ex, ez, sub_eq_zero.mp h])
      have c : y.re - z.re ≠ 0 := fun h => hyz (by rw [ey, ez, sub_eq_zero.mp h])
      positivity
    refine ⟨(x.re - y.re) ^ 2 * (x.re - z.re) ^ 2 * (y.re - z.re) ^ 2, ?_, ?_, ?_⟩
    · push_cast; rw [← ex, ← ey, ← ez]
    · simp [h1, h2, h3, pos]
    · simp [h1, h2, h3, pos.le]
  · suffices ∃ r : ℝ, (x - y) ^ 2 * (x - z) ^ 2 * (y - z) ^ 2 = r ∧ r < 0 by
      obtain ⟨r, e, hneg⟩ := this
      exact ⟨r, e, by simp only [hr, iff_false]; exact hneg.not_gt, by simp [hr, hneg]⟩
    -- two of the roots are conjugate, and then the third is its own conjugate
    have third {a b c : ℂ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (h : conj a = b)
        (hc : conj c = a ∨ conj c = b ∨ conj c = c) : a.im ≠ 0 ∧ c.im = 0 := by
      refine ⟨fun h0 => hab ((Complex.conj_eq_iff_im.mpr h0).symm.trans h), ?_⟩
      rcases hc with hc | hc | hc
      · exact absurd ((back hc).symm.trans h).symm hbc
      · exact absurd ((back h).symm.trans (back hc)) hac
      · exact real hc
    have case1 (h : conj x = y) : ∃ r : ℝ, (x - y) ^ 2 * (x - z) ^ 2 * (y - z) ^ 2 = r ∧ r < 0 :=
      have t := third hxy hxz hyz h (cj hz)
      negative h.symm t.1 t.2
    have case2 (h : conj x = z) : ∃ r : ℝ, (x - y) ^ 2 * (x - z) ^ 2 * (y - z) ^ 2 = r ∧ r < 0 := by
      have t := third hxz hxy hyz.symm h (by have := cj hy; tauto)
      obtain ⟨r, e, hneg⟩ := negative h.symm t.1 t.2
      exact ⟨r, by rw [← e]; ring, hneg⟩
    have case3 (h : conj y = z) : ∃ r : ℝ, (x - y) ^ 2 * (x - z) ^ 2 * (y - z) ^ 2 = r ∧ r < 0 := by
      have t := third hyz hxy.symm hxz.symm h (by have := cj hx; tauto)
      obtain ⟨r, e, hneg⟩ := negative h.symm t.1 t.2
      exact ⟨r, by rw [← e]; ring, hneg⟩
    rcases cj hx with h | h | h
    · rcases cj hy with h' | h' | h'
      · exact case1 (back h')
      · rcases cj hz with h'' | h'' | h''
        · exact case2 (back h'')
        · exact case3 (back h'')
        · exact absurd ⟨real h, real h', real h''⟩ hr
      · exact case3 h'
    · exact case1 h
    · exact case2 h

/-- The polynomial `X³ - X - 1` has exactly one real root. -/
theorem one_root : ∃! x : ℝ, x ^ 3 - x - 1 = 0 := by
  obtain ⟨x, -, hx⟩ : (0 : ℝ) ∈ (fun x : ℝ => x ^ 3 - x - 1) '' Set.Icc 1 2 :=
    intermediate_value_Icc (by norm_num) (by fun_prop) ⟨by norm_num, by norm_num⟩
  have hx : x ^ 3 - x - 1 = 0 := hx
  refine ⟨x, hx, fun y hy => ?_⟩
  have hy : y ^ 3 - y - 1 = 0 := hy
  by_contra hne
  have h : x ^ 2 + x * y + y ^ 2 = 1 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    linear_combination hy - hx
  -- the two other roots would have the sum `-x` and the product `x² - 1`
  have h1 : 3 * x ^ 2 ≤ 4 := by nlinarith [sq_nonneg (x + 2 * y)]
  have h2 : x ^ 2 * (x ^ 2 - 1) ^ 2 = 1 := by linear_combination (x ^ 3 - x + 1) * hx
  have h3 : (x ^ 2 - 1) ^ 2 ≤ 1 := by nlinarith [sq_nonneg x]
  nlinarith [sq_nonneg x, sq_nonneg (3 * x ^ 2 - 1), mul_nonneg (sq_nonneg (3 * x ^ 2 - 1))
    (sub_nonneg.mpr h1)]

/-- The claim `m4`. -/
theorem certificate :
    -- the formula for the degree 3
    (∀ p q x y z : ℂ, X ^ 3 + C p * X + C q = (X - C x) * (X - C y) * (X - C z) →
      (x - y) ^ 2 * (x - z) ^ 2 * (y - z) ^ 2 = -4 * p ^ 3 - 27 * q ^ 2) ∧
    -- the formula for the degree 2
    (∀ p q x y : ℂ, X ^ 2 + C p * X + C q = (X - C x) * (X - C y) →
      (x - y) ^ 2 = p ^ 2 - 4 * q) ∧
    -- three different complex roots of a real polynomial of degree 3 with leading coefficient 1: the
    -- product of the squares is real, and it is positive exactly if all three roots are real
    (∀ f : ℝ[X], f.natDegree = 3 → f.leadingCoeff = 1 → ∀ x y z : ℂ, x ≠ y → x ≠ z → y ≠ z →
      aeval x f = 0 → aeval y f = 0 → aeval z f = 0 →
      ∃ r : ℝ, (x - y) ^ 2 * (x - z) ^ 2 * (y - z) ^ 2 = r ∧
        (0 < r ↔ x.im = 0 ∧ y.im = 0 ∧ z.im = 0)) ∧
    -- `X³ - X - 1` has exactly one real root
    ∃! x : ℝ, aeval x (X ^ 3 - X - 1 : ℤ[X]) = 0 := by
  refine ⟨formulas.1, formulas.2, fun f deg mon x y z a b c hx hy hz => ?_, ?_⟩
  · obtain ⟨r, e, h, -⟩ := sign mon deg a b c hx hy hz
    exact ⟨r, e, h⟩
  · simpa using one_root

end Arche.Developments.HaveWeFoundAll.Claim4
