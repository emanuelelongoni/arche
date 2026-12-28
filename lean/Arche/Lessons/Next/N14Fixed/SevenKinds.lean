import Arche.Lessons.Next.N14Fixed.DerivativeKept
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Seven kinds of multiplication

Certificate for `x.top.fixed.seven-kinds.solution`. The change of names by a power is the one of
`top.fixed.false-sees-number.witness`.
-/

namespace Arche.Lessons.Next.N14Fixed.SevenKinds

open Filter Topology Set DerivativeKept

/-- The map `m_λ(x) = λ x`. -/
def m (l : ℝ) (x : ℝ) : ℝ := l * x

/-- `m_λ` and `m_μ` are topologically conjugate. -/
def Conj (l k : ℝ) : Prop := ∃ h : ℝ ≃ₜ ℝ, h ∘ m l = m k ∘ h

/-- The seven sets. -/
def kinds : Set (Set ℝ) := {Iio (-1), {-1}, Ioo (-1) 0, {0}, Ioo 0 1, {1}, Ioi 1}

theorem Conj.refl (l : ℝ) : Conj l l := ⟨Homeomorph.refl ℝ, rfl⟩

theorem Conj.symm {l k : ℝ} (H : Conj l k) : Conj k l := by
  obtain ⟨h, hh⟩ := H
  refine ⟨h.symm, funext fun x => h.injective ?_⟩
  have := congrFun hh (h.symm x)
  simp only [Function.comp_apply, h.apply_symm_apply] at this ⊢
  exact this.symm

/-- Step 1: with `α = ln|μ| / ln|λ| > 0` the power `h` satisfies `h(λ x) = μ h(x)`. -/
theorem conj_of_size {l k : ℝ} (hs : 0 < l * k)
    (h : (|l| < 1 ∧ |k| < 1) ∨ (1 < |l| ∧ 1 < |k|)) : Conj l k := by
  have hl : 0 < |l| := abs_pos.2 (left_ne_zero_of_mul hs.ne')
  have hk : 0 < |k| := abs_pos.2 (right_ne_zero_of_mul hs.ne')
  have hL : Real.log |l| ≠ 0 := by
    rcases h with h | h
    · exact (Real.log_neg hl h.1).ne
    · exact (Real.log_pos h.1).ne'
  have hα : 0 < Real.log |k| / Real.log |l| := by
    rcases h with h | h
    · exact div_pos_of_neg_of_neg (Real.log_neg hk h.2) (Real.log_neg hl h.1)
    · exact div_pos (Real.log_pos h.2) (Real.log_pos h.1)
  have hp : |l| ^ (Real.log |k| / Real.log |l|) = |k| := by
    rw [Real.rpow_def_of_pos hl, mul_div_cancel₀ _ hL, Real.exp_log hk]
  -- the signs agree because `λ` and `μ` have the same sign
  have hlk : pw (Real.log |k| / Real.log |l|) l = k := by
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul hs.ne') with hl0 | hl0
    · have hk0 : k < 0 := by by_contra hc; nlinarith [not_lt.1 hc]
      rw [pw, ite_eq_right hl0.not_ge, hp, abs_of_neg hk0, neg_neg]
    · have hk0 : 0 < k := by by_contra hc; nlinarith [not_lt.1 hc]
      rw [abs_of_pos hl0] at hp ⊢
      rw [pw_nonneg hl0.le, hp, abs_of_pos hk0]
  refine ⟨power _ hα, funext fun x => ?_⟩
  change pw _ (l * x) = k * pw _ x
  rw [pw_mul hα, hlk]

/-- Step 1: numbers in the same set give conjugate maps. -/
theorem same_set {l k : ℝ} (H : ∃ S ∈ kinds, l ∈ S ∧ k ∈ S) : Conj l k := by
  obtain ⟨S, hS, hl, hk⟩ := H
  simp only [kinds, mem_insert_iff, mem_singleton_iff] at hS
  rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hl : l < -1 := hl
    have hk : k < -1 := hk
    refine conj_of_size (by nlinarith) (Or.inr ⟨?_, ?_⟩) <;> rw [abs_of_neg (by linarith)] <;> linarith
  · rw [mem_singleton_iff.1 hl, mem_singleton_iff.1 hk]; exact Conj.refl _
  · refine conj_of_size (mul_pos_of_neg_of_neg hl.2 hk.2) (Or.inl ⟨?_, ?_⟩)
    · rw [abs_of_neg hl.2]; linarith [hl.1]
    · rw [abs_of_neg hk.2]; linarith [hk.1]
  · rw [mem_singleton_iff.1 hl, mem_singleton_iff.1 hk]; exact Conj.refl _
  · refine conj_of_size (mul_pos hl.1 hk.1) (Or.inl ⟨?_, ?_⟩)
    · rw [abs_of_pos hl.1]; exact hl.2
    · rw [abs_of_pos hk.1]; exact hk.2
  · rw [mem_singleton_iff.1 hl, mem_singleton_iff.1 hk]; exact Conj.refl _
  · have hl : 1 < l := hl
    have hk : 1 < k := hk
    refine conj_of_size (by nlinarith) (Or.inr ⟨?_, ?_⟩) <;> rw [abs_of_pos (by linarith)] <;> assumption

/-! ## Step 2: three properties that single out `0`, `1` and `-1` -/

theorem constant_iff (l : ℝ) : (∀ x y, m l x = m l y) ↔ l = 0 := by
  constructor
  · intro h; simpa [m] using h 1 0
  · rintro rfl x y; simp [m]

theorem identity_iff (l : ℝ) : m l = id ↔ l = 1 := by
  constructor
  · intro h; simpa [m] using congrFun h 1
  · rintro rfl; funext x; simp [m]

theorem involution_iff (l : ℝ) : (m l ≠ id ∧ m l ∘ m l = id) ↔ l = -1 := by
  rw [Ne, identity_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have : l * l = 1 := by simpa [m] using congrFun h2 1
    exact (mul_self_eq_one_iff.1 this).resolve_left h1
  · rintro rfl
    exact ⟨by norm_num, by funext x; simp [m]⟩

theorem keeps_constant {l k : ℝ} (H : Conj l k) (h0 : l = 0) : k = 0 := by
  obtain ⟨h, hh⟩ := H
  rw [← constant_iff] at h0 ⊢
  intro x y
  have hx := congrFun hh (h.symm x)
  have hy := congrFun hh (h.symm y)
  simp only [Function.comp_apply, h.apply_symm_apply] at hx hy
  rw [← hx, ← hy, h0]

theorem keeps_identity {l k : ℝ} (H : Conj l k) (h1 : l = 1) : k = 1 := by
  obtain ⟨h, hh⟩ := H
  rw [← identity_iff] at h1 ⊢
  funext x
  have hx := congrFun hh (h.symm x)
  simp only [Function.comp_apply, h.apply_symm_apply] at hx
  rw [← hx, h1, id, h.apply_symm_apply, id]

theorem keeps_involution {l k : ℝ} (H : Conj l k) (h1 : l = -1) : k = -1 := by
  have H' := H.symm
  obtain ⟨h, hh⟩ := H
  rw [← involution_iff] at h1 ⊢
  refine ⟨fun hk => h1.1 ((identity_iff l).2 (keeps_identity H' ((identity_iff k).1 hk))), ?_⟩
  funext x
  have hx : ∀ y, h (m l y) = m k (h y) := congrFun hh
  have h2 : m l (m l (h.symm x)) = h.symm x := congrFun h1.2 _
  have e := hx (m l (h.symm x))
  rw [h2, hx, h.apply_symm_apply] at e
  exact e.symm

/-! ## Step 3: the sign and the size -/

/-- `0` is the only fixed point of `m_μ` for `μ ≠ 1`, so `h 0 = 0`. -/
theorem fixes_zero {l k : ℝ} {h : ℝ ≃ₜ ℝ} (hh : h ∘ m l = m k ∘ h) (hk : k ≠ 1) : h 0 = 0 := by
  have e := congrFun hh 0
  simp only [Function.comp_apply, m, mul_zero] at e
  have : (k - 1) * h 0 = 0 := by linarith
  exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hk)

/-- A homeomorphism of the line with `h 0 = 0` is strictly monotone, so it carries two points on
different sides of `0` to points on different sides of `0`. -/
theorem sides {h : ℝ ≃ₜ ℝ} (h0 : h 0 = 0) {x y : ℝ} (hxy : x * y < 0) : h x * h y < 0 := by
  have hm := h.continuous.strictMono_of_inj h.injective
  rcases mul_neg_iff.1 hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rcases hm with hm | hm <;>
    have h1 := hm hx <;> have h2 := hm hy <;> rw [h0] at h1 h2
  · exact mul_neg_of_pos_of_neg h1 h2
  · exact mul_neg_of_neg_of_pos h1 h2
  · exact mul_neg_of_neg_of_pos h1 h2
  · exact mul_neg_of_pos_of_neg h1 h2

/-- `x` and `λ x` with `x ≠ 0` lie on different sides exactly for `λ < 0`; a conjugacy keeps this. -/
theorem keeps_sign {l k : ℝ} (H : Conj l k) (hk : k ≠ 1) (hl : l < 0) : k < 0 := by
  obtain ⟨h, hh⟩ := H
  have h1 := sides (fixes_zero hh hk) (x := 1) (y := m l 1) (by simpa [m] using hl)
  have e : h (m l 1) = k * h 1 := congrFun hh 1
  rw [e] at h1
  by_contra hc
  nlinarith [mul_nonneg (not_lt.1 hc) (mul_self_nonneg (h 1))]

theorem iterate_m (l x : ℝ) (n : ℕ) : (m l)^[n] x = l ^ n * x := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, m, pow_succ]; ring

/-- `|λ| < 1` exactly if all orbits of `m_λ` tend to `0`. -/
theorem size_iff (l : ℝ) :
    |l| < 1 ↔ ∀ x, Tendsto (fun n => (m l)^[n] x) atTop (𝓝 0) := by
  simp only [iterate_m]
  constructor
  · intro h x
    simpa using (tendsto_pow_atTop_nhds_zero_iff.2 h).mul_const x
  · intro h
    exact tendsto_pow_atTop_nhds_zero_iff.1 (by simpa using h 1)

/-- A homeomorphism with `h 0 = 0` keeps this property. -/
theorem keeps_size {l k : ℝ} (H : Conj l k) (hk : k ≠ 1) (hl : |l| < 1) : |k| < 1 := by
  obtain ⟨h, hh⟩ := H
  have h0 := fixes_zero hh hk
  rw [size_iff] at hl ⊢
  intro x
  have e : ∀ n, h ((m l)^[n] (h.symm x)) = (m k)^[n] x := fun n => by
    have hs : Function.Semiconj h (m l) (m k) := congrFun hh
    rw [(hs.iterate_right n).eq, h.apply_symm_apply]
  have := (h.continuous.tendsto 0).comp (hl (h.symm x))
  rw [h0] at this
  simpa only [Function.comp_def, e] using this

/-- Step 4: conjugate maps have their numbers in the same set. -/
theorem same_of_conj {l k : ℝ} (H : Conj l k) : ∃ S ∈ kinds, l ∈ S ∧ k ∈ S := by
  -- Step 2 settles the case that one of the numbers is `0`, `1` or `-1`
  by_cases l0 : l = 0
  · exact ⟨{0}, by simp [kinds], l0, keeps_constant H l0⟩
  by_cases l1 : l = 1
  · exact ⟨{1}, by simp [kinds], l1, keeps_identity H l1⟩
  by_cases l2 : l = -1
  · exact ⟨{-1}, by simp [kinds], l2, keeps_involution H l2⟩
  have k0 : k ≠ 0 := fun h => l0 (keeps_constant H.symm h)
  have k1 : k ≠ 1 := fun h => l1 (keeps_identity H.symm h)
  have k2 : k ≠ -1 := fun h => l2 (keeps_involution H.symm h)
  -- Step 3 settles the other case
  have sign : l < 0 ↔ k < 0 := ⟨keeps_sign H k1, keeps_sign H.symm l1⟩
  have size : |l| < 1 ↔ |k| < 1 := ⟨keeps_size H k1, keeps_size H.symm l1⟩
  rw [abs_lt, abs_lt] at size
  rcases lt_or_gt_of_ne l0 with hl | hl
  · have hk := sign.1 hl
    rcases lt_or_gt_of_ne l2 with h | h
    · refine ⟨Iio (-1), by simp [kinds], h, lt_of_le_of_ne (not_lt.1 fun hc => ?_) k2⟩
      exact absurd (size.2 ⟨hc, by linarith⟩).1 h.not_gt
    · exact ⟨Ioo (-1) 0, by simp [kinds], ⟨h, hl⟩, (size.1 ⟨h, by linarith⟩).1, hk⟩
  · have hk : 0 < k := lt_of_le_of_ne (not_lt.1 fun hc => absurd (sign.2 hc) hl.not_gt) k0.symm
    rcases lt_or_gt_of_ne l1 with h | h
    · exact ⟨Ioo 0 1, by simp [kinds], ⟨hl, h⟩, hk, (size.1 ⟨by linarith, h⟩).2⟩
    · refine ⟨Ioi 1, by simp [kinds], h, lt_of_le_of_ne (not_lt.1 fun hc => ?_) k1.symm⟩
      exact absurd (size.2 ⟨by linarith, hc⟩).2 h.not_gt

/-- `x.top.fixed.seven-kinds.solution`. The maps `m_λ` and `m_μ` are topologically conjugate if and
only if `λ` and `μ` lie in the same one of the seven sets. -/
theorem seven_kinds (l k : ℝ) :
    (∃ h : ℝ ≃ₜ ℝ, h ∘ m l = m k ∘ h) ↔ ∃ S ∈ kinds, l ∈ S ∧ k ∈ S :=
  ⟨same_of_conj, same_set⟩

end Arche.Lessons.Next.N14Fixed.SevenKinds
