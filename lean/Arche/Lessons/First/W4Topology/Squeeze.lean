import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-!
# The line fits into an interval

Certifies `top.nearness.squeeze.proof`.
-/

namespace Arche.Lessons.First.W4Topology.Squeeze

open Set

/-- The map `h` of the atom, with values in `ℝ`. -/
noncomputable def h (x : ℝ) : ℝ := x / (1 + |x|)

/-- The way back. -/
noncomputable def g (y : ℝ) : ℝ := y / (1 - |y|)

lemma den_pos (x : ℝ) : 0 < 1 + |x| := by positivity

lemma abs_h (x : ℝ) : |h x| = |x| / (1 + |x|) := by
  rw [h, abs_div, abs_of_pos (den_pos x)]

lemma abs_h_lt (x : ℝ) : |h x| < 1 := by
  rw [abs_h, div_lt_one (den_pos x)]
  linarith

lemma h_mem (x : ℝ) : h x ∈ Ioo (-1 : ℝ) 1 := abs_lt.1 (abs_h_lt x)

lemma den_pos' {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) : 0 < 1 - |y| := by
  have := abs_lt.2 hy
  linarith

lemma continuous_h : Continuous h :=
  continuous_id.div (continuous_const.add continuous_abs) fun x => (den_pos x).ne'

lemma continuousOn_g : ContinuousOn g (Ioo (-1) 1) :=
  continuousOn_id.div (continuousOn_const.sub continuous_abs.continuousOn)
    fun _ hy => (den_pos' hy).ne'

lemma g_h (x : ℝ) : g (h x) = x := by
  have hx := (den_pos x).ne'
  have e : 1 - |h x| = 1 / (1 + |x|) := by
    rw [abs_h]
    field_simp
    ring
  rw [g, e, h]
  field_simp

lemma h_g {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) : h (g y) = y := by
  have hy' := (den_pos' hy).ne'
  have e : 1 + |g y| = 1 / (1 - |y|) := by
    rw [g, abs_div, abs_of_pos (den_pos' hy)]
    field_simp
    ring
  rw [h, e, g]
  field_simp

/-- Two formulas, continuous on `S` and on `T` and inverse to each other there, give a
homeomorphism. -/
def ofFormulas {S T : Set ℝ} (u v : ℝ → ℝ) (hu : ContinuousOn u S) (hv : ContinuousOn v T)
    (mu : ∀ x ∈ S, u x ∈ T) (mv : ∀ y ∈ T, v y ∈ S) (l : ∀ x ∈ S, v (u x) = x)
    (r : ∀ y ∈ T, u (v y) = y) : S ≃ₜ T where
  toFun x := ⟨u x, mu x x.2⟩
  invFun y := ⟨v y, mv y y.2⟩
  left_inv x := Subtype.ext (l x x.2)
  right_inv y := Subtype.ext (r y y.2)
  continuous_toFun := (continuousOn_iff_continuous_domRestrict.1 hu).subtype_mk _
  continuous_invFun := (continuousOn_iff_continuous_domRestrict.1 hv).subtype_mk _

/-- Step 1. -/
noncomputable def hHomeo : ℝ ≃ₜ Ioo (-1 : ℝ) 1 where
  toFun x := ⟨h x, h_mem x⟩
  invFun y := g y
  left_inv := g_h
  right_inv y := Subtype.ext (h_g y.2)
  continuous_toFun := continuous_h.subtype_mk _
  continuous_invFun := continuousOn_iff_continuous_domRestrict.1 continuousOn_g

/-- Step 2, bounded intervals: the affine map. -/
noncomputable def bounded {a b : ℝ} (hab : a < b) : Ioo (-1 : ℝ) 1 ≃ₜ Ioo a b :=
  have hd : 0 < b - a := sub_pos.2 hab
  ofFormulas (fun x => (a + b) / 2 + (b - a) / 2 * x) (fun y => (y - (a + b) / 2) / ((b - a) / 2))
    (by fun_prop) (by fun_prop)
    (fun x hx => ⟨by nlinarith [hx.1, hx.2], by nlinarith [hx.1, hx.2]⟩)
    (fun y hy => ⟨by rw [lt_div_iff₀ (by linarith)]; linarith [hy.1],
      by rw [div_lt_iff₀ (by linarith)]; linarith [hy.2]⟩)
    (fun x _ => by field_simp; ring) (fun y _ => by field_simp; ring)

/-- Step 2: `h` preserves the sign, so it restricts to `(0,∞) → (0,1)`. -/
noncomputable def positive : Ioi (0 : ℝ) ≃ₜ Ioo (0 : ℝ) 1 :=
  have sub : Ioo (0 : ℝ) 1 ⊆ Ioo (-1) 1 := Ioo_subset_Ioo_left (by norm_num)
  ofFormulas h g continuous_h.continuousOn (continuousOn_g.mono sub)
    (fun x hx => ⟨div_pos hx (den_pos x), (h_mem x).2⟩)
    (fun _ hy => div_pos hy.1 (den_pos' (sub hy))) (fun x _ => g_h x) (fun _ hy => h_g (sub hy))

/-- Step 2: the shift `x ↦ x + a`. -/
def right (a : ℝ) : Ioi (0 : ℝ) ≃ₜ Ioi a :=
  ofFormulas (fun x => x + a) (fun y => y - a) (by fun_prop) (by fun_prop)
    (fun x hx => by simpa using hx) (fun y hy => by simpa using hy) (fun x _ => by simp)
    (fun y _ => by simp)

/-- Step 2: the reflection `x ↦ a - x`. -/
def left (a : ℝ) : Ioi (0 : ℝ) ≃ₜ Iio a :=
  ofFormulas (fun x => a - x) (fun y => a - y) (by fun_prop) (by fun_prop)
    (fun x hx => by simpa using hx) (fun y hy => by simpa using hy) (fun x _ => by simp)
    (fun y _ => by simp)

/-- The nonempty open intervals of the line, bounded or not. -/
def IsOpenInterval (S : Set ℝ) : Prop :=
  (∃ a b, a < b ∧ S = Ioo a b) ∨ (∃ a, S = Ioi a) ∨ (∃ a, S = Iio a) ∨ S = univ

/-- Step 2. -/
lemma homeo_unit {S : Set ℝ} (hS : IsOpenInterval S) : Nonempty (Ioo (-1 : ℝ) 1 ≃ₜ S) := by
  have half : Ioo (-1 : ℝ) 1 ≃ₜ Ioi (0 : ℝ) := (bounded one_pos).trans positive.symm
  rcases hS with ⟨a, b, hab, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ | rfl
  · exact ⟨bounded hab⟩
  · exact ⟨half.trans (right a)⟩
  · exact ⟨half.trans (left a)⟩
  · exact ⟨hHomeo.symm.trans (Homeomorph.Set.univ ℝ).symm⟩

/-- The new distance. -/
noncomputable def dh (x y : ℝ) : ℝ := |h x - h y|

/-- Step 3: each ball of one metric contains a ball of the other with the same centre. -/
lemma balls (x : ℝ) {r : ℝ} (hr : 0 < r) :
    (∃ s > 0, ∀ x', |x' - x| < s → dh x' x < r) ∧
    (∃ s > 0, ∀ x', dh x' x < s → |x' - x| < r) := by
  constructor
  · obtain ⟨s, hs, H⟩ := Metric.continuous_iff.1 continuous_h x r hr
    exact ⟨s, hs, fun x' hx' => H x' hx'⟩
  · obtain ⟨s, hs, H⟩ := Metric.continuousOn_iff.1 continuousOn_g (h x) (h_mem x) r hr
    refine ⟨s, hs, fun x' hx' => ?_⟩
    have := H (h x') (h_mem x') hx'
    rwa [g_h, g_h, Real.dist_eq] at this

/-- Step 3: the open sets of `dh` are the usual ones. -/
lemma isOpen_iff_dh (U : Set ℝ) :
    IsOpen U ↔ ∀ x ∈ U, ∃ r > 0, ∀ x', dh x' x < r → x' ∈ U := by
  rw [Metric.isOpen_iff]
  constructor
  · intro H x hx
    obtain ⟨r, hr, hU⟩ := H x hx
    obtain ⟨s, hs, hs'⟩ := (balls x hr).2
    exact ⟨s, hs, fun x' hx' => hU (hs' x' hx')⟩
  · intro H x hx
    obtain ⟨r, hr, hU⟩ := H x hx
    obtain ⟨s, hs, hs'⟩ := (balls x hr).1
    exact ⟨s, hs, fun x' hx' => hU x' (hs' x' hx')⟩

lemma h_nat (n : ℕ) : h n = 1 - 1 / ((n : ℝ) + 1) := by
  have : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [h, abs_of_nonneg (Nat.cast_nonneg n)]
  field_simp
  ring

/-- Step 4: the bound for the distances of late terms. -/
lemma dh_nat_le {N m n : ℕ} (hm : N ≤ m) (hn : N ≤ n) : dh m n ≤ 1 / ((N : ℝ) + 1) := by
  have key : ∀ k : ℕ, N ≤ k → 0 < 1 / ((k : ℝ) + 1) ∧ 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
    fun k hk => ⟨by positivity, one_div_le_one_div_of_le (by positivity) (by gcongr)⟩
  rw [dh, h_nat, h_nat, abs_le]
  constructor <;> linarith [(key m hm).1, (key m hm).2, (key n hn).1, (key n hn).2]

/-- Step 4: no real number is a limit for `dh`. -/
lemma no_limit (x : ℝ) : ¬ ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, dh ((n : ℝ) + 1) x < ε := by
  intro H
  obtain ⟨s, hs, hs'⟩ := (balls x one_pos).2
  obtain ⟨N, hN⟩ := H s hs
  obtain ⟨M, hM⟩ := exists_nat_gt (x + 1)
  have h1 := (abs_lt.1 (hs' _ (hN (max N M) (le_max_left _ _)))).2
  have h2 : (M : ℝ) ≤ (max N M : ℕ) := by exact_mod_cast le_max_right N M
  linarith

/-- Certifies `top.nearness.squeeze.proof`: parts (a), (b), (c). The sequence `1, 2, 3, …` is
`n ↦ n + 1` for `n = 0, 1, 2, …`. -/
theorem squeeze :
    (∃ e : ℝ ≃ₜ Ioo (-1 : ℝ) 1, (∀ x, (e x : ℝ) = x / (1 + |x|)) ∧
      ∀ y, e.symm y = (y : ℝ) / (1 - |(y : ℝ)|)) ∧
    (∀ S T : Set ℝ, IsOpenInterval S → IsOpenInterval T → Nonempty (S ≃ₜ T)) ∧
    ((∀ x y, 0 ≤ dh x y) ∧ (∀ x y, dh x y = 0 ↔ x = y) ∧ (∀ x y, dh x y = dh y x) ∧
      (∀ x y z, dh x z ≤ dh x y + dh y z)) ∧
    (∀ U : Set ℝ, IsOpen U ↔ ∀ x ∈ U, ∃ r > 0, ∀ x', dh x' x < r → x' ∈ U) ∧
    (∀ x y, dh x y < 2) ∧
    (∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, dh ((m : ℝ) + 1) ((n : ℝ) + 1) < ε) ∧
    (¬ ∃ x, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, dh ((n : ℝ) + 1) x < ε) ∧
    (∀ a : ℕ → ℝ, (∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, |a m - a n| < ε) →
      ∃ x, ∀ ε > 0, ∃ N, ∀ n ≥ N, |a n - x| < ε) := by
  refine ⟨⟨hHomeo, fun _ => rfl, fun _ => rfl⟩, fun S T hS hT => ?_,
    ⟨fun _ _ => abs_nonneg _, fun x y => ⟨fun e => ?_, ?_⟩, fun _ _ => abs_sub_comm _ _,
      fun _ _ _ => abs_sub_le _ _ _⟩, isOpen_iff_dh, fun x y => ?_, fun ε hε => ?_,
    fun ⟨x, hx⟩ => no_limit x hx, fun a ha => ?_⟩
  · obtain ⟨e⟩ := homeo_unit hS
    obtain ⟨e'⟩ := homeo_unit hT
    exact ⟨e.symm.trans e'⟩
  · have := congrArg g (sub_eq_zero.1 (abs_eq_zero.1 e))
    rwa [g_h, g_h] at this
  · rintro rfl
    simp [dh]
  · rw [dh, abs_lt]
    constructor <;> linarith [(h_mem x).1, (h_mem x).2, (h_mem y).1, (h_mem y).2]
  · obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun m hm n hn => lt_of_le_of_lt ?_ hN⟩
    exact_mod_cast dh_nat_le (Nat.le_succ_of_le hm) (Nat.le_succ_of_le hn)
  · obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff (u := a).2 ha)
    exact ⟨x, Metric.tendsto_atTop.1 hx⟩

end Arche.Lessons.First.W4Topology.Squeeze
