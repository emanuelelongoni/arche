import Mathlib.Analysis.Normed.Group.AddCircle
import Arche.Lessons.Approximation.Dirichlet
import Arche.Lessons.Next.N14Return.FalseEventually

/-! The rotation that comes back worst (`x.ana.recurrence.golden.solution`).

On the circle `ℝ/ℤ` the norm of (the class of) `t` is the distance `|t - round t|` from `t` to the
nearest integer. -/

namespace Arche.Lessons.Next.N14Return.Golden

open MeasureTheory Set Filter
open scoped Topology

/-- The length on a part of the line. -/
noncomputable local instance (s : Set ℝ) : MeasureSpace s := Measure.Subtype.measureSpace

/-! ### Step 1 -/

/-- `T^n(x) - x = nα` on the circle. -/
theorem turn_sub (α : ℝ) (n : ℕ) (x : UnitAddCircle) :
    (fun y : UnitAddCircle => y + (α : UnitAddCircle))^[n] x - x =
      (((n : ℝ) * α : ℝ) : UnitAddCircle) := by
  rw [add_right_iterate, add_sub_cancel_left, ← nsmul_eq_mul, AddCircle.coe_nsmul]

/-- Step 1, part (a). It is Dirichlet's theorem. -/
theorem partA (α : ℝ) {N : ℕ} (hN : 1 ≤ N) : ∃ n : ℕ, 1 ≤ n ∧ n ≤ N ∧ ∀ x : UnitAddCircle,
    ‖(fun y : UnitAddCircle => y + (α : UnitAddCircle))^[n] x - x‖ ≤ 1 / ((N : ℝ) + 1) := by
  obtain ⟨p, q, h1, h2, h3, -⟩ := Approximation.Dirichlet.pigeonholes α N hN
  refine ⟨q.toNat, by omega, by omega, fun x => ?_⟩
  have hq : ((q.toNat : ℕ) : ℝ) = (q : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
  rw [turn_sub, hq, UnitAddCircle.norm_eq]
  exact (round_le _ p).trans h3

/-! ### Step 2 -/

/-- The number `g = (√5 - 1)/2`. -/
noncomputable def g : ℝ := (√5 - 1) / 2

/-- The other root `g' = (-√5 - 1)/2`. -/
noncomputable def g' : ℝ := (-√5 - 1) / 2

theorem sq5 : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)

theorem g_add : g + g' = -1 := by unfold g g'; ring

theorem g_mul : g * g' = -1 := by unfold g g'; linarith [sq5, show
  (√5 - 1) / 2 * ((-√5 - 1) / 2) = (1 - √5 * √5) / 4 by ring]

theorem g_eq : g ^ 2 + g = 1 := by
  unfold g; linarith [sq5, show ((√5 - 1) / 2) ^ 2 + (√5 - 1) / 2 = (√5 * √5 - 1) / 4 by ring]

theorem irr5 : Irrational √5 := by
  simpa using Nat.Prime.irrational_sqrt (p := 5) (by norm_num)

theorem irr_g : Irrational g := by
  simpa [g] using (irr5.sub_natCast 1).div_natCast (m := 2) (by norm_num)

theorem irr_g' : Irrational g' := by
  simpa [g'] using (irr5.neg.sub_natCast 1).div_natCast (m := 2) (by norm_num)

/-- `(p - ng)(p - ng') = p² + pn - n²`. -/
theorem product (p : ℤ) (n : ℕ) :
    ((p : ℝ) - n * g) * (p - n * g') = ((p ^ 2 + p * n - n ^ 2 : ℤ) : ℝ) := by
  push_cast
  linear_combination (-(p : ℝ) * n) * g_add + ((n : ℝ) ^ 2) * g_mul

/-- An integer is not a multiple `n t`, `n ≥ 1`, of an irrational number. -/
theorem sub_ne {t : ℝ} (ht : Irrational t) {n : ℕ} (hn : 1 ≤ n) (p : ℤ) : (p : ℝ) - n * t ≠ 0 := by
  intro h
  exact (ht.natCast_mul (m := n) (by omega)).ne_int p (by linarith)

/-- Step 2, part (b), for the nearest integer. -/
theorem partB' {n : ℕ} (hn : 1 ≤ n) :
    1 / (3 * (n : ℝ)) < |(n : ℝ) * g - round ((n : ℝ) * g)| := by
  set p := round ((n : ℝ) * g)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hhalf : |(p : ℝ) - n * g| ≤ 1 / 2 := by
    rw [abs_sub_comm]; exact abs_sub_round _
  -- the integer is not zero
  have hne : (p ^ 2 + p * n - n ^ 2 : ℤ) ≠ 0 := by
    intro h
    have h' := product p n
    rw [h, Int.cast_zero] at h'
    exact (mul_ne_zero (sub_ne irr_g hn p) (sub_ne irr_g' hn p)) h'
  have hone : (1 : ℝ) ≤ |(p : ℝ) - n * g| * |(p : ℝ) - n * g'| := by
    rw [← abs_mul, product, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hne
  -- the other factor is smaller than `3n`
  have h5 : √5 < 5 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hother : |(p : ℝ) - n * g'| < 3 * n := by
    calc |(p : ℝ) - n * g'| = |((p : ℝ) - n * g) + n * (g - g')| := by ring_nf
      _ ≤ |(p : ℝ) - n * g| + |(n : ℝ) * (g - g')| := abs_add_le _ _
      _ = |(p : ℝ) - n * g| + n * √5 := by
          rw [show g - g' = √5 by unfold g g'; ring,
            abs_of_nonneg (show (0 : ℝ) ≤ n * √5 by positivity)]
      _ ≤ 1 / 2 + n * √5 := by linarith
      _ ≤ n * (1 / 2 + √5) := by nlinarith
      _ < 3 * n := by nlinarith
  have hpos : 0 < |(p : ℝ) - n * g| := abs_pos.2 (sub_ne irr_g hn p)
  rw [abs_sub_comm, div_lt_iff₀ (by positivity)]
  calc (1 : ℝ) ≤ |(p : ℝ) - n * g| * |(p : ℝ) - n * g'| := hone
    _ < |(p : ℝ) - n * g| * (3 * n) := mul_lt_mul_of_pos_left hother hpos

/-! ### Step 3 -/

/-- The map of `[0,1]` that sends `x` to the fractional part of `x + g`. -/
noncomputable def T (x : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
  ⟨Int.fract (x + g), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

theorem g_bounds : 0 < g ∧ g < 1 := by
  have h1 : 1 < √5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : √5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> unfold g <;> linarith

theorem T_one : (T ⟨1, by norm_num, le_rfl⟩ : ℝ) = g := by
  change Int.fract (1 + g) = g
  rw [Int.fract_one_add]
  exact Int.fract_eq_self.2 ⟨g_bounds.1.le, g_bounds.2⟩

/-- `T` preserves length: on `[0,1)` it is the rotation, and one point has the length `0`. -/
theorem T_preserves : MeasurePreserving T (volume : Measure (Icc (0 : ℝ) 1)) volume := by
  have hm : Measurable T :=
    (measurable_fract.comp (measurable_subtypeVal.add_const g)).subtype_mk
  refine ⟨hm, Measure.ext fun s hs => ?_⟩
  obtain ⟨B, hB, rfl⟩ := hs
  rw [Measure.map_apply hm (measurable_subtypeVal hB),
    Measure.Subtype.volume_def, comap_subtypeVal_apply measurableSet_Icc,
    comap_subtypeVal_apply measurableSet_Icc, Subtype.image_preimage_coe, inter_comm]
  have hset : (Subtype.val '' (T ⁻¹' (Subtype.val ⁻¹' B)) : Set ℝ) =
      {x | Int.fract (x + g) ∈ B} ∩ Icc 0 1 := by
    ext x
    simp [T, and_comm]
  -- the point `1` does not count
  have hae {A : Set ℝ} (hA : MeasurableSet A) :
      volume (A ∩ Icc (0 : ℝ) 1) = volume (A ∩ Ico 0 1) := by
    rw [← Measure.restrict_apply hA, ← Measure.restrict_apply hA,
      Measure.restrict_congr_set Ico_ae_eq_Icc]
  have hA : MeasurableSet {x : ℝ | Int.fract (x + g) ∈ B} :=
    (measurable_fract.comp (measurable_id.add_const g)) hB
  rw [hset, hae hA, hae hB,
    ← FalseEventually.volume_rotation g hB]
  congr 1
  ext x
  simp [and_comm]

/-- For `n ≥ 1` the difference `T^n(x) - x` differs from `ng` by an integer. -/
theorem T_iterate (n : ℕ) (x : Icc (0 : ℝ) 1) :
    ∃ k : ℤ, (T^[n] x : ℝ) - x = n * g - k := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k + ⌊(T^[n] x : ℝ) + g⌋, ?_⟩
    rw [Function.iterate_succ_apply']
    change Int.fract ((T^[n] x : ℝ) + g) - x = _
    rw [Int.fract]
    push_cast
    linarith

/-- Step 3, part (c), for this map: no point comes back at the rate `C f(n)`. -/
theorem partC' {f : ℕ → ℝ} (hf : Tendsto (fun n : ℕ => (n : ℝ) * f n) atTop (𝓝 0))
    (x : Icc (0 : ℝ) 1) (C : ℝ) :
    ¬ {n : ℕ | 1 ≤ n ∧ |(T^[n] x : ℝ) - x| ≤ C * f n}.Infinite := by
  intro hinf
  have hlim : Tendsto (fun n : ℕ => C * ((n : ℝ) * f n)) atTop (𝓝 0) := by
    simpa using hf.const_mul C
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually_lt_const (show (0 : ℝ) < 1 / 3 by norm_num))
  obtain ⟨n, ⟨h1, h2⟩, hn⟩ := hinf.exists_gt N
  obtain ⟨k, hk⟩ := T_iterate n x
  have hn0 : (0 : ℝ) < n := by exact_mod_cast h1
  have h3 : 1 / (3 * (n : ℝ)) < C * f n := by
    refine (partB' h1).trans_le ((round_le _ k).trans ?_)
    rw [← hk]; exact h2
  rw [div_lt_iff₀ (by positivity)] at h3
  have := hN n hn.le
  nlinarith

/-- `x.ana.recurrence.golden.solution`. The norm on the circle is the distance to the nearest
integer.
(a) For the rotation by `α` and `N ≥ 1` one `n ≤ N` brings all points back up to `1/(N+1)`.
(b) `g² + g = 1`, the number `p² + pn - n²` is `(p - ng)(p - ng')`, and `‖ng‖ > 1/(3n)`.
(c) If `n f(n) → 0`, then for the rotation of `[0,1]` by `g`, which preserves length, no point has a
number `C` with `|T^n(x) - x| ≤ C f(n)` for infinitely many `n`. So the statement of the rate of
return with `f(n)` in place of `n^{-1}` is false. -/
theorem solution :
    (∀ t : ℝ, ‖(t : UnitAddCircle)‖ = |t - round t|) ∧
    (∀ (α : ℝ) (N : ℕ), 1 ≤ N → ∃ n : ℕ, 1 ≤ n ∧ n ≤ N ∧ ∀ x : UnitAddCircle,
      ‖(fun y : UnitAddCircle => y + (α : UnitAddCircle))^[n] x - x‖ ≤ 1 / ((N : ℝ) + 1)) ∧
    (g ^ 2 + g = 1 ∧
      (∀ (p : ℤ) (n : ℕ), ((p : ℝ) - n * g) * (p - n * g') = ((p ^ 2 + p * n - n ^ 2 : ℤ) : ℝ)) ∧
      ∀ n : ℕ, 1 ≤ n → 1 / (3 * (n : ℝ)) < ‖(((n : ℝ) * g : ℝ) : UnitAddCircle)‖) ∧
    ∀ f : ℕ → ℝ, Tendsto (fun n : ℕ => (n : ℝ) * f n) atTop (𝓝 0) →
      MeasurePreserving T (volume : Measure (Icc (0 : ℝ) 1)) volume ∧
      (∀ (x : Icc (0 : ℝ) 1) (C : ℝ),
        ¬ {n : ℕ | 1 ≤ n ∧ |(T^[n] x : ℝ) - x| ≤ C * f n}.Infinite) ∧
      ¬ ∀ S : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1, MeasurePreserving S volume volume →
        ∀ᵐ x : Icc (0 : ℝ) 1, ∃ C : ℝ,
          {n : ℕ | 1 ≤ n ∧ |(S^[n] x : ℝ) - x| ≤ C * f n}.Infinite := by
  refine ⟨fun t => UnitAddCircle.norm_eq, fun α N hN => partA α hN, ⟨g_eq, product, fun n hn => ?_⟩,
    fun f hf => ⟨T_preserves, partC' hf, fun h => ?_⟩⟩
  · rw [UnitAddCircle.norm_eq]; exact partB' hn
  · have : IsProbabilityMeasure (volume : Measure (Icc (0 : ℝ) 1)) :=
      ⟨by rw [Measure.Subtype.volume_univ measurableSet_Icc.nullMeasurableSet]; simp⟩
    obtain ⟨x, C, hC⟩ := (h T T_preserves).exists
    exact partC' hf x C hC

end Arche.Lessons.Next.N14Return.Golden
