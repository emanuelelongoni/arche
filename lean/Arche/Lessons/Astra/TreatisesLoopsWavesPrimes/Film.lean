import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

namespace Arche.Lessons.Astra.TreatisesLoopsWavesPrimes.Film

open MeasureTheory

abbrev Square := UnitAddCircle × UnitAddCircle

/-- After any starting time, crossings of any prescribed vertical line are dense
on that line. Consecutive crossings differ in height by the given slope modulo one. -/
theorem crossings (a : ℝ) (ha : Irrational a) (p : Square) (x : UnitAddCircle) (T : ℝ) :
    ∃ t : ℝ, T ≤ t ∧
      (∀ k : ℕ, p.1 + ((↑(t + k)) : UnitAddCircle) = x) ∧
      DenseRange (fun k : ℕ => p.2 + ((↑((t + k) * a)) : UnitAddCircle)) := by
  obtain ⟨u, hu⟩ := QuotientAddGroup.mk_surjective (x - p.1 - (T : UnitAddCircle))
  have hu : (u : UnitAddCircle) = x - p.1 - (T : UnitAddCircle) := hu
  let t := T + Int.fract u
  refine ⟨t, le_add_of_nonneg_right (Int.fract_nonneg u), ?_, ?_⟩
  · intro k
    have hk : ((k : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_eq_zero_iff]
      exact ⟨(k : ℤ), by simp [zsmul_eq_mul]⟩
    simp only [t, AddCircle.coe_add, hk, add_zero, AddCircle.coe_fract, hu]
    abel
  · have d : DenseRange (· • (a : UnitAddCircle) : ℕ → UnitAddCircle) :=
      denseRange_zsmul_iff_nsmul.mp
        (AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa using ha))
    intro y
    let b := p.2 + (↑(t * a) : UnitAddCircle)
    have c : Continuous (fun z : UnitAddCircle => b + z) := by fun_prop
    have h := map_mem_closure
      (t := Set.range (fun k : ℕ => p.2 + (↑((t + k) * a) : UnitAddCircle)))
      c (d (y - b)) (by
        rintro _ ⟨k, rfl⟩
        refine ⟨k, ?_⟩
        simp only [b, add_mul, AddCircle.coe_add, ← nsmul_eq_mul, AddCircle.coe_nsmul, add_assoc])
    simpa using h

/-- Every forward tail of the line comes near every point of the square. -/
theorem forward_line (a : ℝ) (ha : Irrational a) (p : Square) (T : ℝ) :
    DenseRange (fun t : Set.Ici T =>
      ((p.1 + (↑(t : ℝ) : UnitAddCircle), p.2 + (↑((t : ℝ) * a) : UnitAddCircle)) : Square)) := by
  intro q
  obtain ⟨t, ht, hx, hd⟩ := crossings a ha p q.1 T
  have c : Continuous (fun z : UnitAddCircle => ((q.1, z) : Square)) := by fun_prop
  change (q.1, q.2) ∈ _
  apply map_mem_closure c (hd q.2)
  rintro _ ⟨k, rfl⟩
  refine ⟨⟨t + k, ht.trans (le_add_of_nonneg_right (Nat.cast_nonneg k))⟩, ?_⟩
  exact Prod.ext (hx k) rfl

/-- A measurable region admits a continuous picture of arbitrarily small
mean square error, for the area measure on the glued unit square. -/
theorem continuous_picture {U : Set Square} (hU : MeasurableSet U) {ε : ℝ} (he : 0 < ε) :
    ∃ g : Square → ℂ, Continuous g ∧
      (∫ p, ‖U.indicator (fun _ => 1) p - g p‖ ^ 2) < ε := by
  have hf : MemLp (U.indicator (fun _ => (1 : ℂ))) (ENNReal.ofReal 2) volume :=
    (memLp_const (1 : ℂ)).indicator hU.nullMeasurableSet
  obtain ⟨g, hg, _⟩ := hf.exists_boundedContinuous_integral_rpow_sub_le
    (p := 2) (by norm_num) (half_pos he)
  simp only [Real.rpow_two] at hg
  exact ⟨g, g.continuous, hg.trans_lt (half_lt_self he)⟩

end Arche.Lessons.Astra.TreatisesLoopsWavesPrimes.Film
