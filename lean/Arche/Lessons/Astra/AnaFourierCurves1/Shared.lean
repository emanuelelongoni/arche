import Arche.Lessons.FourierSeries.Fejer
import Arche.Lessons.MeasureTheory.ContinuousDense

namespace Arche.Lessons.Astra.AnaFourierCurves1.Shared
noncomputable section
open _root_.MeasureTheory Set Filter Topology UnitAddTorus ComplexConjugate
open scoped Real ENNReal
open Arche.Lessons.FourierSeries

variable {d : ℕ}

-- Match the normalized circle used by UnitAddTorus.integral_preimage
-- and mFourierLp. This is the pushforward of length on a unit interval.
scoped instance (priority := high) : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
scoped instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
scoped instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

abbrev X (d : ℕ) := Fin d → ℝ
abbrev Z (d : ℕ) := Fin d → ℤ
abbrev T (d : ℕ) := UnitAddTorus (Fin d)
abbrev CSpace (d : ℕ) := C(T d, ℂ)
abbrev H (d : ℕ) := Lp ℂ 2 (volume : Measure (T d))
abbrev embed : CSpace d →L[ℂ] H d := ContinuousMap.toLp 2 volume ℂ

/-- Two cubes of frequencies. We allow boundary modes of weight zero
in intermediate formulas for the product of the kernels. -/
def box (d N : ℕ) : Finset (Z d) :=
  Fintype.piFinset (fun _ => Fejer.band N)

def inside (d N : ℕ) : Finset (Z d) :=
  Fintype.piFinset (fun _ => Finset.Ioo (-(N:ℤ)) N)

def wt (N : ℕ) (n : Z d) := ∏ i, Fejer.w N (n i)

lemma mem_box {N : ℕ} {n : Z d} : n ∈ box d N ↔ ∀ i, (n i).natAbs ≤ N := by
  simp only [box,Fintype.mem_piFinset,Fejer.band,Finset.mem_Icc]
  exact forall_congr' fun i => by omega

lemma mem_inside {N : ℕ} {n : Z d} : n ∈ inside d N ↔ ∀ i, (n i).natAbs < N := by
  simp only [inside,Fintype.mem_piFinset,Finset.mem_Ioo]
  exact forall_congr' fun i => by omega

lemma exhaust (d : ℕ) : Tendsto (box d) atTop atTop := by
  refine tendsto_atTop.2 fun s => ?_
  have h : ∀ᶠ N in atTop, ∀ n ∈ s, ∀ i, (n i).natAbs ≤ N :=
    (eventually_all_finite s.finite_toSet).mpr fun n _ =>
      eventually_all.mpr fun i => eventually_ge_atTop _
  exact h.mono fun _ a _ hn => mem_box.mpr (a _ hn)

lemma weight {N : ℕ} {n : Z d} (h : n ∈ inside d N) :
    wt N n = ∏ i, (1 - ((n i).natAbs:ℂ)/N) := by
  refine Finset.prod_congr rfl fun i _ => ?_
  have e := mem_inside.mp h i
  have p : N ≠ 0 := by omega
  rw [Fejer.w,Nat.cast_sub e.le,sub_div,div_self (by exact_mod_cast p)]

lemma off {N : ℕ} {n : Z d} (h : n ∉ inside d N) : wt N n = 0 := by
  rw [mem_inside] at h
  push Not at h
  obtain ⟨i,hi⟩ := h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Fejer.w,Nat.sub_eq_zero_of_le hi])

lemma norm_wt (N : ℕ) (n : Z d) : ‖wt N n‖ ≤ 1 := by
  rw [wt,norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  rw [Fejer.w,norm_div,Complex.norm_natCast,Complex.norm_natCast]
  rcases Nat.eq_zero_or_pos N with rfl|p
  · simp
  rw [div_le_one (by positivity : 0 < (N:ℝ))]
  exact_mod_cast Nat.sub_le N (n i).natAbs

def poly (s : Finset (Z d)) (a : Z d → ℂ) : CSpace d := ∑ n ∈ s, a n • mFourier n

lemma poly_apply (s : Finset (Z d)) (a : Z d → ℂ) (x : T d) :
    poly s a x = ∑ n ∈ s, a n * mFourier n x := by
  simp only [poly,sum_apply,smul_apply,smul_eq_mul]

def avg (a : Z d → ℂ) (N : ℕ) := poly (box d N) (fun n => wt N n * a n)

lemma avg_apply (a : Z d → ℂ) (N : ℕ) (x : T d) :
    avg a N x = ∑ n ∈ inside d N, (∏ i, (1 - ((n i).natAbs:ℂ)/N)) * a n * mFourier n x := by
  have h : inside d N ⊆ box d N :=
    fun _ e => mem_box.mpr (fun i => (mem_inside.mp e i).le)
  rw [avg,poly_apply,← Finset.sum_subset h (fun n _ e => by rw [off e]; ring)]
  exact Finset.sum_congr rfl fun n hn => by rw [weight hn]

lemma integ {E : Type} [NormedAddCommGroup E] {g : T d → E} (h : Continuous g) :
    Integrable g := h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma character (n : Z d) (x y : T d) :
    mFourier n (x-y) = mFourier n x * mFourier (-n) y := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.sub_apply, Pi.neg_apply, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => Fejer.charSub _ _ _
end
end Arche.Lessons.Astra.AnaFourierCurves1.Shared

