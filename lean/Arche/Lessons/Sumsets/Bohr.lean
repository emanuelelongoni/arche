import Arche.Lessons.Sumsets.Shared
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The size of a Bohr set, and a progression in it. -/

noncomputable section
open Finset MeasureTheory
open scoped Classical
namespace Arche.Lessons.Sumsets.Bohr
open Shared

/-- The translates s for which a-s differs from a number in [0,ϱ) by an integer. -/
def window (ϱ a : ℝ) : Set ℝ := {s | Int.fract (a - s) < ϱ}

lemma window_measurable (ϱ a : ℝ) : MeasurableSet (window ϱ a) :=
  measurableSet_lt (measurable_fract.comp (measurable_const.sub measurable_id)) measurable_const

/-- For s in [0,1) the fractional part of a-s is given by two cases. -/
lemma fract_sub (a s : ℝ) (h0 : 0 ≤ s) (h1 : s < 1) :
    Int.fract (a - s) = if s ≤ Int.fract a then Int.fract a - s else Int.fract a - s + 1 := by
  have b0 := Int.fract_nonneg a
  have b1 := Int.fract_lt_one a
  have e := Int.self_sub_floor a
  split_ifs with c
  · exact Int.fract_eq_iff.mpr ⟨by linarith, by linarith, ⌊a⌋, by linarith⟩
  · push Not at c
    exact Int.fract_eq_iff.mpr ⟨by linarith, by linarith, ⌊a⌋ - 1, by push_cast; linarith⟩

/-- These s fill the part ϱ of [0,1). -/
lemma window_volume (ϱ a : ℝ) (h1 : ϱ < 1) :
    (volume.restrict (Set.Ico (0 : ℝ) 1)) (window ϱ a) = ENNReal.ofReal ϱ := by
  rw [Measure.restrict_apply (window_measurable ϱ a)]
  have b0 := Int.fract_nonneg a
  have b1 := Int.fract_lt_one a
  set b := Int.fract a with hb
  by_cases c : b < ϱ
  · have e : window ϱ a ∩ Set.Ico 0 1 = Set.Icc 0 b ∪ Set.Ioo (b + 1 - ϱ) 1 := by
      ext s
      simp only [window, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ico, Set.mem_union,
        Set.mem_Icc, Set.mem_Ioo]
      constructor
      · rintro ⟨h, s0, s1⟩
        rw [fract_sub a s s0 s1] at h
        split_ifs at h with d
        · exact Or.inl ⟨s0, d⟩
        · exact Or.inr ⟨by linarith, s1⟩
      · rintro (⟨s0, d⟩ | ⟨d, s1⟩)
        · refine ⟨?_, s0, by linarith⟩
          rw [fract_sub a s s0 (by linarith), ite_eq_left d]; linarith
        · refine ⟨?_, by linarith, s1⟩
          rw [fract_sub a s (by linarith) s1, ite_eq_right (by linarith)]; linarith
    have dis : Disjoint (Set.Icc 0 b) (Set.Ioo (b + 1 - ϱ) 1) :=
      Set.disjoint_left.mpr fun s h h' => by linarith [h.2, h'.1]
    rw [e, measure_union dis measurableSet_Ioo, Real.volume_Icc, Real.volume_Ioo,
      ← ENNReal.ofReal_add (by linarith) (by linarith)]
    congr 1; ring
  · have e : window ϱ a ∩ Set.Ico 0 1 = Set.Ioc (b - ϱ) b := by
      push Not at c
      ext s
      simp only [window, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ico, Set.mem_Ioc]
      constructor
      · rintro ⟨h, s0, s1⟩
        rw [fract_sub a s s0 s1] at h
        split_ifs at h with d
        · exact ⟨by linarith, d⟩
        · linarith
      · rintro ⟨d, d'⟩
        refine ⟨?_, by linarith, by linarith⟩
        rw [fract_sub a s (by linarith) (by linarith), ite_eq_left d']; linarith
    rw [e, Real.volume_Ioc]; congr 1; ring

variable {N : ℕ} [NeZero N]

/-- The coordinate ξx/N of the point that belongs to x. -/
def coord (ξ x : ZMod N) : ℝ := (ξ.val : ℝ) * x.val / N

/-- Two coordinates whose translated fractional parts are close bound the size of ξ(x-y)/N. -/
lemma size_sub (ξ x y : ZMod N) (t : ℝ) :
    size ξ (x - y) ≤ |Int.fract (coord ξ x - t) - Int.fract (coord ξ y - t)| := by
  have h := size_eq (N := N) (ξ.val : ℤ) ((x.val : ℤ) - (y.val : ℤ))
  have e1 : (((ξ.val : ℤ)) : ZMod N) = ξ := by simp
  have e2 : (((x.val : ℤ) - (y.val : ℤ) : ℤ) : ZMod N) = x - y := by push_cast; simp
  rw [e1, e2] at h
  rw [h]
  refine (near_le _ (⌊coord ξ x - t⌋ - ⌊coord ξ y - t⌋)).trans (le_of_eq ?_)
  rw [Int.fract, Int.fract]
  congr 1
  unfold coord; push_cast; ring

/-- Step 1. Part (a), by the mean of n(t) over the unit cube. -/
lemma large (Γ : Finset (ZMod N)) (ϱ : ℝ) (h0 : 0 < ϱ) (h1 : ϱ < 1 / 2) :
    ϱ ^ #Γ * N ≤ #(bohr Γ ϱ) := by
  let : IsProbabilityMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) := ⟨by simp⟩
  let μ : Measure (Γ → ℝ) := Measure.pi fun _ => volume.restrict (Set.Ico (0 : ℝ) 1)
  let S (x : ZMod N) : Set (Γ → ℝ) := Set.univ.pi fun ξ => window ϱ (coord ξ.1 x)
  have mS (x) : MeasurableSet (S x) := .univ_pi fun ξ => window_measurable _ _
  have vol (x) : μ.real (S x) = ϱ ^ #Γ := by
    rw [measureReal_def, Measure.pi_pi]
    simp_rw [window_volume ϱ _ (by linarith)]
    rw [prod_const, card_univ, Fintype.card_coe, ENNReal.toReal_pow, ENNReal.toReal_ofReal h0.le]
  let n (t : Γ → ℝ) : ℝ := ∑ x, (S x).indicator (fun _ => (1 : ℝ)) t
  have int (x) : Integrable ((S x).indicator fun _ => (1 : ℝ)) μ :=
    (integrable_const 1).indicator (mS x)
  have mean : ∫ t, n t ∂μ = ϱ ^ #Γ * N := by
    rw [integral_finsetSum _ fun x _ => int x]
    simp_rw [integral_indicator_const (1 : ℝ) (mS _), vol]
    simp [mul_comm]
  obtain ⟨t, ht⟩ := exists_integral_le (integrable_finsetSum _ fun x _ => int x : Integrable n μ)
  rw [mean] at ht
  let C : Finset (ZMod N) := {x | t ∈ S x}
  have nC : n t = #C := by simp [n, C, Set.indicator_apply]
  replace ht := ht.trans_eq nC
  have pos : (0 : ℝ) < #C :=
    lt_of_lt_of_le (by have := NeZero.pos N; positivity) ht
  obtain ⟨y, hy⟩ := card_pos.mp (by exact_mod_cast pos)
  refine ht.trans (Nat.cast_le.mpr ?_)
  refine card_le_card_of_injOn (fun x => x - y) (fun x hx => ?_) fun _ _ _ _ e =>
    sub_left_injective e
  refine mem_bohr.mpr fun ξ hξ => (size_sub ξ x y (t ⟨ξ, hξ⟩)).trans ?_
  have a := (mem_filter.mp hx).2 ⟨ξ, hξ⟩ (Set.mem_univ _)
  have b := (mem_filter.mp hy).2 ⟨ξ, hξ⟩ (Set.mem_univ _)
  simp only [window, Set.mem_ofPred_eq] at a b
  have a0 := Int.fract_nonneg (coord ξ x - t ⟨ξ, hξ⟩)
  have b0 := Int.fract_nonneg (coord ξ y - t ⟨ξ, hξ⟩)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Step 2. Two points in one small cube. -/
lemma cube (Γ : Finset (ZMod N)) (m : ℕ) (hm : 0 < m) (small : m ^ #Γ < N) :
    ∃ q : ZMod N, q ≠ 0 ∧ ∀ ξ ∈ Γ, size ξ q < 1 / m := by
  have pm : (0 : ℝ) < m := by exact_mod_cast hm
  let cell (x : ZMod N) (ξ : Γ) : ℕ := ⌊m * Int.fract (coord ξ.1 x - 0)⌋₊
  have maps : ∀ x ∈ (univ : Finset (ZMod N)), cell x ∈ Fintype.piFinset fun _ : Γ => range m := by
    intro x _
    refine Fintype.mem_piFinset.mpr fun ξ => mem_range.mpr ?_
    refine (Nat.floor_lt (mul_nonneg pm.le (Int.fract_nonneg _))).mpr ?_
    exact mul_lt_of_lt_one_right pm (Int.fract_lt_one _)
  obtain ⟨x, -, y, -, ne, e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (by simpa [ZMod.card] using small) maps
  refine ⟨x - y, sub_ne_zero.mpr ne, fun ξ hξ => (size_sub ξ x y 0).trans_lt ?_⟩
  have c := congrFun e ⟨ξ, hξ⟩
  simp only [cell] at c
  have u0 := mul_nonneg pm.le (Int.fract_nonneg (coord ξ x - 0))
  have v0 := mul_nonneg pm.le (Int.fract_nonneg (coord ξ y - 0))
  have u1 := Nat.floor_le u0
  have u2 := Nat.lt_floor_add_one (m * Int.fract (coord ξ x - 0))
  have v1 := Nat.floor_le v0
  have v2 := Nat.lt_floor_add_one (m * Int.fract (coord ξ y - 0))
  rw [← c] at v1 v2
  rw [lt_div_iff₀ pm, ← abs_of_pos pm, ← abs_mul, sub_mul, mul_comm _ (m : ℝ), mul_comm _ (m : ℝ)]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Step 3. The multiples of one very good element. -/
lemma progression (pr : N.Prime) (Γ : Finset (ZMod N)) (ne : Γ.Nonempty) (ϱ : ℝ) (h0 : 0 < ϱ)
    (h1 : ϱ < 1 / 2) :
    ∃ q : ZMod N, q ≠ 0 ∧ ∃ l : ℕ,
      Set.InjOn (fun j : ℤ => (j : ZMod N) * q) (Set.Icc (-l) l) ∧
      (∀ j : ℤ, -l ≤ j → j ≤ l → (j : ZMod N) * q ∈ bohr Γ ϱ) ∧
      ϱ * ((N : ℝ) ^ (1 / (#Γ : ℝ)) - 1) ≤ 2 * l + 1 := by
  have : Fact N.Prime := ⟨pr⟩
  have k0 : #Γ ≠ 0 := ne.card_pos.ne'
  have one : 1 < (N : ℝ) ^ (1 / (#Γ : ℝ)) :=
    Real.one_lt_rpow (by exact_mod_cast pr.one_lt)
      (by have := ne.card_pos; positivity)
  obtain ⟨m, hm⟩ : ∃ m, m + 1 = ⌈(N : ℝ) ^ (1 / (#Γ : ℝ))⌉₊ :=
    ⟨_, Nat.sub_add_cancel (Nat.ceil_pos.mpr (by linarith))⟩
  have below : (m : ℝ) < (N : ℝ) ^ (1 / (#Γ : ℝ)) := Nat.lt_ceil.mp (by omega)
  have above : (N : ℝ) ^ (1 / (#Γ : ℝ)) - 1 ≤ m := by
    have := Nat.le_ceil ((N : ℝ) ^ (1 / (#Γ : ℝ)))
    rw [← hm] at this; push_cast at this; linarith
  have m1 : 0 < m := by
    have := Nat.lt_ceil.mpr (by simpa using one : ((1 : ℕ) : ℝ) < (N : ℝ) ^ (1 / (#Γ : ℝ)))
    omega
  have small : m ^ #Γ < N := by
    have := pow_lt_pow_left₀ below (by positivity) k0
    rw [one_div, Real.rpow_inv_natCast_pow (by positivity) k0] at this
    exact_mod_cast this
  have mN : m < N := (Nat.le_self_pow k0 m).trans_lt small
  have pm : (0 : ℝ) < m := by exact_mod_cast m1
  obtain ⟨q, q0, hq⟩ := cube Γ m m1 small
  let l := ⌊ϱ * m⌋₊
  have hl : (l : ℝ) ≤ ϱ * m := Nat.floor_le (by positivity)
  have l2 : 2 * l < N := by
    have : (2 * l : ℝ) < m := by nlinarith
    have : 2 * l < m := by exact_mod_cast this
    omega
  refine ⟨q, q0, l, ?_, ?_, ?_⟩
  · intro i hi j hj e
    have z := (ZMod.intCast_eq_intCast_iff_dvd_sub i j N).mp (mul_right_cancel₀ q0 e)
    have := Int.eq_zero_of_abs_lt_dvd z (by
      rw [abs_lt]; constructor <;> linarith [hi.1, hi.2, hj.1, hj.2, (by exact_mod_cast l2 : (2 * l : ℤ) < N)])
    omega
  · intro j j0 j1
    refine mem_bohr.mpr fun ξ hξ => ?_
    have e := size_eq (N := N) (ξ.val : ℤ) (j * (q.val : ℤ))
    have e1 : (((ξ.val : ℤ)) : ZMod N) = ξ := by simp
    have e2 : ((j * (q.val : ℤ) : ℤ) : ZMod N) = j * q := by push_cast; simp
    rw [e1, e2] at e
    have aj : |(j : ℝ)| ≤ l := by
      rw [abs_le]; constructor <;> [exact_mod_cast j0; exact_mod_cast j1]
    calc size ξ (j * q) = near (j * ((ξ.val : ℝ) * q.val / N)) := by
          rw [e]; congr 1; push_cast; ring
      _ ≤ |(j : ℝ)| * size ξ q := near_int_mul _ _
      _ ≤ l * (1 / m) := mul_le_mul aj (hq ξ hξ).le (near_nonneg _) (by positivity)
      _ ≤ ϱ := by rw [mul_one_div, div_le_iff₀ pm]; exact hl
  · have := Nat.lt_floor_add_one (ϱ * m)
    have a := mul_le_mul_of_nonneg_left above h0.le
    by_cases c : 1 ≤ ϱ * m
    · change _ ≤ 2 * (⌊ϱ * m⌋₊ : ℝ) + 1
      linarith
    · have : (0 : ℝ) ≤ l := by positivity
      linarith

/-- nt.sumsets.bohr.proof -/
theorem bohr_sets (N : ℕ) [NeZero N] (Γ : Finset (ZMod N)) (ne : Γ.Nonempty) (ϱ : ℝ)
    (h0 : 0 < ϱ) (h1 : ϱ < 1 / 2) :
    (∀ a b : ℤ, size (a : ZMod N) (b : ZMod N) = near ((a : ℝ) * b / N)) ∧
    ϱ ^ #Γ * N ≤ #(bohr Γ ϱ) ∧
    (N.Prime → ∃ q : ZMod N, q ≠ 0 ∧ ∃ l : ℕ,
      Set.InjOn (fun j : ℤ => (j : ZMod N) * q) (Set.Icc (-l) l) ∧
      (∀ j : ℤ, -l ≤ j → j ≤ l → (j : ZMod N) * q ∈ bohr Γ ϱ) ∧
      ϱ * ((N : ℝ) ^ (1 / (#Γ : ℝ)) - 1) ≤ 2 * l + 1) :=
  ⟨size_eq, large Γ ϱ h0 h1, fun pr => progression pr Γ ne ϱ h0 h1⟩
end Arche.Lessons.Sumsets.Bohr
