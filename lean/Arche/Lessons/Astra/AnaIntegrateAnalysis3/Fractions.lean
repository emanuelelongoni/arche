import Mathlib

namespace Arche.Lessons.Astra.AnaIntegrateAnalysis3.Fractions

open MeasureTheory Set Filter
open scoped ENNReal

def pairs (ε x : ℝ) : Set (ℤ × ℕ) :=
  {z | 1 ≤ z.2 ∧ |x - (z.1 : ℝ) / z.2| < 1 / (z.2 : ℝ) ^ (2 + ε)}

def A (ε : ℝ) (q : ℕ) : Set ℝ :=
  {x | x ∈ Icc 0 1 ∧ ∃ p : ℤ, (p, q) ∈ pairs ε x}

private theorem bounds {ε x : ℝ} (hε : 0 < ε) (hx : x ∈ Icc (0:ℝ) 1)
    {p : ℤ} {q : ℕ} (h : (p,q) ∈ pairs ε x) : p ∈ Icc (0:ℤ) (q:ℤ) := by
  obtain ⟨hq,hp⟩ := h
  change 1 ≤ q at hq
  have h1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have h0 : (0:ℝ) < q := by linarith
  have hr : 1 / (q:ℝ) ^ (2 + ε) ≤ 1 / q := by
    apply one_div_le_one_div_of_le h0
    exact Real.self_le_rpow_of_one_le h1 (by linarith)
  have ht : |x - (p:ℝ) / q| < 1 / q := lt_of_lt_of_le hp hr
  rw [sub_div' h0.ne', abs_div, abs_of_pos h0, div_lt_div_iff_of_pos_right h0,
    abs_lt] at ht
  have hl : (-1:ℝ) < p := by nlinarith [hx.1]
  have hu : (p:ℝ) < q + 1 := by nlinarith [hx.2]
  have hl' : -1 < p := by exact_mod_cast hl
  have hu' : p < (q:ℤ) + 1 := by exact_mod_cast hu
  exact ⟨by omega, by omega⟩

private theorem estimate {ε : ℝ} (hε : 0 < ε) (q : ℕ) :
    volume (A ε q) ≤ ENNReal.ofReal (4 / (q:ℝ) ^ (1 + ε)) := by
  by_cases hq : q = 0
  · have he : A ε q = ∅ := by ext; simp [A, pairs, hq]
    simp [he]
  have h1 : (1:ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hq
  have h0 : (0:ℝ) < q := by linarith
  let r := 1 / (q:ℝ) ^ (2 + ε)
  let s := fun p : ℤ => Ioo ((p:ℝ) / q - r) ((p:ℝ) / q + r)
  let I := Finset.Icc (0:ℤ) (q:ℤ)
  have hsub : A ε q ⊆ ⋃ p ∈ I, s p := by
    rintro x ⟨hx,p,hp⟩
    refine mem_iUnion₂.mpr ⟨p, Finset.mem_Icc.mpr (bounds hε hx hp), ?_⟩
    have hh : |x - (p:ℝ) / q| < r := hp.2
    rw [abs_lt] at hh
    exact ⟨by linarith, by linarith⟩
  have hs (p : ℤ) : volume (s p) = ENNReal.ofReal (2*r) := by
    dsimp [s]
    rw [Real.volume_Ioo]
    congr 1
    ring
  have hc : I.card = q + 1 := by simp [I, Int.card_Icc]
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le I s).trans ?_)
  simp_rw [hs]
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity), hc]
  apply ENNReal.ofReal_le_ofReal
  dsimp [r]
  rw [show 2 + ε = 1 + (1 + ε) by ring, Real.rpow_add h0, Real.rpow_one]
  push_cast
  field_simp
  linarith

theorem certificate {ε : ℝ} (hε : 0 < ε) :
    (∀ q : ℕ, volume (A ε q) ≤ ENNReal.ofReal (4 / (q:ℝ) ^ (1 + ε))) ∧
    Summable (fun q : ℕ => 4 / (q:ℝ) ^ (1 + ε)) ∧
    (∑' q, volume (A ε q)) ≠ ∞ ∧
    (∀ᵐ x : ℝ, {q | x ∈ A ε q}.Finite) ∧
    (∀ᵐ x : ℝ, (pairs ε x).Finite) ∧
    (∀ x : ℝ, Irrational x → (pairs 0 x).Infinite) := by
  have hs : Summable (fun q : ℕ => 4 / (q:ℝ) ^ (1 + ε)) := by
    simpa only [mul_one_div] using
      (Real.summable_one_div_nat_rpow.mpr (by linarith : 1 < 1 + ε)).mul_left (4:ℝ)
  have ht : (∑' q, volume (A ε q)) ≠ ∞ :=
    ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (tsum_le_tsum (estimate hε))
  have ha : ∀ᵐ x : ℝ, {q | x ∈ A ε q}.Finite := ae_finite_setOfPred_mem (s := A ε) ht
  refine ⟨estimate hε, hs, ht, ha, ?_, ?_⟩
  · have hall : ∀ᵐ x : ℝ, ∀ m : ℤ, {q | x - m ∈ A ε q}.Finite :=
      by
        apply ae_all_iff.mpr
        intro m
        exact (measurePreserving_sub_right volume (m:ℝ)).quasiMeasurePreserving.ae
          (p := fun y : ℝ => {q | y ∈ A ε q}.Finite) ha
    filter_upwards [hall] with x hx
    let m := ⌊x⌋
    have hy : x - m ∈ Icc (0:ℝ) 1 :=
      ⟨sub_nonneg.mpr (Int.floor_le x), (Int.fract_lt_one x).le⟩
    let S := fun q : ℕ => (fun p : ℤ => (p + m*q, q)) '' Icc (0:ℤ) (q:ℤ)
    have hS (q : ℕ) : (S q).Finite := (finite_Icc _ _).image _
    refine ((hx m).biUnion (t := S) (fun q _ => hS q)).subset ?_
    rintro ⟨p,q⟩ hp
    have hq : 1 ≤ q := hp.1
    have h0 : (0:ℝ) < q := by exact_mod_cast (show 0 < q from hq)
    have he : x - m - ((p - m*q : ℤ):ℝ) / q = x - (p:ℝ) / q := by
      push_cast
      field_simp
      ring
    have hp' : (p - m*q, q) ∈ pairs ε (x - m) := by
      refine ⟨hq, ?_⟩
      change |x - m - ((p - m*q : ℤ):ℝ) / q| < 1 / (q:ℝ) ^ (2 + ε)
      rw [he]
      exact hp.2
    exact mem_iUnion₂.mpr ⟨q, ⟨hy, _, hp'⟩, _, bounds hε hy hp', by simp⟩
  · intro x hx hf
    apply Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational hx
    refine (hf.image (fun z : ℤ × ℕ => (z.1:ℚ) / z.2)).subset ?_
    intro r hr
    refine ⟨(r.num,r.den), ⟨r.den_pos, ?_⟩, Rat.num_div_den r⟩
    change |x - (r.num:ℝ) / r.den| < 1 / (r.den:ℝ) ^ ((2:ℝ) + 0)
    rw [add_zero, Real.rpow_two, ← Rat.cast_def]
    exact hr

end Arche.Lessons.Astra.AnaIntegrateAnalysis3.Fractions
