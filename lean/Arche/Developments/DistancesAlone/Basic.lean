import Arche.Lessons.First.W5Near.PowersOfTwo
import Arche.Lessons.First.W5Near.SameLimits

set_option autoImplicit false

/-!
Words shared by the certificates of the prose of `dev.ana.near.limits.distances-alone`.

A distance on a set `X` is a function `X → X → ℝ`, so that several of them can live on one set. The
laws, the balls, limits, Cauchy sequences and completeness for such a function are those of
`Arche.Lessons.First.W5Near.SameLimits`. The halving distance is `PowersOfTwo.d`, and `size n` is
`d n 0`.
-/

namespace Arche.Developments.DistancesAlone

open Filter Topology
open Arche.Lessons.First.W5Near.PowersOfTwo Arche.Lessons.First.W5Near.SameLimits

/-- The usual distance of two integers. -/
def usual (m n : ℤ) : ℝ := |(m : ℝ) - n|

/-- The usual distance of two real numbers. -/
def line (x y : ℝ) : ℝ := |x - y|

section Maps
variable {X Y : Type*}

/-- `f` is continuous at `p`, for the distance `d` on `X` and `e` on `Y`. -/
def ContAt (d : X → X → ℝ) (e : Y → Y → ℝ) (f : X → Y) (p : X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x, d x p < δ → e (f x) (f p) < ε

/-- `f` is uniformly continuous: one `δ` serves for all pairs of points. -/
def UnifCont (d : X → X → ℝ) (e : Y → Y → ℝ) (f : X → Y) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x x', d x x' < δ → e (f x) (f x') < ε

/-- A uniformly continuous map keeps Cauchy sequences. -/
theorem UnifCont.cauchy {d : X → X → ℝ} {e : Y → Y → ℝ} {f : X → Y} (hf : UnifCont d e f)
    {x : ℕ → X} (hx : IsCauchy d x) : IsCauchy e fun n => f (x n) := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hf ε hε
  obtain ⟨N, hN⟩ := hx δ hδ
  exact ⟨N, fun m hm n hn => h _ _ (hN m hm n hn)⟩

/-- A continuous map respects limits. -/
theorem ContAt.lim {d : X → X → ℝ} {e : Y → Y → ℝ} {f : X → Y} {p : X} (hd : IsDistance d)
    (he : IsDistance e) (hf : ContAt d e f p) {x : ℕ → X} (hx : Lim d x p) :
    Lim e (fun n => f (x n)) (f p) := by
  rw [lim_iff he]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hf ε hε
  obtain ⟨N, hN⟩ := (lim_iff hd).1 hx δ hδ
  exact ⟨N, fun n hn => h _ (hN n hn)⟩

end Maps

theorem isDistance_line : IsDistance line where
  nonneg _ _ := abs_nonneg _
  zero_iff _ _ := abs_eq_zero.trans sub_eq_zero
  symm _ _ := abs_sub_comm _ _
  triangle _ _ _ := abs_sub_le _ _ _

theorem isDistance_usual : IsDistance usual where
  nonneg _ _ := abs_nonneg _
  zero_iff _ _ := abs_eq_zero.trans (sub_eq_zero.trans Int.cast_inj)
  symm _ _ := abs_sub_comm _ _
  triangle _ _ _ := abs_sub_le _ _ _

theorem isDistance_d : IsDistance d where
  nonneg _ _ := size_nonneg _
  zero_iff := d_eq_zero
  symm := d_symm
  triangle x y z := d_triangle x y z

/-- Two integers that are closer than 1 in the usual sense are equal. -/
theorem usual_lt_one {m n : ℤ} : usual m n < 1 ↔ m = n := by
  have e : usual m n = ((|m - n| : ℤ) : ℝ) := by simp [usual]
  rw [e, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff, sub_eq_zero]

/-- For the halving distance `x_n → p` says that every power of two divides all late `x_n - p`. -/
theorem lim_d_iff {x : ℕ → ℤ} {p : ℤ} :
    Lim d x p ↔ ∀ k : ℕ, ∃ N, ∀ n ≥ N, (2 : ℤ) ^ k ∣ x n - p := by
  rw [lim_iff isDistance_d]
  constructor
  · intro h k
    obtain ⟨N, hN⟩ := h (2 ^ k)⁻¹ (by positivity)
    exact ⟨N, fun n hn => (size_le_iff _ k).1 (hN n hn).le⟩
  · intro h r hr
    obtain ⟨k, hk⟩ := ((inv_pow_lim (b := 2) (by norm_num)).eventually_lt_const hr).exists
    obtain ⟨N, hN⟩ := h k
    exact ⟨N, fun n hn => ((size_le_iff _ k).2 (hN n hn)).trans_lt hk⟩

/-- `|2n| = |n|/2` for the halving size. -/
theorem size_two_mul (n : ℤ) : size (2 * n) = size n / 2 := by
  by_cases hn : n = 0
  · simp [hn, size_zero]
  · have h1 := (dvd_iff_le hn _).2 le_rfl
    have h2 := mt (dvd_iff_le hn (padicValInt 2 n + 1)).1 (by omega)
    rw [size_of_ne hn, size_eq (n := 2 * n) (k := padicValInt 2 n + 1)]
    · rw [pow_succ, mul_inv, div_eq_mul_inv]
    · rw [pow_succ']; exact mul_dvd_mul_left 2 h1
    · rw [pow_succ']; exact fun h => h2 ((mul_dvd_mul_iff_left two_ne_zero).1 h)

end Arche.Developments.DistancesAlone
