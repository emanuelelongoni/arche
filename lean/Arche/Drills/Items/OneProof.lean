import Arche.Developments.OneProof.Pictures
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic

set_option autoImplicit false

open Set Filter Topology Metric TopologicalSpace
open Arche.Developments.OneProof.Pictures

namespace Arche.Drills.Items.OneProof

/-!
Certificates for the drills of
`library/drills/dev.ana.contract.banach.one-proof-many-spaces.yaml`.

A picture is a non-empty compact set of points of the plane, and the distance of two pictures is
the one of Hausdorff, as in `Arche.Developments.OneProof.Pictures`.
-/

/-! ### Copies of itself -/

/-- One of the four copies: half as large, and moved into the corner `i` of the sheet. -/
noncomputable def put (i : Fin 2 × Fin 2) (x : Plane) : Plane :=
  !₂[(x 0 + (i.1 : ℕ)) / 2, (x 1 + (i.2 : ℕ)) / 2]

/-- The edge of the sheet. -/
def edge : Set Plane := {p | p ∈ sheet ∧ ((p 0 = 0 ∨ p 0 = 1) ∨ p 1 = 0 ∨ p 1 = 1)}

/-- The four corner points of the sheet. -/
def cornerPoints : Set Plane := {p | ∀ i, p i = 0 ∨ p i = 1}

theorem put_shorten : Shorten (1 / 2) put := by
  intro i x y
  refine le_of_eq ?_
  have : put i x - put i y = (1 / 2 : ℝ) • (x - y) := by
    ext j; fin_cases j <;> simp [put] <;> ring
  rw [dist_eq_norm, dist_eq_norm, this, norm_smul]
  norm_num

theorem mem_put {A : Set Plane} {p : Plane} :
    p ∈ copies put A ↔ ∃ i j : Fin 2, !₂[2 * p 0 - (i : ℕ), 2 * p 1 - (j : ℕ)] ∈ A := by
  rw [mem_copies]
  constructor
  · rintro ⟨⟨i, j⟩, a, ha, rfl⟩
    refine ⟨i, j, ?_⟩
    convert ha using 1
    ext k; fin_cases k <;> simp [put] <;> ring
  · rintro ⟨i, j, h⟩
    refine ⟨(i, j), _, h, ?_⟩
    ext k; fin_cases k <;> simp [put]

theorem put_sheet : copies put sheet = sheet := by
  ext p
  simp only [mem_put, sheet, mem_ofPred_eq, Fin.forall_fin_two, Fin.exists_fin_two, mem_Icc]
  simp
  constructor
  · rintro ((h | h) | (h | h)) <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h.1.1, h.1.2, h.2.1, h.2.2]
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    rcases le_total (p 0) (1 / 2) with a | a <;> rcases le_total (p 1) (1 / 2) with b | b
    · exact .inl (.inl ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩)
    · exact .inl (.inr ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩)
    · exact .inr (.inl ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩)
    · exact .inr (.inr ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩)

/-- The full square is left alone, and it is the only picture that is. The edge becomes the edge
with a cross in it, and the four corner points become nine points. -/
theorem four_corners :
    copies put sheet = sheet ∧
    (∀ K : Picture, copies put (K : Set Plane) = K ↔ (K : Set Plane) = sheet) ∧
    copies put edge = {p | p ∈ sheet ∧
      ((p 0 = 0 ∨ p 0 = 1 / 2 ∨ p 0 = 1) ∨ p 1 = 0 ∨ p 1 = 1 / 2 ∨ p 1 = 1)} ∧
    copies put edge ≠ edge ∧
    cornerPoints.ncard = 4 ∧
    copies put cornerPoints = {p | ∀ i, p i = 0 ∨ p i = 1 / 2 ∨ p i = 1} ∧
    (copies put cornerPoints).ncard = 9 ∧ copies put cornerPoints ≠ cornerPoints := by
  have hE : copies put edge = {p | p ∈ sheet ∧
      ((p 0 = 0 ∨ p 0 = 1 / 2 ∨ p 0 = 1) ∨ p 1 = 0 ∨ p 1 = 1 / 2 ∨ p 1 = 1)} := by
    ext p
    constructor
    · intro h
      refine ⟨put_sheet ▸ copies_mono put (show edge ⊆ sheet from fun _ h => h.1) h, ?_⟩
      obtain ⟨i, j, -, h⟩ := mem_put.1 h
      fin_cases i <;> fin_cases j <;> simp at h <;>
        rcases h with (h | h) | h | h <;>
        first
        | exact .inl (.inl (by linarith))
        | exact .inl (.inr (.inl (by linarith)))
        | exact .inl (.inr (.inr (by linarith)))
        | exact .inr (.inl (by linarith))
        | exact .inr (.inr (.inl (by linarith)))
        | exact .inr (.inr (.inr (by linarith)))
    · rintro ⟨hs, h⟩
      rw [← put_sheet] at hs
      obtain ⟨i, j, hs⟩ := mem_put.1 hs
      refine mem_put.2 ⟨i, j, hs, ?_⟩
      have h0 := hs 0
      have h1 := hs 1
      fin_cases i <;> fin_cases j <;> simp at h0 h1 ⊢ <;>
        rcases h with (h | h | h) | h | h | h <;>
        first
        | exact .inl (.inl (by linarith))
        | exact .inl (.inr (by linarith))
        | exact .inr (.inl (by linarith))
        | exact .inr (.inr (by linarith))
  have hP : copies put cornerPoints = {p | ∀ i, p i = 0 ∨ p i = 1 / 2 ∨ p i = 1} := by
    ext p
    simp only [mem_put, cornerPoints, mem_ofPred_eq, Fin.forall_fin_two, Fin.exists_fin_two]
    simp
    constructor
    · rintro ((⟨a, b⟩ | ⟨a, b⟩) | (⟨a, b⟩ | ⟨a, b⟩)) <;> rcases a with a | a <;>
        rcases b with b | b <;> constructor <;>
        first
        | exact .inl (by linarith)
        | exact .inr (.inl (by linarith))
        | exact .inr (.inr (by linarith))
    · rintro ⟨a | a | a, b | b | b⟩ <;> rw [a, b] <;> norm_num
  have h9 : ({p | ∀ i, p i = 0 ∨ p i = 1 / 2 ∨ p i = 1} : Set Plane).ncard = 9 := by
    have : ({p | ∀ i, p i = 0 ∨ p i = 1 / 2 ∨ p i = 1} : Set Plane) =
        range fun k : Fin 3 × Fin 3 => (!₂[((k.1 : ℕ) : ℝ) / 2, ((k.2 : ℕ) : ℝ) / 2] : Plane) := by
      ext p
      constructor
      · intro h
        have key (t : ℝ) (h : t = 0 ∨ t = 1 / 2 ∨ t = 1) : ∃ k : Fin 3, ((k : ℕ) : ℝ) / 2 = t := by
          rcases h with rfl | rfl | rfl
          · exact ⟨0, by norm_num⟩
          · exact ⟨1, by norm_num⟩
          · exact ⟨2, by norm_num⟩
        obtain ⟨i, hi⟩ := key _ (h 0)
        obtain ⟨j, hj⟩ := key _ (h 1)
        exact ⟨(i, j), by ext k; fin_cases k <;> simp [hi, hj]⟩
      · rintro ⟨⟨i, j⟩, rfl⟩ k
        fin_cases k
        · fin_cases i <;> simp
        · fin_cases j <;> simp
    rw [this, ← Nat.card_coe_set_eq, Nat.card_range_of_injective, Nat.card_eq_fintype_card]
    · rfl
    · rintro ⟨i, j⟩ ⟨k, l⟩ h
      have h0 := congrArg (fun p : Plane => p 0) h
      have h1 := congrArg (fun p : Plane => p 1) h
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      have h0 : ((i : ℕ) : ℝ) = (k : ℕ) := by linarith
      have h1 : ((j : ℕ) : ℝ) = (l : ℕ) := by linarith
      rw [Prod.mk.injEq]
      exact ⟨Fin.ext (by exact_mod_cast h0), Fin.ext (by exact_mod_cast h1)⟩
  have h4 : cornerPoints.ncard = 4 := by
    have : cornerPoints =
        range fun k : Fin 2 × Fin 2 => (!₂[((k.1 : ℕ) : ℝ), ((k.2 : ℕ) : ℝ)] : Plane) := by
      ext p
      constructor
      · intro h
        have key (t : ℝ) (h : t = 0 ∨ t = 1) : ∃ k : Fin 2, ((k : ℕ) : ℝ) = t := by
          rcases h with rfl | rfl
          · exact ⟨0, by norm_num⟩
          · exact ⟨1, by norm_num⟩
        obtain ⟨i, hi⟩ := key _ (h 0)
        obtain ⟨j, hj⟩ := key _ (h 1)
        exact ⟨(i, j), by ext k; fin_cases k <;> simp [hi, hj]⟩
      · rintro ⟨⟨i, j⟩, rfl⟩ k
        fin_cases k
        · fin_cases i <;> simp
        · fin_cases j <;> simp
    rw [this, ← Nat.card_coe_set_eq, Nat.card_range_of_injective, Nat.card_eq_fintype_card]
    · rfl
    · rintro ⟨i, j⟩ ⟨k, l⟩ h
      have h0 := congrArg (fun p : Plane => p 0) h
      have h1 := congrArg (fun p : Plane => p 1) h
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      rw [Prod.mk.injEq]
      exact ⟨Fin.ext (by exact_mod_cast h0), Fin.ext (by exact_mod_cast h1)⟩
  refine ⟨put_sheet, fun K => ⟨fun hK => ?_, fun hK => by rw [hK, put_sheet]⟩, hE, ?_, h4, hP,
    hP ▸ h9, ?_⟩
  · let Q : Picture := ⟨⟨sheet, isCompact_sheet⟩, nonempty_sheet⟩
    have : K = Q := round_unique (by norm_num) (by norm_num) put_shorten
      (NonemptyCompacts.ext hK) (NonemptyCompacts.ext put_sheet)
    rw [this]; rfl
  · intro h
    have : (!₂[1 / 2, 1 / 4] : Plane) ∈ edge := by
      rw [← h, hE]
      refine ⟨fun i => ?_, .inl (.inr (.inl (by simp)))⟩
      fin_cases i <;> simp <;> norm_num
    have := this.2
    norm_num at this
  · intro h
    have := hP ▸ h9
    rw [h, h4] at this
    norm_num at this

/-- The one map that shrinks the plane towards `0` by the factor `c`. -/
noncomputable def shrink (c : ℝ) (_ : Fin 1) (x : Plane) : Plane := c • x

theorem shrink_shorten {c : ℝ} (hc : 0 ≤ c) : Shorten c (shrink c) := fun _ x y => by
  rw [shrink, shrink, dist_smul₀, Real.norm_of_nonneg hc]

theorem round_shrink {c : ℝ} (hc : 0 ≤ c) (x : Plane) :
    round (shrink c) (shrink_shorten hc) ({x} : Picture) = {c • x} := by
  apply NonemptyCompacts.ext
  ext y
  simp [mem_copies, shrink, eq_comm]

theorem dist_dots (x y : Plane) : dist ({x} : Picture) {y} = ‖x - y‖ := by
  rw [← dist_eq_norm]
  exact NonemptyCompacts.isometry_singleton.dist_eq x y

/-- A point at the distance `1` from `0`. -/
noncomputable def unit : Plane := EuclideanSpace.single 0 1

theorem norm_unit : ‖unit‖ = 1 := by simp [unit]

/-- Ten is the smallest number of rounds after which two pictures that had the distance `1` are
certainly nearer than `1/1000`. Two dots at the distance `1`, and a round that halves everything,
still have the distance `1/512` after nine rounds. -/
theorem how_many_rounds :
    IsLeast {n : ℕ | ∀ T : Picture → Picture, (∀ A B, dist (T A) (T B) ≤ dist A B / 2) →
      ∀ K L, dist K L = 1 → dist (T^[n] K) (T^[n] L) < 1 / 1000} 10 ∧
    2 ^ 10 = 1024 ∧ 2 ^ 9 = 512 := by
  refine ⟨⟨fun T hT K L h => ?_, fun n hn => ?_⟩, by norm_num, by norm_num⟩
  · have (n : ℕ) : dist (T^[n] K) (T^[n] L) ≤ 1 / 2 ^ n := by
      induction n with
      | zero => simp [h]
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ]
        refine (hT _ _).trans ((div_le_div_of_nonneg_right ih two_pos.le).trans (le_of_eq ?_))
        rw [div_div]
    exact (this 10).trans_lt (by norm_num)
  · by_contra! hlt
    have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have it (x : Plane) (k : ℕ) : (round (shrink (1 / 2)) (shrink_shorten h0))^[k] ({x} : Picture) =
        {(1 / 2 : ℝ) ^ k • x} := by
      induction k with
      | zero => simp
      | succ k ih => rw [Function.iterate_succ_apply', ih, round_shrink h0, smul_smul, pow_succ']
    have := hn (round (shrink (1 / 2)) (shrink_shorten h0))
      (fun A B => (dist_round_le h0 _ A B).trans (le_of_eq (by ring))) {unit} {0}
      (by rw [dist_dots, sub_zero, norm_unit])
    rw [it, it, dist_dots, smul_zero, sub_zero, norm_smul, norm_unit, mul_one,
      Real.norm_of_nonneg (by positivity)] at this
    have h9 : (1 / 2 : ℝ) ^ 9 ≤ (1 / 2) ^ n :=
      pow_le_pow_of_le_one h0 (by norm_num) (by omega)
    norm_num at this h9
    linarith

/-- Eight is the largest distance that a leaf `Y` can have from the picture `K` that a round leaves
alone, if the maps have the factor `3/4` and `Y` has the distance `2` from its image. There is
exactly one such picture `K`, and `d ≤ 2 + (3/4) d` holds for the distance `d`. -/
theorem leaf_missed :
    IsGreatest {d : ℝ | ∃ (m : ℕ) (_ : NeZero m) (S : Fin m → Plane → Plane)
      (h : Shorten (3 / 4) S) (Y K : Picture),
      dist Y (round S h Y) = 2 ∧ round S h K = K ∧ dist Y K = d} 8 ∧
    (∀ (m : ℕ) [NeZero m] (S : Fin m → Plane → Plane) (h : Shorten (3 / 4) S),
      (∃! K : Picture, round S h K = K) ∧
      ∀ Y K : Picture, dist Y (round S h Y) = 2 → round S h K = K →
        dist Y K ≤ 2 + 3 / 4 * dist Y K) ∧
    (2 : ℝ) / (1 - 3 / 4) = 8 := by
  have h0 : (0 : ℝ) ≤ 3 / 4 := by norm_num
  have h1 : (3 / 4 : ℝ) < 1 := by norm_num
  refine ⟨⟨⟨1, inferInstance, shrink (3 / 4), shrink_shorten h0, {(8 : ℝ) • unit}, {0}, ?_, ?_, ?_⟩,
    ?_⟩, fun m _ S h => ⟨?_, fun Y K hY hK => ?_⟩, by norm_num⟩
  · rw [round_shrink h0, dist_dots, smul_smul, ← sub_smul, norm_smul, norm_unit]; norm_num
  · rw [round_shrink h0, smul_zero]
  · rw [dist_dots, sub_zero, norm_smul, norm_unit]; norm_num
  · rintro d ⟨m, _, S, h, Y, K, hY, hK, rfl⟩
    have := dist_fixed_le h0 h1 h hK Y
    rw [hY] at this
    norm_num at this
    exact this
  · obtain ⟨K, hK⟩ := exists_fixed h0 h1 h
    exact ⟨K, hK, fun L hL => round_unique h0 h1 h hL hK⟩
  · have a := dist_triangle Y (round S h Y) K
    have b := dist_round_le h0 h Y K
    rw [hK] at b
    linarith

/-! ### Near the identity -/

/-- The series `1 + C + C² + ⋯` adds up to `(4/3)(1 + C)`, and this is the inverse of `1 - C`; its
first row is `4/3`, `2/3`. -/
theorem invert_by_series (C : Matrix (Fin 2) (Fin 2) ℝ) (hC : C = !![0, 1 / 2; 1 / 2, 0]) :
    C ^ 2 = (1 / 4 : ℝ) • 1 ∧ HasSum (fun k : ℕ => (1 / 4 : ℝ) ^ k) (4 / 3) ∧
    HasSum (fun k : ℕ => C ^ k) ((4 / 3 : ℝ) • (1 + C)) ∧
    (1 - C) * ((4 / 3 : ℝ) • (1 + C)) = 1 ∧ (1 - C)⁻¹ = (4 / 3 : ℝ) • (1 + C) ∧
    (1 - C)⁻¹ 0 0 = 4 / 3 ∧ (1 - C)⁻¹ 0 1 = 2 / 3 := by
  have h2 : C ^ 2 = (1 / 4 : ℝ) • 1 := by
    subst hC
    ext i j; fin_cases i <;> fin_cases j <;> simp [pow_two] <;> norm_num
  have hg : HasSum (fun k : ℕ => (1 / 4 : ℝ) ^ k) (4 / 3) := by
    convert hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num) using 1
    norm_num
  have hi : (1 - C) * ((4 / 3 : ℝ) • (1 + C)) = 1 := by
    have : (1 - C) * (1 + C) = 1 - C ^ 2 := by noncomm_ring
    rw [mul_smul_comm, this, h2, ← one_smul ℝ (1 : Matrix (Fin 2) (Fin 2) ℝ), smul_smul, ← sub_smul,
      smul_smul]
    norm_num
  have hinv : (1 - C)⁻¹ = (4 / 3 : ℝ) • (1 + C) := Matrix.inv_eq_right_inv hi
  refine ⟨h2, hg, ?_, hi, hinv, ?_, ?_⟩
  · rw [smul_add]
    refine HasSum.even_add_odd ?_ ?_
    · simpa only [pow_mul, h2, smul_pow, one_pow] using
        hg.smul_const (1 : Matrix (Fin 2) (Fin 2) ℝ)
    · simpa only [pow_succ, pow_mul, h2, smul_pow, one_pow, smul_mul_assoc, one_mul] using
        hg.smul_const C
  · rw [hinv, hC]; simp
  · rw [hinv, hC]; simp; norm_num

/-- No. For every size `n ≥ 1` the matrix `2` is a counterexample, since `1 - 2 = -1`. The converse
of the question holds for every square matrix: if `C` is small, `1 - C` is invertible. -/
theorem must_it_be_small :
    (∀ n : ℕ, 1 ≤ n → ∃ C : Matrix (Fin n) (Fin n) ℝ, C = (2 : ℝ) • 1 ∧ 1 - C = -1 ∧
      IsUnit (1 - C) ∧
      ¬ ∃ q < 1, ∀ p : EuclideanSpace ℝ (Fin n), ‖C.toEuclideanLin p‖ ≤ q * ‖p‖) ∧
    ∀ (n : ℕ) (C : Matrix (Fin n) (Fin n) ℝ) (q : ℝ), q < 1 →
      (∀ p : EuclideanSpace ℝ (Fin n), ‖C.toEuclideanLin p‖ ≤ q * ‖p‖) → IsUnit (1 - C) := by
  refine ⟨fun n hn => ?_, fun n C q hq h => ?_⟩
  · have e : (1 : Matrix (Fin n) (Fin n) ℝ) - (2 : ℝ) • 1 = -1 := by
      rw [two_smul]; abel
    refine ⟨_, rfl, e, e ▸ isUnit_one.neg, ?_⟩
    rintro ⟨q, hq, h⟩
    have := h (EuclideanSpace.single ⟨0, hn⟩ 1)
    simp [norm_smul] at this
    linarith
  · rw [← Matrix.mulVec_injective_iff_isUnit]
    refine (injective_iff_map_eq_zero (Matrix.mulVecLin (1 - C))).2 fun v hv => ?_
    rw [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv
    have := h (WithLp.toLp 2 v)
    rw [Matrix.toLpLin_toLp, ← hv] at this
    have h0 : ‖WithLp.toLp 2 v‖ = 0 := by nlinarith [norm_nonneg (WithLp.toLp 2 v)]
    simpa using h0

/-! ### Which maps can be undone near 0? -/

/-- On an open interval round `0` the function `f` has an inverse function `g`, and `g` has a
derivative at `f 0`. The inverse is defined on the values of `f` on this interval. -/
def Undone (f : ℝ → ℝ) : Prop :=
  ∃ a b : ℝ, a < 0 ∧ 0 < b ∧ ∃ g : ℝ → ℝ, (∀ x ∈ Ioo a b, g (f x) = x) ∧
    DifferentiableWithinAt ℝ g (f '' Ioo a b) (f 0)

/-- `sin x` and `e^x - 1` can be undone, and their values fill a neighbourhood of `f 0`; `x²` and
`x³` cannot. The slopes at `0` are `0, 1, 0, 1`. In no interval round `0` does `x²` take each value
once. The function `x³` has an inverse on the whole line, but no inverse has a derivative at `0`. -/
theorem which_near_zero :
    ¬ Undone (fun x => x ^ 2) ∧ Undone Real.sin ∧ ¬ Undone (fun x => x ^ 3) ∧
    Undone (fun x => Real.exp x - 1) ∧
    HasDerivAt (fun x : ℝ => x ^ 2) 0 0 ∧ HasDerivAt Real.sin 1 0 ∧
    HasDerivAt (fun x : ℝ => x ^ 3) 0 0 ∧ HasDerivAt (fun x => Real.exp x - 1) 1 0 ∧
    (∀ a b : ℝ, a < 0 → 0 < b → ¬ InjOn (fun x : ℝ => x ^ 2) (Ioo a b)) ∧
    (∀ a b : ℝ, a < 0 → 0 < b → Real.sin '' Ioo a b ∈ 𝓝 (Real.sin 0) ∧
      (fun x => Real.exp x - 1) '' Ioo a b ∈ 𝓝 (Real.exp 0 - 1)) ∧
    Function.Bijective (fun x : ℝ => x ^ 3) := by
  have sq (a b : ℝ) (ha : a < 0) (hb : 0 < b) : ¬ InjOn (fun x : ℝ => x ^ 2) (Ioo a b) := by
    intro h
    have hm : 0 < min (-a) b := lt_min (by linarith) hb
    have h1 := min_le_left (-a) b
    have h2 := min_le_right (-a) b
    have := h (x₁ := min (-a) b / 2) (x₂ := -(min (-a) b / 2)) ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ (by ring)
    linarith
  have c3 : HasDerivAt (fun x : ℝ => x ^ 3) 0 0 := by simpa using hasDerivAt_pow 3 (0 : ℝ)
  have s1 : HasStrictDerivAt Real.sin 1 0 := by simpa using Real.hasStrictDerivAt_sin 0
  have s2 : HasStrictDerivAt (fun x => Real.exp x - 1) 1 0 := by
    have := (Real.hasStrictDerivAt_exp 0).sub_const 1
    rwa [Real.exp_zero] at this
  refine ⟨?_, ?_, ?_, ?_, by simpa using hasDerivAt_pow 2 (0 : ℝ), s1.hasDerivAt,
    c3, s2.hasDerivAt, sq, fun a b ha hb => ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨a, b, ha, hb, g, hg, -⟩
    exact sq a b ha hb (LeftInvOn.injOn hg)
  · refine ⟨-(Real.pi / 2), Real.pi / 2, by linarith [Real.pi_pos], by linarith [Real.pi_pos],
      Real.arcsin, fun x hx => Real.arcsin_sin hx.1.le hx.2.le, ?_⟩
    rw [Real.sin_zero]
    exact (Real.differentiableAt_arcsin.2 ⟨by norm_num, by norm_num⟩).differentiableWithinAt
  · rintro ⟨a, b, ha, hb, g, hg, hd⟩
    have h0 : (0 : ℝ) ∈ Ioo a b := ⟨ha, hb⟩
    obtain ⟨d, hd⟩ : ∃ d, HasDerivWithinAt g d ((fun x : ℝ => x ^ 3) '' Ioo a b) (0 ^ 3) :=
      ⟨_, hd.hasDerivWithinAt⟩
    have h1 : HasDerivWithinAt (g ∘ fun x : ℝ => x ^ 3) (d * 0) (Ioo a b) 0 :=
      HasDerivWithinAt.comp (h₂ := g) (h := fun x : ℝ => x ^ 3) 0 hd c3.hasDerivWithinAt
        (mapsTo_image _ _)
    have h2 := (h1.congr (f₁ := fun x => x) (fun x hx => (hg x hx).symm) (hg 0 h0).symm).hasDerivAt
      (Ioo_mem_nhds ha hb)
    have := h2.unique (hasDerivAt_id' (0 : ℝ))
    norm_num at this
  · refine ⟨-1, 1, by norm_num, by norm_num, fun y => Real.log (y + 1), fun x _ => by simp, ?_⟩
    have : DifferentiableAt ℝ (fun y => Real.log (y + 1)) (Real.exp 0 - 1) :=
      (differentiableAt_id.add_const 1).log (by simp)
    exact this.differentiableWithinAt
  · rw [← s1.map_nhds_eq one_ne_zero]
    exact image_mem_map (Ioo_mem_nhds ha hb)
  · have := s2.map_nhds_eq one_ne_zero
    rw [← this]
    exact image_mem_map (Ioo_mem_nhds ha hb)
  · exact (Odd.strictMono_pow (by decide)).injective
  · intro y
    rcases le_total 0 y with h | h
    · exact ⟨y ^ ((3 : ℕ) : ℝ)⁻¹, Real.rpow_inv_natCast_pow h (by norm_num)⟩
    · refine ⟨-(-y) ^ ((3 : ℕ) : ℝ)⁻¹, ?_⟩
      have := Real.rpow_inv_natCast_pow (neg_nonneg.2 h) (n := 3) (by norm_num)
      simp only [Odd.neg_pow (by decide : Odd 3), this, neg_neg]

/-- `T` has the factor `1/3` on the numbers from `-6` to `6`. -/
def Third (T : ℝ → ℝ) : Prop :=
  ∀ x ∈ Icc (-6 : ℝ) 6, ∀ y ∈ Icc (-6 : ℝ) 6, |T x - T y| ≤ 1 / 3 * |x - y|

/-- Four is the largest length `c` of the first step from `0` for which no step with the factor
`1/3` leads out of the interval. For each `c > 4` the step `x/3 + c` leads out at `6`. -/
theorem enough_room :
    IsGreatest {c : ℝ | ∀ T, Third T → |T 0 - 0| ≤ c → MapsTo T (Icc (-6) 6) (Icc (-6) 6)} 4 ∧
    (∀ T, Third T → ∀ x ∈ Icc (-6 : ℝ) 6, |T x| ≤ |T x - T 0| + |T 0| ∧ |T x| ≤ 2 + |T 0|) ∧
    ∀ c : ℝ, 4 < c → Third (fun x => 1 / 3 * x + c) ∧ 1 / 3 * 6 + c = 2 + c ∧ 6 < 2 + c := by
  have est (T : ℝ → ℝ) (hT : Third T) (x : ℝ) (hx : x ∈ Icc (-6 : ℝ) 6) :
      |T x| ≤ |T x - T 0| + |T 0| ∧ |T x| ≤ 2 + |T 0| := by
    have h1 : |T x| ≤ |T x - T 0| + |T 0| := by simpa using abs_add_le (T x - T 0) (T 0)
    have h2 := hT x hx 0 (by norm_num)
    have h3 : |x - 0| ≤ 6 := by rw [sub_zero]; exact abs_le.2 hx
    exact ⟨h1, by linarith⟩
  have ex (c : ℝ) : Third (fun x => 1 / 3 * x + c) := fun x _ y _ => by
    rw [add_sub_add_right_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  refine ⟨⟨fun T hT h0 x hx => ?_, fun c hc => ?_⟩, est, fun c hc => ⟨ex c, by ring, by linarith⟩⟩
  · rw [sub_zero] at h0
    exact abs_le.1 ((est T hT x hx).2.trans (by linarith))
  · by_contra! h
    have := (hc _ (ex c) (by simp [abs_of_pos (by linarith : (0 : ℝ) < c)])
      (show (6 : ℝ) ∈ Icc (-6 : ℝ) 6 by norm_num)).2
    linarith

/-! ### Another sense of near -/

/-- The step `T(x) = x - (x² - 2)` among the whole numbers. -/
def digitStep (x : ℤ) : ℤ := x - (x ^ 2 - 2)

/-- The walk goes from `4` to `-10` and `-108`. Both have the remainder `39` modulo `49`, and so has
every later place. Indeed `39² - 2 = 31 · 49`. -/
theorem one_more_digit :
    digitStep 4 = -10 ∧ digitStep (-10) = -108 ∧
    (∀ r : ℤ, (0 ≤ r ∧ r ≤ 48 ∧ r ≡ -10 [ZMOD 49]) ↔ r = 39) ∧
    (∀ r : ℤ, (0 ≤ r ∧ r ≤ 48 ∧ r ≡ -108 [ZMOD 49]) ↔ r = 39) ∧
    (-10 : ℤ) + 49 = 39 ∧ (-108 : ℤ) + 147 = 39 ∧ (147 : ℤ) = 3 * 49 ∧
    (∀ n : ℕ, 1 ≤ n → digitStep^[n] 4 ≡ 39 [ZMOD 49]) ∧
    (39 : ℤ) ^ 2 - 2 = 1519 ∧ (1519 : ℤ) = 31 * 49 := by
  refine ⟨by decide, by decide, fun r => ?_, fun r => ?_, by norm_num, by norm_num, by norm_num,
    fun n hn => ?_, by norm_num, by norm_num⟩
  · unfold Int.ModEq; omega
  · unfold Int.ModEq; omega
  · induction n, hn using Nat.le_induction with
    | base => decide
    | succ n _ ih =>
      rw [Function.iterate_succ_apply']
      exact (ih.sub ((ih.pow 2).sub_right 2)).trans (by decide)

/-- No: after `1000` steps that can be divided by `49`, the difference from the start can be divided
by `49`. The same holds for every number `d` in the place of `49`, for instance each power of `7`,
and for every number of steps. -/
theorem do_errors_add :
    (¬ ∃ w : ℕ → ℤ, (∀ i < 1000, 49 ∣ w (i + 1) - w i) ∧ ¬ 49 ∣ w 1000 - w 0) ∧
    ∀ (d : ℤ) (w : ℕ → ℤ) (n : ℕ), (∀ i < n, d ∣ w (i + 1) - w i) → d ∣ w n - w 0 := by
  have key (d : ℤ) (w : ℕ → ℤ) (n : ℕ) (h : ∀ i < n, d ∣ w (i + 1) - w i) : d ∣ w n - w 0 := by
    rw [← Finset.sum_range_sub]
    exact Finset.dvd_sum fun i hi => h i (Finset.mem_range.1 hi)
  exact ⟨fun ⟨w, h, hn⟩ => hn (key 49 w 1000 h), key⟩

/-! ### Made of itself -/

/-- A bounded continuous function on the real line. -/
def Tame (f : ℝ → ℝ) : Prop := Continuous f ∧ ∃ C, ∀ x, |f x| ≤ C

/-- If two bounded continuous functions differ by at most `D`, the right sides `R f` and `R g`
differ by at most `q D`. -/
def Factor (R : (ℝ → ℝ) → ℝ → ℝ) (q : ℝ) : Prop :=
  ∀ f g, Tame f → Tame g → ∀ D, (∀ x, |f x - g x| ≤ D) → ∀ x, |R f x - R g x| ≤ q * D

/-- The argument: the space of the bounded continuous functions is complete, so a right side with a
factor below `1` determines exactly one of them. -/
theorem exactly_one {R : (ℝ → ℝ) → ℝ → ℝ} {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (hR : ∀ f, Tame f → Tame (R f)) (h : Factor R q) :
    ∃! f : ℝ → ℝ, Tame f ∧ ∀ x, f x = R f x := by
  have tame (f : BoundedContinuousFunction ℝ ℝ) : Tame f := ⟨f.continuous, ‖f‖, f.norm_coe_le_norm⟩
  let F (f : ℝ → ℝ) (hf : Tame f) : BoundedContinuousFunction ℝ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup f hf.1 hf.2.choose hf.2.choose_spec
  let T (f : BoundedContinuousFunction ℝ ℝ) := F (R f) (hR f (tame f))
  have hT : ContractingWith ⟨q, hq⟩ T := by
    refine ⟨by exact_mod_cast hq1, LipschitzWith.of_dist_le_mul fun f g => ?_⟩
    refine (BoundedContinuousFunction.dist_le (mul_nonneg hq dist_nonneg)).2 fun x => ?_
    exact h f g (tame f) (tame g) _ (fun x => BoundedContinuousFunction.dist_coe_le_dist x) x
  refine ⟨⇑(ContractingWith.fixedPoint T hT), ⟨tame _, fun x => ?_⟩, fun f hf => ?_⟩
  · exact (DFunLike.congr_fun hT.fixedPoint_isFixedPt x).symm
  · have : Function.IsFixedPt T (F f hf.1) := by
      ext x
      exact (hf.2 x).symm
    exact congrArg (fun g : BoundedContinuousFunction ℝ ℝ => (g : ℝ → ℝ)) (hT.fixedPoint_unique this)

/-- The distance from `x` to the nearest whole number. -/
noncomputable def tent (x : ℝ) : ℝ := |x - round x|

theorem tent_le (x : ℝ) (z : ℤ) : tent x ≤ |x - z| := round_le x z

theorem continuous_tent : Continuous tent := by
  refine (LipschitzWith.of_le_add (f := tent) fun x y => ?_).continuous
  rw [Real.dist_eq]
  have := abs_add_le (x - y) (y - round y)
  rw [sub_add_sub_cancel] at this
  exact (tent_le x (round y)).trans (this.trans (by rw [tent]; linarith))

theorem tent_add_int (x : ℝ) (n : ℤ) : tent (x + n) = tent x := by
  rw [tent, tent, round_add_intCast]; push_cast; congr 1; ring

/-- Every function with the two properties has the values `1/2` at `1/2` and `2/3` at `1/3` (and at
`2/3`), and there is a continuous function with these properties. -/
theorem height_of_the_mountain :
    (∀ x, (∀ z : ℤ, tent x ≤ |x - z|) ∧ ∃ z : ℤ, tent x = |x - z|) ∧
    (∀ f : ℝ → ℝ, Continuous f → (∀ x, f (x + 1) = f x) → (∀ x, f x = tent x + 1 / 2 * f (2 * x)) →
      f 0 = 0 ∧ f (1 / 2) = 1 / 2 ∧ f (1 / 3) = 2 / 3 ∧ f (2 / 3) = 2 / 3) ∧
    ∃ f : ℝ → ℝ, Continuous f ∧ (∀ x, f (x + 1) = f x) ∧ ∀ x, f x = tent x + 1 / 2 * f (2 * x) := by
  refine ⟨fun x => ⟨tent_le x, _, rfl⟩, fun f _ hp he => ?_, ?_⟩
  · have r0 : round (0 : ℝ) = 0 := round_zero
    have t0 : tent 0 = 0 := by simp [tent]
    have t2 : tent (1 / 2) = 1 / 2 := by
      have : round (1 / 2 : ℝ) = 1 := by rw [round_eq]; norm_num
      rw [tent, this]; norm_num [abs_of_neg]
    have t3 : tent (1 / 3) = 1 / 3 := by
      have : round (1 / 3 : ℝ) = 0 := by rw [round_eq, Int.floor_eq_zero_iff]; norm_num
      rw [tent, this]; norm_num
    have t4 : tent (2 / 3) = 1 / 3 := by
      have : round (2 / 3 : ℝ) = 1 := by rw [round_eq, Int.floor_eq_iff]; norm_num
      rw [tent, this]; norm_num [abs_of_neg]
    have h0 := he 0
    have h1 := hp 0
    have h2 := he (1 / 2)
    have h3 := he (1 / 3)
    have h4 := he (2 / 3)
    have h5 := hp (1 / 3)
    norm_num at h0 h1 h2 h3 h4 h5
    norm_num at t2 t3 t4
    norm_num
    rw [t0] at h0
    rw [t2] at h2
    rw [t3] at h3
    rw [t4] at h4
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · have bd (x : ℝ) : |tent x| ≤ 1 / 2 := by
      rw [tent, abs_abs]; exact abs_sub_round x
    obtain ⟨f, ⟨⟨hc, C, hC⟩, he⟩, -⟩ := exactly_one (R := fun f x => tent x + 1 / 2 * f (2 * x))
      (q := 1 / 2) (by norm_num) (by norm_num)
      (fun f hf => ⟨continuous_tent.add (continuous_const.mul (hf.1.comp (by fun_prop))),
        1 / 2 + 1 / 2 * hf.2.choose, fun x => by
          have h1 := hf.2.choose_spec (2 * x)
          have h2 := bd x
          rw [abs_le] at h1 h2 ⊢
          constructor <;> linarith⟩)
      (fun f g _ _ D hD x => by
        have := hD (2 * x)
        rw [abs_le] at this ⊢
        constructor <;> linarith)
    -- `f(x + n) - f(x)` is at most `2C`, and so at most `C`, and so at most `C/2`, …
    have key (k : ℕ) : ∀ (x : ℝ) (n : ℤ), |f (x + n) - f x| ≤ (1 / 2) ^ k * (2 * C) := by
      induction k with
      | zero =>
        intro x n
        have h1 := hC (x + n)
        have h2 := hC x
        rw [abs_le] at h1 h2 ⊢
        constructor <;> linarith
      | succ k ih =>
        intro x n
        have h1 := ih (2 * x) (2 * n)
        have h2 : 2 * (x + n) = 2 * x + ((2 * n : ℤ) : ℝ) := by push_cast; ring
        rw [he (x + n), he x, tent_add_int, h2, pow_succ]
        rw [abs_le] at h1 ⊢
        constructor <;> linarith
    refine ⟨f, hc, fun x => ?_, he⟩
    have lim : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k * (2 * C)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).mul_const (2 * C)
    have := ge_of_tendsto' lim fun k => key k x 1
    rw [Int.cast_one] at this
    exact sub_eq_zero.1 (abs_nonpos_iff.1 this)

/-- The first and the third right side have the factors `1/2` and `1/3`, so exactly one bounded
continuous function solves the equation. The second right side has the factor `1` and none below `1`;
`(1/2) cos x` is a solution, and with each solution `f` also `f + 1` is one. The first part is the
sentence with which the question begins. -/
theorem which_is_determined :
    -- a step with one factor below `1` leaves exactly one bounded continuous function alone
    (∀ (R : (ℝ → ℝ) → ℝ → ℝ) (q : ℝ), 0 ≤ q → q < 1 → (∀ f, Tame f → Tame (R f)) → Factor R q →
      ∃! f : ℝ → ℝ, Tame f ∧ ∀ x, f x = R f x) ∧
    -- the first equation
    (Factor (fun f x => Real.cos x + 1 / 2 * f (3 * x)) (1 / 2) ∧
      ∃! f : ℝ → ℝ, Tame f ∧ ∀ x, f x = Real.cos x + 1 / 2 * f (3 * x)) ∧
    -- the second
    (Factor (fun f x => Real.cos x + f (x + Real.pi)) 1 ∧
      (∀ q < 1, ¬ Factor (fun f x => Real.cos x + f (x + Real.pi)) q) ∧
      (Tame (fun x => 1 / 2 * Real.cos x) ∧
        ∀ x, 1 / 2 * Real.cos x = Real.cos x + 1 / 2 * Real.cos (x + Real.pi)) ∧
      (∀ f : ℝ → ℝ, (Tame f ∧ ∀ x, f x = Real.cos x + f (x + Real.pi)) →
        Tame (fun x => f x + 1) ∧ ∀ x, f x + 1 = Real.cos x + (f (x + Real.pi) + 1)) ∧
      ¬ ∃! f : ℝ → ℝ, Tame f ∧ ∀ x, f x = Real.cos x + f (x + Real.pi)) ∧
    -- the third
    (Factor (fun f x => 1 + 1 / 3 * Real.sin (f (x ^ 2))) (1 / 3) ∧
      ∃! f : ℝ → ℝ, Tame f ∧ ∀ x, f x = 1 + 1 / 3 * Real.sin (f (x ^ 2))) ∧
    ∀ u v : ℝ, |Real.sin u - Real.sin v| ≤ |u - v| := by
  have hs (u v : ℝ) : |Real.sin u - Real.sin v| ≤ |u - v| :=
    Real.abs_sin_sub_sin_le u v
  have F1 : Factor (fun f x => Real.cos x + 1 / 2 * f (3 * x)) (1 / 2) := fun f g _ _ D hD x => by
    have := hD (3 * x)
    rw [abs_le] at this ⊢
    constructor <;> linarith
  have F3 : Factor (fun f x => 1 + 1 / 3 * Real.sin (f (x ^ 2))) (1 / 3) := fun f g _ _ D hD x => by
    have := (hs (f (x ^ 2)) (g (x ^ 2))).trans (hD (x ^ 2))
    rw [abs_le] at this ⊢
    constructor <;> linarith
  have add (f : ℝ → ℝ) (hf : Tame f ∧ ∀ x, f x = Real.cos x + f (x + Real.pi)) :
      Tame (fun x => f x + 1) ∧ ∀ x, f x + 1 = Real.cos x + (f (x + Real.pi) + 1) := by
    obtain ⟨⟨hc, C, hC⟩, he⟩ := hf
    refine ⟨⟨hc.add continuous_const, C + 1, fun x => ?_⟩, fun x => by linarith [he x]⟩
    have := hC x
    rw [abs_le] at this ⊢
    constructor <;> linarith
  refine ⟨fun R q hq hq1 hR h => exactly_one hq hq1 hR h,
    ⟨F1, exactly_one (by norm_num) (by norm_num) (fun f hf => ?_) F1⟩,
    ⟨fun f g _ _ D hD x => ?_, fun q hq h => ?_, ?_, add, ?_⟩,
    ⟨F3, exactly_one (by norm_num) (by norm_num) (fun f hf => ?_) F3⟩, hs⟩
  · obtain ⟨hc, C, hC⟩ := hf
    refine ⟨by fun_prop, 1 + 1 / 2 * C, fun x => ?_⟩
    have h1 := hC (3 * x)
    have h2 := Real.abs_cos_le_one x
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith
  · simpa using hD (x + Real.pi)
  · have := h (fun _ => 1) (fun _ => 0) ⟨continuous_const, 1, by simp⟩ ⟨continuous_const, 0, by simp⟩
      1 (by simp) 0
    simp at this
    linarith
  · refine ⟨⟨by fun_prop, 1, fun x => ?_⟩, fun x => ?_⟩
    · have := Real.abs_cos_le_one x
      rw [abs_le] at this ⊢
      constructor <;> linarith
    · simp only [Real.cos_add_pi]; ring
  · rintro ⟨f, hf, hu⟩
    have := congrFun (hu _ (add f hf)) 0
    simp at this
  · obtain ⟨hc, C, hC⟩ := hf
    refine ⟨by fun_prop, 2, fun x => ?_⟩
    have h2 := Real.abs_sin_le_one (f (x ^ 2))
    rw [abs_le] at h2 ⊢
    constructor <;> linarith

end Arche.Drills.Items.OneProof
