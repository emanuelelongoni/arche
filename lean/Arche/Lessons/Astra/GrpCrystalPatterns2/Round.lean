import Arche.Lessons.Astra.GrpCrystalPatterns2.RoundStart
import Arche.Lessons.Astra.GrpCrystalPatterns2.RoundThreshold

/-! A finite integral matrix group preserves a form whose unit lattice vectors span. -/

namespace Arche.Lessons.Astra.GrpCrystalPatterns2.Round

open Shared RoundBase RoundStart RoundSqueeze RoundThreshold Module Matrix
open scoped Classical Topology

noncomputable section

/-- Choose the largest attainable dimension of the span of shortest vectors.
If the span is proper, squeezing gives a strictly larger one. -/
theorem round {n : ℕ} (hn : 1 ≤ n) (G : Subgroup (IntGL n)) (hf : Finite G) :
    ∃ T : OrthCoords n, RoundForm G T := by
  let dims := {k : ℕ | ∃ T : OrthCoords n, Invariant G T ∧ Lower T ∧
    finrank ℝ (unitSpan T) = k}
  have hfin : dims.Finite := by
    refine (Set.finite_Iic (finrank ℝ (Vec n))).subset ?_
    rintro _ ⟨T, _, _, rfl⟩
    exact (unitSpan T).finrank_le
  obtain ⟨A, hA, hl, _⟩ := normalized hn G hf
  obtain ⟨k, hk, hm⟩ := hfin.isCompact.exists_isGreatest ⟨_, A, hA, hl, rfl⟩
  obtain ⟨T, hi, hT, rfl⟩ := hk
  refine ⟨T, hi, hT, ?_⟩
  change unitSpan T = ⊤
  by_contra hp
  obtain ⟨U, hu, hlu, hlt⟩ := improve hn hi hT hp
  exact (Submodule.finrank_lt_finrank_of_lt hlt).not_ge (hm ⟨U, hu, hlu, rfl⟩)

def signs : Subgroup (IntGL 2) :=
  (Matrix.GeneralLinearGroup.diagonal : (Fin 2 → ℤˣ) →* IntGL 2).range

def rectangle (c : ℝ) (x : Vec 2) : ℝ := x 0 ^ 2 + c * x 1 ^ 2

private theorem card_signs : Nat.card signs = 4 := by
  let e : (Fin 2 → ℤˣ) ≃* signs :=
    MonoidHom.ofInjective Matrix.GeneralLinearGroup.diagonal_injective
  rw [← Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, Fintype.card_fun]
  norm_num

private theorem signs_preserve (c : ℝ) (g : IntGL 2) (hg : g ∈ signs) (x : Vec 2) :
    rectangle c (linAct g x) = rectangle c x := by
  obtain ⟨u, rfl⟩ := hg
  have he : realMat (GeneralLinearGroup.diagonal u) =
      Matrix.diagonal (fun i => ((u i : ℤ) : ℝ)) := by
    ext i j
    by_cases h : i = j <;> simp [realMat, h]
  have hs (i : Fin 2) : (linAct (GeneralLinearGroup.diagonal u) x i) ^ 2 = x i ^ 2 := by
    rw [linAct, he, Matrix.mulVec_diagonal, mul_pow]
    rcases Int.units_eq_one_or (u i) with h | h <;> simp [h]
  rw [rectangle, rectangle, hs, hs]

private theorem rectangle_coords {c : ℝ} (hc : 0 < c) :
    ∃ T : OrthCoords 2, ∀ x, sqLen T x = rectangle c x := by
  let f (i : Fin 2) : ℝ ≃ₗ[ℝ] ℝ :=
    if i = 0 then LinearEquiv.refl ℝ ℝ
    else LinearEquiv.smulOfNeZero ℝ ℝ (Real.sqrt c) (Real.sqrt_pos.mpr hc).ne'
  let A : Vec 2 ≃ₗ[ℝ] Vec 2 := LinearEquiv.piCongrRight f
  let T := A.trans (WithLp.linearEquiv 2 ℝ (Vec 2)).symm
  refine ⟨T, fun x => ?_⟩
  rw [sqLen, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  change ‖f 0 (x 0)‖ ^ 2 + ‖f 1 (x 1)‖ ^ 2 = rectangle c x
  simp [f, rectangle, Real.norm_eq_abs, mul_pow, Real.sq_sqrt hc.le]

private theorem integer_square {x : ℤ} (hx : x ≠ 0) : 1 ≤ (x : ℝ) ^ 2 := by
  have hp : (0 : ℤ) < x ^ 2 := sq_pos_of_ne_zero hx
  exact_mod_cast (show (1 : ℤ) ≤ x ^ 2 by omega)

private theorem rect_lower {c : ℝ} (hc : 1 ≤ c) (z : ZVec 2) (hz : z ≠ 0) :
    1 ≤ rectangle c (embedZ z) := by
  simp only [rectangle, embedZ]
  by_cases h : z 0 = 0
  · have hn : z 1 ≠ 0 := by
      intro h1
      apply hz
      ext i
      fin_cases i <;> simp [h, h1]
    exact (one_le_mul_of_one_le_of_one_le hc (integer_square hn)).trans
      (le_add_of_nonneg_left (sq_nonneg _))
  · exact (integer_square h).trans (le_add_of_nonneg_right
      (mul_nonneg (zero_le_one.trans hc) (sq_nonneg _)))

private theorem rect_four (z : ZVec 2) :
    rectangle 4 (embedZ z) = 1 ↔ z = ![1, 0] ∨ z = ![-1, 0] := by
  constructor
  · intro h
    simp only [rectangle, embedZ] at h
    have hz : z 1 = 0 := by
      by_contra hn
      linarith [integer_square hn, sq_nonneg ((z 0 : ℤ) : ℝ)]
    have he : (z 0 : ℝ) ^ 2 = 1 := by simpa [hz] using h
    have h0 : z 0 = 1 ∨ z 0 = -1 := by exact_mod_cast sq_eq_one_iff.mp he
    rcases h0 with hp | hm
    · left
      ext i
      fin_cases i <;> simp [hp, hz]
    · right
      ext i
      fin_cases i <;> simp [hm, hz]
  · rintro (rfl | rfl) <;> norm_num [rectangle, embedZ]

private theorem rect_one :
    ∃ T : OrthCoords 2, (∀ x, sqLen T x = rectangle 1 x) ∧ RoundForm signs T := by
  obtain ⟨T, ht⟩ := rectangle_coords (show (0 : ℝ) < 1 by norm_num)
  refine ⟨T, ht, ?_, ?_, ?_⟩
  · intro g hg x
    rw [ht, ht, signs_preserve 1 g hg]
  · intro z hz
    rw [ht]
    exact rect_lower le_rfl z hz
  · apply eq_top_iff.mpr
    rw [← (Pi.basisFun ℝ (Fin 2)).span_eq]
    refine Submodule.span_mono ?_
    rintro _ ⟨i, rfl⟩
    refine ⟨⟨Pi.single i (1 : ℤ), ?_⟩, ?_⟩
    · ext j
      simp [Pi.basisFun_apply, Pi.single_apply, embedZ]
    · rw [ht, Pi.basisFun_apply]
      fin_cases i <;> norm_num [rectangle, Pi.single_apply]

/-- The second coordinate vector witnesses failure of the lower bound even
if the quadratic expression is extended to nonpositive coefficients. -/
theorem below_one (c : ℝ) (hc : c < 1) :
    ∃ z : ZVec 2, z ≠ 0 ∧ rectangle c (embedZ z) < 1 := by
  refine ⟨![0, 1], ?_, ?_⟩
  · intro he
    simpa using congrFun he 1
  · simpa [rectangle, embedZ] using hc

/-- The four diagonal sign matrices preserve `x² + c y²`. For `c = 4` the
shortest vectors lie on the first axis. For `c = 1` both axes occur. -/
theorem diagonal_example :
    Nat.card signs = 4 ∧
    (∀ c : ℝ, 0 < c →
      (∃ T : OrthCoords 2, ∀ x, sqLen T x = rectangle c x) ∧
      ∀ g ∈ signs, ∀ x, rectangle c (linAct g x) = rectangle c x) ∧
    (∀ z : ZVec 2, z ≠ 0 → 1 ≤ rectangle 4 (embedZ z)) ∧
    (∀ z : ZVec 2, rectangle 4 (embedZ z) = 1 ↔ z = ![1, 0] ∨ z = ![-1, 0]) ∧
    (∃ T : OrthCoords 2, (∀ x, sqLen T x = rectangle 1 x) ∧ RoundForm signs T) ∧
    (∀ c : ℝ, 0 < c → c < 1 → ∃ z : ZVec 2, z ≠ 0 ∧ rectangle c (embedZ z) < 1) := by
  exact ⟨card_signs, fun c hc => ⟨rectangle_coords hc, signs_preserve c⟩,
    rect_lower (by norm_num), rect_four, rect_one, fun c _ => below_one c⟩

end

end Arche.Lessons.Astra.GrpCrystalPatterns2.Round
