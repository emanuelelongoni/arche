import Arche.Lessons.Wavelets.Frames

open scoped InnerProductSpace RealInnerProductSpace

namespace Arche.Lessons.Wavelets.ThreeVectors

noncomputable section

abbrev Plane := EuclideanSpace ℝ (Fin 2)

variable {e : Fin 3 → Plane}

/-- Step 1: the inner product of two of the vectors is `-1/2`. -/
lemma cross {u v w : Plane} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (h : u + v + w = 0) :
    ⟪u, v⟫ = -1/2 := by
  have e : w = -(u + v) := (neg_eq_of_add_eq_zero_right h).symm
  have n := norm_add_sq_real u v
  rw [← norm_neg (u + v), ← e, hu, hv, hw] at n
  linarith

/-- Two unit vectors with the inner product `-1/2` are linearly independent. -/
lemma independent {u v : Plane} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : ⟪u, v⟫ = -1/2) {s t : ℝ}
    (z : s • u + t • v = 0) : s = 0 ∧ t = 0 := by
  have h1 := congrArg (fun q => ⟪u, q⟫) z
  have h2 := congrArg (fun q => ⟪v, q⟫) z
  simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hu, hv, h,
    real_inner_comm u v, inner_zero_right] at h1 h2
  constructor <;> linarith

lemma pairs (h1 : ∀ i, ‖e i‖ = 1) (h0 : e 0 + e 1 + e 2 = 0) :
    ⟪e 0, e 1⟫ = -1/2 ∧ ⟪e 0, e 2⟫ = -1/2 ∧ ⟪e 1, e 2⟫ = -1/2 :=
  ⟨cross (h1 0) (h1 1) (h1 2) h0,
    cross (h1 0) (h1 2) (h1 1) (by rw [← h0]; abel),
    cross (h1 1) (h1 2) (h1 0) (by rw [← h0]; abel)⟩

/-- Step 1. The frame operator is `3/2`: check it on `e₁` and `e₂`, which span the plane. -/
lemma operator (h1 : ∀ i, ‖e i‖ = 1) (h0 : e 0 + e 1 + e 2 = 0) (x : Plane) :
    ∑ i, ⟪x, e i⟫ • e i = (3/2 : ℝ) • x := by
  obtain ⟨a, b, c⟩ := pairs h1 h0
  have e2 : e 2 = -(e 0 + e 1) := (neg_eq_of_add_eq_zero_right h0).symm
  have li : LinearIndependent ℝ ![e 0, e 1] := by
    rw [LinearIndependent.pair_iff]
    exact fun s t z => independent (h1 0) (h1 1) a z
  have sp : Submodule.span ℝ (Set.range ![e 0, e 1]) = ⊤ :=
    li.span_eq_top_of_card_eq_finrank (by simp)
  have hx : x ∈ Submodule.span ℝ (Set.range ![e 0, e 1]) := by rw [sp]; trivial
  rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    Set.singleton_union, Submodule.mem_span_pair] at hx
  obtain ⟨s, t, rfl⟩ := hx
  have q0 : ∑ i, ⟪e 0, e i⟫ • e i = (3/2 : ℝ) • e 0 := by
    rw [Fin.sum_univ_three, a, b, real_inner_self_eq_norm_sq, h1, e2]
    module
  have q1 : ∑ i, ⟪e 1, e i⟫ • e i = (3/2 : ℝ) • e 1 := by
    rw [Fin.sum_univ_three, c, real_inner_comm, a, real_inner_self_eq_norm_sq, h1, e2]
    module
  calc ∑ i, ⟪s • e 0 + t • e 1, e i⟫ • e i
      = s • (∑ i, ⟪e 0, e i⟫ • e i) + t • ∑ i, ⟪e 1, e i⟫ • e i := by
        rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
        module
    _ = _ := by rw [q0, q1]; module

/-- Step 1. The product with `x`. -/
lemma energy (h1 : ∀ i, ‖e i‖ = 1) (h0 : e 0 + e 1 + e 2 = 0) (x : Plane) :
    ∑ i, ⟪x, e i⟫^2 = 3/2 * ‖x‖^2 := by
  have h := congrArg (fun q => ⟪x, q⟫) (operator h1 h0 x)
  simp only [inner_sum, inner_smul_right, real_inner_self_eq_norm_sq] at h
  rw [← h]
  exact Finset.sum_congr rfl fun i _ => sq _

lemma total (h0 : e 0 + e 1 + e 2 = 0) (x : Plane) : ∑ i, ⟪x, e i⟫ = 0 := by
  rw [← inner_sum, Fin.sum_univ_three, h0, inner_zero_right]

lemma frame (h1 : ∀ i, ‖e i‖ = 1) (h0 : e 0 + e 1 + e 2 = 0) :
    Frames.IsFrame ℝ e (3/2) (3/2) := by
  have k (x : Plane) : (∑' i, ‖⟪e i, x⟫‖^2) = 3/2 * ‖x‖^2 := by
    rw [tsum_fintype, ← energy h1 h0 x]
    exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs, real_inner_comm]
  exact ⟨by norm_num, le_rfl, fun x => (hasSum_fintype _).summable, fun x => (k x).ge,
    fun x => (k x).le⟩

/-- Step 2. All solutions. -/
lemma solutions (h1 : ∀ i, ‖e i‖ = 1) (h0 : e 0 + e 1 + e 2 = 0) (x : Plane) (a : Fin 3 → ℝ) :
    x = ∑ i, a i • e i ↔ ∃ c : ℝ, ∀ i, a i = 2/3 * ⟪x, e i⟫ + c := by
  have sol (c : ℝ) : ∑ i, (2/3 * ⟪x, e i⟫ + c) • e i = x := by
    have s : ∑ i, (2/3 * ⟪x, e i⟫ + c) • e i =
        (2/3 : ℝ) • (∑ i, ⟪x, e i⟫ • e i) + c • (e 0 + e 1 + e 2) := by
      simp only [Fin.sum_univ_three]; module
    rw [s, operator h1 h0, h0]; module
  constructor
  · intro hx
    have d := (sol 0).trans hx
    have e2 : e 2 = -(e 0 + e 1) := (neg_eq_of_add_eq_zero_right h0).symm
    let b : Fin 3 → ℝ := fun i => a i - (2/3 * ⟪x, e i⟫ + 0)
    have z : (b 0 - b 2) • e 0 + (b 1 - b 2) • e 1 = 0 := by
      have z' : ∑ i, b i • e i = 0 := by
        simp only [b, sub_smul, Finset.sum_sub_distrib]
        rw [← d, sub_self]
      rw [Fin.sum_univ_three, e2] at z'
      rw [← z']; module
    obtain ⟨p, q⟩ := independent (h1 0) (h1 1) (pairs h1 h0).1 z
    refine ⟨b 2, fun i => ?_⟩
    have p' : b 0 = b 2 := by linarith
    have q' : b 1 = b 2 := by linarith
    have : b i = b 2 := by fin_cases i <;> simp [p', q']
    rw [← this]; simp only [b]; ring
  · rintro ⟨c, hc⟩
    simp only [hc]
    exact (sol c).symm

/-- Step 2. The sum of the squares, from part (c) of the theorem on frames with the dual frame
`(2/3) e_i`. -/
lemma squares (h1 : ∀ i, ‖e i‖ = 1) (h0 : e 0 + e 1 + e 2 = 0) (x : Plane) (c : ℝ) :
    ∑ i, (2/3 * ⟪x, e i⟫ + c)^2 = ∑ i, 4/9 * ⟪x, e i⟫^2 + 3 * c^2 := by
  obtain ⟨S, ⟨hS, _, _, _⟩, d, hd, _, least⟩ := Frames.frames.1 e _ _ (frame h1 h0)
  have S_eq (y : Plane) : S y = (3/2 : ℝ) • y := by
    rw [← operator h1 h0 y]
    refine (hS y).unique ?_
    simp only [real_inner_comm y]
    exact hasSum_fintype _
  have d_eq (i : Fin 3) : d i = (2/3 : ℝ) • e i := by
    rw [← hd i, S_eq, smul_smul]; norm_num
  have hx := (solutions h1 h0 x (fun i => 2/3 * ⟪x, e i⟫ + c)).mpr ⟨c, fun _ => rfl⟩
  have l := (least x (fun i => 2/3 * ⟪x, e i⟫ + c) (hasSum_fintype _).summable
    (by
      have s := hasSum_fintype fun i => (2/3 * ⟪x, e i⟫ + c) • e i
      rwa [← hx] at s)).2
  simp only [tsum_fintype, d_eq, real_inner_comm x, real_inner_smul_right, add_sub_cancel_left,
    Real.norm_eq_abs, sq_abs] at l
  rw [l]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by ring
  · simp

/-- x.ana.wavelets.three-vectors.solution. The identity, all solutions, the least sum of squares,
and the recovery of `x` from two of the three numbers. -/
theorem threeVectors (h1 : ∀ i, ‖e i‖ = 1) (h0 : e 0 + e 1 + e 2 = 0) (x : Plane) :
    (∑ i, ⟪x, e i⟫^2 = 3/2 * ‖x‖^2) ∧
    (∀ a : Fin 3 → ℝ, x = ∑ i, a i • e i ↔ ∃ c : ℝ, ∀ i, a i = 2/3 * ⟪x, e i⟫ + c) ∧
    (∀ a : Fin 3 → ℝ, x = ∑ i, a i • e i →
      ∑ i, (2/3 * ⟪x, e i⟫)^2 ≤ ∑ i, a i^2 ∧
      (∑ i, a i^2 = ∑ i, (2/3 * ⟪x, e i⟫)^2 → ∀ i, a i = 2/3 * ⟪x, e i⟫)) ∧
    (∀ j, ⟪x, e j⟫ = -∑ i ∈ Finset.univ.erase j, ⟪x, e i⟫) ∧
    ∀ j, x = (2/3 : ℝ) • (∑ i ∈ Finset.univ.erase j, ⟪x, e i⟫ • e i +
      (-∑ i ∈ Finset.univ.erase j, ⟪x, e i⟫) • e j) := by
  have lost (j : Fin 3) : ⟪x, e j⟫ = -∑ i ∈ Finset.univ.erase j, ⟪x, e i⟫ := by
    have t := total h0 x
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)] at t
    linarith
  refine ⟨energy h1 h0 x, solutions h1 h0 x, fun a ha => ?_, lost, fun j => ?_⟩
  · obtain ⟨c, hc⟩ := (solutions h1 h0 x a).mp ha
    have s := squares h1 h0 x c
    have s0 := squares h1 h0 x 0
    simp only [← hc, add_zero] at s s0
    refine ⟨by rw [s, s0]; nlinarith [sq_nonneg c], fun h i => ?_⟩
    have : c = 0 := by
      rw [s, s0] at h
      have : c^2 = 0 := by linarith
      simpa using this
    rw [hc, this, add_zero]
  · rw [← lost, Finset.sum_erase_add _ _ (Finset.mem_univ j), operator h1 h0, smul_smul]
    norm_num

end
end Arche.Lessons.Wavelets.ThreeVectors
