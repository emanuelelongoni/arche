import Arche.Lessons.Control.Poles
import Mathlib.Analysis.InnerProductSpace.PiL2
/-! # Observing a state through its output (`ana.control.observer.proof`) -/
open Matrix NormedSpace Polynomial Set MeasureTheory
open scoped Topology Matrix.Norms.Operator
noncomputable section
namespace Arche.Lessons.Control.Observer
open Shared Gramian Kalman Decay
variable {n m r : ℕ}

/-- On `[0,T]` only the starting point `0` has the output `0`. -/
def Visible (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin r) (Fin n) ℝ) (T : ℝ) : Prop :=
  ∀ x₀ : V n, (∀ t ∈ Icc 0 T, C *ᵥ exp (t • A) *ᵥ x₀ = 0) → x₀ = 0

/-- The pair `(A,C)` is observable. -/
def Observable (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin r) (Fin n) ℝ) : Prop :=
  ∃ T : ℝ, 0 < T ∧ Visible A C T

/-- The Euclidean norm. -/
abbrev eu (x : V n) : ℝ := ‖WithLp.toLp 2 x‖

section
variable (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin r) (Fin n) ℝ)

/-- Step 1: for each `T > 0` the condition is that `(Aᵀ,Cᵀ)` is controllable. -/
lemma visible_iff {T : ℝ} (hT : 0 < T) : Visible A C T ↔ Controllable Aᵀ Cᵀ := by
  have out : ∀ (x : V n) s, v Aᵀ Cᵀ T x s = C *ᵥ exp ((T - s) • A) *ᵥ x := fun x s => by
    simp only [v, transpose_transpose]
  have k := (kalman Aᵀ Cᵀ).2.out 1 3
  have k' : (∀ T : ℝ, 0 < T → ControllableIn Aᵀ Cᵀ T) ↔ (K Aᵀ Cᵀ).rank = n :=
    (kalman Aᵀ Cᵀ).2.out 2 3
  have c : Controllable Aᵀ Cᵀ ↔ ControllableIn Aᵀ Cᵀ T :=
    ⟨fun h => k'.mpr h T hT, fun h => k.mp ⟨T, hT, h⟩⟩
  rw [c, controllable_iff Aᵀ Cᵀ hT, ← Matrix.mulVec_injective_iff_isUnit]
  constructor
  · intro h x y hxy
    refine sub_eq_zero.mp (h (x - y) fun t ht => ?_)
    have z : W Aᵀ Cᵀ T *ᵥ (x - y) = 0 := by rw [mulVec_sub, sub_eq_zero]; exact hxy
    have := v_zero Aᵀ Cᵀ hT (y := x - y) (by rw [z, dotProduct_zero]) (T - t)
      ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
    rwa [out, sub_sub_cancel] at this
  · intro inj x hx
    refine inj ?_
    change W Aᵀ Cᵀ T *ᵥ x = W Aᵀ Cᵀ T *ᵥ 0
    -- `v_x = 0` on `[0,T]`, so `W x = 0`
    rw [mulVec_zero, ← L_v Aᵀ Cᵀ hT.le, L, intervalIntegral.integral_congr (g := fun _ => 0)]
    · simp
    · intro s hs
      rw [uIcc_of_le hT.le] at hs
      simp only [out, hx (T - s) ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩, mulVec_zero]

/-- Step 2: the characteristic polynomial of `A - LC` can be prescribed. -/
lemma prescribe (h : Observable A C) {p : ℝ[X]} (hp : p.Monic) (dp : p.natDegree = n) :
    ∃ L : Matrix (Fin n) (Fin r) ℝ, (A - L * C).charpoly = p := by
  obtain ⟨T, hT, vis⟩ := h
  obtain ⟨F, hF⟩ := (Poles.poles Aᵀ Cᵀ).1.mp ((visible_iff A C hT).mp vis) p hp dp
  refine ⟨-Fᵀ, ?_⟩
  rw [← hF, ← charpoly_transpose, transpose_sub, transpose_mul, transpose_neg, transpose_transpose,
    Matrix.mul_neg, sub_neg_eq_add]
end

/-- The decay in the Euclidean norm. -/
lemma decay_eu {M : Matrix (Fin n) (Fin n) ℝ} (h : Stable M) :
    ∃ c > 0, ∃ a > 0, ∀ t : ℝ, 0 ≤ t → ∀ x : V n,
      eu (exp (t • M) *ᵥ x) ≤ c * Real.exp (-a * t) * eu x := by
  obtain ⟨c, hc, a, ha, H⟩ := decay h
  have low : ∀ x : V n, ‖x‖ ≤ eu x := fun x => by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
    exact PiLp.norm_apply_le (WithLp.toLp 2 x) i
  have up : ∀ x : V n, eu x ≤ (Real.sqrt n + 1) * ‖x‖ := fun x => by
    rw [eu, EuclideanSpace.norm_eq]
    have : ∑ i, ‖(WithLp.toLp 2 x) i‖ ^ 2 ≤ n * ‖x‖ ^ 2 := by
      refine (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
        (norm_le_pi_norm x i) 2).trans_eq ?_
      simp
    refine (Real.sqrt_le_sqrt this).trans ?_
    rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  refine ⟨(Real.sqrt n + 1) * c, by positivity, a, ha, fun t ht x => (up _).trans ?_⟩
  rw [mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← mul_assoc]
  exact (H t ht x).trans (mul_le_mul_of_nonneg_left (low x) (by positivity))

/-- `x` is a solution on `[0,∞)` of `x' = Ax + g`, as an integral equation. -/
def Solves (A : Matrix (Fin n) (Fin n) ℝ) (g x : ℝ → V n) : Prop :=
  ContinuousOn x (Ici 0) ∧ ∀ t, 0 ≤ t → x t = x 0 + ∫ s in (0:ℝ)..t, (A *ᵥ x s + g s)

lemma cont_mulVec {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℝ) {y : ℝ → V l} {S : Set ℝ}
    (h : ContinuousOn y S) : ContinuousOn (fun t => M *ᵥ y t) S :=
  (LinearMap.toContinuousLinearMap M.mulVecLin).continuous.comp_continuousOn h

lemma Solves.prim {A : Matrix (Fin n) (Fin n) ℝ} {g x : ℝ → V n} (h : Solves A g x) {T : ℝ}
    (hT : 0 ≤ T) (hg : IntervalIntegrable g volume 0 T) : VPrim T x (fun t => A *ᵥ x t + g t) := by
  refine (vprim_iff hT ?_).mpr fun t ht => h.2 t ht.1
  refine ContinuousOn.intervalIntegrable ?_ |>.add hg
  rw [uIcc_of_le hT]
  exact cont_mulVec A (h.1.mono Icc_subset_Ici_self)

/-- The error `x - x̂` satisfies `e' = (A - LC)e`. -/
lemma error (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin r) (Fin n) ℝ) (L : Matrix (Fin n) (Fin r) ℝ) {u : ℝ → V m} {x xh : ℝ → V n}
    (hu : ∀ T, IsControl T u) (hx : Solves A (fun t => B *ᵥ u t) x)
    (hxh : Solves A (fun t => B *ᵥ u t + L *ᵥ (C *ᵥ x t - C *ᵥ xh t)) xh) {T : ℝ} (hT : 0 ≤ T) :
    VPrim T (fun t => x t - xh t) (fun t => (A - L * C) *ᵥ (x t - xh t)) := by
  have iB : IntervalIntegrable (fun t => B *ᵥ u t) volume 0 T := ((hu T).mulVec B).int hT
  have cx := hx.1.mono (Icc_subset_Ici_self : Icc 0 T ⊆ _)
  have ch := hxh.1.mono (Icc_subset_Ici_self : Icc 0 T ⊆ _)
  have iL : IntervalIntegrable (fun t => L *ᵥ (C *ᵥ x t - C *ᵥ xh t)) volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hT]
    exact cont_mulVec L ((cont_mulVec C cx).sub (cont_mulVec C ch))
  have p := hx.prim hT iB
  have q := hxh.prim hT (iB.add iL)
  intro i
  convert (p i).add ((q i).const_mul (-1)) using 1
  · funext t
    change x t i - xh t i = _
    ring
  · funext t
    have e : (A - L * C) *ᵥ (x t - xh t) = (A *ᵥ x t + B *ᵥ u t) -
        (A *ᵥ xh t + (B *ᵥ u t + L *ᵥ (C *ᵥ x t - C *ᵥ xh t))) := by
      rw [sub_mulVec, mulVec_sub, ← mulVec_mulVec, mulVec_sub C]; abel
    refine (congrFun e i).trans ?_
    rw [Pi.sub_apply]; ring

/-- The matrix of the system for `(x, x̂)` with the control `u = F x̂`. -/
def joint (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin r) (Fin n) ℝ) (L : Matrix (Fin n) (Fin r) ℝ) (F : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  fromBlocks A (B * F) (L * C) (A + B * F - L * C)

/-- Step 3: in the coordinates `x` and `x - x̂` the matrix is a block triangle. -/
lemma joint_charpoly (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin r) (Fin n) ℝ) (L : Matrix (Fin n) (Fin r) ℝ) (F : Matrix (Fin m) (Fin n) ℝ) :
    (joint A B C L F).charpoly = (A + B * F).charpoly * (A - L * C).charpoly := by
  let S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := fromBlocks 1 0 1 (-1)
  have SS : S * S = 1 := by
    simp only [S, fromBlocks_multiply]
    rw [← fromBlocks_one]
    congr 1 <;> simp
  let U : (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)ˣ := ⟨S, S, SS, SS⟩
  have tri : S * joint A B C L F * S = fromBlocks (A + B * F) (-(B * F)) 0 (A - L * C) := by
    simp only [S, joint, fromBlocks_multiply]
    congr 1 <;> simp <;> abel
  have := charpoly_units_conj U (joint A B C L F)
  rw [← this, show (U : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) = S from rfl,
    inv_eq_right_inv SS, tri, charpoly_fromBlocks_zero₂₁]

/-- `ana.control.observer.proof`, parts (a), (b) and (c). In (b) the constants are chosen for the
matrix `M = A - LC` before everything else. -/
theorem observer (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin r) (Fin n) ℝ) :
    ((Observable A C ↔ Controllable Aᵀ Cᵀ) ∧ (Observable A C → ∀ T : ℝ, 0 < T → Visible A C T)) ∧
    (Observable A C → ∀ p : ℝ[X], p.Monic → p.natDegree = n →
      ∃ L : Matrix (Fin n) (Fin r) ℝ, (A - L * C).charpoly = p) ∧
    (∀ M : Matrix (Fin n) (Fin n) ℝ, Stable M → ∃ c > 0, ∃ a > 0,
      ∀ (r m : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
        (C : Matrix (Fin r) (Fin n) ℝ) (L : Matrix (Fin n) (Fin r) ℝ), A - L * C = M →
        ∀ (u : ℝ → V m) (x xh : ℝ → V n), (∀ T, IsControl T u) →
          Solves A (fun t => B *ᵥ u t) x →
          Solves A (fun t => B *ᵥ u t + L *ᵥ (C *ᵥ x t - C *ᵥ xh t)) xh →
          ∀ t, 0 ≤ t → eu (x t - xh t) ≤ c * Real.exp (-a * t) * eu (x 0 - xh 0)) ∧
    (∀ (m : ℕ) (B : Matrix (Fin n) (Fin m) ℝ) (L : Matrix (Fin n) (Fin r) ℝ)
        (F : Matrix (Fin m) (Fin n) ℝ),
      (∀ x xh : ℝ → V n,
        (∀ t, 0 ≤ t → HasDerivWithinAt x (A *ᵥ x t + B *ᵥ (F *ᵥ xh t)) (Ici 0) t) →
        (∀ t, 0 ≤ t → HasDerivWithinAt xh
          (A *ᵥ xh t + B *ᵥ (F *ᵥ xh t) + L *ᵥ (C *ᵥ x t - C *ᵥ xh t)) (Ici 0) t) →
        ∀ t, 0 ≤ t → HasDerivWithinAt (fun t => Sum.elim (x t) (xh t))
          (joint A B C L F *ᵥ Sum.elim (x t) (xh t)) (Ici 0) t) ∧
      (joint A B C L F).charpoly = (A + B * F).charpoly * (A - L * C).charpoly) := by
  have a : Observable A C ↔ Controllable Aᵀ Cᵀ :=
    ⟨fun ⟨T, hT, h⟩ => (visible_iff A C hT).mp h, fun h => ⟨1, one_pos, (visible_iff A C one_pos).mpr h⟩⟩
  refine ⟨⟨a, fun h T hT => (visible_iff A C hT).mpr (a.mp h)⟩,
    fun h p hp dp => prescribe A C h hp dp, ?_, ?_⟩
  · intro M hM
    obtain ⟨c, hc, al, hal, H⟩ := decay_eu hM
    refine ⟨c, hc, al, hal, fun r m A B C L e u x xh hu hx hxh t ht => ?_⟩
    have := free M ht (e ▸ error A B C L hu hx hxh ht) t (right_mem_Icc.mpr ht)
    exact this ▸ H t ht _
  · refine fun m B L F => ⟨fun x xh hx hxh t ht => ?_, joint_charpoly A B C L F⟩
    have e : joint A B C L F *ᵥ Sum.elim (x t) (xh t) = Sum.elim (A *ᵥ x t + B *ᵥ (F *ᵥ xh t))
        (A *ᵥ xh t + B *ᵥ (F *ᵥ xh t) + L *ᵥ (C *ᵥ x t - C *ᵥ xh t)) := by
      rw [joint, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, sub_mulVec, add_mulVec,
        mulVec_sub, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
      congr 1
      abel
    rw [e]
    refine hasDerivWithinAt_pi.mpr fun i => ?_
    rcases i with i | i
    · exact hasDerivWithinAt_pi.mp (hx t ht) i
    · exact hasDerivWithinAt_pi.mp (hxh t ht) i

end Arche.Lessons.Control.Observer
