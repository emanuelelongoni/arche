import Arche.Lessons.First.W5Operators.DualNorm
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false

namespace Arche.Developments.FreeRides.Claim6

/-!
Certificate for the claim `m6` of `dev.ana.operators.quotient.free-rides`, the exercise "One
equation".

`‖f‖` is the operator norm of Mathlib, the least factor of `f`. The plane has the Euclidean length
as `EuclideanSpace ℝ (Fin 2)`, the length `|a| + |b|` as `PiLp 1 _`, and the length `max(|a|, |b|)`
as `Fin 2 → ℝ`.
-/

open Arche.Lessons.First.W5Operators.DualNorm (norm_isLUB)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The subspace of the solutions of `f x = 0`. -/
def U (f : StrongDual ℝ V) : Submodule ℝ V := LinearMap.ker f.toLinearMap

theorem mem_U {f : StrongDual ℝ V} {x : V} : x ∈ U f ↔ f x = 0 := Iff.rfl

/-- No vector of the class of `x` is shorter than `|f x| / ‖f‖`. -/
theorem le_length {f : StrongDual ℝ V} (hf : f ≠ 0) (x : V) {u : V} (hu : u ∈ U f) :
    |f x| / ‖f‖ ≤ ‖x - u‖ := by
  rw [div_le_iff₀' (norm_pos_iff.2 hf)]
  have h := f.le_opNorm (x - u)
  rwa [map_sub, mem_U.1 hu, sub_zero, Real.norm_eq_abs] at h

/-- The vector `(f x / f y) y` lies in the class of `x`. -/
theorem sub_mem {f : StrongDual ℝ V} (x : V) {y : V} (hy : f y ≠ 0) :
    x - (f x / f y) • y ∈ U f := by
  rw [mem_U, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hy, sub_self]

theorem bddBelow (f : StrongDual ℝ V) (x : V) :
    BddBelow (Set.range fun u : U f => ‖x - u‖) :=
  ⟨0, by rintro _ ⟨u, rfl⟩; exact norm_nonneg _⟩

/-- The distance of `x` from the kernel is `|f x| / ‖f‖`. -/
theorem distance {f : StrongDual ℝ V} (hf : f ≠ 0) (x : V) :
    ⨅ u : U f, ‖x - u‖ = |f x| / ‖f‖ := by
  have pos : 0 < ‖f‖ := norm_pos_iff.2 hf
  refine le_antisymm ?_ (le_ciInf fun u => le_length hf x u.2)
  -- it is enough that `d ‖f‖ ≤ |f x|`, and `‖f‖` is the least upper bound of `|f y|`, `‖y‖ ≤ 1`
  set d := ⨅ u : U f, ‖x - u‖ with hd
  have d0 : 0 ≤ d := Real.iInf_nonneg fun _ => norm_nonneg _
  have key (y : V) (hy : ‖y‖ ≤ 1) : d * |f y| ≤ |f x| := by
    by_cases h0 : f y = 0
    · rw [h0, abs_zero, mul_zero]; exact abs_nonneg _
    have h : d ≤ ‖x - (x - (f x / f y) • y)‖ := ciInf_le (bddBelow f x) ⟨_, sub_mem x h0⟩
    rw [sub_sub_cancel, norm_smul, Real.norm_eq_abs, abs_div] at h
    rw [← le_div_iff₀ (abs_pos.2 h0)]
    exact h.trans (mul_le_of_le_one_right (by positivity) hy)
  rw [le_div_iff₀ pos]
  rcases d0.eq_or_lt with h | h
  · rw [← h, zero_mul]; exact abs_nonneg _
  · rw [← le_div_iff₀' h]
    refine (norm_isLUB f).2 ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [Real.norm_eq_abs, le_div_iff₀' h]
    exact key y hy

/-- If `f x ≠ 0`, the class of `x` has a shortest vector if and only if `f` reaches its norm at a
vector of length 1. -/
theorem reached {f : StrongDual ℝ V} (hf : f ≠ 0) {x : V} (hx : f x ≠ 0) :
    (∃ u ∈ U f, ‖x - u‖ = ⨅ u : U f, ‖x - u‖) ↔ ∃ y : V, ‖y‖ = 1 ∧ |f y| = ‖f‖ := by
  have pos : 0 < ‖f‖ := norm_pos_iff.2 hf
  have px : 0 < |f x| := abs_pos.2 hx
  rw [distance hf]
  constructor
  · rintro ⟨u, hu, h⟩
    have p : 0 < ‖x - u‖ := h ▸ div_pos px pos
    refine ⟨‖x - u‖⁻¹ • (x - u), ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ p.ne']
    · rw [map_smul, map_sub, mem_U.1 hu, sub_zero, smul_eq_mul, abs_mul, abs_inv, abs_norm, h]
      field_simp
  · rintro ⟨y, hy, h⟩
    have h0 : f y ≠ 0 := abs_pos.1 (h ▸ pos)
    refine ⟨_, sub_mem x h0, ?_⟩
    rw [sub_sub_cancel, norm_smul, Real.norm_eq_abs, abs_div, h, hy, mul_one]

/-! ## The three ways of walking -/

/-- A functional has the norm `M` if `M` is a factor and is reached at some `y ≠ 0`. -/
theorem norm_eq {f : StrongDual ℝ V} {M : ℝ} (hM : 0 ≤ M) (h : ∀ x, |f x| ≤ M * ‖x‖) (y : V)
    (hy : 0 < ‖y‖) (e : |f y| = M * ‖y‖) : ‖f‖ = M := by
  refine le_antisymm (f.opNorm_le_bound hM h) (le_of_mul_le_mul_right ?_ hy)
  rw [← e]
  exact f.le_opNorm y

/-- The functional `a - 2b` for the Euclidean length. -/
noncomputable def f₂ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
  EuclideanSpace.proj 0 - (2 : ℝ) • EuclideanSpace.proj 1

/-- The functional `a - 2b` for the length `|a| + |b|`. -/
noncomputable def f₁ : StrongDual ℝ (PiLp 1 fun _ : Fin 2 => ℝ) :=
  PiLp.proj 1 (fun _ : Fin 2 => ℝ) 0 - (2 : ℝ) • PiLp.proj 1 (fun _ : Fin 2 => ℝ) 1

/-- The functional `a - 2b` for the length `max(|a|, |b|)`. -/
noncomputable def f₀ : StrongDual ℝ (Fin 2 → ℝ) :=
  ContinuousLinearMap.proj 0 - (2 : ℝ) • ContinuousLinearMap.proj 1

theorem f₂_apply (p : EuclideanSpace ℝ (Fin 2)) : f₂ p = p 0 - 2 * p 1 := rfl
theorem f₁_apply (p : PiLp 1 fun _ : Fin 2 => ℝ) : f₁ p = p 0 - 2 * p 1 := rfl
theorem f₀_apply (p : Fin 2 → ℝ) : f₀ p = p 0 - 2 * p 1 := rfl

theorem length₂ (p : EuclideanSpace ℝ (Fin 2)) : ‖p‖ = √(p 0 ^ 2 + p 1 ^ 2) := by
  simp [EuclideanSpace.norm_eq]

theorem length₁ (p : PiLp 1 fun _ : Fin 2 => ℝ) : ‖p‖ = |p 0| + |p 1| := by
  simp [PiLp.norm_eq_of_L1]

theorem length₀ (p : Fin 2 → ℝ) : ‖p‖ = max |p 0| |p 1| := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_)
    (max_le (norm_le_pi_norm p 0) (norm_le_pi_norm p 1))
  fin_cases i
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem norm_f₂ : ‖f₂‖ = √5 := by
  refine norm_eq (Real.sqrt_nonneg 5) (fun p => ?_) !₂[1, -2] ?_ ?_
  · rw [f₂_apply, length₂, ← Real.sqrt_mul (by norm_num)]
    exact Real.abs_le_sqrt (by nlinarith [sq_nonneg (2 * p 0 + p 1)])
  · rw [length₂]; norm_num
  · rw [f₂_apply, length₂, ← Real.sqrt_mul (by norm_num)]
    norm_num

theorem norm_f₁ : ‖f₁‖ = 2 := by
  refine norm_eq (by norm_num) (fun p => ?_) !₁[0, 1] ?_ ?_
  · rw [f₁_apply, length₁]
    have := abs_sub (p 0) (2 * p 1)
    rw [abs_mul, abs_two] at this
    linarith [abs_nonneg (p 0)]
  · rw [length₁]; norm_num
  · rw [f₁_apply, length₁]; norm_num

theorem norm_f₀ : ‖f₀‖ = 3 := by
  refine norm_eq (by norm_num) (fun p => ?_) ![1, -1] ?_ ?_
  · rw [f₀_apply, length₀]
    have := abs_sub (p 0) (2 * p 1)
    rw [abs_mul, abs_two] at this
    linarith [le_max_left |p 0| |p 1|, le_max_right |p 0| |p 1|]
  · rw [length₀]; norm_num
  · rw [f₀_apply, length₀]; norm_num

theorem ne_zero {f : StrongDual ℝ V} {M : ℝ} (h : ‖f‖ = M) (hM : 0 < M) : f ≠ 0 :=
  norm_pos_iff.1 (h ▸ hM)

/-- The claim `m6`. -/
theorem certificate :
    (∀ (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (f : StrongDual ℝ V), f ≠ 0 →
      -- the distance of `x` from the kernel of `f`
      (∀ x : V, ⨅ u : U f, ‖x - u‖ = |f x| / ‖f‖) ∧
      -- it is reached if and only if `f` reaches its norm at a vector of length 1
      ∀ x : V, f x ≠ 0 → ((∃ u ∈ U f, ‖x - u‖ = ⨅ u : U f, ‖x - u‖) ↔
        ∃ y : V, ‖y‖ = 1 ∧ |f y| = ‖f‖)) ∧
    -- the kernel
    (∀ (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (f : StrongDual ℝ V) (x : V),
      x ∈ U f ↔ f x = 0) ∧
    -- the three lengths on the plane, and the functional `a - 2b`
    ((∀ p : EuclideanSpace ℝ (Fin 2), ‖p‖ = √(p 0 ^ 2 + p 1 ^ 2) ∧ f₂ p = p 0 - 2 * p 1) ∧
      (∀ p : PiLp 1 fun _ : Fin 2 => ℝ, ‖p‖ = |p 0| + |p 1| ∧ f₁ p = p 0 - 2 * p 1) ∧
      ∀ p : Fin 2 → ℝ, ‖p‖ = max |p 0| |p 1| ∧ f₀ p = p 0 - 2 * p 1) ∧
    -- its three norms
    (‖f₂‖ = √5 ∧ ‖f₁‖ = 2 ∧ ‖f₀‖ = 3) ∧
    -- and the three lengths for the house at (1, 3)
    (⨅ u : U f₂, ‖!₂[1, 3] - (u : EuclideanSpace ℝ (Fin 2))‖ = √5 ∧
      ⨅ u : U f₁, ‖!₁[1, 3] - (u : PiLp 1 fun _ : Fin 2 => ℝ)‖ = 5 / 2 ∧
      ⨅ u : U f₀, ‖![1, 3] - (u : Fin 2 → ℝ)‖ = 5 / 3) := by
  refine ⟨fun V _ _ f hf => ⟨distance hf, fun x hx => reached hf hx⟩, fun _ _ _ _ _ => Iff.rfl,
    ⟨fun p => ⟨length₂ p, rfl⟩, fun p => ⟨length₁ p, rfl⟩, fun p => ⟨length₀ p, rfl⟩⟩,
    ⟨norm_f₂, norm_f₁, norm_f₀⟩, ?_, ?_, ?_⟩
  · rw [distance (ne_zero norm_f₂ (by positivity)), norm_f₂, f₂_apply]
    norm_num
  · rw [distance (ne_zero norm_f₁ (by norm_num)), norm_f₁, f₁_apply]
    norm_num
  · rw [distance (ne_zero norm_f₀ (by norm_num)), norm_f₀, f₀_apply]
    norm_num

end Arche.Developments.FreeRides.Claim6
