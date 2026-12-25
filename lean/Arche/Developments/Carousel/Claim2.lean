import Arche.Lessons.First.W5Operators.Space
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false

/-!
Certificate for the claim `m2` of `dev.ana.operators.exponential.carousel`, stated in the section
"Maps with a length".

`IsBdd T` says `‖Tx‖ ≤ C‖x‖` with one number `C ≥ 0`, and `opNorm T` is the least upper bound of
`‖Tx‖` on the ball `‖x‖ ≤ 1`. Both, and the argument with the bounded functions on this ball, are in
the certificate of the atom `ana.operators.space`; Mathlib's space of bounded linear maps is not used.
-/

namespace Arche.Developments.Carousel.Claim2

open Filter Topology Metric Set
open Arche.Lessons.First.W5Operators.Space

/-- The plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The map `N(s, v) = (v, 0)`. -/
noncomputable def N : Plane →ₗ[ℝ] Plane where
  toFun x := !₂[x 1, 0]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' c x := by ext i; fin_cases i <;> simp

theorem isBdd_N : IsBdd N := by
  refine ⟨1, zero_le_one, fun x => ?_⟩
  rw [one_mul, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  simp only [N, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, norm_zero]
  nlinarith [sq_nonneg ‖x 0‖]

theorem N_ne_zero : N ≠ 0 := fun h => by
  have := congrArg (fun y : Plane => y 0) (LinearMap.congr_fun h !₂[0, 1])
  simp [N] at this

theorem N_comp_N : N ∘ₗ N = 0 := by
  ext x i
  fin_cases i <;> simp [N]

/-- The claim `m2`. -/
theorem certificate :
    (∀ (𝕜 : Type*) [RCLike 𝕜] (V W : Type*) [NormedAddCommGroup V] [NormedSpace 𝕜 V]
      [NormedAddCommGroup W] [NormedSpace 𝕜 W],
      -- the norm is the least factor
      (∀ T : V →ₗ[𝕜] W, IsBdd T →
        IsLeast {C : ℝ | 0 ≤ C ∧ ∀ x, ‖T x‖ ≤ C * ‖x‖} (opNorm T)) ∧
      -- the norm of a product is at most the product of the norms
      (∀ (U : Type*) [NormedAddCommGroup U] [NormedSpace 𝕜 U] (S : V →ₗ[𝕜] W) (T : U →ₗ[𝕜] V),
        IsBdd S → IsBdd T → IsBdd (S ∘ₗ T) ∧ opNorm (S ∘ₗ T) ≤ opNorm S * opNorm T) ∧
      -- if `W` is complete and the bounded maps `T n` settle in the norm, they converge in the norm
      -- to a bounded linear map, which is also the limit at every single vector
      (CompleteSpace W → ∀ T : ℕ → V →ₗ[𝕜] W, (∀ n, IsBdd (T n)) →
        (∀ ε > 0, ∃ n₀, ∀ m ≥ n₀, ∀ n ≥ n₀, opNorm (T m - T n) < ε) →
        ∃ L : V →ₗ[𝕜] W, IsBdd L ∧ Tendsto (fun n => opNorm (T n - L)) atTop (𝓝 0) ∧
          ∀ x, Tendsto (fun n => T n x) atTop (𝓝 (L x)))) ∧
    -- `N` takes `(s, v)` to `(v, 0)`; it is not `0`, but its square is, so the rule for the
    -- product cannot be an equation
    ((∀ s v : ℝ, N !₂[s, v] = !₂[v, 0]) ∧ IsBdd N ∧ N ≠ 0 ∧ N ∘ₗ N = 0 ∧
      opNorm (N ∘ₗ N) < opNorm N * opNorm N) := by
  refine ⟨fun 𝕜 _ V W _ _ _ _ => ⟨fun T hT => ⟨⟨opNorm_nonneg T, le_opNorm hT⟩,
    fun C hC => opNorm_le hC.1 hC.2⟩, fun U _ _ S T hS hT => comp hS hT, ?_⟩,
    fun s v => ?_, isBdd_N, N_ne_zero, N_comp_N, ?_⟩
  · intro _ T hT hc
    have : CompleteSpace (L 𝕜 V W) := complete
    let u : ℕ → L 𝕜 V W := fun n => ⟨T n, hT n⟩
    have hu : CauchySeq u := Metric.cauchySeq_iff.2 fun ε hε => by
      obtain ⟨n₀, h⟩ := hc ε hε
      exact ⟨n₀, fun m hm n hn => by rw [dist_eq]; exact h m hm n hn⟩
    obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hu
    have norms : Tendsto (fun n => opNorm (T n - l.1)) atTop (𝓝 0) := by
      refine (tendsto_iff_dist_tendsto_zero.1 hl).congr fun n => dist_eq _ _
    refine ⟨l.1, l.2, norms, fun x => ?_⟩
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      (by simpa using norms.mul_const ‖x‖)
    exact le_opNorm (u n - l).2 x
  · ext i; fin_cases i <;> simp [N]
  · have pos : 0 < opNorm N := (opNorm_nonneg N).lt_of_ne fun h =>
      N_ne_zero (eq_zero_of_opNorm isBdd_N h.symm)
    have zero : opNorm (N ∘ₗ N) = 0 := by
      rw [N_comp_N]
      exact le_antisymm (opNorm_le le_rfl (by simp)) (opNorm_nonneg _)
    rw [zero]
    exact mul_pos pos pos

end Arche.Developments.Carousel.Claim2
