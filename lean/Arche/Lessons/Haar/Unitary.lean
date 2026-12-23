import Mathlib

noncomputable section
namespace Arche.Lessons.Haar.Unitary
open MeasureTheory Measure Module
open scoped InnerProductSpace ComplexConjugate

variable {G V : Type} [Group G]

section Algebra
variable [AddCommGroup V] [Module ℂ V] (r : G →* Module.End ℂ V)

def Stable (U : Submodule ℂ V) := ∀ g : G, ∀ v ∈ U, r g v ∈ U

/-- An iterated internal direct sum with irreducible leaves. -/
inductive Split : Submodule ℂ V → Prop
| leaf (U) (stable : Stable r U) (nz : U ≠ ⊥)
    (simple : ∀ W < U, Stable r W → W = ⊥) : Split U
| join (U W) (disj : Disjoint U W) (left : Split U) (right : Split W) : Split (U ⊔ W)

def fixed : Submodule ℂ V where
  carrier := {v | ∀ g, r g v = v}
  zero_mem' := fun g => map_zero _
  add_mem' := fun {x y} hx hy g => by rw [map_add, hx g, hy g]
  smul_mem' := fun c x hx g => by rw [map_smul, hx g]

variable [FiniteDimensional ℂ V]

/-- top.haar.unitary.proof (b). Split invariant subspaces by dimension induction. -/
theorem splitWith (B : InnerProductSpace.Core ℂ V)
    (inv : ∀ g x y, B.inner (r g x) (r g y) = B.inner x y)
    (U : Submodule ℂ V) (hu : Stable r U) (hn : U ≠ ⊥) : Split r U := by
  let : InnerProductSpace.Core ℂ V := B
  let : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let : InnerProductSpace ℂ V := InnerProductSpace.ofCore B.toCore
  by_cases h : ∀ W < U, Stable r W → W = ⊥
  · exact .leaf U hu hn h
  push Not at h
  obtain ⟨W, hw, hs, nz⟩ := h
  have hc : IsCompl W Wᗮ := Submodule.isCompl_orthogonal W
  have stab : Stable r Wᗮ := by
    intro g v hv
    apply (W.mem_orthogonal _).mpr
    intro w hmem
    have e := inv g (r g⁻¹ w) v
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one,
      one_apply_eq_self] at e
    exact e.trans ((W.mem_orthogonal _).mp hv _ (hs _ _ hmem))
  let Z := Wᗮ ⊓ U
  have hz : Stable r Z := fun g v hv => ⟨stab g v hv.1, hu g v hv.2⟩
  have dis : Disjoint W Z := hc.disjoint.mono_right inf_le_left
  have eq : W ⊔ Z = U := by
    unfold Z
    rw [← sup_inf_assoc_of_le _ hw.le, hc.sup_eq_top, top_inf_eq]
  have zne : Z ≠ ⊥ := fun he => hw.ne (by simpa [he] using eq)
  have zl : Z < U := lt_of_le_of_ne inf_le_right fun he =>
    nz (dis.eq_bot_of_le (he.symm ▸ hw.le))
  have a := splitWith B inv W hs nz
  have b := splitWith B inv Z hz zne
  exact eq ▸ Split.join W Z dis a b
termination_by finrank ℂ U
decreasing_by all_goals exact Submodule.finrank_lt_finrank_of_lt (by assumption)

end Algebra

variable [MetricSpace G] [CompactSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  (ρ : G →* (V →L[ℂ] V))

def alg : G →* Module.End ℂ V where
  toFun g := (ρ g).toLinearMap
  map_one' := by rw [map_one]; rfl
  map_mul' x y := by rw [map_mul]; rfl

variable (μ : Measure G) [IsHaarMeasure μ] [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
include μ in
/-- top.haar.unitary.proof (a). Average an arbitrary initial scalar product
using the right Haar probability obtained by inversion. -/
theorem invariant (hc : Continuous ρ) :
    ∃ B : InnerProductSpace.Core ℂ V, ∀ g x y,
      B.inner (ρ g x) (ρ g y) = B.inner x y := by
  let e := (FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
    (show finrank ℂ V = finrank ℂ (EuclideanSpace ℂ (Fin (finrank ℂ V))) by simp)).some.toContinuousLinearEquiv
  let F := fun x y g => inner ℂ (e (ρ g x)) (e (ρ g y))
  have cont (x y : V) : Continuous (F x y) :=
    (e.continuous.comp (hc.clm_apply continuous_const)).inner
      (e.continuous.comp (hc.clm_apply continuous_const))
  have int (x y : V) := (cont x y).integrable_of_hasCompactSupport
    (μ := μ.inv) (HasCompactSupport.of_compactSpace _)
  let A := fun x y => ∫ g, F x y g ∂μ.inv
  have diag (x : V) : RCLike.re (A x x) = ∫ g, ‖e (ρ g x)‖ ^ 2 ∂μ.inv := by
    unfold A
    rw [← integral_re (int x x)]
    simp [F, inner_self_eq_norm_sq_to_K, pow_two]
  let B : InnerProductSpace.Core ℂ V :=
    { inner := A
      conj_inner_symm := by
        intro x y
        change conj (A y x) = A x y
        unfold A
        rw [← integral_conj]
        simp [F, inner_conj_symm]
      re_inner_nonneg := fun x => (diag x).symm ▸ integral_nonneg (fun _ => sq_nonneg _)
      add_left := by
        intro x y z
        change A (x+y) z = A x z + A y z
        unfold A
        rw [← integral_add (int x z) (int y z)]
        simp [F, inner_add_left]
      smul_left := by
        intro x y c
        change A (c • x) y = conj c * A x y
        unfold A
        rw [← integral_const_mul]
        simp [F, inner_smul_left]
      definite := by
        intro x hx
        change A x x = 0 at hx
        by_contra hn
        have ct : Continuous fun g => ‖e (ρ g x)‖ ^ 2 :=
          (e.continuous.comp (hc.clm_apply continuous_const)).norm.pow 2
        have hp := integral_pos_of_integrable_nonneg_ne_zero ct
          (ct.integrable_of_hasCompactSupport (μ := μ.inv) (HasCompactSupport.of_compactSpace _))
          (fun _ => sq_nonneg _) (x := 1) (by simp [hn])
        rw [← diag, hx, map_zero] at hp
        exact lt_irrefl _ hp }
  refine ⟨B, fun g x y => ?_⟩
  change A (ρ g x) (ρ g y) = A x y
  unfold A
  rw [← integral_mul_right_eq_self (F x y) g]
  simp [F, map_mul]

/-- top.haar.unitary.proof (c). The operator mean projects onto the fixed
space, and taking its trace integrates the character. -/
theorem dimension (hc : Continuous ρ) :
    (finrank ℂ (fixed (alg ρ)) : ℂ) = ∫ g, LinearMap.trace ℂ V (alg ρ g) ∂μ := by
  let P := ∫ g, ρ g ∂μ
  have hi := hc.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have proj : LinearMap.IsProj (fixed (alg ρ)) P.toLinearMap := by
    constructor
    · intro v g
      change ρ g (P v) = P v
      unfold P
      rw [ContinuousLinearMap.integral_apply hi,
        ← (ρ g).integral_comp_comm ((hc.clm_apply continuous_const).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))]
      simpa only [map_mul, mul_apply_eq_comp] using
        (integral_mul_left_eq_self (μ := μ) (fun x => ρ x v) g)
    · intro v hv
      change P v = v
      unfold P
      rw [ContinuousLinearMap.integral_apply hi]
      have h : ∀ g, ρ g v = v := hv
      simp [h]
  let tr := LinearMap.toContinuousLinearMap ((LinearMap.trace ℂ V).comp
    (LinearMap.toContinuousLinearMap.symm.toLinearMap : (V →L[ℂ] V) →ₗ[ℂ] Module.End ℂ V))
  rw [← proj.trace]
  exact (tr.integral_comp_comm hi).symm

/-- top.haar.unitary.proof (a)–(c), using Euclidean coordinates
only to start the averaging. -/
theorem unitary [Nontrivial V] (hc : Continuous ρ) :
    (∃ B : InnerProductSpace.Core ℂ V, ∀ g x y, B.inner (ρ g x) (ρ g y) = B.inner x y) ∧
    Split (alg ρ) ⊤ ∧
    (finrank ℂ (fixed (alg ρ)) : ℂ) = ∫ g, LinearMap.trace ℂ V (alg ρ g) ∂μ := by
  obtain ⟨B, h⟩ := invariant ρ μ hc
  have split := splitWith (alg ρ) B h ⊤ (fun _ _ _ => Submodule.mem_top) top_ne_bot
  exact ⟨⟨B, h⟩, split, dimension ρ μ hc⟩

end Arche.Lessons.Haar.Unitary
