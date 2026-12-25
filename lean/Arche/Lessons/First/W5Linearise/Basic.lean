import Arche.Lessons.First.W5Near.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic

set_option autoImplicit false

/-!
The derivative of a map between normed spaces, in ε and δ, and its first properties.

A map `f : U → W` of the prose is a map on all of `V` whose values outside `U` are never used:
`IsDerivOn 𝕜 U f a A` only speaks of steps `h` with `a + h ∈ U`. For open `U` this is the same as
`IsDeriv 𝕜 f a A`, where all short steps are allowed, and the same as Mathlib's `HasFDerivAt`. That
bridge is for other files. The properties are proved here from the definition.
-/

namespace Arche.Lessons.First.W5Linearise.Basic

open Filter Topology
open Arche.Lessons.First.W5Near.NormMetric (IsNorm Equivalent)

section Definition
variable (𝕜 : Type*) {V W : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W]

/-- The bounded linear map `A` is a derivative at `a` of the map `f` given on `U`: the definition of
`ana.linearise.derivative`. -/
def IsDerivOn (U : Set V) (f : V → W) (a : V) (A : V →L[𝕜] W) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ h : V, ‖h‖ < δ → a + h ∈ U → ‖f (a + h) - f a - A h‖ ≤ ε * ‖h‖

/-- The same for a map given on all of `V`, or on a set that contains a ball around `a`. -/
def IsDeriv (f : V → W) (a : V) (A : V →L[𝕜] W) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ h : V, ‖h‖ < δ → ‖f (a + h) - f a - A h‖ ≤ ε * ‖h‖

end Definition

section
variable {𝕜 V W : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W] {U : Set V} {f g : V → W} {a : V} {A B : V →L[𝕜] W}

/-- An open set contains all short steps from its point `a`. -/
theorem exists_step (hU : IsOpen U) (ha : a ∈ U) : ∃ ρ > 0, ∀ h : V, ‖h‖ < ρ → a + h ∈ U := by
  obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.mp hU a ha
  exact ⟨ρ, hρ, fun h hh => hb (by simpa [dist_eq_norm] using hh)⟩

theorem isDerivOn_univ : IsDerivOn 𝕜 Set.univ f a A ↔ IsDeriv 𝕜 f a A := by
  simp [IsDerivOn, IsDeriv]

/-- For open `U` the condition `a + h ∈ U` may be left out. -/
theorem isDerivOn_iff_isDeriv (hU : IsOpen U) (ha : a ∈ U) :
    IsDerivOn 𝕜 U f a A ↔ IsDeriv 𝕜 f a A := by
  constructor
  · intro H ε hε
    obtain ⟨δ, hδ, H⟩ := H ε hε
    obtain ⟨ρ, hρ, hs⟩ := exists_step hU ha
    exact ⟨min δ ρ, lt_min hδ hρ, fun h hh =>
      H h (hh.trans_le (min_le_left _ _)) (hs h (hh.trans_le (min_le_right _ _)))⟩
  · intro H ε hε
    obtain ⟨δ, hδ, H⟩ := H ε hε
    exact ⟨δ, hδ, fun h hh _ => H h hh⟩

/-- The bridge to Mathlib: the definition in ε and δ is `HasFDerivAt`. -/
theorem isDeriv_iff_hasFDerivAt : IsDeriv 𝕜 f a A ↔ HasFDerivAt f A a := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  constructor
  · intro H ε hε
    obtain ⟨δ, hδ, H⟩ := H ε hε
    exact Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun h hh => H h (by simpa using hh)⟩
  · intro H ε hε
    obtain ⟨δ, hδ, H⟩ := Metric.eventually_nhds_iff.mp (H hε)
    exact ⟨δ, hδ, fun h hh => H (by simpa using hh)⟩

/-- The bridge for a map given on an open set `U`. -/
theorem isDerivOn_iff_hasFDerivAt (hU : IsOpen U) (ha : a ∈ U) :
    IsDerivOn 𝕜 U f a A ↔ HasFDerivAt f A a :=
  (isDerivOn_iff_isDeriv hU ha).trans isDeriv_iff_hasFDerivAt

/-- Step 1. If `A` has the property in the definition, then `A v` is the limit in (c). -/
theorem along_line (hU : IsOpen U) (ha : a ∈ U) (H : IsDerivOn 𝕜 U f a A) (v : V) :
    Tendsto (fun t : 𝕜 => t⁻¹ • (f (a + t • v) - f a)) (𝓝[≠] 0) (𝓝 (A v)) := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hv' : 0 < ‖v‖ := norm_pos_iff.mpr hv
  obtain ⟨ρ, hρ, hs⟩ := exists_step hU ha
  refine Metric.tendsto_nhdsWithin_nhds.mpr fun η hη => ?_
  -- The prose has the bound `ε ‖v‖`. Here `ε = η / (2 ‖v‖)`.
  obtain ⟨δ, hδ, H⟩ := H (η / (2 * ‖v‖)) (by positivity)
  refine ⟨min δ ρ / ‖v‖, div_pos (lt_min hδ hρ) hv', fun {t} ht0 ht => ?_⟩
  have ht0 : t ≠ 0 := ht0
  have hh : ‖t • v‖ < min δ ρ := by
    rw [norm_smul]
    exact (lt_div_iff₀ hv').mp (by simpa using ht)
  have key := H (t • v) (hh.trans_le (min_le_left _ _)) (hs _ (hh.trans_le (min_le_right _ _)))
  have e : t⁻¹ • (f (a + t • v) - f a) - A v = t⁻¹ • (f (a + t • v) - f a - A (t • v)) := by
    rw [smul_sub _ (f (a + t • v) - f a), map_smul, inv_smul_smul₀ ht0]
  have ht' : 0 < ‖t‖ := norm_pos_iff.mpr ht0
  rw [dist_eq_norm, e, norm_smul, norm_inv]
  calc ‖t‖⁻¹ * ‖f (a + t • v) - f a - A (t • v)‖
      ≤ ‖t‖⁻¹ * (η / (2 * ‖v‖) * ‖t • v‖) := by gcongr
    _ = η / 2 := by rw [norm_smul]; field_simp
    _ < η := half_lt_self hη

/-- Step 2, part (a). The limit in Step 1 does not mention `A`. -/
theorem unique (hU : IsOpen U) (ha : a ∈ U) (hA : IsDerivOn 𝕜 U f a A)
    (hB : IsDerivOn 𝕜 U f a B) : A = B :=
  ContinuousLinearMap.ext fun v =>
    tendsto_nhds_unique (along_line hU ha hA v) (along_line hU ha hB v)

/-- Step 2, the estimate with `ε = 1`: a differentiable map changes by at most a fixed multiple of
the step. -/
theorem step_bound (H : IsDerivOn 𝕜 U f a A) :
    ∃ δ > 0, ∀ h : V, ‖h‖ < δ → a + h ∈ U → ‖f (a + h) - f a‖ ≤ (‖A‖ + 1) * ‖h‖ := by
  obtain ⟨δ, hδ, H⟩ := H 1 one_pos
  refine ⟨δ, hδ, fun h hh hu => ?_⟩
  calc ‖f (a + h) - f a‖ = ‖A h + (f (a + h) - f a - A h)‖ := by rw [add_sub_cancel]
    _ ≤ ‖A‖ * ‖h‖ + 1 * ‖h‖ := (norm_add_le _ _).trans (add_le_add (A.le_opNorm h) (H h hh hu))
    _ = (‖A‖ + 1) * ‖h‖ := by ring

/-- Step 2, part (b). -/
theorem continuousWithinAt (H : IsDerivOn 𝕜 U f a A) : ContinuousWithinAt f U a := by
  obtain ⟨δ, hδ, H⟩ := step_bound H
  refine Metric.continuousWithinAt_iff.mpr fun ε hε => ?_
  have hM : 0 < ‖A‖ + 1 := by positivity
  refine ⟨min δ (ε / (‖A‖ + 1)), lt_min hδ (by positivity), fun {x} hx hd => ?_⟩
  rw [dist_eq_norm] at hd ⊢
  have key := H (x - a) (hd.trans_le (min_le_left _ _)) (by rwa [add_sub_cancel])
  rw [add_sub_cancel] at key
  refine key.trans_lt ?_
  rw [mul_comm]
  exact (lt_div_iff₀ hM).mp (hd.trans_le (min_le_right _ _))

/-- Step 4, a bounded linear map: the error is `0`. -/
theorem linear (T : V →L[𝕜] W) : IsDerivOn 𝕜 U T a T := fun ε hε =>
  ⟨1, one_pos, fun h _ _ => by
    rw [map_add, add_sub_cancel_left, sub_self, norm_zero]; positivity⟩

/-- Step 4, a constant map: the error is `0`. -/
theorem const (c : W) : IsDerivOn 𝕜 U (fun _ : V => c) a (0 : V →L[𝕜] W) := fun ε hε =>
  ⟨1, one_pos, fun h _ _ => by
    rw [sub_self, zero_apply, sub_self, norm_zero]; positivity⟩

/-- Step 4, a sum: the errors add up. -/
theorem add (hf : IsDerivOn 𝕜 U f a A) (hg : IsDerivOn 𝕜 U g a B) :
    IsDerivOn 𝕜 U (fun x => f x + g x) a (A + B) := by
  intro ε hε
  obtain ⟨δ, hδ, hf⟩ := hf (ε / 2) (half_pos hε)
  obtain ⟨δ', hδ', hg⟩ := hg (ε / 2) (half_pos hε)
  refine ⟨min δ δ', lt_min hδ hδ', fun h hh hu => ?_⟩
  have h1 := hf h (hh.trans_le (min_le_left _ _)) hu
  have h2 := hg h (hh.trans_le (min_le_right _ _)) hu
  have e : f (a + h) + g (a + h) - (f a + g a) - (A + B) h
      = (f (a + h) - f a - A h) + (g (a + h) - g a - B h) := by
    rw [add_apply]; abel
  rw [e]
  exact (norm_add_le _ _).trans (by linarith)

/-- Step 4, a multiple: the error is multiplied. -/
theorem smul (t : 𝕜) (hf : IsDerivOn 𝕜 U f a A) :
    IsDerivOn 𝕜 U (fun x => t • f x) a (t • A) := by
  intro ε hε
  obtain ⟨δ, hδ, hf⟩ := hf (ε / (‖t‖ + 1)) (by positivity)
  refine ⟨δ, hδ, fun h hh hu => ?_⟩
  have e : t • f (a + h) - t • f a - (t • A) h = t • (f (a + h) - f a - A h) := by
    rw [smul_apply, smul_sub, smul_sub]
  rw [e, norm_smul]
  calc ‖t‖ * ‖f (a + h) - f a - A h‖ ≤ (‖t‖ + 1) * (ε / (‖t‖ + 1) * ‖h‖) := by
        gcongr
        · linarith
        · exact hf h hh hu
    _ = ε * ‖h‖ := by field_simp

end

/-! ### Part (d): two norms on one space

A norm on a given space is a function with the laws of a norm, as in `W5Near.NormMetric`. -/

section TwoNorms
variable {𝕜 V W : Type*} [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V] [AddCommGroup W] [Module 𝕜 W]

/-- `U` is open for the norm `N`. -/
def OpenFor (N : V → ℝ) (U : Set V) : Prop := ∀ x ∈ U, ∃ r > 0, ∀ y, N (y - x) < r → y ∈ U

/-- The linear map `A` is bounded for the norms `N` and `M`. -/
def BoundedFor (N : V → ℝ) (M : W → ℝ) (A : V →ₗ[𝕜] W) : Prop := ∃ C : ℝ, ∀ v, M (A v) ≤ C * N v

/-- The definition of the derivative for the norms `N` on `V` and `M` on `W`. -/
def IsDerivFor (N : V → ℝ) (M : W → ℝ) (U : Set V) (f : V → W) (a : V) (A : V →ₗ[𝕜] W) : Prop :=
  BoundedFor N M A ∧ ∀ ε > 0, ∃ δ > 0, ∀ h : V, N h < δ → a + h ∈ U →
    M (f (a + h) - f a - A h) ≤ ε * N h

variable {N N' : V → ℝ} {M M' : W → ℝ} {U : Set V} {f : V → W} {a : V}

omit [AddCommGroup V] in
theorem equivalent_symm (h : Equivalent N N') : Equivalent N' N := by
  obtain ⟨c, C, hc, hC, h⟩ := h
  refine ⟨C⁻¹, c⁻¹, by positivity, by positivity, fun v => ⟨?_, ?_⟩⟩
  · exact (inv_mul_le_iff₀ hC).mpr (h v).2
  · exact (le_inv_mul_iff₀ hc).mpr (h v).1

/-- Step 3. The same sets are open. -/
theorem openFor_of_equivalent (h : Equivalent N N') (hU : OpenFor N U) : OpenFor N' U := by
  obtain ⟨c, C, hc, hC, h⟩ := h
  intro x hx
  obtain ⟨r, hr, H⟩ := hU x hx
  refine ⟨c * r, by positivity, fun y hy => H y ?_⟩
  exact lt_of_mul_lt_mul_left ((h _).1.trans_lt hy) hc.le

/-- Step 3. The same maps are bounded, and the error satisfies
`‖r(h)‖' ≤ C ε ‖h‖ ≤ (C / c) ε ‖h‖'`. -/
theorem isDerivFor_of_equivalent (hN0 : ∀ v, 0 ≤ N v) (hN : Equivalent N N')
    (hM : Equivalent M M') {A : V →ₗ[𝕜] W}
    (H : IsDerivFor N M U f a A) : IsDerivFor N' M' U f a A := by
  obtain ⟨c, _, hc, _, hN⟩ := hN
  obtain ⟨_, C, _, hC, hM⟩ := hM
  obtain ⟨⟨K, hK⟩, H⟩ := H
  -- An estimate for the old norms gives one for the new norms.
  have transfer : ∀ (k : ℝ) (_ : 0 ≤ k) (v : V) (w : W), M w ≤ k * N v →
      M' w ≤ C / c * k * N' v := fun k hk v w hw =>
    calc M' w ≤ C * M w := (hM w).2
      _ ≤ C * (k * N v) := by gcongr
      _ = C / c * k * (c * N v) := by field_simp
      _ ≤ C / c * k * N' v := by gcongr; exact (hN v).1
  refine ⟨⟨C / c * |K|, fun v => transfer |K| (abs_nonneg K) v _ ((hK v).trans ?_)⟩,
    fun ε hε => ?_⟩
  · exact mul_le_mul_of_nonneg_right (le_abs_self K) (hN0 v)
  · obtain ⟨δ, hδ, H⟩ := H (ε / (C / c)) (by positivity)
    refine ⟨c * δ, by positivity, fun h hh hu => ?_⟩
    have := transfer _ (by positivity) h _
      (H h (lt_of_mul_lt_mul_left ((hN h).1.trans_lt hh) hc.le) hu)
    rwa [mul_div_cancel₀ ε (by positivity : C / c ≠ 0)] at this

/-- Part (d): equivalent norms have the same open sets and the same derivatives. -/
theorem equivalent_norms (hN0 : IsNorm 𝕜 N) (hN0' : IsNorm 𝕜 N') (hN : Equivalent N N')
    (hM : Equivalent M M') : (OpenFor N U ↔ OpenFor N' U) ∧
      ∀ A : V →ₗ[𝕜] W, IsDerivFor N M U f a A ↔ IsDerivFor N' M' U f a A :=
  ⟨⟨openFor_of_equivalent hN, openFor_of_equivalent (equivalent_symm hN)⟩, fun _ =>
    ⟨isDerivFor_of_equivalent hN0.nonneg hN hM,
      isDerivFor_of_equivalent hN0'.nonneg (equivalent_symm hN) (equivalent_symm hM)⟩⟩

/-- In finite dimension all norms are equivalent: `ana.near.finite-dimension`. -/
theorem equivalent_of_finite [FiniteDimensional 𝕜 V] (hN : IsNorm 𝕜 N) (hN' : IsNorm 𝕜 N') :
    Equivalent N N' :=
  (W5Near.FiniteDimension.byCompactness (Module.finBasis 𝕜 V) N hN).2.1 N' hN'

end TwoNorms

section Main
variable {𝕜 V W : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W]

/-- The norm of a normed space is a norm in the sense of part (d). -/
theorem isNorm_norm : IsNorm 𝕜 (fun v : V => ‖v‖) :=
  ⟨norm_nonneg, fun _ => norm_eq_zero.mp, norm_smul, norm_add_le⟩

theorem openFor_norm {U : Set V} : OpenFor (fun v : V => ‖v‖) U ↔ IsOpen U := by
  rw [Metric.isOpen_iff]
  simp only [OpenFor, Set.subset_def, Metric.mem_ball, dist_eq_norm]

/-- For the norms of `V` and `W` the definition of part (d) is the definition `IsDerivOn`. -/
theorem isDerivFor_norm {U : Set V} {f : V → W} {a : V} {A : V →ₗ[𝕜] W} :
    IsDerivFor (fun v : V => ‖v‖) (fun w : W => ‖w‖) U f a A ↔
      ∃ B : V →L[𝕜] W, (B : V →ₗ[𝕜] W) = A ∧ IsDerivOn 𝕜 U f a B := by
  constructor
  · rintro ⟨⟨C, hC⟩, H⟩
    exact ⟨A.mkContinuous C hC, rfl, H⟩
  · rintro ⟨B, rfl, H⟩
    exact ⟨⟨‖B‖, B.le_opNorm⟩, H⟩

/-- Certifies `ana.linearise.first-properties.proof`: parts (a) to (e). In (d) the norms of `V` and
`W` are replaced by functions `N` and `M` with the laws of a norm. -/
theorem first_properties {U : Set V} (hU : IsOpen U) {a : V} (ha : a ∈ U) (f : V → W) :
    -- (a)
    (∀ A B : V →L[𝕜] W, IsDerivOn 𝕜 U f a A → IsDerivOn 𝕜 U f a B → A = B) ∧
    -- (b)
    (∀ A : V →L[𝕜] W, IsDerivOn 𝕜 U f a A → ContinuousWithinAt f U a) ∧
    -- (c)
    (∀ A : V →L[𝕜] W, IsDerivOn 𝕜 U f a A → ∀ v : V,
      Tendsto (fun t : 𝕜 => t⁻¹ • (f (a + t • v) - f a)) (𝓝[≠] 0) (𝓝 (A v))) ∧
    -- (d)
    (∀ (N : V → ℝ) (M : W → ℝ), IsNorm 𝕜 N → IsNorm 𝕜 M →
      (Equivalent (fun v => ‖v‖) N ∧ Equivalent (fun w => ‖w‖) M ∨
        FiniteDimensional 𝕜 V ∧ FiniteDimensional 𝕜 W) →
      OpenFor N U ∧ ∀ A : V →ₗ[𝕜] W, IsDerivFor N M U f a A ↔
        ∃ B : V →L[𝕜] W, (B : V →ₗ[𝕜] W) = A ∧ IsDerivOn 𝕜 U f a B) ∧
    -- (e)
    (∀ T : V →L[𝕜] W, IsDerivOn 𝕜 U T a T) ∧
    (∀ c : W, IsDerivOn 𝕜 U (fun _ : V => c) a (0 : V →L[𝕜] W)) ∧
    (∀ (g : V → W) (A B : V →L[𝕜] W), IsDerivOn 𝕜 U f a A → IsDerivOn 𝕜 U g a B →
      IsDerivOn 𝕜 U (fun x => f x + g x) a (A + B)) ∧
    ∀ (t : 𝕜) (A : V →L[𝕜] W), IsDerivOn 𝕜 U f a A →
      IsDerivOn 𝕜 U (fun x => t • f x) a (t • A) := by
  refine ⟨fun A B => unique hU ha, fun A => continuousWithinAt, fun A => along_line hU ha,
    fun N M hN hM h => ?_, linear, const, fun g A B => add, fun t A => smul t⟩
  obtain ⟨eN, eM⟩ : Equivalent (fun v => ‖v‖) N ∧ Equivalent (fun w => ‖w‖) M := by
    rcases h with h | ⟨_, _⟩
    · exact h
    · exact ⟨equivalent_of_finite (𝕜 := 𝕜) isNorm_norm hN,
        equivalent_of_finite (𝕜 := 𝕜) isNorm_norm hM⟩
  obtain ⟨h1, h2⟩ := equivalent_norms (U := U) (f := f) (a := a) isNorm_norm hN eN eM
  exact ⟨h1.mp (openFor_norm.mpr hU), fun A => (h2 A).symm.trans isDerivFor_norm⟩

end Main

end Arche.Lessons.First.W5Linearise.Basic
