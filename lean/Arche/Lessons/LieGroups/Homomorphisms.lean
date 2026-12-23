import Mathlib
import Arche.Lessons.Haar.ClosedSubgroups
import Arche.Lessons.LieGroups.Products

noncomputable section
namespace Arche.Lessons.LieGroups.Homomorphisms
open NormedSpace Filter Set Haar.ClosedSubgroups
open scoped Topology

section Line
variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]

/-- An exponential line determines its direction. -/
lemma direction_unique {a b : B} (h : ∀ t : ℝ, exp (t • a) = exp (t • b)) : a = b := by
  have da := hasDerivAt_exp_smul_const a (0 : ℝ)
  have db := hasDerivAt_exp_smul_const b (0 : ℝ)
  rw [zero_smul, exp_zero, one_mul] at da db
  exact da.unique (by simpa only [h] using db)

/-- Step 1. The average of the homomorphism over a short interval shows that it is
differentiable. -/
theorem line (g : ℝ → B) (cont : Continuous g) (zero : g 0 = 1)
    (add : ∀ s t, g (s + t) = g s * g t) : ∃! a : B, ∀ t : ℝ, g t = exp (t • a) := by
  let P : ℝ → B := fun u => ∫ s in (0 : ℝ)..u, g s
  have dP (u : ℝ) : HasDerivAt P (g u) u :=
    intervalIntegral.integral_hasDerivAt_right (cont.intervalIntegrable _ _)
      (cont.stronglyMeasurableAtFilter _ _) cont.continuousAt
  -- the matrix `M = ∫₀ᵃ g` is invertible for small `a`
  obtain ⟨a, ha⟩ : ∃ a : ℝ, IsUnit (P a) := by
    have lim : Tendsto (fun u : ℝ => u⁻¹ • P u) (𝓝[≠] 0) (𝓝 1) := by
      have := (hasDerivAt_iff_tendsto_slope_zero.mp (dP 0))
      simpa [P, zero] using this
    have near : ∀ᶠ u in 𝓝[≠] (0 : ℝ), IsUnit (u⁻¹ • P u) :=
      lim (Units.isOpen.mem_nhds isUnit_one)
    obtain ⟨u, hu, h0⟩ := (near.and self_mem_nhdsWithin).exists
    refine ⟨u, ?_⟩
    have h0 : u ≠ 0 := h0
    have : P u = (Units.mk0 u h0) • (u⁻¹ • P u) := by
      rw [Units.smul_def, Units.val_mk0, smul_smul, mul_inv_cancel₀ h0, one_smul]
    rw [this]
    exact hu.smul _
  obtain ⟨M, hM⟩ := ha
  -- `g t * M` is the integral over `[t, t + a]`
  have shift (t : ℝ) : g t * M.val = P (t + a) - P t := by
    have e : g t * P a = ∫ s in (0 : ℝ)..a, g (t + s) := by
      simp only [add]
      exact ((ContinuousLinearMap.mul ℝ B (g t)).intervalIntegral_comp_comm
        (cont.intervalIntegrable _ _)).symm
    rw [hM, e, intervalIntegral.integral_comp_add_left (f := g), add_zero]
    exact (intervalIntegral.integral_interval_sub_left (cont.intervalIntegrable _ _)
      (cont.intervalIntegrable _ _)).symm
  have diff (t : ℝ) : DifferentiableAt ℝ g t := by
    have e : g = fun t => (P (t + a) - P t) * M⁻¹.val := by
      funext t; rw [← shift, mul_assoc, M.mul_inv, mul_one]
    rw [e]
    exact ((((dP (t + a)).comp_add_const t a).sub (dP t)).mul_const _).differentiableAt
  let A := deriv g 0
  have eqn (t : ℝ) : HasDerivAt g (A * g t) t := by
    have h : HasDerivAt (fun s => g (s + -t) * g t) (A * g t) t := by
      have := (diff 0).hasDerivAt
      rw [← add_neg_cancel t] at this
      have h := (this.comp_add_const t (-t)).mul_const (g t)
      simpa only [add_neg_cancel] using h
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    change g s = g (s + -t) * g t
    rw [← add, neg_add_cancel_right]
  refine ⟨A, fun t => ?_, fun b hb => ?_⟩
  · have e := ODE_solution_unique_univ (v := fun _ => ContinuousLinearMap.mul ℝ B A)
      (s := fun _ => univ) (t₀ := 0)
      (fun _ => (ContinuousLinearMap.mul ℝ B A).lipschitzWith.lipschitzOnWith)
      (fun t => ⟨eqn t, trivial⟩)
      (fun t => ⟨hasDerivAt_exp_smul_const' A t, trivial⟩) (by simp [zero])
    exact congrFun e t
  · have db := hasDerivAt_exp_smul_const b (0 : ℝ)
    rw [zero_smul, exp_zero, one_mul] at db
    refine db.unique ?_
    simp only [← hb]
    exact (diff 0).hasDerivAt

end Line

section General
variable {A B : Type} [NormedRing A] [CompleteSpace A] [NormedAlgebra ℚ A] [NormedAlgebra ℝ A]
  [NormedRing B] [CompleteSpace B] [NormedAlgebra ℚ B] [NormedAlgebra ℝ B]

/-- The algebra is zero or its unit has the norm `1`. This holds for matrices of every size. -/
def Unital (A : Type) [NormedRing A] : Prop := Subsingleton A ∨ ‖(1 : A)‖ = 1

omit [NormedAlgebra ℚ A] in
lemma sum' (hA : Unital A) (X Y : A) :
    Tendsto (fun k : ℕ => (exp ((k : ℝ)⁻¹ • X) * exp ((k : ℝ)⁻¹ • Y)) ^ k) atTop
      (𝓝 (exp (X + Y))) := by
  rcases hA with h | h
  · exact tendsto_const_nhds.congr fun _ => Subsingleton.elim _ _
  · have : NormOneClass A := ⟨h⟩
    exact Products.sum X Y

omit [NormedAlgebra ℚ A] in
lemma commutator' (hA : Unital A) (X Y : A) :
    Tendsto (fun k : ℕ => (exp ((k : ℝ)⁻¹ • X) * exp ((k : ℝ)⁻¹ • Y) * exp ((k : ℝ)⁻¹ • -X) *
      exp ((k : ℝ)⁻¹ • -Y)) ^ (k ^ 2)) atTop (𝓝 (exp (X * Y - Y * X))) := by
  rcases hA with h | h
  · exact tendsto_const_nhds.congr fun _ => Subsingleton.elim _ _
  · have : NormOneClass A := ⟨h⟩
    exact Products.commutator X Y

variable {G : Subgroup Aˣ} {H : Subgroup Bˣ}

/-- The element `e^{tX}` of the group. -/
def el (X : directions G) (t : ℝ) : G := ⟨ex (t • X.val), X.2 t⟩

/-- The relation `φ(e^{tX}) = e^{tD(X)}` for all `X` in the Lie algebra and all real `t`. -/
def Differential (φ : G →* H) (D : directions G → directions H) : Prop :=
  ∀ X t, φ (el X t) = el (D X) t

lemma el_cont (X : directions G) : Continuous (el X) := by
  refine Continuous.subtype_mk ?_ _
  refine Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr ?_
  exact exp_continuous.comp (by fun_prop)

/-- Step 2: the first step gives the direction in the target. -/
lemma exists_direction (φ : G →* H) (cφ : Continuous φ) (X : directions G) :
    ∃ Y : directions H, ∀ t, φ (el X t) = el Y t := by
  let g : ℝ → B := fun t => (φ (el X t)).val.val
  have el0 : el X 0 = 1 := Subtype.ext (by simp [el])
  have add (s t : ℝ) : el X (s + t) = el X s * el X t := by
    refine Subtype.ext (Units.ext ?_)
    change exp ((s + t) • X.val) = exp (s • X.val) * exp (t • X.val)
    rw [add_smul, exp_add_of_commute (((Commute.refl _).smul_left s).smul_right t)]
  obtain ⟨a, ha, -⟩ := line g
    (Units.continuous_val.comp (continuous_subtypeVal.comp (cφ.comp (el_cont X))))
    (by simp [g, el0]) (fun s t => by simp [g, add])
  have e (t : ℝ) : (φ (el X t)).val = ex (t • a) := Units.ext (ha t)
  exact ⟨⟨a, fun t => by rw [← e]; exact (φ (el X t)).2⟩, fun t => Subtype.ext (e t)⟩

lemma same_direction {Y : directions H} {b : B}
    (h : ∀ t : ℝ, (el Y t).val.val = exp (t • b)) : Y.val = b := direction_unique h

omit [NormedAlgebra ℚ A] [NormedAlgebra ℝ A] in
/-- Convergence in the group is convergence of matrices. -/
lemma lift_tendsto {u : ℕ → G} {g : G}
    (h : Tendsto (fun k => (u k).val.val) atTop (𝓝 g.val.val)) : Tendsto u atTop (𝓝 g) := by
  rw [tendsto_subtype_rng]
  exact Units.isOpenEmbedding_val.isEmbedding.tendsto_nhds_iff.mpr h

omit [NormedAlgebra ℚ A] [NormedAlgebra ℝ A] [CompleteSpace B] [NormedAlgebra ℚ B]
  [NormedAlgebra ℝ B] in
lemma val_lim {φ : G →* H} (cφ : Continuous φ) {u : ℕ → G} {g : G}
    (h : Tendsto (fun k => (u k).val.val) atTop (𝓝 g.val.val)) :
    Tendsto (fun k => (φ (u k)).val.val) atTop (𝓝 (φ g).val.val) :=
  ((Units.continuous_val.comp (continuous_subtypeVal.comp cφ)).tendsto g).comp (lift_tendsto h)

/-- Step 2: sums, by the first product formula. -/
lemma additive (hA : Unital A) (hB : Unital B) {φ : G →* H} (cφ : Continuous φ)
    {D : directions G → directions H} (h : Differential φ D) (X Y Z : directions G)
    (hZ : Z.val = X.val + Y.val) : (D Z).val = (D X).val + (D Y).val := by
  apply same_direction
  intro t
  rw [← h]
  let u : ℕ → G := fun k => (el X ((k : ℝ)⁻¹ * t) * el Y ((k : ℝ)⁻¹ * t)) ^ k
  have l : Tendsto (fun k => (u k).val.val) atTop (𝓝 (el Z t).val.val) := by
    have := sum' hA (t • X.val) (t • Y.val)
    rw [← smul_add, ← hZ] at this
    refine this.congr fun k => ?_
    simp [u, el, smul_smul]
  have r := sum' hB (t • (D X).val) (t • (D Y).val)
  rw [← smul_add] at r
  refine tendsto_nhds_unique (val_lim cφ l) (r.congr fun k => ?_)
  simp only [u, map_pow, map_mul, h _ _]
  simp [el, smul_smul]

/-- Step 2: commutators, by the second product formula for `tX` and `Y`. -/
lemma bracketed (hA : Unital A) (hB : Unital B) {φ : G →* H} (cφ : Continuous φ)
    {D : directions G → directions H} (h : Differential φ D) (X Y Z : directions G)
    (hZ : Z.val = X.val * Y.val - Y.val * X.val) :
    (D Z).val = (D X).val * (D Y).val - (D Y).val * (D X).val := by
  apply same_direction
  intro t
  rw [← h]
  let u : ℕ → G := fun k => (el X ((k : ℝ)⁻¹ * t) * el Y (k : ℝ)⁻¹ * el X (-((k : ℝ)⁻¹ * t)) *
    el Y (-(k : ℝ)⁻¹)) ^ (k ^ 2)
  have br {R : Type} [NormedRing R] [NormedAlgebra ℝ R] (x y : R) :
      (t • x) * y - y * (t • x) = t • (x * y - y * x) := by
    rw [smul_mul_assoc, mul_smul_comm, smul_sub]
  have l : Tendsto (fun k => (u k).val.val) atTop (𝓝 (el Z t).val.val) := by
    have := commutator' hA (t • X.val) Y.val
    rw [br, ← hZ] at this
    refine this.congr fun k => ?_
    simp [u, el, smul_smul]
  have r := commutator' hB (t • (D X).val) (D Y).val
  rw [br] at r
  refine tendsto_nhds_unique (val_lim cφ l) (r.congr fun k => ?_)
  simp only [u, map_pow, map_mul, h _ _]
  simp [el, smul_smul]

/-- Part (a) for closed groups in finite-dimensional real algebras. -/
theorem partA (hA : Unital A) (hB : Unital B) (cG : IsClosed (G : Set Aˣ))
    (cH : IsClosed (H : Set Bˣ)) (φ : G →* H) (cφ : Continuous φ) :
    ∃ D : tangent G cG →ₗ[ℝ] tangent H cH, Differential φ D ∧
      (∀ D' : directions G → directions H, Differential φ D' → D' = D) ∧
      ∀ X Y Z : tangent G cG, Z.val = X.val * Y.val - Y.val * X.val →
        (D Z).val = (D X).val * (D Y).val - (D Y).val * (D X).val := by
  choose D hD using exists_direction φ cφ
  have hD : Differential φ D := hD
  have hom (r : ℝ) (X Z : directions G) (hZ : Z.val = r • X.val) :
      (D Z).val = r • (D X).val := by
    apply same_direction
    intro t
    have e : el Z t = el X (t * r) := Subtype.ext (by simp [el, hZ, smul_smul])
    rw [← hD, e, hD]
    simp [el, smul_smul]
  refine ⟨{ toFun := D
            map_add' := fun X Y => Subtype.ext (additive hA hB cφ hD X Y _ rfl)
            map_smul' := fun r X => Subtype.ext (hom r X _ rfl) }, hD, fun D' h' => ?_,
    fun X Y Z h => bracketed hA hB cφ hD X Y Z h⟩
  funext X
  refine Subtype.ext (same_direction fun t => ?_)
  rw [← h', hD]
  rfl

/-- Part (b), step 3. -/
theorem partB [FiniteDimensional ℝ A] (cG : IsClosed (G : Set Aˣ))
    (φ ψ : G →* H) {D : directions G → directions H} (h : Differential φ D)
    (h' : Differential ψ D) : ∀ g ∈ connectedComponent (1 : G), φ g = ψ g := by
  let S : Subgroup G := φ.eqLocus ψ
  obtain ⟨U, W, L, -, -, oW, oneW, bij, -⟩ := chart G cG
  have nbhd : (S : Set G) ∈ 𝓝 (1 : G) := by
    refine mem_of_superset ((oW.preimage continuous_subtypeVal).mem_nhds oneW) fun g hg => ?_
    obtain ⟨X, hX, e⟩ := bij.surjOn ⟨hg, g.2⟩
    have e : g = el ⟨X, hX.2⟩ 1 := Subtype.ext (by simp [el, e])
    change φ g = ψ g
    rw [e, h, h']
  have op : IsOpen (S : Set G) := S.isOpen_of_mem_nhds nbhd
  have clopen : IsClopen (S : Set G) := ⟨S.isClosed_of_isOpen op, op⟩
  exact fun g hg => clopen.connectedComponent_subset S.one_mem hg

end General

open scoped Matrix.Norms.Operator

lemma unitalMatrix {K : Type} [RCLike K] (n : ℕ) : Unital (Matrix (Fin n) (Fin n) K) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Or.inl inferInstance
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact Or.inr norm_one

/-- grp.lie.homomorphisms.proof. Both parts for closed groups of real invertible matrices. -/
theorem homomorphisms {n m : ℕ} (G : Subgroup (Matrix (Fin n) (Fin n) ℝ)ˣ)
    (H : Subgroup (Matrix (Fin m) (Fin m) ℝ)ˣ)
    (cG : IsClosed (G : Set (Matrix (Fin n) (Fin n) ℝ)ˣ))
    (cH : IsClosed (H : Set (Matrix (Fin m) (Fin m) ℝ)ˣ)) (φ : G →* H) (cφ : Continuous φ) :
    (∃ D : tangent G cG →ₗ[ℝ] tangent H cH, Differential φ D ∧
      (∀ D' : directions G → directions H, Differential φ D' → D' = D) ∧
      ∀ X Y Z : tangent G cG, Z.val = X.val * Y.val - Y.val * X.val →
        (D Z).val = (D X).val * (D Y).val - (D Y).val * (D X).val) ∧
    ∀ (ψ : G →* H) (_ : Continuous ψ) (D : directions G → directions H),
      Differential φ D → Differential ψ D → ∀ g ∈ connectedComponent (1 : G), φ g = ψ g :=
  ⟨partA (unitalMatrix n) (unitalMatrix m) cG cH φ cφ,
    fun ψ _ _ h h' => partB cG φ ψ h h'⟩

end Arche.Lessons.LieGroups.Homomorphisms
