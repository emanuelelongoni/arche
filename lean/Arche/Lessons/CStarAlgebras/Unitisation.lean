import Arche.Lessons.CStarAlgebras.Identity
import Mathlib.Algebra.Algebra.Unitization
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Adding an identity

`ana.cstar.unitisation`. `Unitization ℂ A` is used only as a complex algebra with a conjugation: its
norms are functions `N`, and Mathlib's norm on it is not used. `x.fst` is the number and `x.snd` the
element of `A`, so the pair `(a, λ)` of the prose is `inl λ + inr a`.
-/

namespace Arche.Lessons.CStarAlgebras.Unitisation

open Filter Topology
open Arche.Lessons.CStarAlgebras.Identity
open Unitization (inr inl)

variable {A : Type*} [NonUnitalCStarAlgebra A]

/-- `A` has an identity. -/
def HasOne (A : Type*) [Mul A] : Prop := ∃ e : A, ∀ a, e * a = a ∧ a * e = a

theorem fst_sub (x y : Unitization ℂ A) : (x - y).fst = x.fst - y.fst := by
  rw [sub_eq_add_neg, Unitization.fst_add, Unitization.fst_neg, sub_eq_add_neg]

theorem snd_sub (x y : Unitization ℂ A) : (x - y).snd = x.snd - y.snd := by
  rw [sub_eq_add_neg, Unitization.snd_add, Unitization.snd_neg, sub_eq_add_neg]

/-- The operator `L_x : b ↦ a b + λ b` on `A`, for `x = (a, λ)`. -/
noncomputable def L : Unitization ℂ A →ₗ[ℂ] (A →L[ℂ] A) where
  toFun x := ContinuousLinearMap.mul ℂ A x.snd + x.fst • ContinuousLinearMap.id ℂ A
  map_add' x y := by
    rw [Unitization.snd_add, Unitization.fst_add, map_add, add_smul]; abel
  map_smul' z x := by
    rw [Unitization.snd_smul, Unitization.fst_smul, map_smul, smul_eq_mul, mul_smul, smul_add]; rfl

theorem L_apply (x : Unitization ℂ A) (b : A) : L x b = x.snd * b + x.fst • b := rfl

/-- In the larger algebra `L_x b` is the product `x b`. -/
theorem inr_L (x : Unitization ℂ A) (b : A) :
    (inr (L x b) : Unitization ℂ A) = x * inr b := by
  apply Unitization.ext
  · simp
  · simp [L_apply, add_comm]

theorem L_mul (x y : Unitization ℂ A) : L (x * y) = (L x).comp (L y) := by
  ext b
  apply Unitization.inr_injective (R := ℂ)
  rw [ContinuousLinearMap.comp_apply, inr_L, inr_L, inr_L, mul_assoc]

theorem L_one : L (1 : Unitization ℂ A) = ContinuousLinearMap.id ℂ A := by
  ext b; simp [L_apply]

/-- The norm of `x` is the operator norm of `L_x`. -/
noncomputable def opNorm (x : Unitization ℂ A) : ℝ := ‖L x‖

/-- Step 1. The new norm extends the norm of `A`. -/
theorem opNorm_inr (a : A) : opNorm (inr a : Unitization ℂ A) = ‖a‖ := by
  have hL : ∀ b, L (inr a : Unitization ℂ A) b = a * b := fun b => by simp [L_apply]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun b => ?_
    rw [hL]
    exact norm_mul_le a b
  · by_cases h0 : a = 0
    · rw [h0, norm_zero]; exact norm_nonneg _
    have h := (L (inr a : Unitization ℂ A)).le_opNorm (star a)
    rw [hL, CStarRing.norm_self_mul_star, norm_star] at h
    exact le_of_mul_le_mul_right h (norm_pos_iff.mpr h0)

/-- Step 2. If `A` has no identity, then `x ↦ L_x` is injective. -/
theorem eq_zero_of_L (hA : ¬ HasOne A) {x : Unitization ℂ A} (h : L x = 0) : x = 0 := by
  have hx : ∀ b, x.snd * b + x.fst • b = 0 := fun b => by rw [← L_apply, h]; rfl
  by_cases h0 : x.fst = 0
  · have e : x = inr x.snd := Unitization.ext (by simp [h0]) (by simp)
    have := opNorm_inr x.snd
    rw [← e, opNorm, h, norm_zero] at this
    rw [e, norm_eq_zero.mp this.symm, Unitization.inr_zero]
  · exfalso
    set e : A := -(x.fst⁻¹ • x.snd) with he
    have h1 : ∀ b, e * b = b := fun b => by
      rw [he, neg_mul, smul_mul_assoc, eq_neg_of_add_eq_zero_left (hx b), smul_neg, neg_neg,
        smul_smul, inv_mul_cancel₀ h0, one_smul]
    have h2 : ∀ b, b * star e = b := fun b => by
      have := congrArg star (h1 (star b))
      rwa [star_mul, star_star] at this
    have h3 : e = star e := (h2 e).symm.trans (h1 (star e))
    exact hA ⟨e, fun a => ⟨h1 a, by rw [h3]; exact h2 a⟩⟩

theorem L_injective (hA : ¬ HasOne A) : Function.Injective (L (A := A)) :=
  (injective_iff_map_eq_zero _).mpr fun _ => eq_zero_of_L hA

theorem exists_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (l : E →ₗ[ℂ] ℂ)
    (h : IsClosed (LinearMap.ker l : Set E)) : ∃ C : ℝ, ∀ x, ‖l x‖ ≤ C * ‖x‖ := by
  obtain ⟨C, -, hC⟩ := SemilinearMapClass.bound_of_continuous l (l.continuous_of_isClosed_ker h)
  exact ⟨C, hC⟩

/-- Step 3. The function `(a, λ) ↦ λ` is continuous for the new norm, because its kernel `A` is
complete and hence closed. -/
theorem exists_fst_bound (hA : ¬ HasOne A) :
    ∃ C : ℝ, ∀ x : Unitization ℂ A, ‖x.fst‖ ≤ C * opNorm x := by
  let V := LinearMap.range (L (A := A))
  let E : Unitization ℂ A ≃ₗ[ℂ] V := LinearEquiv.ofInjective L (L_injective hA)
  let l : V →ₗ[ℂ] ℂ :=
    { toFun := fun v => (E.symm v).fst
      map_add' := fun v w => by rw [map_add, Unitization.fst_add]
      map_smul' := fun z v => by rw [map_smul, Unitization.fst_smul]; rfl }
  have hl : ∀ x, l (E x) = x.fst := fun x => by
    change (E.symm (E x)).fst = _
    rw [E.symm_apply_apply]
  let j : A →ₗ[ℂ] V :=
    { toFun := fun a => E (inr a)
      map_add' := fun a b => by rw [Unitization.inr_add, map_add]
      map_smul' := fun z a => by rw [Unitization.inr_smul, map_smul]; rfl }
  have hj : Isometry j := AddMonoidHomClass.isometry_of_norm j fun a => opNorm_inr a
  have hker : (LinearMap.ker l : Set V) = Set.range j := by
    ext v
    obtain ⟨x, rfl⟩ := E.surjective v
    rw [SetLike.mem_coe, LinearMap.mem_ker, hl]
    constructor
    · exact fun h => ⟨x.snd, congrArg E (Unitization.ext (by simp [h]) (by simp))⟩
    · rintro ⟨a, ha⟩
      rw [← E.injective ha]
      simp
  have hc : IsClosed (LinearMap.ker l : Set V) := by
    rw [hker]; exact hj.isClosedEmbedding.isClosed_range
  obtain ⟨C, hC⟩ := exists_bound (E := LinearMap.range (L (A := A))) l hc
  exact ⟨C, fun x => by rw [← hl x]; exact hC (E x)⟩

theorem opNorm_add_le (x y : Unitization ℂ A) : opNorm (x + y) ≤ opNorm x + opNorm y := by
  rw [opNorm, map_add]; exact norm_add_le _ _

theorem opNorm_smul (z : ℂ) (x : Unitization ℂ A) : opNorm (z • x) = ‖z‖ * opNorm x := by
  rw [opNorm, map_smul]; exact norm_smul _ _

theorem opNorm_mul_le (x y : Unitization ℂ A) : opNorm (x * y) ≤ opNorm x * opNorm y := by
  rw [opNorm, L_mul]; exact ContinuousLinearMap.opNorm_comp_le _ _

theorem eq_smul_one_add (x : Unitization ℂ A) : x = inr x.snd + x.fst • 1 :=
  Unitization.ext (by simp) (by simp)

theorem opNorm_one [Nontrivial A] : opNorm (1 : Unitization ℂ A) = 1 := by
  rw [opNorm, L_one]; exact ContinuousLinearMap.norm_id

/-- Step 3. The larger algebra is complete. -/
theorem complete [Nontrivial A] (hA : ¬ HasOne A) (u : ℕ → Unitization ℂ A)
    (hu : ∀ ε > 0, ∃ n₀, ∀ m ≥ n₀, ∀ n ≥ n₀, opNorm (u m - u n) < ε) :
    ∃ x, ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, opNorm (u n - x) < ε := by
  obtain ⟨C, hC⟩ := exists_fst_bound hA
  have hC' : ∀ x : Unitization ℂ A, ‖x.fst‖ ≤ (|C| + 1) * opNorm x := fun x =>
    (hC x).trans (mul_le_mul_of_nonneg_right ((le_abs_self C).trans (by linarith)) (norm_nonneg _))
  have hK : 0 < |C| + 1 := by positivity
  have h1 : CauchySeq fun n => (u n).fst := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨n₀, h⟩ := hu (ε / (|C| + 1)) (by positivity)
    refine ⟨n₀, fun m hm n hn => ?_⟩
    rw [dist_eq_norm, ← fst_sub]
    refine (hC' _).trans_lt ?_
    have := h m hm n hn
    rwa [lt_div_iff₀' hK] at this
  have snd_le : ∀ x : Unitization ℂ A, ‖x.snd‖ ≤ opNorm x + ‖x.fst‖ := fun x => by
    have e : inr x.snd = x + (-x.fst) • (1 : Unitization ℂ A) := by
      conv_rhs => rw [eq_smul_one_add x]
      simp
    rw [← opNorm_inr, e]
    refine (opNorm_add_le _ _).trans ?_
    rw [opNorm_smul, opNorm_one, norm_neg, mul_one]
  have h2 : CauchySeq fun n => (u n).snd := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨n₀, h⟩ := hu (ε / 2) (by positivity)
    obtain ⟨n₁, h'⟩ := Metric.cauchySeq_iff.mp h1 (ε / 2) (by positivity)
    refine ⟨max n₀ n₁, fun m hm n hn => ?_⟩
    have a1 := h m (le_of_max_le_left hm) n (le_of_max_le_left hn)
    have a2 := h' m (le_of_max_le_right hm) n (le_of_max_le_right hn)
    rw [dist_eq_norm, ← fst_sub] at a2
    rw [dist_eq_norm, ← snd_sub]
    linarith [snd_le (u m - u n)]
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete h1
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete h2
  refine ⟨inr a + z • 1, fun ε hε => ?_⟩
  obtain ⟨n₀, h⟩ := Metric.tendsto_atTop.mp hz (ε / 2) (by positivity)
  obtain ⟨n₁, h'⟩ := Metric.tendsto_atTop.mp ha (ε / 2) (by positivity)
  refine ⟨max n₀ n₁, fun n hn => ?_⟩
  have a1 := h n (le_of_max_le_left hn)
  have a2 := h' n (le_of_max_le_right hn)
  rw [dist_eq_norm] at a1 a2
  have e : u n - (inr a + z • 1) = inr ((u n).snd - a) + ((u n).fst - z) • 1 := by
    conv_lhs => rw [eq_smul_one_add (u n)]
    rw [Unitization.inr_sub, sub_smul]; abel
  rw [e]
  refine (opNorm_add_le _ _).trans_lt ?_
  rw [opNorm_inr, opNorm_smul, opNorm_one, mul_one]
  linarith

/-- Step 4. First inequality. -/
theorem sq_opNorm_le (x : Unitization ℂ A) : opNorm x ^ 2 ≤ opNorm (star x * x) := by
  have key : ∀ b, ‖L x b‖ ^ 2 ≤ opNorm (star x * x) * ‖b‖ ^ 2 := fun b => by
    have e : star (L x b) * L x b = star b * L (star x * x) b := by
      apply Unitization.inr_injective (R := ℂ)
      rw [Unitization.inr_mul, Unitization.inr_star, inr_L, Unitization.inr_mul, inr_L, star_mul,
        Unitization.inr_star]
      simp only [mul_assoc]
    have h : ‖L (star x * x) b‖ ≤ opNorm (star x * x) * ‖b‖ :=
      ContinuousLinearMap.le_opNorm (L (star x * x)) b
    calc ‖L x b‖ ^ 2 = ‖star b * L (star x * x) b‖ := by
          rw [← e, CStarRing.norm_star_mul_self, sq]
      _ ≤ ‖star b‖ * ‖L (star x * x) b‖ := norm_mul_le _ _
      _ ≤ ‖b‖ * (opNorm (star x * x) * ‖b‖) := by
          rw [norm_star]
          exact mul_le_mul_of_nonneg_left h (norm_nonneg b)
      _ = _ := by ring
  have h0 : 0 ≤ opNorm (star x * x) := norm_nonneg _
  have : opNorm x ≤ √(opNorm (star x * x)) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun b => ?_
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt h0]
    exact key b
  calc opNorm x ^ 2 ≤ √(opNorm (star x * x)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
    _ = _ := Real.sq_sqrt h0

theorem opNorm_le_star (x : Unitization ℂ A) : opNorm x ≤ opNorm (star x) := by
  have h := (sq_opNorm_le x).trans (opNorm_mul_le (star x) x)
  have h0 : 0 ≤ opNorm x := norm_nonneg _
  have h1 : 0 ≤ opNorm (star x) := norm_nonneg _
  by_contra! hlt
  nlinarith

/-- Step 4. The condition `‖x* x‖ = ‖x‖ ^ 2`. -/
theorem opNorm_star_mul_self (x : Unitization ℂ A) : opNorm (star x * x) = opNorm x ^ 2 := by
  refine le_antisymm ?_ (sq_opNorm_le x)
  have h : opNorm (star x) = opNorm x :=
    (by simpa using opNorm_le_star (star x) : opNorm (star x) ≤ opNorm x).antisymm
      (opNorm_le_star x)
  calc _ ≤ opNorm (star x) * opNorm x := opNorm_mul_le _ _
    _ = _ := by rw [h, sq]

theorem nontrivial_of_not_hasOne (hA : ¬ HasOne A) : Nontrivial A := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  exact hA ⟨0, fun a => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

theorem isCStarNorm (hA : ¬ HasOne A) : IsCStarNorm (opNorm (A := A)) := by
  have := nontrivial_of_not_hasOne hA
  exact
    { add_le := opNorm_add_le
      smul := opNorm_smul
      eq_zero := fun x hx => eq_zero_of_L hA (norm_eq_zero.mp hx)
      mul_le := opNorm_mul_le
      one := opNorm_one
      star_mul_self := opNorm_star_mul_self
      complete := complete hA }

/-- `ana.cstar.unitisation.proof`. The first two parts recall the product and the conjugation of
`Unitization ℂ A`. Then: there is exactly one C*-norm; it extends the norm of `A`; `A` is an ideal
that is closed under limits for this norm; the quotient is `ℂ`. -/
theorem unitisation (A : Type*) [NonUnitalCStarAlgebra A] (hA : ¬ HasOne A) :
    (∀ (a b : A) (l m : ℂ), (inl l + inr a : Unitization ℂ A) * (inl m + inr b) =
      inl (l * m) + inr (a * b + l • b + m • a)) ∧
    (∀ (a : A) (l : ℂ), star (inl l + inr a : Unitization ℂ A) = inl (star l) + inr (star a)) ∧
    (1 : Unitization ℂ A) = inl 1 + inr 0 ∧
    ∃ N : Unitization ℂ A → ℝ, IsCStarNorm N ∧ (∀ M, IsCStarNorm M → M = N) ∧
      (∀ a : A, N (inr a) = ‖a‖) ∧
      (∀ (u : ℕ → A) (x : Unitization ℂ A), Tendsto (fun n => N (inr (u n) - x)) atTop (𝓝 0) →
        ∃ a : A, x = inr a) ∧
      ((RingHom.ker (Unitization.fstHom ℂ A : Unitization ℂ A →+* ℂ) : Set (Unitization ℂ A)) = Set.range inr) ∧
      Nonempty ((Unitization ℂ A ⧸ RingHom.ker (Unitization.fstHom ℂ A : Unitization ℂ A →+* ℂ)) ≃ₐ[ℂ] ℂ) := by
  refine ⟨fun a b l m => Unitization.ext (by simp) (by simp; abel),
    fun a l => Unitization.ext (by simp) (by simp), Unitization.ext (by simp) (by simp),
    opNorm, isCStarNorm hA, fun M hM => hM.unique (isCStarNorm hA), opNorm_inr,
    fun u x h => ?_, ?_, ?_⟩
  · obtain ⟨C, hC⟩ := exists_fst_bound hA
    have h1 : ‖x.fst‖ ≤ 0 := by
      have := h.const_mul C
      rw [mul_zero] at this
      refine ge_of_tendsto' this fun n => ?_
      have := hC (inr (u n) - x)
      rwa [fst_sub, Unitization.fst_inr, zero_sub, norm_neg] at this
    exact ⟨x.snd, Unitization.ext (by simpa using h1) (by simp)⟩
  · ext x
    constructor
    · intro h
      have h : x.fst = 0 := h
      exact ⟨x.snd, Unitization.ext (by simp [h]) (by simp)⟩
    · rintro ⟨a, rfl⟩
      exact Unitization.fst_inr ℂ a
  · exact ⟨Ideal.quotientKerAlgEquivOfSurjective (f := Unitization.fstHom ℂ A)
      fun z => ⟨inl z, Unitization.fst_inl A z⟩⟩

open scoped ZeroAtInfty in
/-- The example in `ana.cstar.unitisation`: the functions on `ℝ` that tend to `0` have no identity,
and with the constants they are the continuous functions with equal limits at `±∞`. -/
theorem example_real : ¬ HasOne C₀(ℝ, ℂ) ∧
    ∃ Ψ : Unitization ℂ C₀(ℝ, ℂ) →⋆ₐ[ℂ] C(ℝ, ℂ), Function.Injective Ψ ∧
      (∀ (f : C₀(ℝ, ℂ)) (z : ℂ) (x : ℝ), Ψ (inl z + inr f) x = z + f x) ∧
      Set.range Ψ = {f : C(ℝ, ℂ) | ∃ l, Tendsto f atBot (𝓝 l) ∧ Tendsto f atTop (𝓝 l)} := by
  have lim : ∀ f : C₀(ℝ, ℂ), Tendsto f atBot (𝓝 0) ∧ Tendsto f atTop (𝓝 0) := fun f => by
    have := f.zero_at_infty'
    rwa [cocompact_eq_atBot_atTop, tendsto_sup] at this
  let ψ : C₀(ℝ, ℂ) →⋆ₙₐ[ℂ] C(ℝ, ℂ) :=
    { toFun := fun f => f.toContinuousMap
      map_smul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl
      map_star' := fun _ => rfl }
  let Ψ := Unitization.starLift ψ
  have hΨ : ∀ (x : Unitization ℂ C₀(ℝ, ℂ)) (t : ℝ), Ψ x t = x.fst + x.snd t := fun _ _ => rfl
  have limΨ : ∀ x, Tendsto (Ψ x) atBot (𝓝 x.fst) ∧ Tendsto (Ψ x) atTop (𝓝 x.fst) := fun x => by
    constructor
    · have := (lim x.snd).1.const_add x.fst
      rwa [add_zero] at this
    · have := (lim x.snd).2.const_add x.fst
      rwa [add_zero] at this
  refine ⟨?_, Ψ, fun x y h => ?_, fun f z x => by rw [hΨ]; simp, ?_⟩
  · rintro ⟨e, he⟩
    let g : C₀(ℝ, ℂ) := ⟨⟨fun t => ((1 + ‖t‖)⁻¹ : ℝ), by
      have h : ∀ t : ℝ, 1 + ‖t‖ ≠ 0 := fun t => by positivity
      exact Complex.continuous_ofReal.comp
        (Continuous.inv₀ (continuous_const.add continuous_norm) h)⟩, by
      have h1 : Tendsto (fun t : ℝ => (1 + ‖t‖)⁻¹) (cocompact ℝ) (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1 tendsto_norm_cocompact_atTop)
      have := (Complex.continuous_ofReal.tendsto 0).comp h1
      rwa [Complex.ofReal_zero] at this⟩
    have hg : ∀ t, g t ≠ 0 := fun t => by
      change (((1 + ‖t‖)⁻¹ : ℝ) : ℂ) ≠ 0
      exact Complex.ofReal_ne_zero.mpr (by positivity)
    have h1 : ∀ t, e t = 1 := fun t => by
      have : e t * g t = g t := congrArg (fun f : C₀(ℝ, ℂ) => f t) (he g).1
      exact mul_right_cancel₀ (hg t) (by rw [this, one_mul])
    have h2 := (lim e).2
    rw [show (e : ℝ → ℂ) = fun _ => 1 from funext h1] at h2
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h2)
  · have h1 : x.fst = y.fst := tendsto_nhds_unique (limΨ x).2 (h ▸ (limΨ y).2)
    refine Unitization.ext h1 (DFunLike.ext _ _ fun t => ?_)
    have := congrArg (fun f : C(ℝ, ℂ) => f t) h
    simp only [hΨ, h1] at this
    exact add_left_cancel this
  · ext f
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.fst, limΨ x⟩
    · rintro ⟨l, h1, h2⟩
      let g : C₀(ℝ, ℂ) := ⟨⟨fun t => f t - l, by fun_prop⟩, by
        rw [cocompact_eq_atBot_atTop, tendsto_sup]
        constructor
        · simpa using h1.sub_const l
        · simpa using h2.sub_const l⟩
      refine ⟨inl l + inr g, ContinuousMap.ext fun t => ?_⟩
      rw [hΨ]
      simp only [Unitization.fst_add, Unitization.fst_inl, Unitization.fst_inr, add_zero,
        Unitization.snd_add, Unitization.snd_inl, Unitization.snd_inr, zero_add]
      exact add_sub_cancel l (f t)

end Arche.Lessons.CStarAlgebras.Unitisation
