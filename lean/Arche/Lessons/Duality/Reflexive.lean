import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Tactic
import Arche.Lessons.Duality.Separation
import Arche.Lessons.Duality.Alaoglu
import Arche.Lessons.Duality.SequenceSpaces

/-! Reflexive spaces: the theorem of Goldstine, reflexivity as weak compactness of the unit ball,
and the sequence spaces. The map `J` is Mathlib's `NormedSpace.inclusionInDoubleDual`. -/

namespace Arche.Lessons.Duality.Reflexive

open Set Filter Topology Shared
open scoped ENNReal

universe u

/-- The dual space with its norm. -/
abbrev D (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] := StrongDual ℝ X

section General

/-- A linear function that vanishes where finitely many others vanish is a linear combination of
them. -/
theorem combination {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι] (L : ι → V →ₗ[ℝ] ℝ)
    (F : V →ₗ[ℝ] ℝ) (h : ∀ v, (∀ i, L i v = 0) → F v = 0) :
    ∃ c : ι → ℝ, ∀ v, F v = ∑ i, c i * L i v := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
    (mem_span_of_iInf_ker_le_ker (L := L) (K := F) fun v hv => h v fun i =>
      (Submodule.mem_iInf _).1 hv i)
  exact ⟨c, fun v => by rw [← hc]; simp⟩

/-- The closure of a convex set is convex in a topology given by seminorms. -/
theorem convex_closure {V ι : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    {p : SeminormFamily ℝ V ι} (hp : WithSeminorms p) {S : Set V} (hS : Convex ℝ S) :
    Convex ℝ (closure S) := by
  have := hp.isTopologicalAddGroup
  have := hp.continuousSMul
  exact hS.closure

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- `J x` is the function `f ↦ f x` on the dual space. -/
noncomputable abbrev J (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : X →L[ℝ] D (D X) :=
  NormedSpace.inclusionInDoubleDual ℝ X

theorem J_apply (x : X) (f : D X) : J X x f = f x := rfl

/-- `‖J x‖ = ‖x‖`, since some `f` of norm `1` has `f x = ‖x‖`. -/
theorem norm_J (x : X) : ‖J X x‖ = ‖x‖ := by
  refine le_antisymm ((J X x).opNorm_le_bound (norm_nonneg x) fun f => ?_) ?_
  · rw [J_apply, mul_comm]
    exact f.le_opNorm x
  · by_cases hx : x = 0
    · simp [hx]
    · obtain ⟨f, hf, hfx⟩ := Extension.norming x hx
      have := (J X x).le_opNorm f
      rwa [J_apply, hfx, hf, norm_norm, mul_one] at this

/-- The unit ball of `X**` as a set in the weak-star topology. -/
def ball (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Set (WeakDual ℝ (D X)) :=
  {ψ | ‖WeakDual.toStrongDual ψ‖ ≤ 1}

/-- The map `J` into `X**` with the weak-star topology. -/
noncomputable def j (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    X →ₗ[ℝ] WeakDual ℝ (D X) := StrongDual.toWeakDual.toLinearMap.comp (J X).toLinearMap

theorem j_apply (x : X) (f : D X) : j X x f = f x := rfl

/-- The image `J(B)` of the unit ball. -/
noncomputable def imageBall (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Set (WeakDual ℝ (D X)) :=
  j X '' Metric.closedBall 0 1

/-- Step 1. A weak-star continuous linear function on `X**` is the evaluation at some `f ∈ X*`. -/
theorem weak_star_functional (F : WeakDual ℝ (D X) →L[ℝ] ℝ) : ∃ f : D X, ∀ ψ, F ψ = ψ f := by
  obtain ⟨s, C, h⟩ := (Separation.continuous_iff_bound
    (WeakDual.withSeminorms ℝ (D X)) F.toLinearMap).1 F.continuous
  -- `F` vanishes where the evaluations at the finitely many `f_i` all vanish
  have ker (ψ : WeakDual ℝ (D X)) (hψ : ∀ f : s, ψ f = 0) : F ψ = 0 := by
    have zero : s.sup (WeakDual.seminormFamily ℝ (D X)) ψ ≤ 0 :=
      Seminorm.finset_sup_apply_le le_rfl fun f hf => by
        rw [WeakDual.seminormFamily_apply, hψ ⟨f, hf⟩, norm_zero]
    have zero := le_antisymm zero (apply_nonneg _ _)
    have := h ψ
    rw [zero, mul_zero] at this
    exact abs_nonpos_iff.1 this
  -- by linear algebra it is a linear combination of them
  obtain ⟨c, hc⟩ := combination (V := WeakDual ℝ (D X))
    (fun f : s => (WeakDual.pairing ℝ (D X)).flip f) F.toLinearMap ker
  refine ⟨∑ i, c i • (i : D X), fun ψ => (hc ψ).trans ?_⟩
  rw [map_sum]
  exact Finset.sum_congr rfl fun f _ => (map_smul ψ (c f) (f : D X)).symm

/-- The norm of `f ∈ X*` is the supremum of `f` on the unit ball. -/
theorem norm_le_of_ball (f : D X) {M : ℝ} (h : ∀ x : X, ‖x‖ ≤ 1 → f x ≤ M) : ‖f‖ ≤ M := by
  have h0 : 0 ≤ M := by simpa using h 0 (by simp)
  refine ContinuousLinearMap.opNorm_le_of_unit_norm h0 fun x hx => abs_le.2 ⟨?_, h x hx.le⟩
  have := h (-x) (by rw [norm_neg]; exact hx.le)
  rw [map_neg] at this
  linarith

/-- Step 2, the separation: a point `ψ` outside the closure of `J(B)` and some `f ∈ X*` with
`f ≤ M < ψ f` on `B`. -/
theorem separate_point (ψ : WeakDual ℝ (D X)) (hn : ψ ∉ closure (imageBall X)) :
    ∃ (f : D X) (M : ℝ), (∀ x : X, ‖x‖ ≤ 1 → f x ≤ M) ∧ M < ψ f := by
  have conv : Convex ℝ (closure (imageBall X)) :=
    convex_closure (WeakDual.withSeminorms ℝ (D X))
      ((convex_closedBall (0 : X) 1).linear_image (j X))
  have zero : (0 : X) ∈ Metric.closedBall (0 : X) 1 := by simp
  obtain ⟨F, c, c', h1, h2, h3⟩ := Separation.separate_compact (WeakDual.withSeminorms ℝ (D X))
    (convex_singleton ψ) conv (disjoint_singleton_left.2 hn) (singleton_nonempty ψ)
    ⟨_, subset_closure ⟨0, zero, rfl⟩⟩ isCompact_singleton isClosed_closure
  obtain ⟨g, hg⟩ := weak_star_functional F
  -- `f = -g` has `ψ f > sup_B f`
  have sup (x : X) (hx : ‖x‖ ≤ 1) : (-g) x ≤ -c' := by
    have := h3 (j X x) (subset_closure ⟨x, by simpa using hx, rfl⟩)
    rw [hg, j_apply] at this
    change -(g x) ≤ _
    linarith
  have value : -c' < ψ (-g) := by
    have := (h1 ψ rfl).trans_lt h2
    rw [hg] at this
    rw [map_neg]
    linarith
  exact ⟨-g, -c', sup, value⟩

/-- Step 2, part (a), Goldstine: a point of the ball outside the closure of `J(B)` would be
separated from it by some `f ∈ X*`. -/
theorem goldstine : ball X ⊆ closure (imageBall X) := by
  intro ψ hψ
  by_contra hn
  obtain ⟨f, M, sup, value⟩ := separate_point ψ hn
  have norm : ‖f‖ ≤ M := norm_le_of_ball f sup
  have le : ψ f ≤ ‖f‖ := (le_abs_self _).trans <| by
    simpa using (WeakDual.toStrongDual ψ).le_of_opNorm_le hψ f
  linarith

/-- The weak topology of `X` is the one that `X` inherits from the weak-star topology of `X**`. -/
theorem inducing : IsInducing fun x : WeakSpace ℝ X => j X ((toWeakSpace ℝ X).symm x) := by
  have star : IsInducing fun (ψ : WeakDual ℝ (D X)) (f : D X) => ψ f := ⟨rfl⟩
  exact (star.of_comp_iff).1 ⟨rfl⟩

theorem image_weak : (fun x : WeakSpace ℝ X => j X ((toWeakSpace ℝ X).symm x)) ''
    (toWeakSpace ℝ X '' Metric.closedBall 0 1) = imageBall X := by
  rw [image_image]
  rfl

/-- Step 3, part (b): reflexive exactly if the unit ball is weakly compact. -/
theorem reflexive_iff : Function.Surjective (J X) ↔
    IsCompact (toWeakSpace ℝ X '' Metric.closedBall (0 : X) 1) := by
  rw [inducing.isCompact_iff, image_weak]
  constructor
  · -- `J(B)` is the whole unit ball of `X**`, which is compact
    intro surj
    have : imageBall X = ball X := by
      ext ψ
      constructor
      · rintro ⟨x, hx, rfl⟩
        change ‖J X x‖ ≤ 1
        rw [norm_J]
        simpa using hx
      · intro hψ
        obtain ⟨x, hx⟩ := surj (WeakDual.toStrongDual ψ)
        refine ⟨x, ?_, congrArg StrongDual.toWeakDual hx⟩
        rw [mem_closedBall_zero_iff, ← norm_J, hx]
        exact hψ
    rw [this]
    exact (Alaoglu.alaoglu (D X)).1
  · -- `J(B)` is compact, so closed, so the whole unit ball
    intro compact ψ
    have all : ball X ⊆ imageBall X := by
      have := goldstine (X := X)
      rwa [compact.isClosed.closure_eq] at this
    by_cases h0 : ψ = 0
    · exact ⟨0, by rw [h0, map_zero]⟩
    have hn : ‖ψ‖ ≠ 0 := norm_ne_zero_iff.2 h0
    obtain ⟨x, -, hx⟩ := all (show StrongDual.toWeakDual (‖ψ‖⁻¹ • ψ) ∈ ball X from by
      change ‖‖ψ‖⁻¹ • ψ‖ ≤ 1
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn])
    have hx : J X x = ‖ψ‖⁻¹ • ψ := hx
    exact ⟨‖ψ‖ • x, by rw [map_smul, hx, smul_smul, mul_inv_cancel₀ hn, one_smul]⟩

end General

/-! ### Step 4. Sequence spaces -/

/-- For `1 < p < ∞` there is a conjugate exponent `q` with `1 ≤ q < ∞`. -/
theorem exists_conjugate {p : ℝ≥0∞} (h1 : 1 < p) :
    ∃ q : ℝ≥0∞, 1 ≤ q ∧ q ≠ ∞ ∧ p⁻¹ + q⁻¹ = 1 := by
  have hp : p⁻¹ < 1 := ENNReal.inv_lt_one.2 h1
  refine ⟨(1 - p⁻¹)⁻¹, ENNReal.one_le_inv.2 tsub_le_self,
    ENNReal.inv_ne_top.2 (tsub_pos_of_lt hp).ne', ?_⟩
  rw [inv_inv, add_tsub_cancel_of_le hp.le]

/-- `ℓ^p` is reflexive for `1 < p < ∞`: for `ψ` in the bidual, `y ↦ ψ (φ_y)` is a continuous
linear function on `ℓ^q`, so it is given by some `x ∈ ℓ^p`. -/
theorem lp_reflexive (p : ℝ≥0∞) [Fact (1 ≤ p)] (h1 : 1 < p) (hp : p ≠ ∞) :
    Function.Surjective (J (ell p)) := by
  intro ψ
  obtain ⟨q, hq1, hq, hpq⟩ := exists_conjugate h1
  have : Fact (1 ≤ q) := ⟨hq1⟩
  obtain ⟨Φ, hΦ, nΦ⟩ := SequenceSpaces.sequence_spaces.1 p q hp hpq
  obtain ⟨Ψ, hΨ, -⟩ := SequenceSpaces.sequence_spaces.1 q p hq (by rwa [add_comm])
  let φ : ell q ≃ₗᵢ[ℝ] D (ell p) := ⟨Φ, nΦ⟩
  let G : ell q →L[ℝ] ℝ := ψ.comp (φ : ell q →L[ℝ] D (ell p))
  obtain ⟨x, hx⟩ := Ψ.surjective G
  refine ⟨x, ?_⟩
  ext f
  obtain ⟨y, rfl⟩ := Φ.surjective f
  have e : Ψ x y = ψ (Φ y) := congrArg (fun T : ell q →L[ℝ] ℝ => T y) hx
  rw [J_apply, ← e]
  exact (hΦ y x).unique ((hΨ x y).congr_fun fun n => mul_comm _ _)

/-- `c₀` is not reflexive: the sequence `(1,1,…)` gives an element of the bidual that does not
come from `c₀`. -/
theorem c0_not_reflexive : ¬ Function.Surjective (J c0) := by
  intro surj
  obtain ⟨Φ, hΦ, nΦ⟩ := SequenceSpaces.sequence_spaces.2.1
  obtain ⟨Θ, hΘ, -⟩ := SequenceSpaces.sequence_spaces.1 1 ∞ ENNReal.one_ne_top (by simp)
  let φ : ell 1 ≃ₗᵢ[ℝ] D c0 := ⟨Φ, nΦ⟩
  let ψ : D (D c0) := (Θ SequenceSpaces.ones).comp (φ.symm : D c0 →L[ℝ] ell 1)
  obtain ⟨x, hx⟩ := surj ψ
  obtain ⟨n, hn⟩ := exists_ne_one x
  apply hn
  -- the value at `φ_{e_n}` is `x n` and `1`
  have h1 : Φ (unitSeq 1 n) x = (x : ell ∞) n := by
    refine (hΦ _ x).unique ?_
    convert hasSum_ite_eq n ((x : ell ∞) n) using 2 with m
    rw [unit_apply]
    split_ifs with h
    · rw [h, mul_one]
    · rw [mul_zero]
  have h2 : Θ SequenceSpaces.ones (unitSeq 1 n) = 1 := by
    refine (hΘ _ _).unique ?_
    convert hasSum_ite_eq n (1 : ℝ) using 2 with m
    rw [unit_apply]
    exact mul_one _
  have h3 : ψ (Φ (unitSeq 1 n)) = Θ SequenceSpaces.ones (unitSeq 1 n) :=
    congrArg (Θ SequenceSpaces.ones) (φ.symm_apply_apply (unitSeq 1 n))
  rw [← h1, ← h2, ← h3, ← hx, J_apply]

/-- `ℓ^1` is not reflexive: otherwise every continuous linear function on `ℓ^∞` would be given
by an element of `ℓ^1`. -/
theorem l1_not_reflexive : ¬ Function.Surjective (J (ell 1)) := by
  intro surj
  obtain ⟨Φ, hΦ, nΦ⟩ := SequenceSpaces.sequence_spaces.1 1 ∞ ENNReal.one_ne_top (by simp)
  obtain ⟨φ, hφ⟩ := SequenceSpaces.sequence_spaces.2.2
  let Λ : ell ∞ ≃ₗᵢ[ℝ] D (ell 1) := ⟨Φ, nΦ⟩
  obtain ⟨y, hy⟩ := surj (φ.comp (Λ.symm : D (ell 1) →L[ℝ] ell ∞))
  obtain ⟨x, hx⟩ := hφ y
  apply hx
  have h1 : J (ell 1) y (Φ x) = φ x := by
    rw [hy]
    exact congrArg φ (Λ.symm_apply_apply x)
  rw [← h1, J_apply, ← (hΦ x y).tsum_eq]
  exact tsum_congr fun n => mul_comm _ _

/-- `ana.duality.reflexive.proof`. For a real Banach space `X` with the closed unit ball `B`:
`‖J x‖ = ‖x‖`; (a) `J(B)` lies in the unit ball of `X**` and is dense in it for the weak-star
topology; (b) `J` is surjective exactly if `B` is weakly compact. (c) `ℓ^p` is reflexive for
`1 < p < ∞`, and `c₀` and `ℓ^1` are not. -/
theorem reflexive :
    (∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
      (∀ (x : X) (f : D X), J X x f = f x) ∧ (∀ x : X, ‖J X x‖ = ‖x‖) ∧
      (imageBall X ⊆ ball X ∧ ball X ⊆ closure (imageBall X)) ∧
      (Function.Surjective (J X) ↔
        IsCompact (toWeakSpace ℝ X '' Metric.closedBall (0 : X) 1))) ∧
    (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 1 < p → p ≠ ∞ → Function.Surjective (J (ell p))) ∧
    ¬ Function.Surjective (J c0) ∧ ¬ Function.Surjective (J (ell 1)) := by
  refine ⟨fun X _ _ _ => ⟨J_apply, norm_J, ⟨?_, goldstine⟩, reflexive_iff⟩,
    fun p _ h1 hp => lp_reflexive p h1 hp, c0_not_reflexive, l1_not_reflexive⟩
  rintro _ ⟨x, hx, rfl⟩
  change ‖J X x‖ ≤ 1
  rw [norm_J]
  simpa using hx

end Arche.Lessons.Duality.Reflexive
