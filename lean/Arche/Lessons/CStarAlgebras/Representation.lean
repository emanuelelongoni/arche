import Arche.Lessons.CStarAlgebras.EnoughStates
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Every C*-algebra is an algebra of operators

`ana.cstar.representation`. The Hilbert space of one state is Mathlib's GNS construction. The bound
`‖π a‖ ≤ ‖a‖` and the invariance of the norm are taken from `Identity.lean`.
-/

universe u

namespace Arche.Lessons.CStarAlgebras.Representation

open Arche.Lessons.CStarAlgebras
open Arche.Lessons.CStarAlgebras.Positive Arche.Lessons.CStarAlgebras.EnoughStates
open scoped InnerProductSpace

/-- A representation of `A` on a Hilbert space, with the space as a part of the data. -/
structure Rep (A : Type u) [CStarAlgebra A] where
  /-- the Hilbert space -/
  H : Type u
  [normed : NormedAddCommGroup H]
  [inner : InnerProductSpace ℂ H]
  [complete : CompleteSpace H]
  /-- the action -/
  π : A →⋆ₐ[ℂ] (H →L[ℂ] H)

attribute [instance] Rep.normed Rep.inner Rep.complete

section GNS

variable {A : Type u} [CStarAlgebra A]

open scoped ComplexOrder in
/-- The construction of Gelfand, Naimark and Segal for one state (`ana.banach-algebras.states`). -/
theorem exists_gns {ω : A →ₗ[ℂ] ℂ} (hω : IsState ω) : ∃ (R : Rep A) (v : R.H), ‖v‖ = 1 ∧
    (∀ a, ω a = ⟪v, R.π a v⟫_ℂ) ∧ DenseRange fun a => R.π a v := by
  let _ := CStarAlgebra.spectralOrder A
  have _ := CStarAlgebra.spectralOrderedRing A
  let f : A →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀ ω fun a ha => by
    obtain ⟨x, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
    obtain ⟨t, ht, e⟩ := hω.1 x
    rw [e]
    exact_mod_cast ht
  have hf : ∀ a, f a = ω a := fun _ => rfl
  let v : f.GNS := (f.toPreGNS 1 : f.PreGNS)
  have hv : ∀ a, f.gnsStarAlgHom a v = (f.toPreGNS a : f.PreGNS) := fun a => by
    simp [v]
  have hin : ∀ a, ω a = ⟪v, f.gnsStarAlgHom a v⟫_ℂ := fun a => by
    rw [hv, UniformSpace.Completion.inner_coe, PositiveLinearMap.preGNS_inner_def]
    simp [hf]
  refine ⟨⟨f.GNS, f.gnsStarAlgHom⟩, v, ?_, hin, ?_⟩
  · have h := hin 1
    rw [hω.2, map_one] at h
    change 1 = ⟪v, v⟫_ℂ at h
    rw [inner_self_eq_norm_sq_to_K] at h
    have h' : ‖v‖ ^ 2 = 1 := by
      have := congrArg Complex.re h
      simpa [← Complex.ofReal_pow] using this.symm
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg v) two_ne_zero).mp h'
  · have : (fun a => f.gnsStarAlgHom a v) =
        ((↑) : f.PreGNS → f.GNS) ∘ f.toPreGNS := funext hv
    change DenseRange (fun a => f.gnsStarAlgHom a v)
    rw [this]
    exact UniformSpace.Completion.denseRange_coe.comp f.toPreGNS.surjective.denseRange
      (UniformSpace.Completion.continuous_coe _)

end GNS

section Sum

variable {A : Type u} [CStarAlgebra A] [Nontrivial A]

/-- A representation does not increase the norm; the space `0` is allowed here. -/
theorem Rep.norm_le (R : Rep A) (a : A) : ‖R.π a‖ ≤ ‖a‖ := by
  rcases subsingleton_or_nontrivial R.H with h | h
  · rw [Subsingleton.elim (R.π a) 0, norm_zero]
    exact norm_nonneg a
  · exact Identity.norm_le R.π a

variable {ι : Type u} (R : ι → Rep A)

/-- The families `(x i)` with `x i ∈ H i` and `∑ ‖x i‖ ^ 2 < ∞`. -/
abbrev SumSpace := lp (fun i => (R i).H) 2

/-- The action of `a` in each component. -/
noncomputable def sumOp (a : A) : SumSpace R →L[ℂ] SumSpace R :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun i => (R i).π a (x i), by
        refine Memℓp.mono' ((lp.memℓp x).norm.const_mul ‖a‖) fun i => ?_
        exact (((R i).π a).le_of_opNorm_le ((R i).norm_le a) _).trans (le_abs_self _)⟩
      map_add' := fun x y => by ext i; simp
      map_smul' := fun z x => by ext i; simp }
    ‖a‖ fun x => by
      refine (lp.norm_mono two_ne_zero (y := (‖a‖ : ℂ) • x) fun i => ?_).trans
        (by rw [norm_smul, Complex.norm_real, norm_norm])
      change ‖(R i).π a (x i)‖ ≤ ‖(‖a‖ : ℂ) • x i‖
      rw [norm_smul, Complex.norm_real, norm_norm]
      exact ((R i).π a).le_of_opNorm_le ((R i).norm_le a) _

theorem sumOp_apply (a : A) (x : SumSpace R) (i : ι) : sumOp R a x i = (R i).π a (x i) := rfl

/-- The direct sum of a family of representations. -/
noncomputable def sum : Rep A where
  H := SumSpace R
  π :=
    { toFun := sumOp R
      map_one' := by ext x i; simp [sumOp_apply]
      map_mul' := fun a b => by ext x i; simp [sumOp_apply]
      map_zero' := by ext x i; simp [sumOp_apply]
      map_add' := fun a b => by ext x i; simp [sumOp_apply]
      commutes' := fun z => by ext x i; simp [sumOp_apply, Algebra.algebraMap_eq_smul_one]
      map_star' := fun a => by
        refine (ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun x y => ?_
        rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
        refine tsum_congr fun i => ?_
        rw [sumOp_apply, sumOp_apply, map_star, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_left] }

/-- Each summand is seen in the norm of the sum. -/
theorem norm_le_sum (a : A) (i : ι) : ‖(R i).π a‖ ≤ ‖(sum R).π a‖ := by
  classical
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  change _ ≤ ‖sumOp R a‖ * _
  have h1 : sumOp R a (lp.single 2 i x) i = (R i).π a x := by
    change (R i).π a ((lp.single 2 i x : SumSpace R) i) = _
    rw [lp.single_apply_self]
  calc ‖(R i).π a x‖ = ‖sumOp R a (lp.single 2 i x) i‖ := by rw [h1]
    _ ≤ ‖sumOp R a (lp.single 2 i x)‖ := lp.norm_apply_le_norm two_ne_zero _ i
    _ ≤ ‖sumOp R a‖ * ‖(lp.single 2 i x : SumSpace R)‖ := ContinuousLinearMap.le_opNorm _ _
    _ = _ := by rw [lp.norm_single (by norm_num)]

end Sum

section Main

variable (A : Type u) [CStarAlgebra A] [Nontrivial A]

/-- The set of all states. -/
abbrev States := {ω : A →ₗ[ℂ] ℂ // IsState ω}

variable {A}

/-- The representation of a state. -/
noncomputable def stateRep (ω : States A) : Rep A := (exists_gns ω.2).choose

omit [Nontrivial A] in
theorem stateRep_spec (ω : States A) : ∃ v : (stateRep ω).H, ‖v‖ = 1 ∧
    (∀ a, ω.1 a = ⟪v, (stateRep ω).π a v⟫_ℂ) ∧ DenseRange fun a => (stateRep ω).π a v :=
  (exists_gns ω.2).choose_spec

/-- Step 1. For each `a` the representation of some state keeps the norm of `a`. -/
theorem exists_norm_eq (a : A) : ∃ ω : States A, ‖(stateRep ω).π a‖ = ‖a‖ := by
  obtain ⟨ω, hω, h⟩ := exists_state_star_mul_self a
  refine ⟨⟨ω, hω⟩, ((stateRep _).norm_le a).antisymm ?_⟩
  have spec := stateRep_spec ⟨ω, hω⟩
  generalize stateRep ⟨ω, hω⟩ = R at spec ⊢
  obtain ⟨v, hv, hin, -⟩ := spec
  change ∀ a, ω a = ⟪v, R.π a v⟫_ℂ at hin
  have e : (‖R.π a v‖ ^ 2 : ℝ) = ‖a‖ ^ 2 := by
    have h1 := hin (star a * a)
    rw [h, map_mul, map_star, ContinuousLinearMap.star_eq_adjoint] at h1
    change _ = ⟪v, ContinuousLinearMap.adjoint (R.π a) (R.π a v)⟫_ℂ at h1
    rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K] at h1
    have := congrArg Complex.re h1
    simpa [← Complex.ofReal_pow] using this.symm
  rw [← (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e]
  exact (R.π a).unit_le_opNorm v hv.le

/-- A representation that keeps the norm lives on a space different from `0`, and its image is
closed. -/
theorem Rep.nontrivial_of_injective (R : Rep A) (h : Function.Injective R.π) : Nontrivial R.H := by
  by_contra hn
  rw [not_nontrivial_iff_subsingleton] at hn
  exact one_ne_zero (h (Subsingleton.elim (R.π 1) (R.π 0)))

/-- Step 2. The sum over all states keeps every norm. -/
theorem norm_sum_states (a : A) : ‖(sum (stateRep (A := A))).π a‖ = ‖a‖ := by
  refine (Rep.norm_le _ a).antisymm ?_
  obtain ⟨ω, h⟩ := exists_norm_eq a
  rw [← h]
  exact norm_le_sum _ a ω

omit [Nontrivial A] in
/-- Step 3. The Hilbert space of a state has finite dimension if `A` has. -/
theorem finiteDimensional_stateRep [FiniteDimensional ℂ A] (ω : States A) :
    FiniteDimensional ℂ (stateRep ω).H := by
  have spec := stateRep_spec ω
  generalize stateRep ω = R at spec ⊢
  obtain ⟨v, -, -, hd⟩ := spec
  let L : A →ₗ[ℂ] R.H :=
    { toFun := fun a => R.π a v
      map_add' := fun a b => by rw [map_add]; rfl
      map_smul' := fun z a => by rw [map_smul]; rfl }
  have hc : IsClosed (LinearMap.range L : Set R.H) := Submodule.isClosed_of_finiteDimensional _
  have htop : LinearMap.range L = ⊤ := by
    refine SetLike.coe_injective ?_
    rw [← hc.closure_eq]
    exact hd.closure_range
  exact Module.Finite.of_surjective L (LinearMap.range_eq_top.mp htop)

/-- Step 3. The elements that all representations of a finite set of states send to `0`. -/
noncomputable def killed (F : Finset (States A)) : Submodule ℂ A where
  carrier := {a | ∀ ω ∈ F, (stateRep ω).π a = 0}
  zero_mem' := fun ω _ => map_zero _
  add_mem' := fun ha hb ω hω => by rw [map_add, ha ω hω, hb ω hω, add_zero]
  smul_mem' := fun z a ha ω hω => by rw [map_smul, ha ω hω, smul_zero]

/-- Step 3. Finitely many states are enough. -/
theorem exists_finset [FiniteDimensional ℂ A] : ∃ F : Finset (States A), killed F = ⊥ := by
  classical
  let d : Finset (States A) → ℕ := fun F => Module.finrank ℂ (killed F)
  let F := Function.argmin d
  refine ⟨F, (Submodule.eq_bot_iff _).mpr fun a ha => ?_⟩
  by_contra h0
  obtain ⟨ω, hω⟩ := exists_norm_eq a
  have hlt : killed (insert ω F) < killed F := by
    refine lt_of_le_of_ne (fun b hb η hη => hb η (Finset.mem_insert_of_mem hη)) fun h => ?_
    have : a ∈ killed (insert ω F) := h ▸ ha
    rw [this ω (Finset.mem_insert_self _ _), norm_zero] at hω
    exact h0 (norm_eq_zero.mp hω.symm)
  exact absurd (Submodule.finrank_lt_finrank_of_lt hlt) (not_lt.mpr (Function.argmin_le d _))

/-- Step 3. An injective representation on a space of finite dimension. -/
theorem exists_finiteDimensional [FiniteDimensional ℂ A] :
    ∃ R : Rep A, FiniteDimensional ℂ R.H ∧ Function.Injective R.π := by
  obtain ⟨F, hF⟩ := exists_finset (A := A)
  let S : F → Rep A := fun ω => stateRep ω.1
  refine ⟨sum S, ?_, (injective_iff_map_eq_zero _).mpr fun a ha => ?_⟩
  · have : ∀ i, FiniteDimensional ℂ (S i).H := fun i => finiteDimensional_stateRep i.1
    let L : SumSpace S →ₗ[ℂ] ∀ i, (S i).H :=
      { toFun := fun x i => x i
        map_add' := fun x y => by ext i; simp
        map_smul' := fun z x => by ext i; simp }
    exact FiniteDimensional.of_injective L fun x y h => lp.ext h
  · have : a ∈ killed F := fun ω hω => by
      have := norm_le_sum S a ⟨ω, hω⟩
      rw [ha, norm_zero] at this
      exact norm_le_zero_iff.mp this
    rwa [hF, Submodule.mem_bot] at this

end Main

/-- `ana.cstar.representation.proof`. The conclusions `IsClosed` and the statement on adjoints
describe the algebra `π(A)`. -/
theorem representation (A : Type u) [CStarAlgebra A] [Nontrivial A] :
    (∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)), Nontrivial H ∧ (∀ a, ‖π a‖ = ‖a‖) ∧ Function.Injective π ∧
        IsClosed (Set.range π) ∧
        ∀ T ∈ Set.range π, ContinuousLinearMap.adjoint T ∈ Set.range π) ∧
    (FiniteDimensional ℂ A →
      ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
        (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)), FiniteDimensional ℂ H ∧ Nontrivial H ∧ (∀ a, ‖π a‖ = ‖a‖) ∧
          Function.Injective π ∧ IsClosed (Set.range π) ∧
          ∀ T ∈ Set.range π, ContinuousLinearMap.adjoint T ∈ Set.range π) := by
  have adj : ∀ (R : Rep A), ∀ T ∈ Set.range R.π,
      ContinuousLinearMap.adjoint T ∈ Set.range R.π := by
    rintro R _ ⟨a, rfl⟩
    exact ⟨star a, by rw [map_star, ContinuousLinearMap.star_eq_adjoint]⟩
  constructor
  · let R := sum (stateRep (A := A))
    have hR : ∀ a, ‖R.π a‖ = ‖a‖ := norm_sum_states
    have hi : Function.Injective R.π := (AddMonoidHomClass.isometry_of_norm R.π hR).injective
    have := R.nontrivial_of_injective hi
    exact ⟨R.H, _, _, _, R.π, this, hR, hi, Identity.isClosed_range_of_norm_eq R.π hR, adj R⟩
  · intro hA
    obtain ⟨R, hf, hi⟩ := exists_finiteDimensional (A := A)
    have := R.nontrivial_of_injective hi
    have hR := Identity.norm_eq R.π hi
    exact ⟨R.H, _, _, _, R.π, hf, this, hR, hi, Identity.isClosed_range_of_norm_eq R.π hR, adj R⟩

end Arche.Lessons.CStarAlgebras.Representation
