import Arche.Lessons.CStarAlgebras.Unitisation
import Mathlib.Analysis.CStarAlgebra.GelfandDuality

/-!
# Commutative algebras without an identity

`ana.cstar.commutative`. The theorem for algebras with an identity is Mathlib's
`gelfandStarTransform`; Mathlib's nonunital version is not used. The larger algebra has the norm of
`Unitisation.lean`.
-/

namespace Arche.Lessons.CStarAlgebras.Commutative

open Filter Topology
open Arche.Lessons.CStarAlgebras.Identity Arche.Lessons.CStarAlgebras.Unitisation
open WeakDual WeakDual.CharacterSpace
open scoped ZeroAtInfty

section Characters

variable (A : Type*) [NonUnitalCStarAlgebra A]

/-- The nonzero multiplicative linear maps `A → ℂ`; nothing is assumed about continuity. -/
def X : Type _ := {χ : A →ₗ[ℂ] ℂ // (∀ a b, χ (a * b) = χ a * χ b) ∧ χ ≠ 0}

/-- The coarsest topology for which all `χ ↦ χ a` are continuous. -/
noncomputable instance : TopologicalSpace (X A) :=
  ⨅ a : A, .induced (fun χ => χ.1 a) UniformSpace.toTopologicalSpace

variable {A}

theorem continuous_eval (a : A) : Continuous fun χ : X A => χ.1 a :=
  continuous_iff_le_induced.mpr (iInf_le _ a)

theorem isInducing_eval : IsInducing fun (χ : X A) (a : A) => χ.1 a := by
  refine ⟨?_⟩
  rw [Pi.topologicalSpace, induced_iInf]
  exact iInf_congr fun a => by rw [induced_compose]; rfl

theorem X.ext {χ η : X A} (h : ∀ a, χ.1 a = η.1 a) : χ = η := Subtype.ext (LinearMap.ext h)

/-- What the theorem asserts about `A`, without the assertion on compactness. -/
def Duality (A : Type*) [NonUnitalCStarAlgebra A] : Prop :=
  T2Space (X A) ∧ LocallyCompactSpace (X A) ∧
    ∃ φ : A →⋆ₙₐ[ℂ] C₀(X A, ℂ), Function.Bijective φ ∧ (∀ a χ, φ a χ = χ.1 a) ∧
      ∀ a, ‖φ a‖ = ‖a‖

end Characters

/-- The common part of steps 1, 2 and 3. Let `A` lie in the commutative C*-algebra `B` with an
identity, let `F` extend the elements of `X` to characters of `B` such that all characters that do
not vanish on `A` occur, and let `A` contain the elements at which all other characters vanish. Then
`X` is an open subset of the compact space of characters of `B`, and `A` is `C₀(X)`. -/
theorem duality_of_embedding {A B : Type*} [NonUnitalCStarAlgebra A] [iB : CStarAlgebra B]
    (comm : ∀ x y : B, x * y = y * x) (i : A →⋆ₙₐ[ℂ] B) (hi : ∀ a, ‖i a‖ = ‖a‖)
    (F : X A → (B →ₐ[ℂ] ℂ)) (hF : ∀ χ a, F χ (i a) = χ.1 a)
    (hFc : ∀ b, Continuous fun χ => F χ b)
    (hr : ∀ f : B →ₐ[ℂ] ℂ, (∃ a, f (i a) ≠ 0) → ∃ χ, F χ = f)
    (hker : ∀ b, (∀ f : B →ₐ[ℂ] ℂ, (∀ a, f (i a) = 0) → f b = 0) → ∃ a, i a = b) :
    Duality A ∧ ((∀ f : B →ₐ[ℂ] ℂ, ∃ a, f (i a) ≠ 0) → CompactSpace (X A)) := by
  let _ : CommCStarAlgebra B := { iB with mul_comm := comm }
  let G := gelfandStarTransform B
  have hG : ∀ b (f : characterSpace ℂ B), G b f = f b := fun _ _ => rfl
  have hGn : ∀ b, ‖G b‖ = ‖b‖ := fun b =>
    (gelfandTransform_isometry B).norm_map_of_map_zero (map_zero _) b
  let E : X A → characterSpace ℂ B := fun χ => equivAlgHom.symm (F χ)
  have hE : ∀ χ b, E χ b = F χ b := fun _ _ => rfl
  have hEi : ∀ χ a, E χ (i a) = χ.1 a := fun χ a => (hE χ _).trans (hF χ a)
  have evB : ∀ b : B, Continuous fun f : characterSpace ℂ B => f b := fun b => (G b).continuous
  have hEc : Continuous E :=
    Continuous.subtype_mk (WeakDual.continuous_of_continuous_eval hFc) _
  -- the characters that do not come from `X` are those that vanish on `A`
  have hrange : ∀ f : characterSpace ℂ B, f ∈ Set.range E ↔ ∃ a, f (i a) ≠ 0 := fun f => by
    constructor
    · rintro ⟨χ, rfl⟩
      by_contra! h
      exact χ.2.2 (LinearMap.ext fun a => by rw [← hEi]; exact h a)
    · intro h
      obtain ⟨χ, hχ⟩ := hr (equivAlgHom f) h
      exact ⟨χ, by change equivAlgHom.symm (F χ) = f; rw [hχ, Equiv.symm_apply_apply]⟩
  have hInd : IsInducing E := by
    refine .of_comp hEc (g := fun f a => f (i a)) (continuous_pi fun a => evB _) ?_
    have : (fun (f : characterSpace ℂ B) a => f (i a)) ∘ E = fun (χ : X A) a => χ.1 a :=
      funext fun χ => funext fun a => hEi χ a
    rw [this]
    exact isInducing_eval
  have hinj : Function.Injective E := fun χ η h => X.ext fun a => by rw [← hEi, h, hEi]
  have hopen : IsOpen (Set.range E) := by
    have : Set.range E = ⋃ a, {f : characterSpace ℂ B | f (i a) ≠ 0} := by
      ext f; rw [hrange, Set.mem_iUnion]; rfl
    rw [this]
    exact isOpen_iUnion fun a => isOpen_ne_fun (evB _) continuous_const
  have hOE : IsOpenEmbedding E := ⟨⟨hInd, hinj⟩, hopen⟩
  have hT2 : T2Space (X A) := hOE.isEmbedding.t2Space
  refine ⟨⟨hT2, hOE.locallyCompactSpace, ?_⟩, fun h => ?_⟩
  · -- `â` is in `C₀(X)`
    have hzero : ∀ a, Tendsto (fun χ : X A => χ.1 a) (cocompact (X A)) (𝓝 0) := fun a => by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hc : IsCompact {χ : X A | ε ≤ ‖χ.1 a‖} := by
        rw [hInd.isCompact_iff]
        have : E '' {χ : X A | ε ≤ ‖χ.1 a‖} = {f | ε ≤ ‖f (i a)‖} := by
          ext f
          constructor
          · rintro ⟨χ, hχ, rfl⟩
            change ε ≤ ‖E χ (i a)‖
            rw [hEi]; exact hχ
          · intro hf
            have hf : ε ≤ ‖f (i a)‖ := hf
            obtain ⟨χ, rfl⟩ := (hrange f).mpr ⟨a, fun h0 => by
              rw [h0, norm_zero] at hf; linarith⟩
            exact ⟨χ, by rwa [hEi] at hf, rfl⟩
        rw [this]
        exact (isClosed_le continuous_const (evB _).norm).isCompact
      filter_upwards [hc.compl_mem_cocompact] with χ hχ
      rw [dist_zero_right]
      exact not_le.mp hχ
    let φ : A →⋆ₙₐ[ℂ] C₀(X A, ℂ) :=
      { toFun := fun a => ⟨⟨fun χ => χ.1 a, continuous_eval a⟩, hzero a⟩
        map_smul' := fun z a => DFunLike.ext _ _ fun χ => χ.1.map_smul z a
        map_zero' := DFunLike.ext _ _ fun χ => χ.1.map_zero
        map_add' := fun a b => DFunLike.ext _ _ fun χ => χ.1.map_add a b
        map_mul' := fun a b => DFunLike.ext _ _ fun χ => χ.2.1 a b
        map_star' := fun a => DFunLike.ext _ _ fun χ => by
          change χ.1 (star a) = star (χ.1 a)
          rw [← hEi, ← hEi, map_star, ← hG, map_star, ← hG]
          rfl }
    have hφ : ∀ a χ, φ a χ = χ.1 a := fun _ _ => rfl
    have hn : ∀ a, ‖φ a‖ = ‖a‖ := fun a => by
      have e : ‖φ a‖ = ‖(φ a).toBCF‖ := rfl
      refine le_antisymm ?_ ?_
      · rw [e, BoundedContinuousFunction.norm_le (norm_nonneg a)]
        intro χ
        change ‖χ.1 a‖ ≤ _
        rw [← hEi, ← hi, ← hGn, ← hG]
        exact ContinuousMap.norm_coe_le_norm _ _
      · rw [← hi, ← hGn, ContinuousMap.norm_le _ (norm_nonneg _)]
        intro f
        rw [hG]
        by_cases hf : f (i a) = 0
        · rw [hf, norm_zero]; exact norm_nonneg _
        obtain ⟨χ, rfl⟩ := (hrange f).mpr ⟨a, hf⟩
        rw [hEi, e]
        exact (φ a).toBCF.norm_coe_le_norm χ
    refine ⟨φ, ⟨?_, fun g => ?_⟩, hφ, hn⟩
    · exact (AddMonoidHomClass.isometry_of_norm φ hn).injective
    -- extend `g` by `0`
    let g' : characterSpace ℂ B → ℂ := Function.extend E g 0
    have g'E : ∀ χ, g' (E χ) = g χ := fun χ => hinj.extend_apply _ _ _
    have g'0 : ∀ f, f ∉ Set.range E → g' f = 0 := fun f hf => Function.extend_apply' _ _ _ hf
    have hg' : Continuous g' := by
      refine continuous_iff_continuousAt.mpr fun f => ?_
      by_cases hf : f ∈ Set.range E
      · obtain ⟨χ, rfl⟩ := hf
        rw [← hOE.continuousAt_iff]
        have : g' ∘ E = g := funext g'E
        rw [this]
        exact g.continuous.continuousAt
      · rw [ContinuousAt, g'0 f hf, Metric.tendsto_nhds]
        intro ε hε
        have hc : IsCompact {χ : X A | ε ≤ ‖g χ‖} := by
          have h1 := (Metric.tendsto_nhds.mp g.zero_at_infty') ε hε
          obtain ⟨K, hK, hK'⟩ := mem_cocompact.mp h1
          refine hK.of_isClosed_subset (isClosed_le continuous_const g.continuous.norm) ?_
          intro χ hχ
          by_contra hn
          have h2 := hK' hn
          have h2 : dist (g χ) 0 < ε := h2
          rw [dist_zero_right] at h2
          exact absurd h2 (not_lt.mpr hχ)
        have hcl := (hc.image hEc).isClosed
        have hmem : f ∈ (E '' {χ : X A | ε ≤ ‖g χ‖})ᶜ := fun ⟨χ, _, h⟩ => hf ⟨χ, h⟩
        filter_upwards [hcl.isOpen_compl.mem_nhds hmem] with f' hf'
        rw [dist_zero_right]
        by_cases h' : f' ∈ Set.range E
        · obtain ⟨χ, rfl⟩ := h'
          rw [g'E]
          exact not_le.mp fun h => hf' ⟨χ, h, rfl⟩
        · rw [g'0 f' h', norm_zero]; exact hε
    obtain ⟨b, hb⟩ := G.surjective ⟨g', hg'⟩
    have hb : G b = ⟨g', hg'⟩ := hb
    have hb' : ∀ f : characterSpace ℂ B, f b = g' f := fun f => by rw [← hG, hb]; rfl
    obtain ⟨a, rfl⟩ := hker b fun f hf => by
      have : f b = (equivAlgHom.symm f : characterSpace ℂ B) b := rfl
      rw [this, hb']
      refine g'0 _ fun h => ?_
      obtain ⟨a, ha⟩ := (hrange _).mp h
      exact ha (hf a)
    exact ⟨a, DFunLike.ext _ _ fun χ => by rw [hφ, ← hEi, hb', g'E]⟩
  · have huniv : Set.range E = Set.univ :=
      Set.eq_univ_of_forall fun f => (hrange f).mpr (h (equivAlgHom f))
    have : IsClosedEmbedding E := ⟨hOE.isEmbedding, by rw [huniv]; exact isClosed_univ⟩
    exact this.compactSpace

variable {A : Type*}

/-- The C*-algebra structure on `A` when `e` is an identity. -/
@[reducible] noncomputable def withOne [i : NonUnitalCStarAlgebra A] (e : A)
    (he : ∀ a, e * a = a ∧ a * e = a) : CStarAlgebra A :=
  let R : Ring A :=
    { (inferInstance : NonUnitalRing A) with
      one := e
      one_mul := fun a => (he a).1
      mul_one := fun a => (he a).2 }
  let N : NormedRing A :=
    { R, (inferInstance : NonUnitalNormedRing A) with }
  let L : NormedAlgebra ℂ A :=
    { Algebra.ofModule (fun z a b => smul_mul_assoc z a b) (fun z a b => mul_smul_comm z a b) with
      norm_smul_le := fun z a => norm_smul_le z a }
  { N, L, i with }

/-- Step 1. The theorem for an algebra with an identity. -/
theorem duality_of_one [i : NonUnitalCStarAlgebra A] (comm : ∀ a b : A, a * b = b * a)
    (h : HasOne A) : Duality A ∧ CompactSpace (X A) := by
  obtain ⟨e, he⟩ := h
  have one : ∀ χ : X A, χ.1 e = 1 := fun χ => by
    obtain ⟨a, ha⟩ : ∃ a, χ.1 a ≠ 0 := by
      by_contra! h
      exact χ.2.2 (LinearMap.ext h)
    have := χ.2.1 e a
    rw [(he a).1] at this
    exact mul_right_cancel₀ ha (by rw [← this, one_mul])
  have key := @duality_of_embedding A A i (withOne e he) comm
    { toFun := fun a => a
      map_smul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl
      map_star' := fun _ => rfl }
    (fun _ => rfl)
    (fun χ =>
      letI := withOne e he
      { toFun := χ.1
        map_one' := one χ
        map_mul' := χ.2.1
        map_zero' := χ.1.map_zero
        map_add' := χ.1.map_add
        commutes' := fun z => by
          change χ.1 (z • e) = z
          rw [χ.1.map_smul, one, smul_eq_mul, mul_one] })
    (fun _ _ => rfl) (fun b => continuous_eval b) ?_ fun b _ => ⟨b, rfl⟩
  · exact ⟨key.1, key.2 fun f => ⟨e, by
      let _ := withOne e he
      have : f e = 1 := map_one f
      change f e ≠ 0
      rw [this]; exact one_ne_zero⟩⟩
  · rintro f ⟨a, ha⟩
    let _ := withOne e he
    let χ : A →ₗ[ℂ] ℂ :=
      { toFun := fun a => f a
        map_add' := fun a b => map_add f a b
        map_smul' := fun z b => map_smul f z b }
    exact ⟨⟨χ, fun a b => map_mul f a b, fun h => ha (LinearMap.congr_fun h a)⟩, rfl⟩

section NoOne

variable [NonUnitalCStarAlgebra A]

/-- Step 2. The extension of `χ` to the larger algebra is `(a, λ) ↦ χ a + λ`. -/
noncomputable def extend (χ : X A) : Unitization ℂ A →ₐ[ℂ] ℂ :=
  Unitization.lift
    { χ.1 with
      map_mul' := χ.2.1
      map_zero' := χ.1.map_zero }

theorem extend_apply (χ : X A) (x : Unitization ℂ A) : extend χ x = x.fst + χ.1 x.snd := rfl

/-- Step 2. The only character that vanishes on `A` is `(a, λ) ↦ λ`. -/
theorem eq_fstHom {f : Unitization ℂ A →ₐ[ℂ] ℂ} (h : ∀ a : A, f (Unitization.inr a) = 0) :
    f = Unitization.fstHom ℂ A := by
  refine AlgHom.ext fun x => ?_
  rw [eq_smul_one_add x, map_add, h, map_smul, map_one, map_add, map_smul, map_one]
  change _ = (Unitization.inr x.snd : Unitization ℂ A).fst + _
  rw [Unitization.fst_inr]

/-- Step 2. A character that does not vanish on `A` is the extension of its restriction. -/
theorem exists_extend {f : Unitization ℂ A →ₐ[ℂ] ℂ} (h : ∃ a : A, f (Unitization.inr a) ≠ 0) :
    ∃ χ, extend χ = f := by
  obtain ⟨a, ha⟩ := h
  refine ⟨⟨{ toFun := fun a => f (Unitization.inr a)
             map_add' := fun a b => by rw [Unitization.inr_add, map_add]
             map_smul' := fun z a => by rw [Unitization.inr_smul, map_smul]; rfl },
    fun a b => by
      change f (Unitization.inr (a * b)) = f (Unitization.inr a) * f (Unitization.inr b)
      rw [Unitization.inr_mul, map_mul],
    fun h => ha (LinearMap.congr_fun h a)⟩, AlgHom.ext fun x => ?_⟩
  change x.fst + f (Unitization.inr x.snd) = f x
  conv_rhs => rw [eq_smul_one_add x, map_add, map_smul, map_one, smul_eq_mul, mul_one, add_comm]

/-- Step 3. The theorem for an algebra without an identity. -/
theorem duality_of_not_one (comm : ∀ a b : A, a * b = b * a) (h : ¬ HasOne A) : Duality A := by
  refine (@duality_of_embedding A (Unitization ℂ A) _ (isCStarNorm h).toCStarAlgebra ?_
    (Unitization.inrNonUnitalStarAlgHom ℂ A) opNorm_inr extend ?_ ?_ (fun f => exists_extend)
    ?_).1
  · intro x y
    exact Unitization.ext (mul_comm x.fst y.fst) (by
      rw [Unitization.snd_mul, Unitization.snd_mul, comm x.snd, add_comm (x.fst • y.snd)])
  · intro χ a
    exact (extend_apply χ _).trans (by simp)
  · intro b
    exact continuous_const.add (continuous_eval b.snd)
  · intro b hb
    have h0 : b.fst = 0 := hb (Unitization.fstHom ℂ A) fun a => Unitization.fst_inr ℂ a
    exact ⟨b.snd, Unitization.ext (by simp [h0]) (by simp)⟩

end NoOne

theorem duality [NonUnitalCStarAlgebra A] (comm : ∀ a b : A, a * b = b * a) : Duality A := by
  by_cases h : HasOne A
  · exact (duality_of_one comm h).1
  · exact duality_of_not_one comm h

/-- Step 4. `X` is compact exactly if `A` has an identity. -/
theorem compact_iff [NonUnitalCStarAlgebra A] (comm : ∀ a b : A, a * b = b * a) :
    CompactSpace (X A) ↔ HasOne A := by
  refine ⟨fun hc => ?_, fun h => (duality_of_one comm h).2⟩
  obtain ⟨-, -, φ, hφ, -, -⟩ := duality comm
  let u : C₀(X A, ℂ) := ⟨⟨fun _ => 1, continuous_const⟩, by
    rw [cocompact_eq_bot]; exact tendsto_bot⟩
  obtain ⟨e, he⟩ := hφ.2 u
  have h1 : ∀ a, e * a = a := fun a => hφ.1 (by
    rw [map_mul, he]; exact DFunLike.ext _ _ fun χ => one_mul (φ a χ))
  exact ⟨e, fun a => ⟨h1 a, by rw [comm, h1]⟩⟩

/-- Mathlib's `C₀(X, ℂ)` is the algebra of the statement: continuous functions for which all sets
`{x | ε ≤ |f x|}` are compact, with the supremum norm. -/
theorem zeroAtInfty_iff {Y : Type*} [TopologicalSpace Y] (f : C(Y, ℂ)) :
    (∃ g : C₀(Y, ℂ), ∀ y, g y = f y) ↔ ∀ ε > 0, IsCompact {y | ε ≤ ‖f y‖} := by
  constructor
  · rintro ⟨g, hg⟩ ε hε
    obtain ⟨K, hK, hK'⟩ := mem_cocompact.mp ((Metric.tendsto_nhds.mp g.zero_at_infty') ε hε)
    refine hK.of_isClosed_subset (isClosed_le continuous_const f.continuous.norm) fun y hy => ?_
    by_contra hn
    have h2 : dist (g y) 0 < ε := hK' hn
    rw [dist_zero_right, hg] at h2
    exact absurd h2 (not_lt.mpr hy)
  · intro h
    refine ⟨⟨f, ?_⟩, fun _ => rfl⟩
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [(h ε hε).compl_mem_cocompact] with y hy
    rw [dist_zero_right]
    exact not_le.mp hy

/-- `ana.cstar.commutative.proof`. The case `A = 0` is included. -/
theorem commutative (A : Type*) [NonUnitalCStarAlgebra A] (comm : ∀ a b : A, a * b = b * a) :
    T2Space (X A) ∧ LocallyCompactSpace (X A) ∧
    (∃ φ : A →⋆ₙₐ[ℂ] C₀(X A, ℂ), Function.Bijective φ ∧ (∀ a χ, φ a χ = χ.1 a) ∧
      (∀ a, ‖φ a‖ = ‖a‖) ∧ ∀ a χ, φ (star a) χ = star (φ a χ)) ∧
    (CompactSpace (X A) ↔ HasOne A) ∧ (Subsingleton A → IsEmpty (X A)) := by
  obtain ⟨h1, h2, φ, h3, h4, h5⟩ := duality comm
  refine ⟨h1, h2, ⟨φ, h3, h4, h5, fun a χ => by rw [map_star]; rfl⟩, compact_iff comm,
    fun h => ⟨fun χ => χ.2.2 (LinearMap.ext fun a => ?_)⟩⟩
  rw [Subsingleton.elim a 0, map_zero, map_zero]

end Arche.Lessons.CStarAlgebras.Commutative
