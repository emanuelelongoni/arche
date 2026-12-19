import Arche.Lessons.Balance
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.FreeModule.Basic

set_option autoImplicit false

namespace Arche.Lessons.Modules.ResolutionStart

noncomputable section
open Arche.Balance
open LinearMap (ker)
open Submodule.Quotient (mk)
universe w

/-- mod.resolution.projective, lifting against test modules of the indicated size. -/
def Projective.{t,u,v} (R : Type u) (P : Type v) [Ring R] [AddCommGroup P] [Module R P] : Prop :=
  ∀ {M N : Type t} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (μ : M →ₗ[R] N) (p : P →ₗ[R] N), Function.Surjective μ →
    ∃ q : P →ₗ[R] M, μ.comp q = p

section
universe u v
variable {R : Type u} {P : Type v} [Ring R] [AddCommGroup P] [Module R P]

/-- mod.resolution.projective, comparison at the size of the free presentation. -/
theorem projective_iff : Projective.{max u v} R P ↔ Module.Projective R P := by
  constructor
  · intro lift
    apply Module.Projective.of_lifting_property''
    intro f hf
    let e : P ≃ₗ[R] ULift.{u} P := ULift.moduleEquiv.symm
    obtain ⟨q, hq⟩ := lift (e.toLinearMap.comp f) e.toLinearMap (e.surjective.comp hf)
    exact ⟨q, LinearMap.ext fun x => e.injective (LinearMap.congr_fun hq x)⟩
  · intro h M N _ _ _ _ μ p hμ
    exact Module.projective_lifting_property μ p hμ

/-- mod.resolution.projective, transfer to arbitrary test universes. -/
theorem projective_resize (h : Projective.{max u v} R P) : Projective.{w} R P := by
  have := projective_iff.mp h
  intro M N _ _ _ _ μ p hμ
  exact Module.projective_lifting_property μ p hμ
end

section
variable {R U V W A : Type*} [Ring R] [AddCommGroup U] [Module R U]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  [AddCommGroup A] [Module R A] (f : U →ₗ[R] V) (g : V →ₗ[R] W) (e : g.comp f = 0)

/-- mod.resolution.start.proof step 1, every source element is a cycle. -/
def cycles [Subsingleton W] : V →ₗ[R] ker g :=
  LinearMap.id.codRestrict (ker g) fun _ => Subsingleton.elim _ _

/-- mod.resolution.start.proof step 1, projection on the entire middle module. -/
def π [Subsingleton W] : V →ₗ[R] ker g ⧸ boundaries f g e :=
  (boundaries f g e).mkQ.comp (cycles g)

/-- mod.resolution.start.proof step 1, evaluation of π. -/
theorem π_apply [Subsingleton W] (x : V) :
    π f g e x = mk (⟨x, Subsingleton.elim (g x) 0⟩ : ker g) := rfl

variable (θ : (ker g ⧸ boundaries f g e) ≃ₗ[R] A)

/-- mod.resolution.start.proof step 1, projection followed by θ. -/
def augmentation : ker g →ₗ[R] A := θ.toLinearMap.comp (boundaries f g e).mkQ

/-- mod.resolution.start.proof step 1, evaluation on cycles. -/
theorem augmentation_apply (z : ker g) : augmentation f g e θ z = θ (mk z) := rfl

/-- mod.resolution.start.proof step 2, represent a preimage class. -/
theorem augmentation_surjective : Function.Surjective (augmentation f g e θ) := by
  intro a
  obtain ⟨c, hc⟩ := θ.surjective a
  obtain ⟨z, hz⟩ := (boundaries f g e).mkQ_surjective c
  exact ⟨z, (augmentation_apply f g e θ z).trans ((congrArg θ hz).trans hc)⟩
end

universe a b

/-- mod.resolution.start.proof step 3, lift between modules of different sizes. -/
lemma lift_between {R P : Type*} {M : Type a} {A : Type b} [Ring R]
    [AddCommGroup P] [Module R P] [AddCommGroup M] [Module R M]
    [AddCommGroup A] [Module R A] (proj : Projective.{max a b} R P)
    (μ : M →ₗ[R] A) (p : P →ₗ[R] A) (onto : Function.Surjective μ) :
    ∃ q : P →ₗ[R] M, μ.comp q = p := by
  let down : ULift.{b} M ≃ₗ[R] M := ULift.moduleEquiv
  let up : A ≃ₗ[R] ULift.{a} A := ULift.moduleEquiv.symm
  obtain ⟨q, hq⟩ := proj (up.toLinearMap.comp (μ.comp down.toLinearMap))
    (up.toLinearMap.comp p) (up.surjective.comp (onto.comp down.surjective))
  exact ⟨down.toLinearMap.comp q, LinearMap.ext fun x => up.injective (LinearMap.congr_fun hq x)⟩

/-- mod.resolution.start and mod.resolution.start.proof steps 3–5, including both extremes. -/
theorem start {R L P B K C : Type*} {M : Type a} {A : Type b} [Ring R]
    [AddCommGroup L] [Module R L] [AddCommGroup P] [Module R P]
    [AddCommGroup B] [Module R B] [AddCommGroup K] [Module R K]
    [AddCommGroup M] [Module R M] [AddCommGroup C] [Module R C]
    [AddCommGroup A] [Module R A]
    (dP₁ : L →ₗ[R] P) (dP₀ : P →ₗ[R] B) (dM₁ : K →ₗ[R] M) (dM₀ : M →ₗ[R] C)
    (eP : dP₀.comp dP₁ = 0) (eM : dM₀.comp dM₁ = 0)
    (proj : Projective.{max a b} R P) [Subsingleton B]
    (θ : (ker dM₀ ⧸ boundaries dM₁ dM₀ eM) ≃ₗ[R] A)
    (φ : (ker dP₀ ⧸ boundaries dP₁ dP₀ eP) →ₗ[R] A) :
    let μ := augmentation dM₁ dM₀ eM θ
    let p := φ.comp (π dP₁ dP₀ eP)
    let j := (ker dM₀).subtype
    (∃ α : P →ₗ[R] ker dM₀, μ.comp α = p ∧
      (∀ x, θ (mk (α x)) = φ (mk (cycles dP₀ x))) ∧
      dM₀.comp (j.comp α) = 0 ∧ dM₀.comp (j.comp α) = (0 : B →ₗ[R] C).comp dP₀) ∧
    (Subsingleton P → (∀ α : P →ₗ[R] ker dM₀, μ.comp α = p → α = 0) ∧ μ.comp (0 : P →ₗ[R] ker dM₀) = p) ∧
    (Subsingleton A → ∀ α : P →ₗ[R] ker dM₀, μ.comp α = p) := by
  intro μ p j
  obtain ⟨α, lift⟩ := lift_between proj μ p (augmentation_surjective _ _ _ θ)
  have values : ∀ x, θ (mk (α x)) = φ (mk (cycles dP₀ x)) :=
    fun x => LinearMap.congr_fun lift x
  have killed : dM₀.comp (j.comp α) = 0 := LinearMap.ext fun x => (α x).property
  have sourceZero : dP₀ = 0 := LinearMap.ext fun _ => Subsingleton.elim _ _
  have square : dM₀.comp (j.comp α) = (0 : B →ₗ[R] C).comp dP₀ := by
    rw [killed, sourceZero, LinearMap.comp_zero]
  refine ⟨⟨α, lift, values, killed, square⟩, ?_, ?_⟩
  · intro h
    have only (q : P →ₗ[R] ker dM₀) : q = 0 :=
      LinearMap.ext fun x => (congrArg q (Subsingleton.elim x 0)).trans (map_zero q)
    exact ⟨fun q _ => only q, (only α) ▸ lift⟩
  · intro h q
    have vanishes (r : P →ₗ[R] A) : r = 0 := LinearMap.ext fun _ => Subsingleton.elim _ _
    exact (vanishes _).trans (vanishes p).symm

/-- mod.resolution.start-unique.witness step 1, the zero module. -/
abbrev Zeros := PUnit.{1}

/-- mod.resolution.start-unique.witness step 1, incoming source differential. -/
abbrev pin : Zeros →ₗ[ℤ] ℤ := 0

/-- mod.resolution.start-unique.witness step 1, common outgoing differential. -/
abbrev out : ℤ →ₗ[ℤ] Zeros := 0

/-- mod.resolution.start-unique.witness step 1, multiplication by two. -/
def twice : ℤ →ₗ[ℤ] ℤ := (2 : ℤ) • LinearMap.id

/-- mod.resolution.start-unique.witness step 1, source composite. -/
theorem sourceRow : out.comp pin = 0 := LinearMap.zero_comp _

/-- mod.resolution.start-unique.witness step 1, target composite. -/
theorem targetRow : out.comp twice = 0 := LinearMap.zero_comp _

/-- mod.resolution.start-unique.witness step 1, source homology. -/
abbrev HP := ker out ⧸ boundaries pin out sourceRow

/-- mod.resolution.start-unique.witness step 1, target homology A. -/
abbrev HM := ker out ⧸ boundaries twice out targetRow

/-- mod.resolution.start-unique.witness step 1, only zero is a source boundary. -/
theorem trivialBoundary (z : ker out) (hz : z ∈ boundaries pin out sourceRow) : z = 0 := by
  obtain ⟨k, hk⟩ := (memBoundaries pin out sourceRow z).mp hz
  exact Subtype.ext hk.symm

/-- mod.resolution.start-unique.witness step 1, descend the target projection. -/
def phi : HP →ₗ[ℤ] HM :=
  (boundaries pin out sourceRow).liftQ (boundaries twice out targetRow).mkQ (by
    intro z hz
    apply LinearMap.mem_ker.mpr
    apply (zeroClass twice out targetRow z).mpr
    rw [trivialBoundary z hz]
    exact ⟨0, map_zero twice⟩)

/-- mod.resolution.start-unique.witness step 1, formula on representatives. -/
theorem phi_apply (x : ℤ) : phi (π pin out sourceRow x) = mk (cycles out x) := rfl

/-- mod.resolution.start-unique.witness step 1, lift the value at one. -/
theorem intProjective : Projective.{w} ℤ ℤ := by
  intro N T _ _ mN mT
  rw [AddCommGroup.uniqueIntModule.uniq mN, AddCommGroup.uniqueIntModule.uniq mT]
  clear mN mT
  intro μ p onto
  obtain ⟨n, hn⟩ := onto (p 1)
  let q : ℤ →ₗ[ℤ] N := {
    toFun k := k • n
    map_add' a b := add_smul a b n
    map_smul' a b := mul_smul a b n }
  refine ⟨q, LinearMap.ext fun k => ?_⟩
  change μ (k • n) = p k
  rw [map_smul, hn, ← map_smul, smul_eq_mul, mul_one]

/-- mod.resolution.start-unique.witness steps 1–3 and both closing remarks. -/
theorem notUnique :
    let θ := LinearEquiv.refl ℤ HM
    let μ := augmentation twice out targetRow θ
    let p := phi.comp (π pin out sourceRow)
    let α := cycles out
    let β := -α
    let j := (ker out).subtype
    let h : ℤ →ₗ[ℤ] ℤ := LinearMap.id
    out.comp pin = 0 ∧ out.comp twice = 0 ∧ Projective.{0} ℤ ℤ ∧
    (∀ x, phi (π pin out sourceRow x) = mk (cycles out x)) ∧
    (∀ x, (α x).val = x) ∧ (∀ x, (β x).val = -x) ∧
    μ.comp α = p ∧ μ.comp β = p ∧ α 1 ≠ β 1 ∧ α ≠ β ∧
    j.comp (α - β) = twice.comp h ∧ Function.Injective twice ∧
    Module.Free ℤ Zeros ∧ Module.Free ℤ ℤ ∧ Module.Free ℤ Zeros ∧
    Module.Free ℤ ℤ ∧ Module.Free ℤ ℤ ∧ Module.Free ℤ Zeros := by
  intro θ μ p α β j h
  have first : μ.comp α = p := LinearMap.ext fun x => (phi_apply x).symm
  have diff (x : ℤ) : (α x).val - (β x).val = twice x := by
    change x - -x = 2 * x
    rw [sub_neg_eq_add, two_mul]
  have second : μ.comp β = p := by
    apply LinearMap.ext
    intro x
    have eq := (sameClass twice out targetRow (α x) (β x)).mpr ⟨x, (diff x).symm⟩
    exact eq.symm.trans (phi_apply x).symm
  have atOne : α 1 ≠ β 1 := by
    intro eq
    have bad : (1 : ℤ) = -1 := congrArg Subtype.val eq
    norm_num at bad
  have distinct : α ≠ β := fun eq => atOne (LinearMap.congr_fun eq 1)
  have inj : Function.Injective twice := by
    intro x y he
    exact mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by norm_num) he
  have factor : j.comp (α - β) = twice.comp h := LinearMap.ext diff
  exact ⟨sourceRow, targetRow, intProjective, phi_apply, fun _ => rfl, fun _ => rfl,
    first, second, atOne, distinct, factor, inj, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- mod.resolution.start-unique, negate literal uniqueness using witness step 3. -/
theorem start_unique_false :
    ¬ (∀ (R L P B K C M A : Type) [Ring R]
    [AddCommGroup L] [Module R L] [AddCommGroup P] [Module R P]
    [AddCommGroup B] [Module R B] [AddCommGroup K] [Module R K]
    [AddCommGroup M] [Module R M] [AddCommGroup C] [Module R C]
    [AddCommGroup A] [Module R A]
    (dP₁ : L →ₗ[R] P) (dP₀ : P →ₗ[R] B) (dM₁ : K →ₗ[R] M) (dM₀ : M →ₗ[R] C)
    (eP : dP₀.comp dP₁ = 0) (eM : dM₀.comp dM₁ = 0)
    (_proj : Projective.{0} R P) [Subsingleton B]
    (θ : (ker dM₀ ⧸ boundaries dM₁ dM₀ eM) ≃ₗ[R] A)
    (φ : (ker dP₀ ⧸ boundaries dP₁ dP₀ eP) →ₗ[R] A),
    ∃! α : P →ₗ[R] ker dM₀,
      (augmentation dM₁ dM₀ eM θ).comp α = φ.comp (π dP₁ dP₀ eP)) := by
  intro unique
  obtain ⟨ep, em, proj, _, _, _, first, second, _, distinct, _⟩ := notUnique
  obtain ⟨q, _, only⟩ := unique ℤ Zeros ℤ Zeros ℤ Zeros ℤ HM pin out twice out
    ep em proj (LinearEquiv.refl ℤ HM) phi
  exact distinct ((only _ first).trans (only _ second).symm)

end
end Arche.Lessons.Modules.ResolutionStart
