import Arche.Lessons.VectorBundles.Complement
import Arche.Lessons.VectorBundles.Sections
import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.Finiteness.Basic

/-! top.bundles.swan.proof. The module `Γ(E)` is `Sec E`, with the structure of `Sections.lean`. -/

noncomputable section
open Set Topology Matrix
namespace Arche.Lessons.VectorBundles.Swan
open Shared Shared.VBundle Projections Sections

universe u v w t
variable {K : Type t} [RCLike K] {X : Type u} [TopologicalSpace X] {M N : ℕ}

/-! ### Matrices of functions -/

/-- An `M × N` matrix over `C(X)`, as a function from `X` to matrices. -/
def ev (B : Matrix (Fin M) (Fin N) C(X, K)) (x : X) : Matrix (Fin M) (Fin N) K :=
  Matrix.of fun i j => B i j x

lemma ev_cont (B : Matrix (Fin M) (Fin N) C(X, K)) : Continuous (ev B) :=
  continuous_matrix fun i j => (B i j).continuous

/-- A continuous map from `X` to matrices, as a matrix over `C(X)`. -/
def fam (p : C(X, Matrix (Fin M) (Fin N) K)) : Matrix (Fin M) (Fin N) C(X, K) :=
  Matrix.of fun i j => ⟨fun x => p x i j, p.continuous.matrix_elem i j⟩

@[simp] lemma ev_fam (p : C(X, Matrix (Fin M) (Fin N) K)) (x : X) : ev (fam p) x = p x := rfl

/-- The value at `x` of a vector of functions. -/
def at' (s : Fin N → C(X, K)) (x : X) : Fin N → K := fun i => s i x

lemma at_ext {s s' : Fin N → C(X, K)} (h : ∀ x, at' s x = at' s' x) : s = s' :=
  funext fun i => ContinuousMap.ext fun x => congrFun (h x) i

lemma at_mulVec (B : Matrix (Fin M) (Fin N) C(X, K)) (s : Fin N → C(X, K)) (x : X) :
    at' (B *ᵥ s) x = ev B x *ᵥ at' s x := by
  funext i
  simp [at', Matrix.mulVec, dotProduct, ev]

lemma ev_mul {L : ℕ} (A : Matrix (Fin L) (Fin M) C(X, K)) (B : Matrix (Fin M) (Fin N) C(X, K)) (x : X) :
    ev (A * B) x = ev A x * ev B x := by
  ext i j
  simp [ev, Matrix.mul_apply]

/-! ### Step 1: the sections of `E_p` -/

section Sections
variable (p : C(X, Matrix (Fin N) (Fin N) K)) (hp : ∀ x, p x * p x = p x)

/-- A section of `E_p` is a vector `s` of functions with `p s = s`. -/
def incl : Sec (proj p hp) →ₗ[C(X, K)] (Fin N → C(X, K)) where
  toFun s := fun i => ⟨fun x => (s.val x).1 i,
    (continuous_apply i).comp (proj_continuous_iff.1 s.cont).2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma incl_at (s : Sec (proj p hp)) (x : X) : at' (incl p hp s) x = (s.val x).1 := rfl

/-- The projection `s ↦ p s` of the free module. -/
def onto : (Fin N → C(X, K)) →ₗ[C(X, K)] Sec (proj p hp) where
  toFun s := ⟨fun x => ⟨p x *ᵥ at' s x, by rw [mem_fix, Matrix.mulVec_mulVec, hp]⟩,
    proj_continuous_iff.2 ⟨continuous_id,
      p.continuous.matrix_mulVec (continuous_pi fun i => (s i).continuous)⟩⟩
  map_add' s s' := Sec.ext fun x => Subtype.ext (Matrix.mulVec_add (p x) (at' s x) (at' s' x))
  map_smul' a s := Sec.ext fun x => Subtype.ext (Matrix.mulVec_smul (p x) (a x) (at' s x))

lemma incl_onto (s : Fin N → C(X, K)) : incl p hp (onto p hp s) = fam p *ᵥ s :=
  at_ext fun x => by rw [at_mulVec]; rfl

lemma onto_incl (s : Sec (proj p hp)) : onto p hp (incl p hp s) = s :=
  Sec.ext fun x => Subtype.ext (s.val x).2

/-- `Γ(E_p) = p C(X)^N`: the sections correspond to the image of the matrix `p`. -/
theorem range_incl : LinearMap.range (incl p hp) = LinearMap.range (fam p).mulVecLin ∧
    Function.Injective (incl p hp) := by
  refine ⟨le_antisymm ?_ ?_, Function.LeftInverse.injective (onto_incl p hp)⟩
  · rintro _ ⟨s, rfl⟩
    exact ⟨incl p hp s, by rw [Matrix.mulVecLin_apply, ← incl_onto, onto_incl]⟩
  · rintro _ ⟨s, rfl⟩
    exact ⟨onto p hp s, by rw [incl_onto, Matrix.mulVecLin_apply]⟩

/-- `Γ(E_p)` is a summand of a free module with `N` generators. -/
lemma proj_finite_projective :
    Module.Finite C(X, K) (Sec (proj p hp)) ∧ Module.Projective C(X, K) (Sec (proj p hp)) :=
  ⟨Module.Finite.of_surjective (onto p hp) fun s => ⟨_, onto_incl p hp s⟩,
    Module.Projective.of_split (incl p hp) (onto p hp) (LinearMap.ext (onto_incl p hp))⟩

/-- Each vector of the fibre at `x` is the value of the section `y ↦ p(y) v`. -/
lemma exists_section (x : X) (v : (proj p hp).Fib x) : ∃ s : Sec (proj p hp), s.val x = v :=
  ⟨onto p hp fun i => ContinuousMap.const X (v.1 i), Subtype.ext v.2⟩

end Sections

variable [CompactSpace X] [T2Space X] {E : VBundle.{u, v} K X} {F : VBundle.{u, w} K X}

/-- top.bundles.swan.proof, step 1. -/
theorem finite_projective (E : VBundle.{u, v} K X) :
    Module.Finite C(X, K) (Sec E) ∧ Module.Projective C(X, K) (Sec E) := by
  obtain ⟨N, ⟨p, hp, -, ⟨f⟩⟩, -⟩ := Complement.complement E
  obtain ⟨h1, h2⟩ := proj_finite_projective p hp
  exact ⟨Module.Finite.equiv (pushIso f).symm, Module.Projective.of_equiv (pushIso f).symm⟩

/-! ### Step 2: linear maps -/

omit [CompactSpace X] [T2Space X] in
/-- A linear map between the sections of `E_p` and `E_q` is given by a matrix `B` over `C(X)`, and
`(x, v) ↦ (x, B(x) v)` is a bundle map. -/
lemma hom_of_linear (p : C(X, Matrix (Fin N) (Fin N) K)) (hp : ∀ x, p x * p x = p x)
    (q : C(X, Matrix (Fin M) (Fin M) K)) (hq : ∀ x, q x * q x = q x)
    (Φ : Sec (proj p hp) →ₗ[C(X, K)] Sec (proj q hq)) :
    ∃ φ : Hom (proj p hp) (proj q hq), ∀ s x, (Φ s).val x = φ.lin x (s.val x) := by
  let B : Matrix (Fin M) (Fin N) C(X, K) :=
    LinearMap.toMatrix' ((incl q hq).comp (Φ.comp (onto p hp)))
  -- `Φ(s)(x) = B(x) s(x)`
  have hB : ∀ s x, ((Φ s).val x).1 = ev B x *ᵥ (s.val x).1 := fun s x => by
    have h : B *ᵥ incl p hp s = incl q hq (Φ s) := by
      rw [LinearMap.toMatrix'_mulVec]
      simp only [LinearMap.comp_apply, onto_incl]
    rw [← incl_at, ← incl_at, ← h, at_mulVec]
  have hmem : ∀ x (v : (proj p hp).Fib x), ev B x *ᵥ v.1 ∈ fix (q x) := fun x v => by
    obtain ⟨s, rfl⟩ := exists_section p hp x v
    rw [← hB]; exact ((Φ s).val x).2
  refine ⟨⟨fun x => ((ev B x).mulVecLin ∘ₗ (fix (p x)).subtype).codRestrict (fix (q x)) (hmem x),
    ?_⟩, fun s x => Subtype.ext (hB s x)⟩
  have h := proj_continuous_iff (p := p) (hp := hp).1 continuous_id
  exact proj_continuous_iff.2 ⟨h.1, ((ev_cont B).comp h.1).matrix_mulVec h.2⟩

/-- Each vector is the value of a section. -/
lemma exists_section' (E : VBundle.{u, v} K X) (x : X) (e : E.Fib x) : ∃ s : Sec E, s.val x = e := by
  obtain ⟨N, ⟨p, hp, -, ⟨f⟩⟩, -⟩ := Complement.complement E
  obtain ⟨s, hs⟩ := exists_section p hp x (f.lin x e)
  exact ⟨push f.symm.toHom s, by
    rw [push_val, hs]; exact (f.lin x).symm_apply_apply e⟩

/-- top.bundles.swan.proof, step 2: every linear map comes from exactly one bundle map. -/
theorem linear_maps (Φ : Sec E →ₗ[C(X, K)] Sec F) :
    ∃! φ : Hom E F, ∀ s x, (Φ s).val x = φ.lin x (s.val x) := by
  obtain ⟨N, ⟨p, hp, -, ⟨f⟩⟩, -⟩ := Complement.complement E
  obtain ⟨M, ⟨q, hq, -, ⟨g⟩⟩, -⟩ := Complement.complement F
  obtain ⟨φ, hφ⟩ := hom_of_linear p hp q hq
    ((pushIso g).toLinearMap ∘ₗ Φ ∘ₗ (pushIso f).symm.toLinearMap)
  refine ⟨⟨fun x => (g.lin x).symm.toLinearMap ∘ₗ φ.lin x ∘ₗ (f.lin x).toLinearMap,
    g.cont_symm.comp (φ.cont.comp f.cont)⟩, fun s x => ?_, fun ψ hψ => ?_⟩
  · have h := hφ (pushIso f s) x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply] at h
    exact ((g.lin x).symm_apply_eq.2 h.symm).symm
  · refine Hom.ext fun x e => ?_
    obtain ⟨s, rfl⟩ := exists_section' E x e
    rw [← hψ]
    have h := hφ (pushIso f s) x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply] at h
    exact ((g.lin x).symm_apply_eq.2 h.symm).symm

/-- top.bundles.swan.proof, step 2: the bundle map of the inverse is the inverse, by the
uniqueness. -/
theorem isom_iff : Isom E F ↔ Nonempty (Sec E ≃ₗ[C(X, K)] Sec F) := by
  refine ⟨fun h => h.map pushIso, fun ⟨Φ⟩ => ?_⟩
  obtain ⟨φ, hφ, -⟩ := linear_maps Φ.toLinearMap
  obtain ⟨ψ, hψ, -⟩ := linear_maps Φ.symm.toLinearMap
  have h1 : ∀ x e, ψ.lin x (φ.lin x e) = e := fun x e => by
    let c : Hom E E := ⟨fun x => ψ.lin x ∘ₗ φ.lin x, ψ.cont.comp φ.cont⟩
    have : c = (Iso.refl E).toHom := (linear_maps (LinearMap.id : Sec E →ₗ[C(X, K)] Sec E)).unique
      (fun s x => by
        have := hψ (Φ s) x
        have h2 := hφ s x
        simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply] at this h2
        change s.val x = ψ.lin x (φ.lin x (s.val x))
        rw [← h2]; exact this) fun _ _ => rfl
    exact congrArg (fun c : Hom E E => c.lin x e) this
  have h2 : ∀ x e, φ.lin x (ψ.lin x e) = e := fun x e => by
    let c : Hom F F := ⟨fun x => φ.lin x ∘ₗ ψ.lin x, φ.cont.comp ψ.cont⟩
    have : c = (Iso.refl F).toHom := (linear_maps (LinearMap.id : Sec F →ₗ[C(X, K)] Sec F)).unique
      (fun s x => by
        have := hφ (Φ.symm s) x
        have h2 := hψ s x
        simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] at this h2
        change s.val x = φ.lin x (ψ.lin x (s.val x))
        rw [← h2]; exact this) fun _ _ => rfl
    exact congrArg (fun c : Hom F F => c.lin x e) this
  exact ⟨⟨fun x => LinearEquiv.ofLinearMap (φ.lin x) (ψ.lin x) (LinearMap.ext (h2 x))
    (LinearMap.ext (h1 x)), φ.cont, ψ.cont⟩⟩

/-! ### Step 3: every projective module -/

omit [CompactSpace X] [T2Space X] in
/-- top.bundles.swan.proof, step 3. -/
theorem from_module (P : Type*) [AddCommGroup P] [Module C(X, K) P] [Module.Finite C(X, K) P]
    [Module.Projective C(X, K) P] : ∃ (N : ℕ) (p : C(X, Matrix (Fin N) (Fin N) K))
      (hp : ∀ x, p x * p x = p x), Nonempty (P ≃ₗ[C(X, K)] Sec (proj p hp)) := by
  obtain ⟨N, β, hβ⟩ := Module.Finite.exists_fin' C(X, K) P
  obtain ⟨α, hα⟩ := Module.projective_lifting_property β LinearMap.id hβ
  have hα' : ∀ y, β (α y) = y := fun y => LinearMap.congr_fun hα y
  let P₀ : Matrix (Fin N) (Fin N) C(X, K) := LinearMap.toMatrix' (α ∘ₗ β)
  have hP : ∀ s, P₀ *ᵥ s = α (β s) := fun s => LinearMap.toMatrix'_mulVec _ s
  have h2 : P₀ * P₀ = P₀ := by
    apply Matrix.mulVec_injective
    funext s
    rw [← Matrix.mulVec_mulVec, hP, hP, hα']
  let p : C(X, Matrix (Fin N) (Fin N) K) := ⟨ev P₀, ev_cont P₀⟩
  have hp : ∀ x, p x * p x = p x := fun x => (ev_mul P₀ P₀ x).symm.trans (by rw [h2]; rfl)
  have hf : fam p = P₀ := rfl
  refine ⟨N, p, hp, ⟨LinearEquiv.ofLinearMap (onto p hp ∘ₗ α) (β ∘ₗ incl p hp) ?_ ?_⟩⟩
  · refine LinearMap.ext fun s => ?_
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    rw [← hP, ← hf, ← incl_onto, onto_incl, onto_incl]
    exact hp
  · refine LinearMap.ext fun y => ?_
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    rw [incl_onto, hf, hP, hα', hα']

universe s

/-- top.bundles.swan.proof. Parts (a), (b) and (c). -/
theorem swan (K : Type t) [RCLike K] (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    (∀ E : VBundle.{u, v} K X,
      Module.Finite C(X, K) (Sec E) ∧ Module.Projective C(X, K) (Sec E)) ∧
    (∀ (E : VBundle.{u, v} K X) (F : VBundle.{u, w} K X),
      (∀ Φ : Sec E →ₗ[C(X, K)] Sec F, ∃! φ : Hom E F, ∀ s x, (Φ s).val x = φ.lin x (s.val x)) ∧
      (Isom E F ↔ Nonempty (Sec E ≃ₗ[C(X, K)] Sec F))) ∧
    ∀ (P : Type s) [AddCommGroup P] [Module C(X, K) P] [Module.Finite C(X, K) P]
      [Module.Projective C(X, K) P],
      ∃ E : VBundle.{u, t} K X, Nonempty (P ≃ₗ[C(X, K)] Sec E) :=
  ⟨finite_projective, fun _ _ => ⟨linear_maps, isom_iff⟩, fun P _ _ _ _ => by
    obtain ⟨N, p, hp, h⟩ := from_module (K := K) (X := X) P
    exact ⟨_, h⟩⟩

end Arche.Lessons.VectorBundles.Swan
