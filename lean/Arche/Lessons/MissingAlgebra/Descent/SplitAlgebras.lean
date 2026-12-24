import Arche.Lessons.MissingAlgebra.Descent.VectorSpaces
import Mathlib.GroupTheory.GroupAction.Hom
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-! Split algebras over `k` and finite sets with an action of the group of `E/k`. -/

open scoped TensorProduct
open Module

namespace Arche.Lessons.MissingAlgebra.Descent.SplitAlgebras

open VectorSpaces

variable (k E : Type*) [Field k] [Field E] [Algebra k E]

/-- `A` is split by `E`: `E ⊗ A ≅ E^n` with `n = dim A`. -/
def Split (A : Type*) [CommRing A] [Algebra k A] : Prop :=
  Nonempty (E ⊗[k] A ≃ₐ[E] (Fin (finrank k A) → E))

/-- The set `X(A)` of the homomorphisms `A → E`. -/
def Pts (A : Type*) [CommRing A] [Algebra k A] := A →ₐ[k] E

instance (A : Type*) [CommRing A] [Algebra k A] : FunLike (Pts k E A) A E :=
  inferInstanceAs (FunLike (A →ₐ[k] E) A E)
instance (A : Type*) [CommRing A] [Algebra k A] : AlgHomClass (Pts k E A) k A E :=
  inferInstanceAs (AlgHomClass (A →ₐ[k] E) k A E)

/-- The action `(σx)(a) = σ(x(a))`. -/
instance (A : Type*) [CommRing A] [Algebra k A] : MulAction (E ≃ₐ[k] E) (Pts k E A) where
  smul σ x := (σ : E →ₐ[k] E).comp x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

variable {k E}

theorem smul_pts {A : Type*} [CommRing A] [Algebra k A] (σ : E ≃ₐ[k] E) (x : Pts k E A) (a : A) :
    (σ • x) a = σ (x a) := rfl

theorem pts_ext {A : Type*} [CommRing A] [Algebra k A] {x y : Pts k E A} (h : ∀ a, x a = y a) :
    x = y := AlgHom.ext h

variable (k E) in
/-- The algebra `A(X)` of the functions with `f(σx) = σ(f(x))`. -/
def Fun (X : Type*) [MulAction (E ≃ₐ[k] E) X] : Subalgebra k (X → E) where
  carrier := {f | ∀ (σ : E ≃ₐ[k] E) x, f (σ • x) = σ (f x)}
  mul_mem' hf hg σ x := by simp only [Pi.mul_apply, hf σ x, hg σ x, map_mul]
  add_mem' hf hg σ x := by simp only [Pi.add_apply, hf σ x, hg σ x, map_add]
  algebraMap_mem' c σ x := (σ.commutes c).symm

theorem fun_prop {X : Type*} [MulAction (E ≃ₐ[k] E) X] (f : Fun k E X) (σ : E ≃ₐ[k] E) (x : X) :
    f.1 (σ • x) = σ (f.1 x) := f.2 σ x

/-! ### Step 1 -/

/-- Step 1: the homomorphisms `E^X → E` over `E` are the evaluations. -/
theorem evaluation {X : Type*} [Finite X] (h : (X → E) →ₐ[E] E) : ∃! x, ∀ f, h f = f x := by
  classical
  cases nonempty_fintype X
  let e : X → X → E := fun x => Pi.single x 1
  have hsum : ∑ x, h (e x) = 1 := by
    rw [← map_sum, ← map_one h]
    exact congrArg h (Finset.univ_sum_single (1 : X → E))
  have hidem : ∀ x, h (e x) = 0 ∨ h (e x) = 1 := fun x => by
    have h1 : h (e x) * h (e x) = h (e x) := by rw [← map_mul]; simp [e, ← Pi.single_mul]
    rcases eq_or_ne (h (e x)) 0 with h0 | h0
    · exact Or.inl h0
    · exact Or.inr (mul_left_cancel₀ h0 (h1.trans (mul_one _).symm))
  obtain ⟨x, hx⟩ : ∃ x, h (e x) ≠ 0 := by
    by_contra hc
    push Not at hc
    simp [hc] at hsum
  have hx1 : h (e x) = 1 := (hidem x).resolve_left hx
  have hy : ∀ y, y ≠ x → h (e y) = 0 := fun y hyx => by
    have h0 : h (e y) * h (e x) = 0 := by
      rw [← map_mul, show e y * e x = 0 from ?_, map_zero]
      funext z
      by_cases hz : z = y
      · subst hz; simp [e, hyx]
      · simp [e, hz]
    simpa [hx1] using h0
  refine ⟨x, fun f => ?_, fun y hy' => ?_⟩
  · have hf : f = ∑ y, f y • e y := by
      funext z
      simp [e, Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hf]
    rw [map_sum, Finset.sum_eq_single x (fun y _ hyx => by rw [map_smul, hy y hyx, smul_zero])
      (by simp), map_smul, hx1, smul_eq_mul, mul_one]
  · by_contra hne
    exact hx ((hy' (e x)).trans (Pi.single_eq_of_ne hne _))

/-! ### Step 2 -/

section StepTwo
variable {A : Type*} [CommRing A] [Algebra k A]

/-- The extension `c ⊗ a ↦ c x(a)` of a homomorphism. -/
noncomputable def lift (x : Pts k E A) : E ⊗[k] A →ₐ[E] E :=
  Algebra.TensorProduct.lift (AlgHom.id E E) (x : A →ₐ[k] E) fun _ _ => Commute.all _ _

@[simp] theorem lift_tmul (x : Pts k E A) (c : E) (a : A) : lift x (c ⊗ₜ[k] a) = c * x a := by
  exact Algebra.TensorProduct.lift_tmul _ _ _ _ _

/-- The restriction of a homomorphism over `E` to `1 ⊗ A`. -/
noncomputable def restrict (h : E ⊗[k] A →ₐ[E] E) : Pts k E A :=
  (h.restrictScalars k).comp Algebra.TensorProduct.includeRight

theorem restrict_apply (h : E ⊗[k] A →ₐ[E] E) (a : A) : restrict h a = h (1 ⊗ₜ[k] a) := rfl

/-- The extension is the only one. -/
theorem lift_restrict (h : E ⊗[k] A →ₐ[E] E) : lift (restrict h) = h :=
  Algebra.TensorProduct.ext' fun c a => by
    rw [lift_tmul, restrict_apply, ← smul_eq_mul, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul,
      mul_one]

theorem restrict_lift (x : Pts k E A) : restrict (lift x) = x :=
  pts_ext fun a => by rw [restrict_apply, lift_tmul, one_mul]

variable (k E A) in
/-- The map `Ψ`. -/
noncomputable def psi : E ⊗[k] A →ₐ[E] (Pts k E A → E) := AlgHom.pi lift

theorem psi_apply (t : E ⊗[k] A) (x : Pts k E A) : psi k E A t x = lift x t := rfl

/-- The `n` homomorphisms of a split algebra. -/
theorem points_equiv {ι : Type*} [Finite ι] (e : E ⊗[k] A ≃ₐ[E] (ι → E)) :
    ∃ q : ι ≃ Pts k E A, ∀ t i, lift (q i) t = e t i := by
  let q : ι → Pts k E A := fun i => restrict ((Pi.evalAlgHom E (fun _ => E) i).comp e.toAlgHom)
  have hq : ∀ t i, lift (q i) t = e t i := fun t i => by rw [lift_restrict]; rfl
  have hb : Function.Bijective q := by
    constructor
    · intro i j hij
      by_contra hne
      classical
      have h1 := hq (e.symm (Pi.single i 1)) i
      have h2 := hq (e.symm (Pi.single i 1)) j
      rw [← hij, h1, AlgEquiv.apply_symm_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne (Ne.symm hne)] at h2
      exact one_ne_zero h2
    · intro x
      obtain ⟨i, hi, -⟩ := evaluation ((lift x).comp e.symm.toAlgHom)
      refine ⟨i, ?_⟩
      rw [← restrict_lift x, ← restrict_lift (q i)]
      congr 1
      refine AlgHom.ext fun t => ?_
      rw [hq, ← hi (e t)]
      change lift x (e.symm (e t)) = _
      rw [e.symm_apply_apply]
  exact ⟨Equiv.ofBijective q hb, hq⟩

/-- Step 2: a split algebra has `dim A` homomorphisms to `E`. -/
theorem card_points (h : Split k E A) :
    Finite (Pts k E A) ∧ Nat.card (Pts k E A) = finrank k A := by
  obtain ⟨e⟩ := h
  obtain ⟨q, -⟩ := points_equiv e
  exact ⟨Finite.of_equiv _ q, by rw [← Nat.card_congr q, Nat.card_eq_fintype_card, Fintype.card_fin]⟩

/-- Step 2: `Ψ` is an isomorphism. -/
theorem psi_bijective (h : Split k E A) : Function.Bijective (psi k E A) := by
  obtain ⟨e⟩ := h
  obtain ⟨q, hq⟩ := points_equiv e
  constructor
  · intro s t hst
    refine e.injective (funext fun i => ?_)
    rw [← hq, ← hq, ← psi_apply, hst, psi_apply]
  · intro f
    refine ⟨e.symm fun i => f (q i), funext fun x => ?_⟩
    obtain ⟨i, rfl⟩ := q.surjective x
    rw [psi_apply, hq, AlgEquiv.apply_symm_apply]

/-- Step 2: `Ψ` commutes with the group. -/
theorem psi_equivariant (σ : E ≃ₐ[k] E) (t : E ⊗[k] A) (x : Pts k E A) :
    psi k E A (natural A σ t) x = σ (psi k E A t (σ⁻¹ • x)) := by
  simp only [psi_apply]
  induction t with
  | tmul c a =>
    rw [natural_tmul, lift_tmul, lift_tmul, map_mul, smul_pts]
    congr 1
    exact (σ.apply_symm_apply _).symm
  | add s t hs ht => simp only [map_add, hs, ht]

variable (k E A) in
/-- The map `A → A(X(A))`, `a ↦ (x ↦ x(a))`. -/
def toFun : A →ₐ[k] Fun k E (Pts k E A) where
  toFun a := ⟨fun x => x a, fun _ _ => rfl⟩
  map_one' := Subtype.ext (funext fun x => map_one x)
  map_mul' a b := Subtype.ext (funext fun x => map_mul x a b)
  map_zero' := Subtype.ext (funext fun x => map_zero x)
  map_add' a b := Subtype.ext (funext fun x => map_add x a b)
  commutes' c := Subtype.ext (funext fun x => AlgHomClass.commutes x c)

theorem toFun_apply (a : A) (x : Pts k E A) : (toFun k E A a).1 x = x a := rfl

theorem psi_one (a : A) : psi k E A (1 ⊗ₜ[k] a) = (toFun k E A a).1 :=
  funext fun x => by rw [psi_apply, lift_tmul, one_mul]; rfl

variable [FiniteDimensional k E] [IsGalois k E]

/-- Step 2: `A → A(X(A))` is an isomorphism. -/
theorem toFun_bijective (h : Split k E A) : Function.Bijective (toFun k E A) := by
  obtain ⟨hi, hs⟩ := psi_bijective h
  constructor
  · intro a b hab
    have h1 : (1 : E) ⊗ₜ[k] a = 1 ⊗ₜ[k] b := hi (by rw [psi_one, psi_one, hab])
    exact Algebra.TensorProduct.includeRight_injective (algebraMap k E).injective h1
  · intro f
    obtain ⟨t, ht⟩ := hs f.1
    have hfix : ∀ σ, natural A σ t = t := fun σ => hi (funext fun x => by
      rw [psi_equivariant, ht, ← fun_prop, smul_inv_smul])
    obtain ⟨a, rfl⟩ := (fixed_natural t).1 hfix
    exact ⟨a, Subtype.ext (by rw [← psi_one, ht])⟩

end StepTwo

/-! ### Step 3 -/

section StepThree
variable {X : Type*} [MulAction (E ≃ₐ[k] E) X]

variable (k E X) in
/-- The action `(σf)(x) = σ(f(σ⁻¹x))` on all functions. -/
def twist : (E ≃ₐ[k] E) →* AddMonoid.End (X → E) where
  toFun σ :=
    { toFun := fun f x => σ (f (σ⁻¹ • x))
      map_zero' := funext fun _ => map_zero σ
      map_add' := fun _ _ => funext fun _ => map_add σ _ _ }
  map_one' := by ext f x; change f ((1 : E ≃ₐ[k] E)⁻¹ • x) = f x; rw [inv_one, one_smul]
  map_mul' σ τ := by
    ext f x
    change σ (τ (f ((σ * τ)⁻¹ • x))) = σ (τ (f (τ⁻¹ • σ⁻¹ • x)))
    rw [mul_inv_rev, mul_smul]

theorem semi_twist : Semi (twist k E X) := fun σ _ _ => funext fun _ => map_mul σ _ _

theorem fixed_twist (f : X → E) : f ∈ fixed (semi_twist (k := k) (E := E) (X := X)) ↔ f ∈ Fun k E X := by
  constructor
  · intro h σ x
    have := congrFun (h σ) (σ • x)
    rw [← this]
    change σ (f (σ⁻¹ • σ • x)) = _
    rw [inv_smul_smul]
  · intro h σ
    funext x
    change σ (f (σ⁻¹ • x)) = f x
    rw [← h σ, smul_inv_smul]

variable (k E X) in
def fixedEquiv : fixed (semi_twist (k := k) (E := E) (X := X)) ≃ₗ[k] Fun k E X where
  toFun f := ⟨f.1, (fixed_twist f.1).1 f.2⟩
  invFun f := ⟨f.1, (fixed_twist f.1).2 f.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [FiniteDimensional k E] [IsGalois k E] [Finite X]

variable (k E X) in
/-- Step 3: `dim A(X) = |X|`. -/
theorem finrank_fun : finrank k (Fun k E X) = Nat.card X := by
  cases nonempty_fintype X
  let b := Basis.ofVectorSpace k (fixed (semi_twist (k := k) (E := E) (X := X)))
  rw [← (fixedEquiv k E X).finrank_eq, Nat.card_eq_fintype_card, ← finrank_fintype_fun_eq_card E,
    finrank_eq_nat_card_basis b, finrank_eq_nat_card_basis (basis semi_twist b)]

variable (k E X) in
theorem finite_fun : FiniteDimensional k (Fun k E X) := by
  let b := Basis.ofVectorSpace k (fixed (semi_twist (k := k) (E := E) (X := X)))
  have := Module.Finite.finite_basis (basis semi_twist b)
  have := b.finiteDimensional_of_finite
  exact (fixedEquiv k E X).finiteDimensional

variable (k E X) in
/-- Step 3: the isomorphism `E ⊗ A(X) → E^X`. -/
noncomputable def extend : E ⊗[k] Fun k E X ≃ₐ[E] (X → E) :=
  AlgEquiv.ofBijective
    (Algebra.TensorProduct.lift (Algebra.ofId E (X → E)) (Fun k E X).val fun _ _ => Commute.all _ _) (by
      have h := (extend_bijective (semi_twist (k := k) (E := E) (X := X))).comp
        ((fixedEquiv k E X).symm.baseChange k E _ _).bijective
      convert h using 1
      funext t
      induction t with
      | tmul c f =>
        rw [Algebra.TensorProduct.lift_tmul]
        funext x
        simp [Algebra.ofId_apply, fixedEquiv]
      | add s t hs ht => rw [map_add, hs, ht]; simp only [Function.comp_apply, map_add])

omit [Finite X] in
theorem extend_tmul (c : E) (f : Fun k E X) (x : X) : extend k E X (c ⊗ₜ[k] f) x = c * f.1 x := by
  change (Algebra.TensorProduct.lift (Algebra.ofId E (X → E)) (Fun k E X).val
    (fun _ _ => Commute.all _ _) (c ⊗ₜ[k] f) : X → E) x = _
  rw [Algebra.TensorProduct.lift_tmul]; rfl

variable (k E X) in
/-- Step 3: `A(X)` is split. -/
theorem split_fun : Split k E (Fun k E X) := by
  have e : Fin (finrank k (Fun k E X)) ≃ X := (finCongr (finrank_fun k E X)).trans (Finite.equivFin X).symm
  exact ⟨(extend k E X).trans (AlgEquiv.piCongrLeft' E (fun _ => E) e.symm)⟩

variable (k E) in
/-- The point of `X(A(X))` given by `x`. -/
def point (x : X) : Pts k E (Fun k E X) := (Pi.evalAlgHom k (fun _ => E) x).comp (Fun k E X).val

omit [FiniteDimensional k E] [IsGalois k E] [Finite X] in
theorem point_apply (x : X) (f : Fun k E X) : point k E x f = f.1 x := rfl

variable (k E X) in
/-- Step 3: the homomorphisms `A(X) → E` are the evaluations at the points of `X`. -/
theorem point_bijective : Function.Bijective (point k E : X → Pts k E (Fun k E X)) := by
  obtain ⟨q, hq⟩ := points_equiv (extend k E X)
  have : point k E = q := funext fun x => by
    rw [← restrict_lift (q x)]
    refine pts_ext fun f => ?_
    rw [restrict_apply, hq, extend_tmul, one_mul, point_apply]
  rw [this]
  exact q.bijective

omit [FiniteDimensional k E] [IsGalois k E] [Finite X] in
theorem point_smul (σ : E ≃ₐ[k] E) (x : X) : point k E (σ • x) = σ • point k E x :=
  pts_ext fun f => fun_prop f σ x

end StepThree

/-! ### Step 4 -/

section StepFour
variable {A B : Type*} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

variable (E) in
/-- A homomorphism `h : A → B` gives `x ↦ xh`. -/
def pull (h : A →ₐ[k] B) : Pts k E B →[E ≃ₐ[k] E] Pts k E A where
  toFun x := AlgHom.comp (x : B →ₐ[k] E) h
  map_smul' _ _ := rfl

theorem pull_apply (h : A →ₐ[k] B) (x : Pts k E B) (a : A) : pull E h x a = x (h a) := rfl

/-- A map `u : X → Y` that commutes with the group gives `f ↦ fu`. -/
def push {X Y : Type*} [MulAction (E ≃ₐ[k] E) X] [MulAction (E ≃ₐ[k] E) Y] (u : X →[E ≃ₐ[k] E] Y) :
    Fun k E Y →ₐ[k] Fun k E X where
  toFun f := ⟨fun x => f.1 (u x), fun σ x => by
    change f.1 (u (σ • x)) = σ (f.1 (u x))
    rw [map_smul, fun_prop]⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem push_apply {X Y : Type*} [MulAction (E ≃ₐ[k] E) X] [MulAction (E ≃ₐ[k] E) Y]
    (u : X →[E ≃ₐ[k] E] Y) (f : Fun k E Y) (x : X) : (push u f).1 x = f.1 (u x) := rfl

/-- The two assignments agree under `A ≅ A(X(A))`. -/
theorem push_pull (h : A →ₐ[k] B) (a : A) : push (pull E h) (toFun k E A a) = toFun k E B (h a) := rfl

/-- Step 4: `f ↦ fu` is injective exactly if `u` is surjective. -/
theorem push_injective {X Y : Type*} [MulAction (E ≃ₐ[k] E) X] [MulAction (E ≃ₐ[k] E) Y]
    (u : X →[E ≃ₐ[k] E] Y) : Function.Injective (push u) ↔ Function.Surjective u := by
  classical
  constructor
  · intro hi
    by_contra hs
    -- The function that is `1` outside the image.
    let f : Fun k E Y := ⟨fun y => if y ∈ Set.range u then 0 else 1, fun σ y => by
      have : σ • y ∈ Set.range u ↔ y ∈ Set.range u := by
        constructor
        · rintro ⟨x, hx⟩
          exact ⟨σ⁻¹ • x, by rw [map_smul, hx, inv_smul_smul]⟩
        · rintro ⟨x, rfl⟩
          exact ⟨σ • x, map_smul u σ x⟩
      by_cases h : y ∈ Set.range u
      · simp only [this, h, ite_eq_left, map_zero]
      · simp only [this, h, ite_eq_right, not_false_eq_true, map_one]⟩
    have h0 : f = 0 := hi (Subtype.ext (funext fun x => by
      rw [push_apply, map_zero]
      exact ite_eq_left ⟨x, rfl⟩))
    refine hs fun y => ?_
    by_contra hy
    have : f.1 y = 0 := by rw [h0]; rfl
    exact one_ne_zero ((ite_eq_right hy).symm.trans this)
  · intro hs f g hfg
    refine Subtype.ext (funext fun y => ?_)
    obtain ⟨x, rfl⟩ := hs y
    exact congrFun (congrArg Subtype.val hfg) x

variable [FiniteDimensional k E] [IsGalois k E]

/-- Step 4, part (c). -/
theorem pull_bijective (hB : Split k E B) :
    Function.Bijective (pull E : (A →ₐ[k] B) → (Pts k E B →[E ≃ₐ[k] E] Pts k E A)) := by
  constructor
  · intro h h' hh
    refine AlgHom.ext fun a => (toFun_bijective (E := E) hB).1 ?_
    rw [← push_pull, ← push_pull, hh]
  · intro u
    let e := AlgEquiv.ofBijective (toFun k E B) (toFun_bijective hB)
    refine ⟨e.symm.toAlgHom.comp ((push u).comp (toFun k E A)), ?_⟩
    refine MulActionHom.ext fun x => pts_ext fun a => ?_
    rw [pull_apply, ← toFun_apply]
    change (e (e.symm (push u (toFun k E A a)))).1 x = _
    rw [e.apply_symm_apply]; rfl

/-- Step 4: injective homomorphisms correspond to surjective maps. -/
theorem pull_surjective (hA : Split k E A) (hB : Split k E B) (h : A →ₐ[k] B) :
    Function.Injective h ↔ Function.Surjective (pull E h) := by
  rw [← push_injective]
  have h1 : toFun k E B ∘ h = push (pull E h) ∘ toFun k E A := rfl
  rw [← (toFun_bijective hB).1.of_comp_iff, h1,
    Function.Injective.of_comp_iff' _ (toFun_bijective hA)]

end StepFour

/-! ### Step 5 -/

/-- Step 5 for the algebras `A(X)`. -/
theorem fun_isField {X : Type*} [MulAction (E ≃ₐ[k] E) X] :
    IsField (Fun k E X) ↔ Nonempty X ∧ MulAction.IsPretransitive (E ≃ₐ[k] E) X := by
  classical
  constructor
  · intro hF
    have hne : Nonempty X := by
      by_contra he
      rw [not_nonempty_iff] at he
      obtain ⟨a, b, hab⟩ := hF.exists_pair_ne
      exact hab (Subtype.ext (funext fun x => he.elim x))
    refine ⟨hne, ⟨fun x y => ?_⟩⟩
    by_contra hxy
    -- The function that is `1` on the orbit of `x` and `0` elsewhere.
    let f : Fun k E X := ⟨fun z => if z ∈ MulAction.orbit (E ≃ₐ[k] E) x then 1 else 0, fun σ z => by
      have : σ • z ∈ MulAction.orbit (E ≃ₐ[k] E) x ↔ z ∈ MulAction.orbit (E ≃ₐ[k] E) x := by
        constructor
        · rintro ⟨τ, hτ⟩
          exact ⟨σ⁻¹ * τ, by
            change (σ⁻¹ * τ) • x = z
            rw [mul_smul, show τ • x = σ • z from hτ, inv_smul_smul]⟩
        · rintro ⟨τ, rfl⟩
          exact ⟨σ * τ, mul_smul σ τ x⟩
      by_cases h : z ∈ MulAction.orbit (E ≃ₐ[k] E) x
      · simp only [this, h, ite_eq_left, map_one]
      · simp only [this, h, ite_eq_right, not_false_eq_true, map_zero]⟩
    have hx : f.1 x = 1 := ite_eq_left (MulAction.mem_orbit_self x)
    have hy : f.1 y = 0 := ite_eq_right fun h => hxy h
    have hf0 : f ≠ 0 := fun h => one_ne_zero (hx.symm.trans (by rw [h]; rfl))
    obtain ⟨g, hg⟩ := hF.mul_inv_cancel hf0
    have := congrFun (congrArg Subtype.val hg) y
    change f.1 y * g.1 y = 1 at this
    rw [hy, zero_mul] at this
    exact zero_ne_one this
  · rintro ⟨⟨x₀⟩, ht⟩
    refine ⟨⟨0, 1, fun h => zero_ne_one (congrFun (congrArg Subtype.val h) x₀ : (0 : E) = 1)⟩,
      mul_comm, fun {f} hf => ?_⟩
    have hz : ∀ x, f.1 x ≠ 0 := fun x hx => hf (Subtype.ext (funext fun y => by
      obtain ⟨σ, rfl⟩ := ht.exists_smul_eq x y
      rw [fun_prop, hx, map_zero]; rfl))
    refine ⟨⟨fun x => (f.1 x)⁻¹, fun σ x => by
      change (f.1 (σ • x))⁻¹ = σ (f.1 x)⁻¹
      rw [fun_prop, map_inv₀]⟩, Subtype.ext (funext fun x => ?_)⟩
    exact mul_inv_cancel₀ (hz x)

/-- `fld.descent.split-algebras.proof`. Parts (a) to (d). -/
theorem splitAlgebras [FiniteDimensional k E] [IsGalois k E] :
    (∀ {A : Type*} [CommRing A] [Algebra k A], Split k E A →
      Finite (Pts k E A) ∧ Nat.card (Pts k E A) = finrank k A ∧
      Function.Bijective (toFun k E A) ∧ (∀ a x, (toFun k E A a).1 x = x a) ∧
      (IsField A ↔ Nonempty (Pts k E A) ∧ MulAction.IsPretransitive (E ≃ₐ[k] E) (Pts k E A))) ∧
    (∀ {X : Type*} [MulAction (E ≃ₐ[k] E) X] [Finite X],
      FiniteDimensional k (Fun k E X) ∧ Split k E (Fun k E X) ∧
      finrank k (Fun k E X) = Nat.card X ∧
      Function.Bijective (point k E : X → Pts k E (Fun k E X)) ∧
      (∀ (σ : E ≃ₐ[k] E) (x : X), point k E (σ • x) = σ • point k E x) ∧
      ∀ (x : X) f, point k E x f = f.1 x) ∧
    ∀ {A B : Type*} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B], Split k E A → Split k E B →
      Function.Bijective (pull E : (A →ₐ[k] B) → (Pts k E B →[E ≃ₐ[k] E] Pts k E A)) ∧
      (∀ (h : A →ₐ[k] B) x a, pull E h x a = x (h a)) ∧
      ∀ h : A →ₐ[k] B, Function.Injective h ↔ Function.Surjective (pull E h) :=
  ⟨fun {A} _ _ h => ⟨(card_points h).1, (card_points h).2, toFun_bijective h, toFun_apply, by
      rw [← fun_isField]
      exact (AlgEquiv.ofBijective _ (toFun_bijective h)).toMulEquiv.isField_congr⟩,
    fun {X} _ _ => ⟨finite_fun k E X, split_fun k E X, finrank_fun k E X, point_bijective k E X,
      point_smul, point_apply⟩,
    fun hA hB => ⟨pull_bijective hB, pull_apply, pull_surjective hA hB⟩⟩

end Arche.Lessons.MissingAlgebra.Descent.SplitAlgebras
