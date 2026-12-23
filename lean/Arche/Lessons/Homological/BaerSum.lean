import Arche.Lessons.Homological.Dimension
import Arche.Lessons.ExactSequences.Extensions

/-! `mod.homological.baer-sum.proof`: the sum of two extensions and the sum of their classes. -/

noncomputable section

namespace Arche.Lessons.Homological.BaerSum

open Function SharedA Lifting Long
open Arche.Lessons.ExactSequences.Extensions (restrictions represents)

universe u v w

variable (R : Type u) [CommRing R]

/-- An extension `0 → A → E → C → 0`. -/
structure Extension (A C : Type w) [AddCommGroup A] [Module R A] [AddCommGroup C] [Module R C] where
  E : Type w
  [grp : AddCommGroup E]
  [mod : Module R E]
  i : A →ₗ[R] E
  p : E →ₗ[R] C
  inj : Injective i
  exact : Exact i p
  surj : Surjective p

attribute [instance] Extension.grp Extension.mod

variable {R}
variable {A C : Type w} [AddCommGroup A] [Module R A] [AddCommGroup C] [Module R C]

namespace Extension

/-- An isomorphism of the middle modules that commutes with the maps from `A` and to `C`. -/
def Equivalent (S T : Extension R A C) : Prop :=
  ∃ h : S.E ≃ₗ[R] T.E, (∀ a, h (S.i a) = T.i a) ∧ ∀ x, T.p (h x) = S.p x

instance setoid : Setoid (Extension R A C) where
  r := Equivalent
  iseqv := {
    refl S := ⟨LinearEquiv.refl R S.E, fun _ => rfl, fun _ => rfl⟩
    symm := fun ⟨h, l, r⟩ => ⟨h.symm, fun a => h.injective (by simp [l]),
      fun x => by rw [← r, h.apply_symm_apply]⟩
    trans := fun ⟨h, l, r⟩ ⟨h', l', r'⟩ => ⟨h.trans h', fun a => by simp [l, l'],
      fun x => by simp [r, r']⟩ }

/-- The extension splits. -/
def Splits (S : Extension R A C) : Prop := ∃ s : C →ₗ[R] S.E, ∀ c, S.p (s c) = c

/-! ### Step 1: `E + E'` is an extension -/

variable (S T : Extension R A C)

/-- The pairs `(e, e')` with `p e = p' e'`. -/
abbrev pairs : Submodule R (S.E × T.E) :=
  LinearMap.eqLocus (S.p ∘ₗ LinearMap.fst R S.E T.E) (T.p ∘ₗ LinearMap.snd R S.E T.E)

/-- The map `a ↦ (a, -a)`. -/
def anti : A →ₗ[R] pairs S T :=
  (S.i.prod (-T.i)).codRestrict _ fun a => by
    change S.p (S.i a) = T.p (-T.i a)
    rw [map_neg, S.exact.apply_apply_eq_zero, T.exact.apply_apply_eq_zero, neg_zero]

/-- The class `[(e, e')]`. -/
def pair (e : S.E) (e' : T.E) (h : S.p e = T.p e') : pairs S T ⧸ (anti S T).range :=
  (anti S T).range.mkQ ⟨(e, e'), h⟩

theorem pair_eq_iff {e₁ e₂ : S.E} {e₁' e₂' : T.E} {h₁ h₂} :
    pair S T e₁ e₁' h₁ = pair S T e₂ e₂' h₂ ↔ ∃ a, S.i a = e₁ - e₂ ∧ -T.i a = e₁' - e₂' := by
  refine (Submodule.Quotient.eq _).trans (exists_congr fun a => ?_)
  rw [Subtype.ext_iff, Prod.ext_iff]
  rfl

theorem exists_pair (z : pairs S T ⧸ (anti S T).range) : ∃ e e' h, pair S T e e' h = z := by
  obtain ⟨⟨⟨e, e'⟩, h⟩, rfl⟩ := (anti S T).range.mkQ_surjective z
  exact ⟨e, e', h, rfl⟩

/-- The map `a ↦ [(a, 0)]`. -/
def sumI : A →ₗ[R] pairs S T ⧸ (anti S T).range :=
  (anti S T).range.mkQ ∘ₗ (S.i.prod 0).codRestrict _ fun a => by
    change S.p (S.i a) = T.p 0
    rw [map_zero, S.exact.apply_apply_eq_zero]

/-- The map `[(e, e')] ↦ p e`. It is well defined, because `(a, -a)` goes to `0`. -/
def sumP : (pairs S T ⧸ (anti S T).range) →ₗ[R] C :=
  (anti S T).range.liftQ (S.p ∘ₗ LinearMap.fst R S.E T.E ∘ₗ Submodule.subtype _) (by
    rintro _ ⟨a, rfl⟩
    exact S.exact.apply_apply_eq_zero a)

theorem sumI_apply (a : A) (h) : sumI S T a = pair S T (S.i a) 0 h := rfl

theorem sumP_pair (e e' h) : sumP S T (pair S T e e' h) = S.p e := rfl

/-- `[(a, 0)] = [(0, a)]`. -/
theorem sumI_apply' (a : A) (h) : sumI S T a = pair S T 0 (T.i a) h :=
  (sumI_apply S T a (by simp [S.exact.apply_apply_eq_zero])).trans
    ((pair_eq_iff S T).mpr ⟨a, by simp⟩)

/-- Step 1: the sum of two extensions. -/
def add : Extension R A C where
  E := pairs S T ⧸ (anti S T).range
  i := sumI S T
  p := sumP S T
  inj := by
    refine (injective_iff_map_eq_zero _).mpr fun a ha => ?_
    -- If `[(a, 0)] = 0`, then `(a, 0) = (b, -b)` for some `b`, so `a = 0`.
    have h : pair S T (S.i a) 0 (by simp [S.exact.apply_apply_eq_zero]) = pair S T 0 0 (by simp) :=
      ha.trans (map_zero (anti S T).range.mkQ).symm
    obtain ⟨b, hb, hb'⟩ := (pair_eq_iff S T).mp h
    have b0 : b = 0 := T.inj (by rw [map_zero]; simpa using hb')
    rw [b0, map_zero, sub_zero] at hb
    exact S.inj (hb.symm.trans (map_zero S.i).symm)
  exact z := by
    constructor
    · intro hz
      obtain ⟨e, e', h, rfl⟩ := exists_pair S T z
      -- Then `e` and `e'` lie in `A`, and `(e, e') - (e + e', 0) = (-e', e')`.
      obtain ⟨a, rfl⟩ := (S.exact e).mp hz
      obtain ⟨a', rfl⟩ := (T.exact e').mp (h.symm.trans hz)
      refine ⟨a + a', (pair_eq_iff S T).mpr ⟨a', ?_, ?_⟩⟩
      · rw [map_add, add_sub_cancel_left]
      · change -T.i a' = 0 - T.i a'
        rw [zero_sub]
    · rintro ⟨a, rfl⟩
      exact S.exact.apply_apply_eq_zero a
  surj c := by
    obtain ⟨e, rfl⟩ := S.surj c
    obtain ⟨e', he'⟩ := T.surj (S.p e)
    exact ⟨pair S T e e' he'.symm, rfl⟩

end Extension

open Extension

/-! ### Step 2: the class of `E + E'` -/

section Class

variable {K P : Type w} [AddCommGroup K] [Module R K] [AddCommGroup P] [Module R P]
  (k : K →ₗ[R] P) (π : P →ₗ[R] C)

/-- If `φ` and `φ'` are lifts with the restrictions `u` and `u'`, then
`x ↦ [(φ x, φ' x)]` is a lift to `E + E'` with the restriction `u + u'`. -/
theorem represents_add (S T : Extension R A C) {u u' : K →ₗ[R] A}
    (hu : represents k π S.i S.p u) (hu' : represents k π T.i T.p u') :
    represents k π (S.add T).i (S.add T).p (u + u') := by
  obtain ⟨φ, hφ, rφ⟩ := hu
  obtain ⟨φ', hφ', rφ'⟩ := hu'
  refine ⟨(anti S T).range.mkQ ∘ₗ (φ.prod φ').codRestrict _ fun x => (hφ x).trans (hφ' x).symm,
    fun x => hφ x, fun z => ?_⟩
  refine (pair_eq_iff S T (h₁ := (hφ _).trans (hφ' _).symm)
    (h₂ := by simp [S.exact.apply_apply_eq_zero])).mpr ⟨-u' z, ?_, ?_⟩
  · rw [rφ, LinearMap.add_apply, map_add, map_neg]; abel
  · simp [rφ']

variable [Module.Projective R P] (ik : Injective k) (ep : Exact k π) (sp : Surjective π)

/-- `Ext(C,A) = Hom(K,A) / {v|_K}`. -/
abbrev ExtGroup (A : Type w) [AddCommGroup A] [Module R A] :=
  (K →ₗ[R] A) ⧸ restrictions k A

include ik ep sp in
/-- The bijection of `mod.exact.extensions`: the class of an extension is that of the restriction
of any lift. -/
theorem exists_classes : ∃ c : Quotient (setoid (R := R) (A := A) (C := C)) ≃ ExtGroup k A,
    ∀ (S : Extension R A C) (u : K →ₗ[R] A), represents k π S.i S.p u →
      c ⟦S⟧ = (restrictions k A).mkQ u := by
  have lift (S : Extension R A C) :=
    ExactSequences.Extensions.lift k π ep S.i S.p S.inj S.exact S.surj
  have same (S T : Extension R A C) {u v} (hu : represents k π S.i S.p u)
      (hv : represents k π T.i T.p v) : S ≈ T ↔ (restrictions k A).mkQ u = (restrictions k A).mkQ v :=
    ExactSequences.Extensions.classify k π ik ep sp S.i S.p T.i T.p S.inj S.exact T.inj T.exact hu hv
  choose u hu using lift
  let c : Quotient (setoid (R := R) (A := A) (C := C)) → ExtGroup k A :=
    Quotient.lift (fun S => (restrictions k A).mkQ (u S)) fun S T h => (same S T (hu S) (hu T)).mp h
  refine ⟨Equiv.ofBijective c ⟨?_, fun y => ?_⟩, fun S v hv => (same S S (hu S) hv).mp (Setoid.refl S)⟩
  · rintro ⟨S⟩ ⟨T⟩ h
    exact Quotient.sound ((same S T (hu S) (hu T)).mpr h)
  · obtain ⟨v, rfl⟩ := (restrictions k A).mkQ_surjective y
    obtain ⟨i, q, hi, ex, sq, hv, -⟩ := ExactSequences.Extensions.realize k π ik ep sp v
    exact ⟨⟦⟨_, i, q, hi, ex, sq⟩⟧, ((same _ ⟨_, i, q, hi, ex, sq⟩ (hu _) hv).mp (Setoid.refl _))⟩

end Class

/-! ### `Ext(C,A)` is `Ext^1(C,A)` -/

section Compare

variable {A C K P : Type (max u v)} [AddCommGroup A] [Module R A] [AddCommGroup C] [Module R C]
  [AddCommGroup K] [Module R K] [AddCommGroup P] [Module R P] [Module.Projective R P]
  {k : K →ₗ[R] P} {π : P →ₗ[R] C}

/-- By the long sequence the connecting map `Hom(K,A) → Ext^1(C,A)` is surjective, and its kernel
consists of the restrictions. -/
theorem exists_compare (ik : Injective k) (ep : Exact k π) (sp : Surjective π)
    (Q : Resolution.{u, max u v, max u v} R C) :
    ∃ (PK : Resolution.{u, max u v, max u v} R K) (δ : Ext A PK 0 →ₗ[R] Ext A Q 1)
      (θ : ExtGroup k A ≃+ Ext A Q 1),
      Exact (extMap PK (Resolution.self P) k A 0) δ ∧
      ∀ φ : K →ₗ[R] A, θ ((restrictions k A).mkQ φ) = δ (extZero A PK φ) := by
  let PK := freeResolution.{u, v} R K
  obtain ⟨δ, -, -, h₁, h₂⟩ := ext_first A ik ep sp PK (Resolution.self P) Q
  let Δ : (K →ₗ[R] A) →ₗ[ℤ] Ext A Q 1 :=
    ((δ 0) ∘ₗ (extZero A PK).toLinearMap).toAddMonoidHom.toIntLinearMap
  have hΔ (φ) : Δ φ = δ 0 (extZero A PK φ) := rfl
  have sur : Surjective Δ := fun y => by
    have := Dimension.ext_projective (R := R) A (Resolution.self P) 0
    obtain ⟨z, rfl⟩ := (h₂ 0 y).mp (Subsingleton.elim _ _)
    obtain ⟨φ, rfl⟩ := (extZero A PK).surjective z
    exact ⟨φ, rfl⟩
  have ker : restrictions k A = LinearMap.ker Δ := by
    ext φ
    rw [LinearMap.mem_ker, hΔ, h₁ 0]
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨extZero A _ v, extMap_extZero A PK (Resolution.self P) v⟩
    · rintro ⟨z, hz⟩
      obtain ⟨v, rfl⟩ := (extZero A (Resolution.self P)).surjective z
      rw [extMap_extZero] at hz
      exact ⟨v, (extZero A PK).injective hz⟩
  exact ⟨PK, δ 0, ((Submodule.quotEquivOfEq _ _ ker).trans
    (Δ.quotKerEquivOfSurjective sur)).toAddEquiv, h₁ 0, fun φ => rfl⟩

/-- `mod.homological.baer-sum.proof`. Let `0 → K → P → C → 0` be exact with `P` projective.
(1) `E + E'` with `a ↦ [(a,0)] = [(0,a)]` and `[(e,e')] ↦ p e` is an extension (`Extension.add`
carries the proofs). (2) The equivalence classes of extensions form a commutative group, whose
addition is that of extensions and whose zero is the class of the split extensions. The bijection
with `Ext(C,A) = Hom(K,A)/{v|_K}` that takes the restriction of a lift is an isomorphism of groups,
and `Ext(C,A)` is `Ext^1(C,A)` by the connecting map of the long sequence. -/
theorem certificate (ik : Injective k) (ep : Exact k π) (sp : Surjective π)
    (Q : Resolution.{u, max u v, max u v} R C) :
    (∀ S T : Extension R A C,
      (∀ a, ∃ h h', (S.add T).i a = pair S T (S.i a) 0 h ∧ (S.add T).i a = pair S T 0 (T.i a) h') ∧
      (∀ e e' h, (S.add T).p (pair S T e e' h) = S.p e) ∧
      Injective (S.add T).i ∧ Exact (S.add T).i (S.add T).p ∧ Surjective (S.add T).p) ∧
    (∃ (_ : AddCommGroup (Quotient (setoid (R := R) (A := A) (C := C))))
      (c : Quotient (setoid (R := R) (A := A) (C := C)) ≃+ ExtGroup k A),
      (∀ (S : Extension R A C) (u : K →ₗ[R] A), represents k π S.i S.p u →
        c ⟦S⟧ = (restrictions k A).mkQ u) ∧
      (∀ S T : Extension R A C, (⟦S⟧ + ⟦T⟧ : Quotient setoid) = ⟦S.add T⟧) ∧
      (∀ S : Extension R A C, (⟦S⟧ : Quotient setoid) = 0 ↔ S.Splits)) ∧
    (∃ (PK : Resolution.{u, max u v, max u v} R K) (δ : Ext A PK 0 →ₗ[R] Ext A Q 1)
      (θ : ExtGroup k A ≃+ Ext A Q 1),
      Exact (extMap PK (Resolution.self P) k A 0) δ ∧
      ∀ φ : K →ₗ[R] A, θ ((restrictions k A).mkQ φ) = δ (extZero A PK φ)) := by
  refine ⟨fun S T => ⟨fun a => ⟨by simp [S.exact.apply_apply_eq_zero],
    by simp [T.exact.apply_apply_eq_zero], rfl, sumI_apply' S T a _⟩, fun _ _ _ => rfl,
    (S.add T).inj, (S.add T).exact, (S.add T).surj⟩, ?_, exists_compare ik ep sp Q⟩
  obtain ⟨c, hc⟩ := exists_classes (A := A) k π ik ep sp
  have lift (S : Extension R A C) :=
    ExactSequences.Extensions.lift k π ep S.i S.p S.inj S.exact S.surj
  -- The group structure of `Ext(C,A)` is carried over by the bijection.
  let _ : AddCommGroup (Quotient (setoid (R := R) (A := A) (C := C))) := c.addCommGroup
  refine ⟨inferInstance, c.addEquiv, hc, fun S T => c.injective ?_, fun S => ?_⟩
  · obtain ⟨u, hu⟩ := lift S
    obtain ⟨u', hu'⟩ := lift T
    refine (c.addEquiv.map_add _ _).trans ?_
    change c ⟦S⟧ + c ⟦T⟧ = c ⟦S.add T⟧
    rw [hc S u hu, hc T u' hu', hc _ _ (represents_add k π S T hu hu'), map_add]
  · obtain ⟨u, hu⟩ := lift S
    rw [Splits, ExactSequences.Extensions.split k π ep sp S.i S.p S.inj S.exact hu, ← hc S u hu]
    exact (c.addEquiv.map_eq_zero_iff).symm

end Compare

end Arche.Lessons.Homological.BaerSum
