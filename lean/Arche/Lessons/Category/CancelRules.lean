import Arche.Lessons.Category.IsomorphismRules
import Arche.Lessons.Category.Retractions
import Arche.Lessons.Category.Thin
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
Certificates for the atoms of ticket 477. In Lean, `f ≫ g` is the prose `g ∘ f`. So a monic `f`
cancels in `u ≫ f = v ≫ f`, and an epic `f` in `f ≫ u = f ≫ v`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.CancelRules

open CategoryTheory IsomorphismRules

universe u v

section Rules
variable {C : Type u} [Category.{v} C]

/-! ### Monic arrows -/

/-- cat.cancel.monic-rules.proof, step 2 (composite). Cancel `g` and then `f`. -/
theorem monicComposite {A B D : C} (f : A ⟶ B) (g : B ⟶ D) (hf : Mono f) (hg : Mono g) :
    Mono (f ≫ g) := by
  constructor
  intro X a b same
  have regrouped : (a ≫ f) ≫ g = (b ≫ f) ≫ g := by
    calc
      (a ≫ f) ≫ g = a ≫ (f ≫ g) := Category.assoc _ _ _
      _ = b ≫ (f ≫ g) := same
      _ = (b ≫ f) ≫ g := (Category.assoc _ _ _).symm
  have first : a ≫ f = b ≫ f := hg.right_cancellation _ _ regrouped
  exact hf.right_cancellation _ _ first

/-- cat.cancel.monic-rules. Steps 1 and 3 are `identityMonic` and `firstFactor`. -/
theorem monicRules {A B D : C} (f : A ⟶ B) (g : B ⟶ D) :
    Mono (𝟙 A) ∧ (Mono f → Mono g → Mono (f ≫ g)) ∧ (Mono (f ≫ g) → Mono f) :=
  ⟨Retractions.identityMonic A, monicComposite f g, Retractions.firstFactor f g⟩

/-! ### Epic arrows -/

/-- cat.cancel.epic-rules.proof, step 1 (identity). -/
theorem epicIdentity (A : C) : Epi (𝟙 A) := by
  constructor
  intro Y a b same
  calc
    a = 𝟙 A ≫ a := (Category.id_comp a).symm
    _ = 𝟙 A ≫ b := same
    _ = b := Category.id_comp b

/-- cat.cancel.epic-rules.proof, step 2 (composite). Cancel `f`, applied first, and then `g`. -/
theorem epicComposite {A B D : C} (f : A ⟶ B) (g : B ⟶ D) (hf : Epi f) (hg : Epi g) :
    Epi (f ≫ g) := by
  constructor
  intro Y a b same
  have regrouped : f ≫ (g ≫ a) = f ≫ (g ≫ b) := by
    calc
      f ≫ (g ≫ a) = (f ≫ g) ≫ a := (Category.assoc _ _ _).symm
      _ = (f ≫ g) ≫ b := same
      _ = f ≫ (g ≫ b) := Category.assoc _ _ _
  have first : g ≫ a = g ≫ b := hf.left_cancellation _ _ regrouped
  exact hg.left_cancellation _ _ first

/-- cat.cancel.epic-rules.proof, step 3 (factor). Put `f` before both sides. -/
theorem lastFactor {A B D : C} (f : A ⟶ B) (g : B ⟶ D) (composite : Epi (f ≫ g)) : Epi g := by
  constructor
  intro Y a b same
  have before : (f ≫ g) ≫ a = (f ≫ g) ≫ b := by
    calc
      (f ≫ g) ≫ a = f ≫ (g ≫ a) := Category.assoc _ _ _
      _ = f ≫ (g ≫ b) := congrArg (f ≫ ·) same
      _ = (f ≫ g) ≫ b := (Category.assoc _ _ _).symm
  exact composite.left_cancellation _ _ before

/-- cat.cancel.epic-rules, its three clauses. -/
theorem epicRules {A B D : C} (f : A ⟶ B) (g : B ⟶ D) :
    Epi (𝟙 A) ∧ (Epi f → Epi g → Epi (f ≫ g)) ∧ (Epi (f ≫ g) → Epi g) :=
  ⟨epicIdentity A, epicComposite f g, lastFactor f g⟩

/-- x.cat.cancel.epic-rules.solution, parts (a) and (b). -/
theorem epicRulesSolution {A B D : C} (f : A ⟶ B) (g : B ⟶ D) :
    (Epi f → Epi g → Epi (f ≫ g)) ∧ (Epi (f ≫ g) → Epi g) :=
  ⟨epicComposite f g, lastFactor f g⟩

/-! ### When cancelling gives an isomorphism -/

/-- cat.cancel.iso-criteria.proof, step 2 (monic). Compare `g ∘ f` with `1_A` after `f`. -/
theorem monicWithRightInverse {A B : C} (f : A ⟶ B) (g : B ⟶ A) (hf : Mono f)
    (right : g ≫ f = 𝟙 B) : Inverse f g := by
  have after : (f ≫ g) ≫ f = 𝟙 A ≫ f := by
    calc
      (f ≫ g) ≫ f = f ≫ (g ≫ f) := Category.assoc _ _ _
      _ = f ≫ 𝟙 B := congrArg (f ≫ ·) right
      _ = f := Category.comp_id f
      _ = 𝟙 A ≫ f := (Category.id_comp f).symm
  exact ⟨hf.right_cancellation _ _ after, right⟩

/-- cat.cancel.iso-criteria.proof, step 3 (epic). Compare `f ∘ g` with `1_B` before `f`. -/
theorem epicWithLeftInverse {A B : C} (f : A ⟶ B) (g : B ⟶ A) (hf : Epi f)
    (left : f ≫ g = 𝟙 A) : Inverse f g := by
  have before : f ≫ (g ≫ f) = f ≫ 𝟙 B := by
    calc
      f ≫ (g ≫ f) = (f ≫ g) ≫ f := (Category.assoc _ _ _).symm
      _ = 𝟙 A ≫ f := congrArg (· ≫ f) left
      _ = f := Category.id_comp f
      _ = f ≫ 𝟙 B := (Category.comp_id f).symm
  exact ⟨left, hf.left_cancellation _ _ before⟩

/-- cat.cancel.iso-criteria. Step 1 (both) uses the retraction and the loop arguments. -/
theorem isoCriteria {A B : C} (f : A ⟶ B) :
    (IsIso f ↔ Mono f ∧ ∃ g : B ⟶ A, g ≫ f = 𝟙 B) ∧
    (IsIso f ↔ Epi f ∧ ∃ g : B ⟶ A, f ≫ g = 𝟙 A) ∧
    (IsIso f → Mono f ∧ Epi f) := by
  have both : ∀ g, Inverse f g → Mono f ∧ Epi f := fun g h =>
    ⟨Retractions.retraction f g h.1, Cancellation.loop f g h.2⟩
  simp only [isIso_iff]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, fun ⟨g, h⟩ => both g h⟩
  · exact fun ⟨g, h⟩ => ⟨(both g h).1, g, h.2⟩
  · exact fun ⟨hf, g, right⟩ => ⟨g, monicWithRightInverse f g hf right⟩
  · exact fun ⟨g, h⟩ => ⟨(both g h).2, g, h.1⟩
  · exact fun ⟨hf, g, left⟩ => ⟨g, epicWithLeftInverse f g hf left⟩

/-! ### Monic arrows that factor through each other -/

/-- One round trip, cat.cancel.mutual-factors.proof, steps 1 and 2. -/
theorem roundTrip {R S X : C} {r : R ⟶ X} {s : S ⟶ X} (hr : Mono r) {g : R ⟶ S} {h : S ⟶ R}
    (hg : g ≫ s = r) (hh : h ≫ r = s) : g ≫ h = 𝟙 R := by
  have seen : (g ≫ h) ≫ r = 𝟙 R ≫ r := by
    calc
      (g ≫ h) ≫ r = g ≫ (h ≫ r) := Category.assoc _ _ _
      _ = g ≫ s := congrArg (g ≫ ·) hh
      _ = r := hg
      _ = 𝟙 R ≫ r := (Category.id_comp r).symm
  exact hr.right_cancellation _ _ seen

/-- cat.cancel.mutual-factors. -/
theorem mutualFactors {R S X : C} (r : R ⟶ X) (s : S ⟶ X) (hr : Mono r) (hs : Mono s)
    (g : R ⟶ S) (h : S ⟶ R) (hg : g ≫ s = r) (hh : h ≫ r = s) :
    Inverse g h ∧ IsIso g ∧ IsIso h := by
  have two : Inverse g h := ⟨roundTrip hr hg hh, roundTrip hs hh hg⟩
  exact ⟨two, (isIso_iff g).mpr ⟨h, two⟩, (isIso_iff h).mpr ⟨g, inverseInverse two⟩⟩

end Rules

/-! ### Preorders -/

/-- cat.cancel.thin-arrows, with the category that cat.order.thin makes from the relation `r`. -/
theorem thinArrows {P : Type u} (r : P → P → Prop) (hr : ∀ a, r a a)
    (ht : ∀ a b c, r a b → r b c → r a c) :
    letI : Category.{0} P := (Thin.thinCat hr ht).toCategory
    (∀ {a b : P} (f : a ⟶ b), Mono f ∧ Epi f) ∧
    (∀ {a b : P} (f : a ⟶ b), ¬ r b a → Mono f ∧ Epi f ∧ ¬ IsIso f) ∧
    ((∀ a b, r a b → r b a → a = b) → ∀ {a b : P} (f : a ⟶ b),
      (¬ ∃ e : a = b, f = eqToHom e) → Mono f ∧ Epi f ∧ ¬ IsIso f) := by
  let _ : Category.{0} P := (Thin.thinCat hr ht).toCategory
  have only {a b : P} (f g : a ⟶ b) : f = g := Thin.ends f g
  -- Steps 1 and 2. Both test arrows have the same ends.
  have cancels {a b : P} (f : a ⟶ b) : Mono f ∧ Epi f :=
    ⟨⟨fun g h _ => only g h⟩, ⟨fun g h _ => only g h⟩⟩
  -- Step 3. An inverse would be an arrow back.
  have noReturn {a b : P} (f : a ⟶ b) (back : ¬ r b a) : ¬ IsIso f := by
    intro iso
    obtain ⟨g, _⟩ := (isIso_iff f).mp iso
    exact back (Thin.exists_arrow.mp ⟨g⟩)
  refine ⟨cancels, fun f back => ⟨(cancels f).1, (cancels f).2, noReturn f back⟩, ?_⟩
  -- Step 4. In a partial order an arrow that is not an identity has different ends.
  intro anti a b f notIdentity
  have different : a ≠ b := fun e => notIdentity ⟨e, only _ _⟩
  have back : ¬ r b a := fun h => different (anti a b (Thin.exists_arrow.mp ⟨f⟩) h)
  exact ⟨(cancels f).1, (cancels f).2, noReturn f back⟩

/-! ### An epic arrow without a right inverse -/

open Arche.Cancellation in
/-- cat.cancel.epic-splits.witness, step 1 (after). D is `false` and S is `true`. -/
theorem onlyIdentityAfter (Y : Bool) (g : true ⟶ Y) : ∃ e : true = Y, g = eqToHom e := by
  cases Y
  · exact (noReturn.false g).elim
  · exact ⟨rfl, show g = 𝟙 true from Subsingleton.elim _ _⟩

open Arche.Cancellation in
/-- cat.cancel.epic-splits.witness, steps 2 and 3. Test the universal claim at sealing. -/
theorem epicWithoutSection :
    Epi fileArrow ∧ (¬ ∃ s : true ⟶ false, s ≫ fileArrow = 𝟙 true) ∧
    ¬ ∀ (C : Type) [Category.{0} C] (A B : C) (f : A ⟶ B),
      Epi f → ∃ s : B ⟶ A, s ≫ f = 𝟙 B := by
  have epic : Epi fileArrow := by
    constructor
    intro Y g h _
    obtain ⟨e, hg⟩ := onlyIdentityAfter Y g
    obtain ⟨d, hh⟩ := onlyIdentityAfter Y h
    exact hg.trans hh.symm
  have none : ¬ ∃ s : true ⟶ false, s ≫ fileArrow = 𝟙 true := fun ⟨s, _⟩ => noReturn.false s
  exact ⟨epic, none, fun claim => none (claim Bool false true fileArrow epic)⟩

/-! ### Multiples in the integers -/

/-- The inclusion of the multiples of `n` in the integers, as an arrow between groups. -/
def multiples (n : ℤ) : AddGrpCat.of (AddSubgroup.zmultiples n) ⟶ AddGrpCat.of ℤ :=
  AddGrpCat.ofHom (AddSubgroup.zmultiples n).subtype

/-- cat.cancel.monic-splits.witness-multiples-in-the-integers, step 1 (monic), for a test group in
any universe. -/
theorem multiplesTest (n : ℤ) {G : Type u} [AddGroup G] (g h : G →+ AddSubgroup.zmultiples n)
    (same : ∀ x, multiples n (g x) = multiples n (h x)) : g = h := by
  apply AddMonoidHom.ext
  intro x
  apply Subtype.ext
  exact same x

/-- The same step in the category of groups. -/
theorem multiplesMonic (n : ℤ) : Mono (multiples n) := by
  constructor
  intro G g h same
  exact AddGrpCat.hom_ext
    (multiplesTest n g.hom h.hom fun x => ConcreteCategory.congr_hom same x)

/-- The same atom, step 2 (no-left-inverse). Compute the value at `n` from the value at 1. -/
theorem multiplesNoLeftInverse (n : ℤ) (hn : 2 ≤ n) :
    ¬ ∃ r : AddGrpCat.of ℤ ⟶ AddGrpCat.of (AddSubgroup.zmultiples n),
      multiples n ≫ r = 𝟙 _ := by
  rintro ⟨r, left⟩
  let one : AddSubgroup.zmultiples n := r.hom (1 : ℤ)
  have fixed : r.hom n = (⟨n, AddSubgroup.mem_zmultiples n⟩ : AddSubgroup.zmultiples n) :=
    ConcreteCategory.congr_hom left ⟨n, AddSubgroup.mem_zmultiples n⟩
  have sum : r.hom n = n • one := by
    calc
      r.hom n = r.hom (n • (1 : ℤ)) := by rw [smul_eq_mul, mul_one]
      _ = n • one := map_zsmul r.hom n 1
  have value : n * (one : ℤ) = n := by
    have := congrArg Subtype.val (sum.symm.trans fixed)
    simpa using this
  have isOne : (one : ℤ) = 1 := mul_left_cancel₀ (by omega : n ≠ 0) (value.trans (mul_one n).symm)
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp one.2
  rw [isOne, smul_eq_mul] at hk
  have : n ∣ 1 := ⟨k, by rw [mul_comm]; exact hk.symm⟩
  have := Int.le_of_dvd one_pos this
  omega

/-- The same atom, the closing remarks. A function can fix the multiples, and for `n = 1` and
`n = 0` a homomorphism can. -/
theorem multiplesBoundary :
    (∀ n : ℤ, ∃ r : ℤ → AddSubgroup.zmultiples n, ∀ x : AddSubgroup.zmultiples n, r x = x) ∧
    (∃ r, multiples 1 ≫ r = 𝟙 _) ∧ (∃ r, multiples 0 ≫ r = 𝟙 _) := by
  refine ⟨fun n => ?_, ?_, ?_⟩
  · classical
    exact ⟨fun x => if h : x ∈ AddSubgroup.zmultiples n then ⟨x, h⟩ else 0,
      fun x => dite_eq_left x.2⟩
  · refine ⟨AddGrpCat.ofHom ((AddMonoidHom.id ℤ).codRestrict _ fun x =>
      AddSubgroup.mem_zmultiples_iff.mpr ⟨x, by simp⟩), ?_⟩
    apply ConcreteCategory.hom_ext
    intro x
    rfl
  · refine ⟨AddGrpCat.ofHom 0, ?_⟩
    apply ConcreteCategory.hom_ext
    rintro ⟨x, hx⟩
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
    apply Subtype.ext
    change (0 : ℤ) = x
    simpa using hk

/-- cat.cancel.monic-splits.witness-multiples-in-the-integers. The last clause is step 1 for test
groups in any universe. -/
theorem multiplesWitness :
    (∀ n : ℤ, 2 ≤ n → Mono (multiples n) ∧ ¬ ∃ r, multiples n ≫ r = 𝟙 _) ∧
    (∀ n : ℤ, ∃ r : ℤ → AddSubgroup.zmultiples n, ∀ x : AddSubgroup.zmultiples n, r x = x) ∧
    (∃ r, multiples 1 ≫ r = 𝟙 _) ∧ (∃ r, multiples 0 ≫ r = 𝟙 _) ∧
    (¬ ∀ (C : Type 1) [Category.{0} C] (A B : C) (f : A ⟶ B),
      Mono f → ∃ r : B ⟶ A, f ≫ r = 𝟙 A) ∧
    ∀ (n : ℤ) {G : Type u} [AddGroup G] (g h : G →+ AddSubgroup.zmultiples n),
      (∀ x, multiples n (g x) = multiples n (h x)) → g = h :=
  ⟨fun n hn => ⟨multiplesMonic n, multiplesNoLeftInverse n hn⟩, multiplesBoundary.1,
    multiplesBoundary.2.1, multiplesBoundary.2.2, fun claim =>
      multiplesNoLeftInverse 2 le_rfl (claim AddGrpCat _ _ (multiples 2) (multiplesMonic 2)),
    multiplesTest⟩

/-- x.cat.cancel.even-integers.solution, parts (a) and (b). In (b), 1 + 1 replaces the n ones.
The last clause is part (a) for test groups in any universe. -/
theorem evenIntegers :
    Mono (multiples 2) ∧
    (¬ ∃ r : AddGrpCat.of ℤ ⟶ AddGrpCat.of (AddSubgroup.zmultiples (2 : ℤ)),
      multiples 2 ≫ r = 𝟙 _) ∧
    ∀ {G : Type u} [AddGroup G] (g h : G →+ AddSubgroup.zmultiples (2 : ℤ)),
      (∀ x, multiples 2 (g x) = multiples 2 (h x)) → g = h := by
  refine ⟨multiplesMonic 2, ?_, multiplesTest 2⟩
  rintro ⟨r, left⟩
  let one : AddSubgroup.zmultiples (2 : ℤ) := r.hom (1 : ℤ)
  have fixed : r.hom (2 : ℤ) = (⟨2, AddSubgroup.mem_zmultiples 2⟩ : AddSubgroup.zmultiples (2 : ℤ)) :=
    ConcreteCategory.congr_hom left ⟨2, AddSubgroup.mem_zmultiples 2⟩
  have sum : one + one = r.hom (2 : ℤ) := (map_add r.hom (1 : ℤ) 1).symm
  have value : (one : ℤ) + one = 2 := congrArg Subtype.val (sum.trans fixed)
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp one.2
  rw [smul_eq_mul] at hk
  omega

/-! ### The plane without its origin -/

/-- The plane without the origin. -/
abbrev Plane : Type := {v : EuclideanSpace ℝ (Fin 2) // v ≠ 0}

/-- The unit circle, as a set of points of the punctured plane. -/
abbrev Circle : Type := {v : Plane // ‖v.1‖ = 1}

/-- The inclusion of the circle. -/
def circleIn : TopCat.of Circle ⟶ TopCat.of Plane :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩

theorem normNe (v : Plane) : ‖v.1‖ ≠ 0 := norm_ne_zero_iff.mpr v.2

/-- Slide each point along its ray. The norm is continuous and never 0 on the plane. -/
noncomputable def radial : TopCat.of Plane ⟶ TopCat.of Circle :=
  TopCat.ofHom ⟨fun v => ⟨⟨‖v.1‖⁻¹ • v.1, smul_ne_zero (inv_ne_zero (normNe v)) v.2⟩, by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (normNe v)]⟩, by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact (continuous_subtypeVal.norm.inv₀ normNe).smul continuous_subtypeVal⟩

/-- A point of the circle stays where it is. -/
theorem circleFixed (c : Circle) : radial (circleIn c) = c := by
  apply Subtype.ext
  apply Subtype.ext
  change ‖c.1.1‖⁻¹ • c.1.1 = c.1.1
  rw [c.2, inv_one, one_smul]

/-- The inclusion cancels, for a test space in any universe. Apply the retraction. -/
theorem circleCancels {X : Type u} [TopologicalSpace X] (a b : C(X, Circle))
    (same : ∀ x, circleIn (a x) = circleIn (b x)) : a = b :=
  ContinuousMap.ext fun x =>
    (circleFixed (a x)).symm.trans ((congrArg radial (same x)).trans (circleFixed (b x)))

/-- The retraction cancels, for a test space in any universe. Every point is a value of it. -/
theorem radialCancels {Y : Type u} [TopologicalSpace Y] (a b : C(Circle, Y))
    (same : ∀ v, a (radial v) = b (radial v)) : a = b :=
  ContinuousMap.ext fun c =>
    (congrArg a (circleFixed c)).symm.trans ((same (circleIn c)).trans (congrArg b (circleFixed c)))

/-- cat.cancel.punctured-plane, in the category of spaces. The last two clauses are the two ways of
cancelling, for test spaces in any universe. -/
theorem puncturedPlane :
    circleIn ≫ radial = 𝟙 _ ∧ Mono circleIn ∧ Epi radial ∧
    (∀ v : Plane, (radial ≫ circleIn) v = v ↔ ‖v.1‖ = 1) ∧
    (∀ v : Plane, v.1 0 = 3 → v.1 1 = 4 →
      ((radial ≫ circleIn) v).1 0 = 3 / 5 ∧ ((radial ≫ circleIn) v).1 1 = 4 / 5) ∧
    (radial ≫ circleIn) ≫ (radial ≫ circleIn) = radial ≫ circleIn ∧
    (∀ {X : Type u} [TopologicalSpace X] (a b : C(X, Circle)),
      (∀ x, circleIn (a x) = circleIn (b x)) → a = b) ∧
    (∀ {Y : Type u} [TopologicalSpace Y] (a b : C(Circle, Y)),
      (∀ v, a (radial v) = b (radial v)) → a = b) := by
  have value (v : Plane) : ((radial ≫ circleIn) v).1 = ‖v.1‖⁻¹ • v.1 := rfl
  have left : circleIn ≫ radial = 𝟙 _ := ConcreteCategory.hom_ext _ _ circleFixed
  refine ⟨left, Retractions.retraction _ _ left, Cancellation.loop _ _ left, ?_, ?_,
    idempotent _ _ left, circleCancels, radialCancels⟩
  · intro v
    constructor
    · intro h
      exact h ▸ (radial v).2
    · intro h
      apply Subtype.ext
      rw [value, h, inv_one, one_smul]
  · intro v h0 h1
    have length : ‖v.1‖ = 5 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, h0, h1]
      norm_num
      rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [value, length]
    constructor
    · simp [h0]
      norm_num
    · simp [h1]
      norm_num

end Arche.Lessons.Category.CancelRules
