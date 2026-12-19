import Mathlib.Topology.Homotopy.Equiv

set_option autoImplicit false

namespace Arche.Lessons.Topology.Cylinder

open scoped unitInterval
universe u v

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- top.homotopy.equivalence puts deformation time last. -/
structure Deformation (p q : C(X, Y)) where
  map : C(X × I, Y)
  start : ∀ x, map (x, 0) = p x
  finish : ∀ x, map (x, 1) = q x

/-- top.homotopy.equivalence permits any deformation with the given ends. -/
def Homotopic (p q : C(X, Y)) : Prop := Nonempty (Deformation p q)

/-- Both composites in top.homotopy.equivalence. -/
def IsHomotopyInverse (f : C(X, Y)) (g : C(Y, X)) : Prop :=
  Homotopic (g.comp f) (ContinuousMap.id X) ∧ Homotopic (f.comp g) (ContinuousMap.id Y)

/-- The map condition of top.homotopy.equivalence. -/
def IsHomotopyEquivalence (f : C(X, Y)) : Prop := ∃ g : C(Y, X), IsHomotopyInverse f g

theorem IsHomotopyInverse.swap {f : C(X, Y)} {g : C(Y, X)} :
    IsHomotopyInverse f g → IsHomotopyInverse g f :=
  fun h => ⟨h.2, h.1⟩

/-- Exchange the two factors to compare top.homotopy.equivalence with Mathlib. -/
theorem homotopic_iff (p q : C(X, Y)) : Homotopic p q ↔ ContinuousMap.Homotopic p q := by
  constructor
  · rintro ⟨h⟩
    exact ⟨⟨⟨fun z => h.map z.swap, h.map.continuous.comp continuous_swap⟩,
      h.start, h.finish⟩⟩
  · rintro ⟨h⟩
    exact ⟨⟨⟨fun z => h z.swap, h.continuous.comp continuous_swap⟩,
      h.map_zero_left, h.map_one_left⟩⟩

theorem isHomotopyEquivalence_iff (f : C(X, Y)) :
    IsHomotopyEquivalence f ↔ ∃ e : ContinuousMap.HomotopyEquiv X Y, e.toFun = f := by
  constructor
  · rintro ⟨g, h, k⟩
    exact ⟨⟨f, g, (homotopic_iff _ _).mp h, (homotopic_iff _ _).mp k⟩, rfl⟩
  · rintro ⟨e, rfl⟩
    exact ⟨e.invFun, (homotopic_iff _ _).mpr e.left_inv, (homotopic_iff _ _).mpr e.right_inv⟩

/-! x.top.homotopy.cylinder.solution, step 1. -/

def lowerEnd : C(X, X × I) := ⟨fun x => (x, 0), continuous_id.prodMk continuous_const⟩
def upperEnd : C(X, X × I) := ⟨fun x => (x, 1), continuous_id.prodMk continuous_const⟩
def projection : C(X × I, X) := ⟨Prod.fst, continuous_fst⟩

-- Step 2
theorem retract : projection.comp lowerEnd = ContinuousMap.id X ∧
    projection.comp upperEnd = ContinuousMap.id X := by
  constructor <;> apply ContinuousMap.ext <;> intro x <;> rfl

def stay : Deformation (ContinuousMap.id X) (ContinuousMap.id X) where
  map := ⟨Prod.fst, continuous_fst⟩
  start _ := rfl
  finish _ := rfl

-- Step 3
lemma values (u t : I) : 0 ≤ (u : ℝ) * t ∧ (u : ℝ) * t ≤ 1 :=
  ⟨mul_nonneg u.property.1 t.property.1,
    le_trans (mul_le_of_le_one_left t.property.1 u.property.2) t.property.2⟩

def lower (X : Type u) [TopologicalSpace X] :
    Deformation (lowerEnd.comp projection) (ContinuousMap.id (X × I)) where
  map := ⟨fun z => (z.1.1, ⟨(z.2 : ℝ) * z.1.2, values z.2 z.1.2⟩), by
    apply (continuous_fst.comp continuous_fst).prodMk
    apply Continuous.subtype_mk
    exact (continuous_subtypeVal.comp continuous_snd).mul
      (continuous_subtypeVal.comp (continuous_snd.comp continuous_fst))⟩
  start z := Prod.ext rfl (Subtype.ext (zero_mul (z.2 : ℝ)))
  finish z := Prod.ext rfl (Subtype.ext (one_mul (z.2 : ℝ)))

-- Step 4
lemma upperValues (u t : I) :
    0 ≤ 1 - (u : ℝ) * (1 - (t : ℝ)) ∧ 1 - (u : ℝ) * (1 - (t : ℝ)) ≤ 1 := by
  have h := values u ⟨1 - (t : ℝ), sub_nonneg.mpr t.property.2,
    sub_le_self _ t.property.1⟩
  exact ⟨sub_nonneg.mpr h.2, sub_le_self _ h.1⟩

def upper (X : Type u) [TopologicalSpace X] :
    Deformation (upperEnd.comp projection) (ContinuousMap.id (X × I)) where
  map := ⟨fun z => (z.1.1, ⟨1 - (z.2 : ℝ) * (1 - (z.1.2 : ℝ)), upperValues z.2 z.1.2⟩), by
    apply (continuous_fst.comp continuous_fst).prodMk
    apply Continuous.subtype_mk
    exact continuous_const.sub ((continuous_subtypeVal.comp continuous_snd).mul
      (continuous_const.sub (continuous_subtypeVal.comp (continuous_snd.comp continuous_fst))))⟩
  start z := by
    refine Prod.ext rfl (Subtype.ext ?_)
    change 1 - (0 : ℝ) * (1 - (z.2 : ℝ)) = 1
    rw [zero_mul, sub_zero]
  finish z := by
    refine Prod.ext rfl (Subtype.ext ?_)
    change 1 - (1 : ℝ) * (1 - (z.2 : ℝ)) = (z.2 : ℝ)
    rw [one_mul, sub_sub_cancel]

/-- x.top.homotopy.cylinder, following x.top.homotopy.cylinder.solution with both inverses. -/
theorem cylinder (X : Type u) [TopologicalSpace X] :
    (∀ x : X, lowerEnd x = (x, 0)) ∧ (∀ x : X, upperEnd x = (x, 1)) ∧
    (∀ (x : X) (t : I), projection (x, t) = x) ∧
    projection.comp lowerEnd = ContinuousMap.id X ∧
    projection.comp upperEnd = ContinuousMap.id X ∧
    (∃ H : Deformation (lowerEnd.comp projection) (ContinuousMap.id (X × I)),
      ∀ (x : X) (t u : I), (H.map ((x, t), u)).1 = x ∧
        ((H.map ((x, t), u)).2 : ℝ) = u * t) ∧
    (∃ H : Deformation (upperEnd.comp projection) (ContinuousMap.id (X × I)),
      ∀ (x : X) (t u : I), (H.map ((x, t), u)).1 = x ∧
        ((H.map ((x, t), u)).2 : ℝ) = 1 - u * (1 - t)) ∧
    IsHomotopyInverse (lowerEnd (X := X)) projection ∧
    IsHomotopyInverse (upperEnd (X := X)) projection ∧
    IsHomotopyInverse (projection (X := X)) lowerEnd ∧
    IsHomotopyInverse (projection (X := X)) upperEnd ∧
    IsHomotopyEquivalence (lowerEnd (X := X)) ∧
    IsHomotopyEquivalence (upperEnd (X := X)) ∧
    IsHomotopyEquivalence (projection (X := X)) := by
  -- Step 1. Evaluate the three continuous maps.
  refine ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, ?_⟩
  -- Step 2. Both composites on X use the same stationary homotopy.
  have retract := retract (X := X)
  have k₀ : Homotopic (projection.comp lowerEnd) (ContinuousMap.id X) := by
    rw [retract.1]
    exact ⟨stay⟩
  have k₁ : Homotopic (projection.comp upperEnd) (ContinuousMap.id X) := by
    rw [retract.2]
    exact ⟨stay⟩
  -- Step 3. Scale the height.
  have lower : ∃ H : Deformation (lowerEnd.comp projection) (ContinuousMap.id (X × I)),
      ∀ (x : X) (t u : I), (H.map ((x, t), u)).1 = x ∧
        ((H.map ((x, t), u)).2 : ℝ) = u * t :=
    ⟨lower X, fun _ _ _ => ⟨rfl, rfl⟩⟩
  -- Step 4. Scale the distance to the upper end.
  have upper : ∃ H : Deformation (upperEnd.comp projection) (ContinuousMap.id (X × I)),
      ∀ (x : X) (t u : I), (H.map ((x, t), u)).1 = x ∧
        ((H.map ((x, t), u)).2 : ℝ) = 1 - u * (1 - t) :=
    ⟨upper X, fun _ _ _ => ⟨rfl, rfl⟩⟩
  -- Step 5. Exchange the two conditions to obtain both inverses of the projection.
  have conclude : IsHomotopyInverse (lowerEnd (X := X)) projection ∧
      IsHomotopyInverse (upperEnd (X := X)) projection :=
    ⟨⟨k₀, lower.elim fun h _ => ⟨h⟩⟩, ⟨k₁, upper.elim fun h _ => ⟨h⟩⟩⟩
  exact ⟨retract.1, retract.2, lower,
    upper, conclude.1, conclude.2,
    conclude.1.swap, conclude.2.swap, ⟨projection, conclude.1⟩,
    ⟨projection, conclude.2⟩, ⟨lowerEnd, conclude.1.swap⟩⟩

end Arche.Lessons.Topology.Cylinder
