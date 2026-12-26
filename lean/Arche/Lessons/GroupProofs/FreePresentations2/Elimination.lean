import Arche.Lessons.GroupProofs.FreePresentations2.Shared
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Group

/-!
# Eliminating a generator, for any set of relators
-/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.FreePresentations2.Elimination

open Shared

variable {X : Type*} {x : X}

/-- A word in `X ∖ {x}` read as a word in `X`. -/
def up (w : Word {y // y ≠ x}) : Word X := w.map fun y => (y.1.1, y.2)

lemma val_up {H : Type*} [Group H] (φ : X → H) (w : Word {y // y ≠ x}) :
    val φ (up w) = val (fun y : {y // y ≠ x} => φ y.1) w := by
  simp [val, up, List.map_map, Function.comp_def]

/-- The word `x⁻¹ w`. -/
def defining (w : Word {y // y ≠ x}) : Word X := (x, false) :: up w

open Classical in
/-- What becomes of one letter when `x` is replaced by `w`: `x` becomes `w`, `x⁻¹` becomes the
formal inverse of `w`, every other letter stays. -/
noncomputable def substLetter (w : Word {y // y ≠ x}) (y : X × Bool) : Word {y // y ≠ x} :=
  if h : y.1 = x then cond y.2 w (FreeGroup.invRev w) else [(⟨y.1, h⟩, y.2)]

/-- The word `r[x := w]`. -/
noncomputable def subst (w : Word {y // y ≠ x}) (r : Word X) : Word {y // y ≠ x} :=
  r.flatMap (substLetter w)

/-- The relators `R*`: the words `r[x := w]` for `r ∈ R` other than `x⁻¹ w`. -/
def star (R : Set (Word X)) (w : Word {y // y ≠ x}) : Set (Word {y // y ≠ x}) :=
  {s | ∃ r ∈ R, r ≠ defining w ∧ subst w r = s}

/-- The equation (1): if `φ(x)` is the value of `w`, then `r` and `r[x := w]` have the same value. -/
lemma val_subst {H : Type*} [Group H] (φ : X → H) (w : Word {y // y ≠ x})
    (hx : φ x = val (fun y : {y // y ≠ x} => φ y.1) w) (r : Word X) :
    val (fun y : {y // y ≠ x} => φ y.1) (subst w r) = val φ r := by
  induction r with
  | nil => rfl
  | cons y r ih =>
    rw [subst, List.flatMap_cons, val_append, val_cons, ← ih]
    congr 1
    obtain ⟨y, b⟩ := y
    by_cases h : y = x
    · subst h
      cases b <;> simp [substLetter, val_invRev, hx]
    · cases b <;> simp [substLetter, h, val]

/-- The first statement: elimination of `x` with the help of the relator `x⁻¹ w`. -/
theorem eliminate (R : Set (Word X)) (w : Word {y // y ≠ x}) (hw : defining w ∈ R) :
    ∃ σ : Pres R ≃* Pres (star R w),
      (∀ y : {y // y ≠ x}, σ (gen R y.1) = gen (star R w) y) ∧
      σ (gen R x) = bar (star R w) w ∧
      ∀ y : {y // y ≠ x}, σ.symm (gen (star R w) y) = gen R y.1 := by
  classical
  -- from `P` to `Q`
  let φ : X → Pres (star R w) := fun y =>
    if h : y = x then bar (star R w) w else gen (star R w) ⟨y, h⟩
  have φx : φ x = bar (star R w) w := by simp [φ]
  have φy : (fun y : {y // y ≠ x} => φ y.1) = gen (star R w) := by
    funext y; simp [φ, y.2]
  have hφ : ∀ r ∈ R, val φ r = 1 := by
    intro r hr
    by_cases e : r = defining w
    · rw [e, defining, val_cons, val_up, φy, φx]
      exact inv_mul_cancel _
    · rw [← val_subst φ w (by rw [φx, φy]; rfl), φy]
      exact bar_relator ⟨r, hr, e, rfl⟩
  -- from `Q` to `P`
  have hx : gen R x = val (fun y : {y // y ≠ x} => gen R y.1) w := by
    have h := bar_relator hw
    rw [bar, defining, val_cons, val_up] at h
    exact inv_mul_eq_one.1 h
  have hχ : ∀ s ∈ star R w, val (fun y : {y // y ≠ x} => gen R y.1) s = 1 := by
    rintro _ ⟨r, hr, -, rfl⟩
    rw [val_subst (gen R) w hx]
    exact bar_relator hr
  let σ := dyck φ hφ
  let τ := dyck _ hχ
  have σy (y : {y // y ≠ x}) : σ (gen R y.1) = gen (star R w) y :=
    (dyck_gen φ hφ y.1).trans (congrFun φy y)
  have σx : σ (gen R x) = bar (star R w) w := (dyck_gen φ hφ x).trans φx
  have τy (y : {y // y ≠ x}) : τ (gen (star R w) y) = gen R y.1 := dyck_gen _ hχ y
  -- they undo each other
  have h1 : τ.comp σ = MonoidHom.id _ := hom_ext fun y => by
    by_cases h : y = x
    · subst h
      change τ (σ (gen R y)) = gen R y
      rw [σx, hx]
      exact dyck_bar _ hχ w
    · exact (congrArg τ (σy ⟨y, h⟩)).trans (τy ⟨y, h⟩)
  have h2 : σ.comp τ = MonoidHom.id _ := hom_ext fun y => (congrArg σ (τy y)).trans (σy y)
  exact ⟨MonoidHom.toMulEquiv σ τ h1 h2, σy, σx, τy⟩

/-- A relator that is a consequence of another one may be exchanged for it, if the converse holds
too: the normal closure stays the same. -/
lemma exchange (R : Set (Word X)) {r s : Word X} (hr : r ∈ R) (h1 : bar {r} s = 1)
    (h2 : bar {s} r = 1) :
    Subgroup.normalClosure (FreeGroup.mk '' R) =
      Subgroup.normalClosure (FreeGroup.mk '' (R \ {r} ∪ {s})) := by
  rw [bar_eq_one] at h1 h2
  apply le_antisymm
  · refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨t, ht, rfl⟩
    by_cases e : t = r
    · subst e
      exact Subgroup.normalClosure_mono (Set.image_mono (by simp)) h2
    · exact Subgroup.subset_normalClosure ⟨t, Or.inl ⟨ht, e⟩, rfl⟩
  · refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨t, ht | ht, rfl⟩
    · exact Subgroup.subset_normalClosure ⟨t, ht.1, rfl⟩
    · obtain rfl : t = s := ht
      exact Subgroup.normalClosure_mono (Set.image_mono (by simpa using hr)) h1

/-- In a relator `u x^ε v` the letter `x` is expressed by this word: `u⁻¹ v⁻¹` for `ε = 1`, and
`v u` for `ε = -1`. -/
def solved (u v : Word {y // y ≠ x}) : Bool → Word {y // y ≠ x}
  | true => FreeGroup.invRev u ++ FreeGroup.invRev v
  | false => v ++ u

/-- The words `u x^ε v` and `x⁻¹ w` are consequences of each other, by the four conjugations of the
text. -/
lemma single (u v : Word {y // y ≠ x}) (ε : Bool) :
    bar {up u ++ (x, ε) :: up v} (defining (solved u v ε)) = 1 ∧
      bar {defining (solved u v ε)} (up u ++ (x, ε) :: up v) = 1 := by
  have key {G : Type _} [Group G] (φ : X → G) :
      val φ (defining (solved u v ε)) = 1 ↔ val φ (up u ++ (x, ε) :: up v) = 1 := by
    simp only [defining, val_cons, val_append, val_up]
    generalize φ x = a
    cases ε
    · simp only [solved, val_append, cond]
      generalize val (fun y : {y // y ≠ x} => φ y.1) u = p
      generalize val (fun y : {y // y ≠ x} => φ y.1) v = q
      constructor <;> intro h
      · calc p * (a⁻¹ * q) = p * (a⁻¹ * (q * p)) * p⁻¹ := by group
          _ = 1 := by rw [h]; group
      · calc a⁻¹ * (q * p) = p⁻¹ * (p * (a⁻¹ * q)) * p := by group
          _ = 1 := by rw [h]; group
    · simp only [solved, val_append, val_invRev, cond]
      generalize val (fun y : {y // y ≠ x} => φ y.1) u = p
      generalize val (fun y : {y // y ≠ x} => φ y.1) v = q
      constructor <;> intro h
      · calc p * (a * q) = q⁻¹ * (a⁻¹ * (p⁻¹ * q⁻¹))⁻¹ * q := by group
          _ = 1 := by rw [h]; group
      · calc a⁻¹ * (p⁻¹ * q⁻¹) = q * (p * (a * q))⁻¹ * q⁻¹ := by group
          _ = 1 := by rw [h]; group
  exact ⟨(key _).2 (bar_relator rfl), (key _).1 (bar_relator rfl)⟩

/-- grp.free.generator-elimination.proof-inverse-homomorphisms-for-any-relator-set.
First part: if `x⁻¹ w` is a relator, `x` can be eliminated. Second part: a relator `r₀ = u x^ε v`
with `u`, `v` free of `x` and the word `x⁻¹ w`, with `w = u⁻¹ v⁻¹` or `w = v u`, are consequences of
each other; exchanging them does not change the normal closure, and then the first part applies. -/
theorem generator_elimination (R : Set (Word X)) (x : X) :
    (∀ w : Word {y // y ≠ x}, defining w ∈ R →
      ∃ σ : Pres R ≃* Pres (star R w),
        (∀ y : {y // y ≠ x}, σ (gen R y.1) = gen (star R w) y) ∧
        σ (gen R x) = bar (star R w) w ∧
        ∀ y : {y // y ≠ x}, σ.symm (gen (star R w) y) = gen R y.1) ∧
    ∀ (u v : Word {y // y ≠ x}) (ε : Bool), up u ++ (x, ε) :: up v ∈ R →
      let r₀ := up u ++ (x, ε) :: up v
      let w := solved u v ε
      let R' := R \ {r₀} ∪ {defining w}
      bar {r₀} (defining w) = 1 ∧ bar {defining w} r₀ = 1 ∧
      Subgroup.normalClosure (FreeGroup.mk '' R) = Subgroup.normalClosure (FreeGroup.mk '' R') ∧
      ∃ σ : Pres R ≃* Pres (star R' w),
        (∀ y : {y // y ≠ x}, σ (gen R y.1) = gen (star R' w) y) ∧
        σ (gen R x) = bar (star R' w) w ∧
        ∀ y : {y // y ≠ x}, σ.symm (gen (star R' w) y) = gen R y.1 := by
  refine ⟨fun w hw => eliminate R w hw, fun u v ε h => ?_⟩
  obtain ⟨h1, h2⟩ := single u v ε
  have e := exchange R h h1 h2
  refine ⟨h1, h2, e, ?_⟩
  obtain ⟨σ, a, b, c⟩ := eliminate (R \ {up u ++ (x, ε) :: up v} ∪ {defining (solved u v ε)})
    (solved u v ε) (Or.inr rfl)
  let τ := QuotientGroup.quotientMulEquivOfEq e
  have t (y : X) : τ (gen R y) = gen _ y := rfl
  exact ⟨τ.trans σ, fun y => (congrArg σ (t y)).trans (a y), (congrArg σ (t x)).trans b,
    fun y => (congrArg τ.symm (c y)).trans (τ.symm_apply_eq.2 (t y).symm)⟩

end Arche.Lessons.GroupProofs.FreePresentations2.Elimination
