import Arche.Developments.SuperfluousPoint.Claim1
import Arche.Lessons.First.W4Topology.GluedTorus

set_option autoImplicit false

namespace Arche.Drills.Items.SuperfluousPoint

/-!
Certificates for the drills of
`library/drills/dev.top.built.quotient-map.the-superfluous-point.yaml`.

`GluedCircle.I` is the interval `[0, 1]`, `ends` the smallest equivalence relation on it for which `0`
and `1` are equivalent, `GluedTorus.Q` the square, and `sim` the smallest equivalence relation on it
with `(0, y) ∼ (1, y)` and `(x, 0) ∼ (x, 1)`. A set of the classes in `Quotient s` is open if the points
behind it, `Quotient.mk s ⁻¹' V`, form an open set.
-/

open Set Function Topology
open Arche.Developments.SuperfluousPoint.Claim1 (behind glued_iff near_one not_open_of_gap)
open Arche.Developments.SameSpace.Claim1 (firstHalf image_firstHalf not_isOpen_image wind
  isOpen_firstHalf continuous_wind surjective_wind)
open Arche.Lessons.First.W4Topology.GluedCircle (I S1 e e₀ ends)
open Arche.Lessons.First.W4Topology.GluedTorus (Q sim sim_iff classes IsEnd)
open Arche.Lessons.First.W4Topology

/-! ### What lies behind it? -/

/-- If `A` contains both ends or neither, then only `A` itself lies behind its classes. -/
theorem behind_self {A : Set I} (h : (0 : I) ∈ A ↔ (1 : I) ∈ A) :
    Quotient.mk ends ⁻¹' (Quotient.mk ends '' A) = A := by
  ext t
  rw [behind]
  constructor
  · rintro (h' | ⟨rfl, h'⟩ | ⟨rfl, h'⟩)
    exacts [h', h.2 h', h.1 h']
  · exact Or.inl

/-- Drill `dev.top.built.quotient-map.the-superfluous-point/open-on-the-circle`. The classes of the
elements of the first, the third and the fourth set form an open set of the glued interval, those of
the second and the fifth do not. Behind the classes of the first, the third and the fourth lies the
set itself, and it is open in `[0, 1]`; behind those of the second lies also `1`, and no number between
`1/2` and `1`; behind the class of `0` lies the set with the elements `0` and `1`, which is not open. -/
theorem open_on_the_circle :
    let A₀ : Set I := {t | 1 / 4 < (t : ℝ) ∧ (t : ℝ) < 1 / 2}
    let A₁ : Set I := {t | 0 ≤ (t : ℝ) ∧ (t : ℝ) < 1 / 2}
    let A₂ : Set I := {t | 0 < (t : ℝ) ∧ (t : ℝ) < 1}
    let A₃ : Set I := {t | (t : ℝ) < 1 / 4 ∨ 3 / 4 < (t : ℝ)}
    let A₄ : Set I := {0}
    let q : I → Quotient ends := Quotient.mk ends
    (∀ V : Set (Quotient ends), IsOpen V ↔ IsOpen (q ⁻¹' V)) ∧
    (IsOpen (q '' A₀) ∧ ¬ IsOpen (q '' A₁) ∧ IsOpen (q '' A₂) ∧ IsOpen (q '' A₃) ∧
      ¬ IsOpen (q '' A₄)) ∧
    ((q ⁻¹' (q '' A₀) = A₀ ∧ IsOpen A₀) ∧ (q ⁻¹' (q '' A₂) = A₂ ∧ IsOpen A₂) ∧
      (q ⁻¹' (q '' A₃) = A₃ ∧ IsOpen A₃ ∧ 0 ∈ A₃ ∧ 1 ∈ A₃)) ∧
    (q ⁻¹' (q '' A₁) = A₁ ∪ {1} ∧ ∀ t ∈ q ⁻¹' (q '' A₁), ¬ (1 / 2 ≤ (t : ℝ) ∧ (t : ℝ) < 1)) ∧
    (q ⁻¹' (q '' A₄) = {0, 1} ∧ ¬ IsOpen ({0, 1} : Set I)) := by
  intro A₀ A₁ A₂ A₃ A₄ q
  have c : Continuous fun t : I => (t : ℝ) := continuous_subtypeVal
  have o₀ : IsOpen A₀ := (isOpen_lt continuous_const c).and (isOpen_lt c continuous_const)
  have o₂ : IsOpen A₂ := (isOpen_lt continuous_const c).and (isOpen_lt c continuous_const)
  have o₃ : IsOpen A₃ := IsOpen.union (s₁ := {t : I | (t : ℝ) < 1 / 4})
    (s₂ := {t : I | 3 / 4 < (t : ℝ)}) (isOpen_lt c continuous_const) (isOpen_lt continuous_const c)
  have z₃ : (0 : I) ∈ A₃ := Or.inl (by simp)
  have e₃ : (1 : I) ∈ A₃ := Or.inr (by simp; norm_num)
  have b₀ : q ⁻¹' (q '' A₀) = A₀ := behind_self
    ⟨fun h => absurd h.1 (by simp), fun h => absurd h.2 (by simp; norm_num)⟩
  have b₂ : q ⁻¹' (q '' A₂) = A₂ := behind_self
    ⟨fun h => absurd h.1 (by simp), fun h => absurd h.2 (by simp)⟩
  have b₃ : q ⁻¹' (q '' A₃) = A₃ := behind_self ⟨fun _ => e₃, fun _ => z₃⟩
  have z₁ : (0 : I) ∈ A₁ := ⟨by simp, by simp⟩
  have e₁ : (1 : I) ∉ A₁ := fun h => absurd h.2 (by simp; norm_num)
  have b₁ : q ⁻¹' (q '' A₁) = A₁ ∪ {1} := by
    ext t
    rw [behind]
    simp only [e₁, z₁, and_false, and_true, false_or, mem_union, mem_singleton_iff]
  have b₄ : q ⁻¹' (q '' A₄) = {0, 1} := by
    ext t
    rw [behind]
    simp [A₄]
  have n₄ : ¬ IsOpen (q '' A₄) := not_open_of_gap (c := 0) le_rfl one_pos rfl
    fun t ht => by rw [show t = 0 from ht]; simp
  refine ⟨fun _ => Iff.rfl, ⟨?_, ?_, ?_, ?_, n₄⟩, ⟨⟨b₀, o₀⟩, ⟨b₂, o₂⟩, b₃, o₃, z₃, e₃⟩, ⟨b₁, ?_⟩,
    b₄, ?_⟩
  · change IsOpen (q ⁻¹' (q '' A₀)); rwa [b₀]
  · exact not_open_of_gap (c := 1 / 2) (by norm_num) (by norm_num) z₁ fun t ht => ht.2.le
  · change IsOpen (q ⁻¹' (q '' A₂)); rwa [b₂]
  · change IsOpen (q ⁻¹' (q '' A₃)); rwa [b₃]
  · rw [b₁]
    rintro t (ht | rfl) ⟨h1, h2⟩
    · exact absurd ht.2 (not_lt.2 h1)
    · simp at h2
  · rw [← b₄]; exact n₄

/-- The three points `1`, `2`, `3`. -/
inductive P | one | two | three
  deriving DecidableEq, Fintype

/-- The space of the drill: its open sets are `∅`, `{3}`, `{2, 3}` and the whole. -/
instance spaceP : TopologicalSpace P where
  IsOpen U := U = ∅ ∨ U = {P.three} ∨ U = {P.two, P.three} ∨ U = univ
  isOpen_univ := by simp
  isOpen_inter U V hU hV := by
    rcases hU with rfl | rfl | rfl | rfl <;> rcases hV with rfl | rfl | rfl | rfl <;> simp
  isOpen_sUnion F hF := by
    by_cases h1 : univ ∈ F
    · exact Or.inr (Or.inr (Or.inr (eq_univ_of_univ_subset (subset_sUnion_of_mem h1))))
    by_cases h2 : {P.two, P.three} ∈ F
    · refine Or.inr (Or.inr (Or.inl (subset_antisymm (sUnion_subset fun U hU => ?_)
        (subset_sUnion_of_mem h2))))
      rcases hF U hU with rfl | rfl | rfl | rfl
      exacts [empty_subset _, by simp, subset_rfl, absurd hU h1]
    by_cases h3 : {P.three} ∈ F
    · refine Or.inr (Or.inl (subset_antisymm (sUnion_subset fun U hU => ?_)
        (subset_sUnion_of_mem h3)))
      rcases hF U hU with rfl | rfl | rfl | rfl
      exacts [empty_subset _, subset_rfl, absurd hU h2, absurd hU h1]
    · refine Or.inl (sUnion_eq_empty.2 fun U hU => ?_)
      rcases hF U hU with rfl | rfl | rfl | rfl
      exacts [rfl, absurd hU h3, absurd hU h2, absurd hU h1]

theorem isOpen_P (U : Set P) :
    IsOpen U ↔ U = ∅ ∨ U = {P.three} ∨ U = {P.two, P.three} ∨ U = univ := Iff.rfl

/-- The points `a` and `b` are glued, and nothing else. -/
def glue (a b : P) : Setoid P := Relation.EqvGen.setoid fun x y => x = a ∧ y = b

/-- There are as many open sets of classes as open sets of the space that contain both glued points or
neither. -/
theorem count_open (a b : P) :
    {V : Set (Quotient (glue a b)) | IsOpen V}.ncard =
      {U : Set P | IsOpen U ∧ (a ∈ U ↔ b ∈ U)}.ncard := by
  have hi : Injective fun V : Set (Quotient (glue a b)) => Quotient.mk (glue a b) ⁻¹' V :=
    preimage_injective.2 Quotient.mk_surjective
  rw [← ncard_image_of_injective _ hi]
  congr 1
  ext U
  constructor
  · rintro ⟨V, hV, rfl⟩
    refine ⟨hV, ?_⟩
    change Quotient.mk _ a ∈ V ↔ Quotient.mk _ b ∈ V
    rw [show Quotient.mk (glue a b) a = Quotient.mk _ b from
      Quotient.sound (Relation.EqvGen.rel _ _ ⟨rfl, rfl⟩)]
  · rintro ⟨hU, h⟩
    have key : ∀ x y, glue a b x y → (x ∈ U ↔ y ∈ U) := by
      intro x y hxy
      induction hxy with
      | rel _ _ h' =>
        obtain ⟨rfl, rfl⟩ := h'
        exact h
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    have hb : Quotient.mk (glue a b) ⁻¹' (Quotient.mk (glue a b) '' U) = U := by
      ext x
      exact ⟨fun ⟨y, hy, h'⟩ => (key y x (Quotient.exact h')).1 hy, fun hx => ⟨x, hx, rfl⟩⟩
    refine ⟨Quotient.mk (glue a b) '' U, ?_, hb⟩
    change IsOpen (Quotient.mk (glue a b) ⁻¹' (Quotient.mk (glue a b) '' U))
    rwa [hb]

/-- Drill `dev.top.built.quotient-map.the-superfluous-point/glue-three-points`. With `1` and `2` glued
the glued space has `3` open sets, with `2` and `3` glued also `3`, and with `1` and `3` glued `2`. They
correspond to the open sets of the space that contain both glued points or neither, and these are the
ones that the explanation lists. -/
theorem glue_three_points :
    ({V : Set (Quotient (glue .one .two)) | IsOpen V}.ncard = 3 ∧
      {V : Set (Quotient (glue .two .three)) | IsOpen V}.ncard = 3 ∧
      {V : Set (Quotient (glue .one .three)) | IsOpen V}.ncard = 2) ∧
    (∀ a b : P, {V : Set (Quotient (glue a b)) | IsOpen V}.ncard =
      {U : Set P | IsOpen U ∧ (a ∈ U ↔ b ∈ U)}.ncard) ∧
    ({U : Set P | IsOpen U ∧ (P.one ∈ U ↔ P.two ∈ U)} = {∅, {P.three}, univ} ∧
      {U : Set P | IsOpen U ∧ (P.two ∈ U ↔ P.three ∈ U)} = {∅, {P.two, P.three}, univ} ∧
      {U : Set P | IsOpen U ∧ (P.one ∈ U ↔ P.three ∈ U)} = {∅, univ}) := by
  have h12 : {U : Set P | IsOpen U ∧ (P.one ∈ U ↔ P.two ∈ U)} = {∅, {P.three}, univ} := by
    ext U
    simp only [mem_ofPred_eq, isOpen_P, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, h⟩ <;> simp at h ⊢
    · rintro (rfl | rfl | rfl) <;> simp
  have h23 : {U : Set P | IsOpen U ∧ (P.two ∈ U ↔ P.three ∈ U)} =
      {∅, {P.two, P.three}, univ} := by
    ext U
    simp only [mem_ofPred_eq, isOpen_P, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, h⟩ <;> simp at h ⊢
    · rintro (rfl | rfl | rfl) <;> simp
  have h13 : {U : Set P | IsOpen U ∧ (P.one ∈ U ↔ P.three ∈ U)} = {∅, univ} := by
    ext U
    simp only [mem_ofPred_eq, isOpen_P, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, h⟩ <;> simp at h ⊢
    · rintro (rfl | rfl) <;> simp
  have n1 : ∀ U : Set P, P.three ∈ U → (∅ : Set P) ≠ U := fun U h h' => by
    rw [← h'] at h; exact h
  have n2 : ∀ U : Set P, P.one ∉ U → U ≠ univ := fun U h h' => h (h' ▸ mem_univ _)
  have three : ∀ U : Set P, P.three ∈ U → P.one ∉ U →
      ({∅, U, univ} : Set (Set P)).ncard = 3 := fun U h h' =>
    ncard_eq_three.2 ⟨∅, U, univ, n1 U h, n1 _ (mem_univ _), n2 U h', rfl⟩
  refine ⟨⟨?_, ?_, ?_⟩, count_open, h12, h23, h13⟩
  · rw [count_open, h12]; exact three _ (by simp) (by simp)
  · rw [count_open, h23]; exact three _ (by simp) (by simp)
  · rw [count_open, h13]; exact ncard_pair (n1 _ (mem_univ _))

/-! ### Does it live on the circle? -/

/-- The function `f` on `X` gives a continuous real function on the glued space: there is a continuous
function `g` on the classes with the value `f x` at the class of `x`. -/
def Gives {X : Type*} [TopologicalSpace X] (s : Setoid X) (f : X → ℝ) : Prop :=
  ∃ g : Quotient s → ℝ, Continuous g ∧ ∀ x, g (Quotient.mk s x) = f x

/-- For a continuous function on `[0, 1]` only the values at the two ends count. -/
theorem gives_ends {f : I → ℝ} (hf : Continuous f) : Gives ends f ↔ f 0 = f 1 := by
  constructor
  · rintro ⟨g, -, h⟩
    rw [← h, ← h, Arche.Developments.SuperfluousPoint.Claim1.glued_ends]
  · intro h
    refine ⟨Quotient.lift f fun a b hab => ?_, hf.quotient_lift _, fun _ => rfl⟩
    rcases (glued_iff a b).1 hab with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [rfl, h, h.symm]

/-- Drill `dev.top.built.quotient-map.the-superfluous-point/functions-on-the-circle`. The first, the
third and the fourth function give a continuous function on the glued interval, the second and the
fifth do not. All five are continuous on `[0, 1]`, a continuous function gives one exactly if its values
at `0` and `1` are equal, and the values are those of the explanation. -/
theorem functions_on_the_circle :
    let f₀ : I → ℝ := fun t => Real.sin (2 * Real.pi * t)
    let f₁ : I → ℝ := fun t => t
    let f₂ : I → ℝ := fun t => t * (1 - t)
    let f₃ : I → ℝ := fun t => |(t : ℝ) - 1 / 2|
    let f₄ : I → ℝ := fun t => Real.cos (Real.pi * t)
    (Gives ends f₀ ∧ ¬ Gives ends f₁ ∧ Gives ends f₂ ∧ Gives ends f₃ ∧ ¬ Gives ends f₄) ∧
    (Continuous f₀ ∧ Continuous f₁ ∧ Continuous f₂ ∧ Continuous f₃ ∧ Continuous f₄) ∧
    (∀ f : I → ℝ, Continuous f → (Gives ends f ↔ f 0 = f 1)) ∧
    ((f₀ 0 = 0 ∧ f₀ 1 = 0) ∧ (f₁ 0 = 0 ∧ f₁ 1 = 1) ∧ (f₂ 0 = 0 ∧ f₂ 1 = 0) ∧
      (f₃ 0 = 1 / 2 ∧ f₃ 1 = 1 / 2) ∧ (f₄ 0 = 1 ∧ f₄ 1 = -1)) := by
  intro f₀ f₁ f₂ f₃ f₄
  have c₀ : Continuous f₀ := by fun_prop
  have c₁ : Continuous f₁ := by fun_prop
  have c₂ : Continuous f₂ := by fun_prop
  have c₃ : Continuous f₃ := by fun_prop
  have c₄ : Continuous f₄ := by fun_prop
  have v₀ : f₀ 0 = 0 ∧ f₀ 1 = 0 := by simp [f₀]
  have v₁ : f₁ 0 = 0 ∧ f₁ 1 = 1 := by simp [f₁]
  have v₂ : f₂ 0 = 0 ∧ f₂ 1 = 0 := by simp [f₂]
  have v₃ : f₃ 0 = 1 / 2 ∧ f₃ 1 = 1 / 2 := by
    simp only [f₃, Icc.coe_zero, Icc.coe_one]
    constructor
    · rw [abs_of_neg (by norm_num)]; norm_num
    · rw [abs_of_pos (by norm_num)]; norm_num
  have v₄ : f₄ 0 = 1 ∧ f₄ 1 = -1 := by simp [f₄]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨c₀, c₁, c₂, c₃, c₄⟩, fun f hf => gives_ends hf, v₀, v₁, v₂, v₃, v₄⟩
  · rw [gives_ends c₀, v₀.1, v₀.2]
  · rw [gives_ends c₁, v₁.1, v₁.2]; norm_num
  · rw [gives_ends c₂, v₂.1, v₂.2]
  · rw [gives_ends c₃, v₃.1, v₃.2]
  · rw [gives_ends c₄, v₄.1, v₄.2]; norm_num

/-! ### Is it a quotient map? -/

/-- The definition of the drill: for a continuous surjective map, a set `V` of the target is open
whenever the set of all `x` with `f x ∈ V` is open. -/
def IsQuotMap {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] (f : X → Z) : Prop :=
  ∀ V : Set Z, IsOpen (f ⁻¹' V) → IsOpen V

/-- The real numbers with every set open. -/
def AllOpen : Type := ℝ

instance : TopologicalSpace AllOpen := ⊥

instance : DiscreteTopology AllOpen := ⟨rfl⟩

/-- The map `x ↦ x` from the real numbers with every set open to the line. -/
def same : AllOpen → ℝ := fun x => x

/-- Drill `dev.top.built.quotient-map.the-superfluous-point/which-are-quotient-maps`. All five maps are
continuous and surjective. The first, the third and the fourth are quotient maps, the second and the
fifth are not. `e t` is `(cos 2πt, sin 2πt)`; `e₀` is this map on `[0, 1]` and `wind` this map on
`[0, 1)`. In the second the `t < 1/2` form an open set of `[0, 1)`, they are the set behind their image,
and the image consists of the points of the circle above the horizontal axis and `(1, 0)`; it is not
open. A set `V` of the line is the set of the `x` with `(x, 0)` in the set behind it in the plane. In
the last `{0}` is open in the source and not in the target. -/
theorem which_are_quotient_maps :
    ((Continuous e₀ ∧ Surjective e₀) ∧ (Continuous wind ∧ Surjective wind) ∧
      (Continuous e ∧ Surjective e) ∧
      (Continuous (Prod.fst : ℝ × ℝ → ℝ) ∧ Surjective (Prod.fst : ℝ × ℝ → ℝ)) ∧
      (Continuous same ∧ Surjective same)) ∧
    (IsQuotMap e₀ ∧ ¬ IsQuotMap wind ∧ IsQuotMap e ∧ IsQuotMap (Prod.fst : ℝ × ℝ → ℝ) ∧
      ¬ IsQuotMap same) ∧
    ((∀ t : I, (e₀ t : ℝ × ℝ) = (Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t))) ∧
      (∀ t : Ico (0 : ℝ) 1,
        (wind t : ℝ × ℝ) = (Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t))) ∧
      (∀ t : ℝ, (e t : ℝ × ℝ) = (Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)))) ∧
    (CompactSpace I ∧ T2Space S1) ∧
    (IsOpen {t : Ico (0 : ℝ) 1 | (t : ℝ) < 1 / 2} ∧
      wind ⁻¹' (wind '' {t : Ico (0 : ℝ) 1 | (t : ℝ) < 1 / 2}) =
        {t : Ico (0 : ℝ) 1 | (t : ℝ) < 1 / 2} ∧
      wind '' {t : Ico (0 : ℝ) 1 | (t : ℝ) < 1 / 2} = {z | 0 < z.1.2 ∨ z.1 = (1, 0)} ∧
      ¬ IsOpen (wind '' {t : Ico (0 : ℝ) 1 | (t : ℝ) < 1 / 2})) ∧
    (∀ V : Set ℝ, (fun x : ℝ => (x, (0 : ℝ))) ⁻¹' (Prod.fst ⁻¹' V) = V) ∧
    ((∀ U : Set AllOpen, IsOpen U) ∧ ¬ IsOpen ({0} : Set ℝ)) := by
  have b : wind ⁻¹' (wind '' firstHalf) = firstHalf :=
    preimage_image_eq _ Arche.Developments.SameSpace.Claim1.injective_wind
  have z : ¬ IsOpen ({0} : Set ℝ) := not_isOpen_singleton 0
  refine ⟨⟨⟨GluedCircle.continuous_e₀, GluedCircle.surjective_e₀⟩, ⟨continuous_wind, surjective_wind⟩,
      ⟨GluedCircle.continuous_e, GluedCircle.surjective_e⟩, ⟨continuous_fst, Prod.fst_surjective⟩,
      ⟨continuous_of_discreteTopology, fun x => ⟨x, rfl⟩⟩⟩,
    ⟨fun V => GluedCircle.isQuotientMap_e₀.isOpen_preimage.1, fun h => ?_,
      fun V => GluedCircle.isQuotientMap_e.isOpen_preimage.1, fun V hV => ?_,
      fun h => z (h _ (isOpen_discrete _))⟩,
    ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩, ⟨inferInstance, inferInstance⟩,
    ⟨isOpen_firstHalf, b, ext image_firstHalf, not_isOpen_image⟩, fun _ => rfl,
    fun U => isOpen_discrete U, z⟩
  · exact not_isOpen_image (h _ (by rw [b]; exact isOpen_firstHalf))
  · exact hV.preimage (f := fun x : ℝ => (x, (0 : ℝ))) (by fun_prop)

/-! ### Follow the arrows -/

/-- The number `1/3` of the interval. -/
noncomputable def third : I := ⟨1 / 3, by norm_num, by norm_num⟩
/-- The number `1/2` of the interval. -/
noncomputable def half : I := ⟨1 / 2, by norm_num, by norm_num⟩

theorem third_not_end : ¬ IsEnd third := by
  rintro (h | h) <;> have := congrArg Subtype.val h <;> norm_num [third] at this

theorem half_not_end : ¬ IsEnd half := by
  rintro (h | h) <;> have := congrArg Subtype.val h <;> norm_num [half] at this

/-- Drill `dev.top.built.quotient-map.the-superfluous-point/who-is-glued`. In the class of `(0, 0)`
there are `4` points, in that of `(0, 1/3)` there are `2`, and in that of `(1/2, 1/3)` there is `1`. The
classes are the four corners, the points `(0, 1/3)` and `(1, 1/3)`, and the point `(1/2, 1/3)` alone. -/
theorem who_is_glued :
    ({p : Q | sim (0, 0) p}.ncard = 4 ∧ {p : Q | sim (0, third) p}.ncard = 2 ∧
      {p : Q | sim (half, third) p}.ncard = 1) ∧
    {p : Q | sim (0, 0) p} = {(0, 0), (1, 0), (0, 1), (1, 1)} ∧
    {p : Q | sim (0, third) p} = {(0, third), (1, third)} ∧
    {p : Q | sim (half, third) p} = {(half, third)} ∧
    -- a point inside the square is alone in its class
    (∀ x y : I, 0 < (x : ℝ) → (x : ℝ) < 1 → 0 < (y : ℝ) → (y : ℝ) < 1 →
      {p : Q | sim (x, y) p} = {(x, y)}) := by
  have h01 : (0 : I) ≠ 1 := zero_ne_one
  have h1 : {p : Q | sim (0, 0) p} = {(0, 0), (1, 0), (0, 1), (1, 1)} := by
    ext ⟨x, y⟩
    have := (classes 0 0 (x, y)).2.2.2 (Or.inl rfl) (Or.inl rfl)
    simp only [mem_ofPred_eq, this, IsEnd, mem_insert_iff, mem_singleton_iff, Prod.mk.injEq]
    tauto
  have h2 : {p : Q | sim (0, third) p} = {(0, third), (1, third)} :=
    ext fun p => (classes 0 third p).2.1 (Or.inl rfl) third_not_end
  have h3 : {p : Q | sim (half, third) p} = {(half, third)} :=
    ext fun p => (classes half third p).1 half_not_end third_not_end
  refine ⟨⟨?_, ?_, ?_⟩, h1, h2, h3, fun x y hx hx' hy hy' => ext fun p => (classes x y p).1 ?_ ?_⟩
  · rw [h1, ncard_insert_of_notMem (by simp [h01]), ncard_insert_of_notMem (by simp [h01]),
      ncard_pair (by simp [h01])]
  · rw [h2, ncard_pair (by simp [h01])]
  · rw [h3, ncard_singleton]
  · rintro (rfl | rfl)
    exacts [lt_irrefl _ hx, lt_irrefl _ hx']
  · rintro (rfl | rfl)
    exacts [lt_irrefl _ hy, lt_irrefl _ hy']

/-- For a continuous function on the square one has to compare the values at opposite points of the
sides. -/
theorem gives_sim {f : Q → ℝ} (hf : Continuous f) :
    Gives sim f ↔ (∀ y : I, f (0, y) = f (1, y)) ∧ ∀ x : I, f (x, 0) = f (x, 1) := by
  constructor
  · rintro ⟨g, -, h⟩
    refine ⟨fun y => ?_, fun x => ?_⟩ <;> rw [← h, ← h] <;> refine congrArg g (Quotient.sound ?_)
    exacts [.rel _ _ (.leftRight y), .rel _ _ (.bottomTop x)]
  · rintro ⟨h1, h2⟩
    refine ⟨Quotient.lift f fun a b hab => ?_, hf.quotient_lift _, fun _ => rfl⟩
    refine GluedTorus.sim_least (Setoid.ker f) ?_ hab
    rintro _ _ (y | x)
    exacts [h1 y, h2 x]

/-- Drill `dev.top.built.quotient-map.the-superfluous-point/functions-on-the-torus`. The first, the
third and the fourth function give a continuous function on the glued square, the second and the fifth
do not. All five are continuous on the square, and a continuous function gives one exactly if it has the
same values for `x = 0` and `x = 1`, and for `y = 0` and `y = 1`. The second is `0` at `(0, 1/2)` and
`1/4` at `(1, 1/2)`, and `0` at the four corners; the last `0` at `(0, 0)` and `1` at `(0, 1)`. -/
theorem functions_on_the_torus :
    let f₀ : Q → ℝ := fun p => Real.sin (2 * Real.pi * p.1) * Real.cos (2 * Real.pi * p.2)
    let f₁ : Q → ℝ := fun p => p.1 * (p.2 * (1 - p.2))
    let f₂ : Q → ℝ := fun p => p.1 * (1 - p.1) + p.2 * (1 - p.2)
    let f₃ : Q → ℝ := fun p => Real.cos (2 * Real.pi * (p.1 + p.2))
    let f₄ : Q → ℝ := fun p => Real.sin (2 * Real.pi * p.1) + p.2
    (Gives sim f₀ ∧ ¬ Gives sim f₁ ∧ Gives sim f₂ ∧ Gives sim f₃ ∧ ¬ Gives sim f₄) ∧
    (Continuous f₀ ∧ Continuous f₁ ∧ Continuous f₂ ∧ Continuous f₃ ∧ Continuous f₄) ∧
    (∀ f : Q → ℝ, Continuous f →
      (Gives sim f ↔ (∀ y : I, f (0, y) = f (1, y)) ∧ ∀ x : I, f (x, 0) = f (x, 1))) ∧
    (∀ y : ℝ, Real.cos (2 * Real.pi * (y + 1)) = Real.cos (2 * Real.pi * y)) ∧
    ((f₁ (0, half) = 0 ∧ f₁ (1, half) = 1 / 4) ∧
      (f₁ (0, 0) = 0 ∧ f₁ (0, 1) = 0 ∧ f₁ (1, 0) = 0 ∧ f₁ (1, 1) = 0) ∧ (f₄ (0, 0) = 0 ∧ f₄ (0, 1) = 1)) := by
  intro f₀ f₁ f₂ f₃ f₄
  have c₀ : Continuous f₀ := by fun_prop
  have c₁ : Continuous f₁ := by fun_prop
  have c₂ : Continuous f₂ := by fun_prop
  have c₃ : Continuous f₃ := by fun_prop
  have c₄ : Continuous f₄ := by fun_prop
  have per : ∀ y : ℝ, Real.cos (2 * Real.pi * (y + 1)) = Real.cos (2 * Real.pi * y) := fun y => by
    rw [mul_add, mul_one, Real.cos_add_two_pi]
  have v₁ : f₁ (0, half) = 0 ∧ f₁ (1, half) = 1 / 4 := by
    constructor
    · simp [f₁]
    · simp [f₁, half]; norm_num
  have w₁ : f₁ (0, 0) = 0 ∧ f₁ (0, 1) = 0 ∧ f₁ (1, 0) = 0 ∧ f₁ (1, 1) = 0 := by simp [f₁]
  have v₄ : f₄ (0, 0) = 0 ∧ f₄ (0, 1) = 1 := by simp [f₄]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨c₀, c₁, c₂, c₃, c₄⟩, fun f hf => gives_sim hf, per, v₁, w₁, v₄⟩
  · rw [gives_sim c₀]
    simp [f₀]
  · rw [gives_sim c₁]
    intro h
    have := h.1 half
    rw [v₁.1, v₁.2] at this
    norm_num at this
  · rw [gives_sim c₂]
    simp [f₂]
  · rw [gives_sim c₃]
    refine ⟨fun y => ?_, fun x => ?_⟩
    · simp only [f₃, Icc.coe_zero, Icc.coe_one, zero_add]
      rw [add_comm, per]
    · simp only [f₃, Icc.coe_zero, Icc.coe_one, add_zero]
      rw [per]
  · rw [gives_sim c₄]
    intro h
    have := h.2 0
    rw [v₄.1, v₄.2] at this
    exact zero_ne_one this

end Arche.Drills.Items.SuperfluousPoint
