import Mathlib
import Arche.Lessons.Order.Partitions

set_option autoImplicit false

namespace Arche.Lessons.Order.BlockOperations

open Arche.Lessons.Order.Partitions

universe u

variable {X : Type u} {m : X → X → X} {r : X → X → Prop} {P : Set (Set X)}

def Compatible (m : X → X → X) (r : X → X → Prop) : Prop :=
  ∀ x x' y y', r x x' → r y y' → r (m x y) (m x' y')

def OneSided (m : X → X → X) (r : X → X → Prop) : Prop :=
  ∀ x x', r x x' → ∀ z, r (m z x) (m z x') ∧ r (m x z) (m x' z)

def proj (r : X → X → Prop) (x : X) : classes r := ⟨cls r x, x, rfl⟩

def Induced (m : X → X → X) (r : X → X → Prop)
    (op : classes r → classes r → classes r) : Prop :=
  ∀ x y, op (proj r x) (proj r y) = proj r (m x y)

def OnBlocks (m : X → X → X) (P : Set (Set X)) (op : P → P → P) : Prop :=
  ∀ A B : P, ∀ x ∈ A.1, ∀ y ∈ B.1, m x y ∈ (op A B).1

def block (h : IsPartition P) (x : X) : P :=
  ⟨cls (sameBlock P) x, Eq.mp (congrArg (fun Q => cls (sameBlock P) x ∈ Q) (classes_are_blocks h))
    (show cls (sameBlock P) x ∈ classes (sameBlock P) from ⟨x, rfl⟩)⟩

variable {op op' : classes r → classes r → classes r}

/-- grp.order.classes-equal-or-disjoint for operation-gives-compatibility. -/
theorem proj_eq (h : Equivalence r) {x x' : X} : proj r x = proj r x' ↔ r x x' := by
  constructor
  · intro e
    have eq : cls r x = cls r x' := congrArg Subtype.val e
    show x' ∈ cls r x
    rw [eq]
    exact h.refl x'
  · intro hx
    apply Subtype.ext
    exact (equal_or_disjoint h x x').resolve_right fun d =>
      Set.disjoint_left.mp d hx (h.refl x')

/-- grp.order.quotient-set for compatibility-gives-operation. -/
theorem proj_surjective (r : X → X → Prop) : Function.Surjective (proj r) := by
  rintro ⟨_, x, rfl⟩
  exact ⟨x, rfl⟩

/-- grp.order.well-defined-operation.proof-change-one-argument-at-a-time, operation-gives-compatibility. -/
theorem operation_gives_compatibility (h : Equivalence r) :
    Induced m r op → Compatible m r := by
  intro hi x x' y y' hx hy
  apply (proj_eq h).mp
  calc
    _ = op (proj r x) (proj r y) := (hi x y).symm
    _ = op (proj r x') (proj r y') := congrArg₂ op ((proj_eq h).mpr hx) ((proj_eq h).mpr hy)
    _ = _ := hi x' y'

/-- grp.order.well-defined-operation.proof-change-one-argument-at-a-time, compatible-on-each-side. -/
theorem compatible_on_each_side (hr : ∀ x, r x x) : Compatible m r → OneSided m r :=
  fun hc x x' hx z => ⟨hc z z x x' (hr z) hx, hc x x' z z hx (hr z)⟩

/-- grp.order.well-defined-operation.proof-change-one-argument-at-a-time, one-side-at-a-time. -/
theorem one_side_at_a_time (ht : ∀ x y z, r x y → r y z → r x z) :
    OneSided m r → Compatible m r :=
  fun hs x x' y y' hx hy =>
    ht _ (m x' y) _ (hs x x' hx y).2 (hs y y' hy x').1

/-- grp.order.well-defined-operation.proof-change-one-argument-at-a-time, compatibility-gives-operation. -/
theorem compatibility_gives_operation (h : Equivalence r) :
    Compatible m r → ∃ op, Induced m r op := by
  intro hc
  let Γ (A B C : classes r) := ∃ x y, A = proj r x ∧ B = proj r y ∧ C = proj r (m x y)
  have total (A B : classes r) : ∃ C, Γ A B C := by
    obtain ⟨x, rfl⟩ := proj_surjective r A
    obtain ⟨y, rfl⟩ := proj_surjective r B
    exact ⟨_, x, y, rfl, rfl, rfl⟩
  have single {A B C D : classes r} : Γ A B C → Γ A B D → C = D := by
    rintro ⟨x, y, ax, by₁, rfl⟩ ⟨x', y', ax', by₂, rfl⟩
    exact (proj_eq h).mpr (hc x x' y y' ((proj_eq h).mp (ax.symm.trans ax'))
      ((proj_eq h).mp (by₁.symm.trans by₂)))
  have graph (A B : classes r) : ∃! C, Γ A B C := by
    obtain ⟨C, hc'⟩ := total A B
    exact ⟨C, hc', fun _ hd => single hd hc'⟩
  exact ⟨fun A B => (graph A B).exists.choose, fun x y =>
    single (graph (proj r x) (proj r y)).exists.choose_spec ⟨x, y, rfl, rfl, rfl⟩⟩

/-- grp.order.well-defined-operation.proof-change-one-argument-at-a-time, unique-operation. -/
theorem unique_operation (hi : Induced m r op) (hj : Induced m r op') : op = op' := by
  funext A B
  obtain ⟨x, rfl⟩ := proj_surjective r A
  obtain ⟨y, rfl⟩ := proj_surjective r B
  exact (hi x y).trans (hj x y).symm

/-- grp.order.well-defined-operation.proof-change-one-argument-at-a-time, laws-pass. -/
theorem laws_pass (hi : Induced m r op) :
    (∀ op', Induced m r op' → op' = op) ∧
    (∀ x y, proj r (m x y) = op (proj r x) (proj r y)) ∧
    ((∀ x y z, m (m x y) z = m x (m y z)) → ∀ A B C, op (op A B) C = op A (op B C)) ∧
    ((∀ x y, m x y = m y x) → ∀ A B, op A B = op B A) ∧
    (∀ e, (∀ x, m e x = x ∧ m x e = x) →
      (∀ A, op (proj r e) A = A ∧ op A (proj r e) = A) ∧
      ∀ x x', m x x' = e → m x' x = e →
        op (proj r x) (proj r x') = proj r e ∧ op (proj r x') (proj r x) = proj r e) ∧
    (∀ [Group X], (∀ x y : X, x * y = m x y) →
      ∃ _ : Group (classes r), (∀ A B : classes r, A * B = op A B) ∧
        ∃ p : X →* classes r, (∀ x, p x = proj r x) ∧ Function.Surjective p ∧
          (∀ x : X, (proj r x)⁻¹ = proj r x⁻¹)) := by
  have assoc (ha : ∀ x y z, m (m x y) z = m x (m y z)) :
      ∀ A B C, op (op A B) C = op A (op B C) := by
    intro A B C
    obtain ⟨x, rfl⟩ := proj_surjective r A
    obtain ⟨y, rfl⟩ := proj_surjective r B
    obtain ⟨z, rfl⟩ := proj_surjective r C
    rw [hi, hi, ha, hi, hi]
  have unitLaw (e : X) (he : ∀ x, m e x = x ∧ m x e = x) :
      ∀ A, op (proj r e) A = A ∧ op A (proj r e) = A := by
    intro A
    obtain ⟨x, rfl⟩ := proj_surjective r A
    rw [hi, hi, (he x).1, (he x).2]
    exact ⟨rfl, rfl⟩
  have inverseLaw (e x y : X) (xy : m x y = e) (yx : m y x = e) :
      op (proj r x) (proj r y) = proj r e ∧ op (proj r y) (proj r x) = proj r e := by
    rw [hi, hi, xy, yx]
    exact ⟨rfl, rfl⟩
  refine ⟨fun _ hj => unique_operation hj hi, fun x y => (hi x y).symm, assoc, ?_,
    fun e he => ⟨unitLaw e he, inverseLaw e⟩, ?_⟩
  · intro hc A B
    obtain ⟨x, rfl⟩ := proj_surjective r A
    obtain ⟨y, rfl⟩ := proj_surjective r B
    rw [hi, hi, hc]
  · intro groupX hm
    have ha := assoc (by intro x y z; simp only [← hm, mul_assoc])
    have he := unitLaw 1 (by intro x; rw [← hm, ← hm]; exact ⟨one_mul x, mul_one x⟩)
    have inverses (A : classes r) : ∃ B, op A B = proj r 1 ∧ op B A = proj r 1 := by
      obtain ⟨x, rfl⟩ := proj_surjective r A
      exact ⟨_, inverseLaw 1 x x⁻¹ ((hm _ _).symm.trans (mul_inv_cancel x))
        ((hm _ _).symm.trans (inv_mul_cancel x))⟩
    let inst : Group (classes r) := {
      mul := op
      one := proj r 1
      inv := fun A => (inverses A).choose
      mul_assoc := ha
      one_mul := fun A => (he A).1
      mul_one := fun A => (he A).2
      inv_mul_cancel := fun A => (inverses A).choose_spec.2
    }
    let p : X →* classes r := {
      toFun := proj r
      map_one' := rfl
      map_mul' := fun x y => (congrArg (proj r) (hm x y)).trans (hi x y).symm
    }
    exact ⟨inferInstance, fun _ _ => rfl, p, fun _ => rfl, proj_surjective r,
      fun x => (map_inv p x).symm⟩

/-- grp.order.well-defined-operation.proof-change-one-argument-at-a-time, empty case after blocks. -/
theorem empty_operation [IsEmpty X] (m : X → X → X) (r : X → X → Prop) (hr : Equivalence r) :
    classes r = ∅ ∧ (∃ op, Induced m r op ∧
      ∀ op' : classes r → classes r → classes r, op' = op) ∧ Compatible m r ∧ OneSided m r := by
  have empty := (empty_carrier X).2.1 r
  let : IsEmpty (classes r) := ⟨fun A => by simpa [empty] using A.property⟩
  have hc : Compatible m r := fun x => isEmptyElim x
  exact ⟨empty, ⟨fun A => isEmptyElim A, fun x => isEmptyElim x,
    fun _ => funext fun A => isEmptyElim A⟩, hc, compatible_on_each_side hr.refl hc⟩

/-- grp.order.well-defined-operation.proof-change-one-argument-at-a-time, blocks, the two formulations. -/
theorem blocks_condition (h : IsPartition P) (op : P → P → P) :
    OnBlocks m P op ↔ ∀ x y, op (block h x) (block h y) = block h (m x y) := by
  have mem (x : X) : x ∈ (block h x).1 := (same_block h).refl x
  have identify (A : P) (x : X) (hx : x ∈ A.1) : A = block h x :=
    Subtype.ext (class_is_block h A.property hx).symm
  constructor
  · intro ho x y
    exact identify _ _ (ho _ _ x (mem x) y (mem y))
  · intro ho A B x hx y hy
    rw [identify A x hx, identify B y hy, ho]
    exact mem _

/-- grp.order.well-defined-operation.proof-change-one-argument-at-a-time, blocks, transport along equality of families. -/
theorem blocks (h : IsPartition P) :
    ((∃ op : P → P → P, OnBlocks m P op) ↔ Compatible m (sameBlock P)) ∧
    ∀ op op' : P → P → P, OnBlocks m P op → OnBlocks m P op' → op = op' := by
  have transport (s : X → X → Prop) (hs : Equivalence s)
      (Q : Set (Set X)) (eq : classes s = Q) (b : X → Q)
      (hb : ∀ x, (b x).1 = cls s x) :
      ((∃ f : Q → Q → Q, ∀ x y, f (b x) (b y) = b (m x y)) ↔ Compatible m s) ∧
      ∀ f g : Q → Q → Q, (∀ x y, f (b x) (b y) = b (m x y)) →
        (∀ x y, g (b x) (b y) = b (m x y)) → f = g := by
    subst Q
    have eb : b = proj s := funext fun x => Subtype.ext (hb x)
    subst b
    exact ⟨⟨fun ⟨_, hf⟩ => operation_gives_compatibility hs hf,
      compatibility_gives_operation hs⟩, fun _ _ hf hg => unique_operation hf hg⟩
  simp only [blocks_condition h]
  exact transport _ (same_block h) P (classes_are_blocks h) (block h) (fun _ => rfl)

/-- grp.order.well-defined-operation by grp.order.well-defined-operation.proof-change-one-argument-at-a-time. -/
theorem operations_on_classes (X : Type u) (m : X → X → X) :
    (∀ r : X → X → Prop, Equivalence r →
      ((∃ op, Induced m r op) ↔ Compatible m r) ∧ (Compatible m r ↔ OneSided m r) ∧
      ∀ op, Induced m r op →
        (∀ op', Induced m r op' → op' = op) ∧
        (∀ x y, proj r (m x y) = op (proj r x) (proj r y)) ∧
        ((∀ x y z, m (m x y) z = m x (m y z)) → ∀ A B C, op (op A B) C = op A (op B C)) ∧
        ((∀ x y, m x y = m y x) → ∀ A B, op A B = op B A) ∧
        (∀ e, (∀ x, m e x = x ∧ m x e = x) →
          (∀ A, op (proj r e) A = A ∧ op A (proj r e) = A) ∧
          ∀ x x', m x x' = e → m x' x = e →
            op (proj r x) (proj r x') = proj r e ∧ op (proj r x') (proj r x) = proj r e) ∧
        (∀ [Group X], (∀ x y : X, x * y = m x y) →
          ∃ _ : Group (classes r), (∀ A B : classes r, A * B = op A B) ∧
            ∃ p : X →* classes r, (∀ x, p x = proj r x) ∧ Function.Surjective p ∧
          (∀ x : X, (proj r x)⁻¹ = proj r x⁻¹))) ∧
    (∀ P : Set (Set X), ∀ h : IsPartition P,
      (∀ op : P → P → P, OnBlocks m P op ↔ ∀ x y, op (block h x) (block h y) = block h (m x y)) ∧
      ((∃ op : P → P → P, OnBlocks m P op) ↔ Compatible m (sameBlock P)) ∧
      ∀ op op' : P → P → P, OnBlocks m P op → OnBlocks m P op' → op = op') :=
  ⟨fun _ h => ⟨⟨fun ⟨_, hi⟩ => operation_gives_compatibility h hi, compatibility_gives_operation h⟩,
    ⟨compatible_on_each_side h.refl, one_side_at_a_time (fun _ _ _ => h.trans)⟩,
    fun _ hi => laws_pass hi⟩, fun _ h => ⟨blocks_condition h, blocks h⟩⟩

def lower : Set ℤ := {z | z ≤ -2}
def middle : Set ℤ := {-1, 0, 1}
def upper : Set ℤ := {z | 2 ≤ z}
def three : Set (Set ℤ) := {lower, middle, upper}

/-- grp.order.false-every-partition-multiplies. -/
def EveryPartitionMultiplies : Prop :=
  ∀ (M : Type u) [CommMonoid M] (P : Set (Set M)), IsPartition P →
    ∃ op : P → P → P, OnBlocks (· * ·) P op

/-- grp.order.false-every-partition-multiplies.witness, steps partition, two-answers,
no-operation and failed-condition. -/
theorem everyPartitionMultipliesFails :
    IsPartition three ∧
    (((0 : ℤ) ∈ middle ∧ (2 : ℤ) ∈ upper ∧ (0 * 2 : ℤ) ∈ middle) ∧
      ((1 : ℤ) ∈ middle ∧ (2 : ℤ) ∈ upper ∧ (1 * 2 : ℤ) ∈ upper) ∧ middle ≠ upper) ∧
    (¬ ∃ op : three → three → three, OnBlocks (· * ·) three op) ∧
    (sameBlock three 0 1 ∧ sameBlock three 2 2 ∧ ¬ sameBlock three (0 * 2) (1 * 2)) ∧
    ¬ EveryPartitionMultiplies.{0} := by
  have partition : IsPartition three := by
    constructor
    · intro B hb
      simp only [three, Set.mem_insert_iff, Set.mem_singleton_iff] at hb
      rcases hb with rfl | rfl | rfl
      · exact ⟨-2, by norm_num [lower]⟩
      · exact ⟨0, by norm_num [middle]⟩
      · exact ⟨2, by norm_num [upper]⟩
    · intro B hb C hc ne
      apply Set.disjoint_left.mpr
      intro z hz hw
      simp only [three, Set.mem_insert_iff, Set.mem_singleton_iff] at hb hc
      rcases hb with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl <;>
        first | exact ne rfl | (simp only [lower, middle, upper, Set.mem_ofPred_eq,
          Set.mem_insert_iff, Set.mem_singleton_iff] at hz hw; omega)
    · apply Set.eq_univ_of_forall
      intro z
      simp only [three, Set.sUnion_insert, Set.sUnion_singleton, Set.mem_union,
        lower, middle, upper, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      omega
  have two_answers :
      ((0 : ℤ) ∈ middle ∧ (2 : ℤ) ∈ upper ∧ (0 * 2 : ℤ) ∈ middle) ∧
      ((1 : ℤ) ∈ middle ∧ (2 : ℤ) ∈ upper ∧ (1 * 2 : ℤ) ∈ upper) ∧ middle ≠ upper := by
    have ne : middle ≠ upper := by
      intro e
      have hz : (0 : ℤ) ∈ upper := e ▸ (show (0 : ℤ) ∈ middle by norm_num [middle])
      norm_num [upper] at hz
    exact ⟨by norm_num [middle, upper], by norm_num [middle, upper], ne⟩
  let A : three := ⟨middle, by simp [three]⟩
  let B : three := ⟨upper, by simp [three]⟩
  have no_operation : ¬ ∃ op : three → three → three, OnBlocks (· * ·) three op := by
    rintro ⟨op, ho⟩
    have hz := ho A B 0 two_answers.1.1 2 two_answers.1.2.1
    have ht := ho A B 1 two_answers.2.1.1 2 two_answers.2.1.2.1
    simp only [zero_mul] at hz
    simp only [one_mul] at ht
    have eq : (op A B).1 = middle :=
      (one_block partition 0).unique ⟨(op A B).2, hz⟩ ⟨A.2, two_answers.1.1⟩
    rw [eq] at ht
    norm_num [middle] at ht
  have failed_condition :
      sameBlock three 0 1 ∧ sameBlock three 2 2 ∧ ¬ sameBlock three (0 * 2) (1 * 2) := by
    refine ⟨⟨middle, A.2, two_answers.1.1, two_answers.2.1.1⟩,
      ⟨upper, B.2, two_answers.1.2.1, two_answers.1.2.1⟩, ?_⟩
    rintro ⟨C, hc, hz, ht⟩
    have e : middle = C := (one_block partition (0 * 2)).unique
      ⟨A.2, two_answers.1.2.2⟩ ⟨hc, hz⟩
    exact two_answers.2.2 (e.trans ((one_block partition (1 * 2)).unique
      ⟨hc, ht⟩ ⟨B.2, two_answers.2.1.2.2⟩))
  exact ⟨partition, two_answers, no_operation, failed_condition,
    fun claim => no_operation (claim ℤ three partition)⟩

end Arche.Lessons.Order.BlockOperations
