import Mathlib.Order.Setoid.Partition
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-!
# Equivalence relations and partitions through surjections, and counting by classes
-/

namespace Arche.Lessons.GroupProofs.Order.PartitionsAndCounting

universe u v

variable {X : Type u}

/-- A partition of `X`: a set of non-empty subsets such that each point lies in exactly one. -/
def IsPartition (P : Set (Set X)) : Prop :=
  (∀ B ∈ P, B.Nonempty) ∧ ∀ x, ∃! B, B ∈ P ∧ x ∈ B

/-- The class of `x`. -/
def cls (r : X → X → Prop) (x : X) : Set X := {y | r x y}

/-- The set of classes `X/∼`. -/
def classes (r : X → X → Prop) : Set (Set X) := {C | ∃ x, C = cls r x}

/-- `x ∼_P y` when some block contains both. -/
def sameBlock (P : Set (Set X)) (x y : X) : Prop := ∃ B ∈ P, x ∈ B ∧ y ∈ B

/-- The kernel of a map. -/
def ker {Y : Type v} (f : X → Y) (x y : X) : Prop := f x = f y

/-- The set of fibres of a map. -/
def fibres {Y : Type v} (f : X → Y) : Set (Set X) := {C | ∃ b, C = f ⁻¹' {b}}

theorem ker_equivalence {Y : Type v} (f : X → Y) : Equivalence (ker f) :=
  ⟨fun _ => rfl, fun h => Eq.symm h, fun h k => Eq.trans h k⟩

/-- Step 1. The fibres of a surjection form a partition, and they are the classes of its kernel. -/
theorem surjection_gives_both {Y : Type v} {f : X → Y} (hf : Function.Surjective f) :
    IsPartition (fibres f) ∧ classes (ker f) = fibres f := by
  refine ⟨⟨?_, fun x => ⟨f ⁻¹' {f x}, ⟨⟨f x, rfl⟩, rfl⟩, ?_⟩⟩, ?_⟩
  · rintro _ ⟨b, rfl⟩
    exact hf b
  · rintro _ ⟨⟨b, rfl⟩, hx⟩
    have : f x = b := hx
    rw [this]
  · have same : ∀ x, cls (ker f) x = f ⁻¹' {f x} := fun x => by
      ext y; exact ⟨fun h => Eq.symm h, fun h => Eq.symm h⟩
    ext C
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨f x, same x⟩
    · rintro ⟨b, rfl⟩
      obtain ⟨x, rfl⟩ := hf b
      exact ⟨x, (same x).symm⟩

section FromPartition

variable {P : Set (Set X)} (hP : IsPartition P)

/-- Step 2. The block that contains `x`. -/
noncomputable def block (x : X) : P := ⟨(hP.2 x).choose, (hP.2 x).choose_spec.1.1⟩

theorem mem_block (x : X) : x ∈ (block hP x : Set X) := (hP.2 x).choose_spec.1.2

theorem block_eq {x : X} (B : P) (h : x ∈ (B : Set X)) : block hP x = B :=
  Subtype.ext ((hP.2 x).unique ⟨(block hP x).2, mem_block hP x⟩ ⟨B.2, h⟩)

theorem block_surjective : Function.Surjective (block hP) := by
  intro B
  obtain ⟨x, hx⟩ := hP.1 B B.2
  exact ⟨x, block_eq hP B hx⟩

theorem fibre_block (B : P) : block hP ⁻¹' {B} = B := by
  ext x
  exact ⟨fun h => (show block hP x = B from h) ▸ mem_block hP x, fun h => block_eq hP B h⟩

theorem fibres_block : fibres (block hP) = P := by
  ext C
  constructor
  · rintro ⟨B, rfl⟩
    rw [fibre_block]; exact B.2
  · intro hC
    exact ⟨⟨C, hC⟩, (fibre_block hP ⟨C, hC⟩).symm⟩

theorem ker_block : ker (block hP) = sameBlock P := by
  funext x y
  refine propext ⟨fun h => ⟨block hP x, (block hP x).2, mem_block hP x, ?_⟩, ?_⟩
  · rw [show block hP x = block hP y from h]; exact mem_block hP y
  · rintro ⟨B, hB, hx, hy⟩
    exact (block_eq hP ⟨B, hB⟩ hx).trans (block_eq hP ⟨B, hB⟩ hy).symm

end FromPartition

section FromRelation

variable {r : X → X → Prop}

/-- Step 3. The projection `x ↦ [x]` onto the set of classes. -/
def proj (r : X → X → Prop) (x : X) : classes r := ⟨cls r x, x, rfl⟩

theorem proj_surjective : Function.Surjective (proj r) := by
  rintro ⟨_, x, rfl⟩
  exact ⟨x, rfl⟩

theorem cls_eq_iff (h : Equivalence r) (x y : X) : cls r x = cls r y ↔ r x y := by
  constructor
  · intro e
    have : y ∈ cls r x := e ▸ h.refl y
    exact this
  · intro xy
    ext z
    exact ⟨fun xz => h.trans (h.symm xy) xz, fun yz => h.trans xy yz⟩

theorem ker_proj (h : Equivalence r) : ker (proj r) = r := by
  funext x y
  exact propext (Subtype.ext_iff.trans (cls_eq_iff h x y))

theorem fibre_proj (h : Equivalence r) (C : classes r) : proj r ⁻¹' {C} = C := by
  obtain ⟨_, z, rfl⟩ := C
  ext x
  constructor
  · intro e
    exact (cls_eq_iff h z x).mp (Subtype.ext_iff.mp e).symm
  · intro zx
    exact Subtype.ext ((cls_eq_iff h x z).mpr (h.symm zx))

theorem fibres_proj (h : Equivalence r) : fibres (proj r) = classes r := by
  ext C
  constructor
  · rintro ⟨B, rfl⟩
    rw [fibre_proj h]; exact B.2
  · intro hC
    exact ⟨⟨C, hC⟩, (fibre_proj h ⟨C, hC⟩).symm⟩

theorem classes_partition (h : Equivalence r) : IsPartition (classes r) :=
  fibres_proj h ▸ (surjection_gives_both proj_surjective).1

/-- For the partition into classes the map of Step 2 is the projection. -/
theorem block_classes (h : Equivalence r) : block (classes_partition h) = proj r := by
  funext x
  exact block_eq _ (proj r x) (h.refl x)

end FromRelation

/-- `grp.order.equivalence-and-partition.proof-fibres-of-a-surjection`. The classes of an equivalence
relation are the fibres of the projection, the blocks of a partition are the fibres of the map that
sends a point to its block, and the kernels of the two maps recover the relations. -/
theorem equivalence_partition_correspondence (X : Type u) :
    (∀ r : X → X → Prop, Equivalence r → IsPartition (classes r)) ∧
    (∀ P : Set (Set X), IsPartition P →
      Equivalence (sameBlock P) ∧ classes (sameBlock P) = P) ∧
    ∃ e : {r : X → X → Prop // Equivalence r} ≃ {P : Set (Set X) // IsPartition P},
      (∀ r, (e r : Set (Set X)) = classes r.1) ∧
      ∀ P, (e.symm P : X → X → Prop) = sameBlock P.1 := by
  have two : ∀ P : Set (Set X), IsPartition P →
      Equivalence (sameBlock P) ∧ classes (sameBlock P) = P := by
    intro P hP
    rw [← ker_block hP]
    exact ⟨ker_equivalence _,
      (surjection_gives_both (block_surjective hP)).2.trans (fibres_block hP)⟩
  have three : ∀ r : X → X → Prop, Equivalence r → sameBlock (classes r) = r := by
    intro r h
    rw [← ker_block (classes_partition h), block_classes h, ker_proj h]
  refine ⟨fun r h => classes_partition h, two, ⟨⟨fun r => ⟨classes r.1, classes_partition r.2⟩,
    fun P => ⟨sameBlock P.1, (two P.1 P.2).1⟩, fun r => Subtype.ext (three r.1 r.2),
    fun P => Subtype.ext (two P.1 P.2).2⟩, fun _ => rfl, fun _ => rfl⟩⟩

/-- `grp.order.counting-by-classes.proof-disjoint-union`. Each element lies in exactly one of the
distinct classes `C 0, …, C (m-1)`, so counting one class at a time counts each element once. The last
part says that such a list of the classes exists. -/
theorem counting_by_classes [Finite X] {r : X → X → Prop} (h : Equivalence r) :
    (∀ (m : ℕ) (C : Fin m → Set X), Function.Injective C → Set.range C = classes r →
      Nat.card X = ∑ i, (C i).ncard ∧
      ∀ k, 1 ≤ k → (∀ i, (C i).ncard = k) → m = Nat.card X / k ∧ k ∣ Nat.card X) ∧
    ∃ (m : ℕ) (C : Fin m → Set X), Function.Injective C ∧ Set.range C = classes r := by
  constructor
  · intro m C inj range
    have part := classes_partition h
    rw [← range] at part
    -- every element lies in exactly one class of the list
    let f : (Σ i, C i) → X := fun p => p.2.1
    have bij : Function.Bijective f := by
      constructor
      · rintro ⟨i, x, hx⟩ ⟨j, y, hy⟩ e
        obtain rfl : x = y := e
        obtain rfl : i = j := inj ((part.2 x).unique ⟨⟨i, rfl⟩, hx⟩ ⟨⟨j, rfl⟩, hy⟩)
        rfl
      · intro x
        obtain ⟨_, ⟨i, rfl⟩, hx⟩ := (part.2 x).exists
        exact ⟨⟨i, x, hx⟩, rfl⟩
    have sum : Nat.card X = ∑ i, (C i).ncard := by
      rw [← Nat.card_congr (Equiv.ofBijective f bij), Nat.card_sigma]
      rfl
    refine ⟨sum, fun k hk all => ?_⟩
    have total : Nat.card X = m * k := by simp [sum, all]
    exact ⟨by rw [total, Nat.mul_div_cancel _ hk], ⟨m, by rw [total, mul_comm]⟩⟩
  · have fin : Finite (classes r) := Set.toFinite _
    obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (classes r)
    refine ⟨m, fun i => e.symm i, Subtype.val_injective.comp e.symm.injective, ?_⟩
    rw [show (fun i => (e.symm i : Set X)) = Subtype.val ∘ e.symm from rfl,
      e.symm.surjective.range_comp, Subtype.range_val]

end Arche.Lessons.GroupProofs.Order.PartitionsAndCounting
