import Mathlib.FieldTheory.Galois.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.Bool.Basic
import Mathlib.Order.LatticeIntervals

/-! Roman I B.9, III B.9, IV A.9 and IV 5.13. -/
namespace Arche.OrderTransport

/-- From the embedding convention to the bijection convention. -/
theorem embedding {P Q : Type*} [PartialOrder P] [PartialOrder Q] (f : P → Q)
    (test : ∀ x y, x ≤ y ↔ f x ≤ f y) : Function.Surjective f ↔ Function.Bijective f := by
  refine ⟨fun onto => ⟨?_, onto⟩, fun h => h.2⟩
  intro x y h
  exact le_antisymm ((test x y).mpr h.le) ((test y x).mpr h.ge)

variable {P Q ι : Type*} [Lattice P] [Lattice Q]

/-- Push the bound forward. Lift an arbitrary rival, then reflect its comparisons. -/
theorem pair (f : P ≃o Q) (a b : P) :
    f (a ⊔ b) = f a ⊔ f b ∧ f (a ⊓ b) = f a ⊓ f b := by
  have above := sup_le (f.monotone (le_sup_left (a := a) (b := b)))
    (f.monotone le_sup_right)
  have least (q : Q) (ha : f a ≤ q) (hb : f b ≤ q) : f (a ⊔ b) ≤ q := by
    obtain ⟨t, rfl⟩ := f.surjective q
    exact f.monotone (sup_le (f.le_iff_le.mp ha) (f.le_iff_le.mp hb))
  have below := le_inf (f.monotone (inf_le_left (a := a) (b := b)))
    (f.monotone inf_le_right)
  have greatest (q : Q) (ha : q ≤ f a) (hb : q ≤ f b) : q ≤ f (a ⊓ b) := by
    obtain ⟨s, rfl⟩ := f.surjective q
    exact f.monotone (le_inf (f.le_iff_le.mp ha) (f.le_iff_le.mp hb))
  exact ⟨le_antisymm (least _ le_sup_left le_sup_right) above,
    le_antisymm below (greatest _ inf_le_left inf_le_right)⟩

/-- The blue argument uses the preimage of a given join. -/
theorem printed (f : P → Q) (g : Q → P) (r : Function.RightInverse g f)
    (rev : ∀ x y, x ≤ y ↔ f y ≤ f x) (a : ι → P) {m : P} {j : Q}
    (hm : IsGLB (Set.range a) m) (hj : IsLUB (Set.range (f ∘ a)) j) : f m = j := by
  have upper : j ≤ f m := hj.2 (by
    rintro _ ⟨i, rfl⟩
    exact (rev _ _).mp (hm.1 (Set.mem_range_self i)))
  have pull : g j ≤ m := hm.2 (by
    rintro _ ⟨i, rfl⟩
    apply (rev _ _).mpr
    rw [r j]
    exact hj.1 (Set.mem_range_self (f := f ∘ a) i))
  have back := (rev _ _).mp pull
  rw [r j] at back
  exact le_antisymm back upper

/-- Each source extremum establishes existence as well as the value at the target. -/
theorem reverseFamily (f : P → Q) (onto : Function.Surjective f)
    (rev : ∀ x y, x ≤ y ↔ f y ≤ f x) (a : ι → P) :
    (∀ m, IsGLB (Set.range a) m → IsLUB (Set.range (f ∘ a)) (f m)) ∧
    (∀ j, IsLUB (Set.range a) j → IsGLB (Set.range (f ∘ a)) (f j)) := by
  constructor
  · intro m hm
    constructor
    · rintro _ ⟨i, rfl⟩
      exact (rev _ _).mp (hm.1 (Set.mem_range_self i))
    · intro u hu
      obtain ⟨t, rfl⟩ := onto u
      apply (rev _ _).mp
      apply hm.2
      rintro _ ⟨i, rfl⟩
      exact (rev _ _).mpr (hu (Set.mem_range_self (f := f ∘ a) i))
  · intro j hj
    constructor
    · rintro _ ⟨i, rfl⟩
      exact (rev _ _).mp (hj.1 (Set.mem_range_self i))
    · intro v hv
      obtain ⟨s, rfl⟩ := onto v
      apply (rev _ _).mp
      apply hj.2
      rintro _ ⟨i, rfl⟩
      exact (rev _ _).mpr (hv (Set.mem_range_self (f := f ∘ a) i))

theorem quotient {G : Type*} [Group G] (N : Subgroup G) [N.Normal] (H K : Set.Ici N) :
    (H ⊔ K : Set.Ici N).val.map (QuotientGroup.mk' N) =
      H.val.map (QuotientGroup.mk' N) ⊔ K.val.map (QuotientGroup.mk' N) ∧
    (H ⊓ K : Set.Ici N).val.map (QuotientGroup.mk' N) =
      H.val.map (QuotientGroup.mk' N) ⊓ K.val.map (QuotientGroup.mk' N) :=
  pair (QuotientGroup.comapMk'OrderIso N).symm H K

variable {k E : Type*} [Field k] [Field E] [Algebra k E] [FiniteDimensional k E] [IsGalois k E]

noncomputable def fieldInput : IntermediateField k E ≃o (Subgroup (E ≃ₐ[k] E))ᵒᵈ :=
  IsGalois.intermediateFieldEquivSubgroup

theorem fields (K L : IntermediateField k E) :
    (K ⊓ L).fixingSubgroup = K.fixingSubgroup ⊔ L.fixingSubgroup ∧
    (K ⊔ L).fixingSubgroup = K.fixingSubgroup ⊓ L.fixingSubgroup :=
  (pair fieldInput K L).symm

/- Bit i records membership of the ith letter. -/
abbrev Bits := Bool × Bool
def left : Bits := (true, false)
def right : Bits := (false, true)
def code : Bits → ℕ
  | (false, false) => 1
  | (true, false) => 3
  | (false, true) => 5
  | (true, true) => 15

/-- The two letters are false and true, in that order. -/
def bag (x : Bits) : Set Bool := {i | (if i then x.2 else x.1) = true}

theorem membership (x y : Bits) : bag x ⊆ bag y ↔ x ≤ y := by
  change (∀ i : Bool, (if i then x.2 else x.1) = true →
    (if i then y.2 else y.1) = true) ↔ x ≤ y
  rcases x with ⟨_|_, _|_⟩ <;> rcases y with ⟨_|_, _|_⟩ <;> decide

theorem table :
    (∀ x y, code x = code y → x = y) ∧
    (∀ n, (∃ x, code x = n) ↔ n = 1 ∨ n = 3 ∨ n = 5 ∨ n = 15) ∧
    (∀ x y, x ≤ y ↔ code x ∣ code y) ∧
    (∀ z, left ≤ z ∧ right ≤ z ↔ z = (true, true)) ∧
    (∀ z, z ≤ left ∧ z ≤ right ↔ z = (false, false)) ∧
    left ⊔ right = (true, true) ∧ left ⊓ right = (false, false) := by
  refine ⟨by decide, ?_, by decide, by decide, by decide, by decide, by decide⟩
  intro n
  constructor
  · rintro ⟨x, rfl⟩
    exact (by decide : ∀ b, code b = 1 ∨ code b = 3 ∨ code b = 5 ∨ code b = 15) x
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨(false, false), rfl⟩
    · exact ⟨left, rfl⟩
    · exact ⟨right, rfl⟩
    · exact ⟨(true, true), rfl⟩

def flipBits (x : Bits) : Bits := (!x.1, !x.2)

theorem flipTest : Function.Bijective flipBits ∧ (∀ x y, x ≤ y ↔ flipBits y ≤ flipBits x) ∧
    flipBits (left ⊔ right) ≠ flipBits left ⊔ flipBits right := by
  have twice : ∀ x, flipBits (flipBits x) = x := by decide
  exact ⟨Function.Involutive.bijective twice, by decide, by decide⟩

abbrev Four := Bool × Bool × Bool × Bool
def extra (x : Bits) : Four :=
  let (a, b) := flipBits x
  (a, b, a ⊓ b, a ⊔ b)

theorem rivals :
    extra (false, false) = (true, true, true, true) ∧
    extra left = (false, true, false, true) ∧
    extra right = (true, false, false, true) ∧
    extra (true, true) = (false, false, false, false) ∧
    extra left ⊔ extra right = (true, true, false, true) ∧
    extra left ⊓ extra right = (false, false, false, true) ∧
    (∀ x, extra x ≠ extra left ⊔ extra right) ∧
    (∀ x, extra x ≠ extra left ⊓ extra right) := by decide

theorem extraBits : (∀ x y, x ≤ y ↔ extra y ≤ extra x) ∧ ¬ Function.Surjective extra ∧
    extra (left ⊓ right) ≠ extra left ⊔ extra right ∧
    extra (left ⊔ right) ≠ extra left ⊓ extra right := by
  obtain ⟨_, _, _, _, _, _, noJoin, noMeet⟩ := rivals
  refine ⟨by decide, ?_, noJoin _, noMeet _⟩
  intro onto
  obtain ⟨x, hx⟩ := onto (extra left ⊔ extra right)
  exact noJoin x hx

end Arche.OrderTransport
