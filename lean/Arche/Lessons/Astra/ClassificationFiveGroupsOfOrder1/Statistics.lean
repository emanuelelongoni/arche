import Mathlib
namespace Arche.Lessons.Astra.ClassificationFiveGroupsOfOrder1.Statistics
open Equiv Equiv.Perm
abbrev C (n : ℕ) := Multiplicative (ZMod n)
abbrev A := alternatingGroup (Fin 4)
abbrev D := DihedralGroup 6
abbrev Q := QuaternionGroup 3
abbrev P := C 6 × C 2

set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

def double (x : Perm (Fin 4)) : Bool :=
  decide (x = swap 0 1 * swap 2 3 ∨ x = swap 0 2 * swap 1 3 ∨ x = swap 0 3 * swap 1 2)

def altOrder (x : A) : ℕ := if x = 1 then 1 else if double x.val then 2 else 3

lemma alt (x : A) : orderOf x = altOrder x := by
  have two : ∀ y : A, double y.val → y^2 = 1 := by decide +kernel
  have three : ∀ y : A, y ≠ 1 → ¬ double y.val → y.val.supportFinset.card = 3 := by decide +kernel
  unfold altOrder
  split
  · next h => rw [h,orderOf_one]
  · next h =>
      split
      · next e => exact orderOf_eq_prime (two x e) h
      · next e =>
        have hy := (card_supportFinset_eq_three_iff.mp (three x h e)).orderOf
        rwa [Subgroup.orderOf_coe] at hy


lemma cyclic (n : ℕ) [NeZero n] (x : C n) : orderOf x = n / n.gcd x.toAdd.val := by
  conv_lhs => rw [← ofAdd_toAdd x, orderOf_ofAdd_eq_addOrderOf, ← ZMod.natCast_zmod_val x.toAdd]
  exact ZMod.addOrderOf_coe _ (NeZero.ne n)

lemma pair (x : P) : orderOf x = (6 / Nat.gcd 6 x.1.toAdd.val).lcm (2 / Nat.gcd 2 x.2.toAdd.val) := by
  rw [Prod.orderOf,cyclic,cyclic]

def dihedralOrder : D → ℕ
  | .r i => 6 / Nat.gcd 6 i.val
  | .sr _ => 2

lemma dihedral (x : D) : orderOf x = dihedralOrder x := by
  cases x with
  | r i => exact DihedralGroup.orderOf_r i
  | sr i => exact DihedralGroup.orderOf_sr i

def dicyclicOrder : Q → ℕ
  | .a i => 6 / Nat.gcd 6 i.val
  | .xa _ => 4

lemma dicyclic (x : Q) : orderOf x = dicyclicOrder x := by
  cases x with
  | a i => exact QuaternionGroup.orderOf_a i
  | xa i => exact QuaternionGroup.orderOf_xa i

noncomputable def count (G : Type*) [Group G] (k : ℕ) := Nat.card {g : G // orderOf g = k}
def divisors := [1,2,3,4,6,12]
noncomputable def row (G : Type*) [Group G] := (Nat.card G,divisors.map (count G))

variable {G H : Type*} [Group G] [Group H]

lemma compute [Fintype G] {o : G → ℕ} (ho : ∀ g, orderOf g = o g) :
    row G = (Fintype.card G, divisors.map fun k => (Finset.univ.filter fun g => o g = k).card) := by
  classical
  have eq : count G = fun k => (Finset.univ.filter fun g => o g = k).card := by
    funext k
    rw [count,Nat.card_eq_fintype_card,Fintype.card_subtype]
    simp only [ho]
  rw [row,Nat.card_eq_fintype_card,eq]

lemma c12 : row (C 12) = (12,[1,1,2,2,2,4]) := by
  rw [compute (cyclic 12)]
  decide +kernel

lemma c6c2 : row P = (12,[1,3,2,0,6,0]) := by
  rw [compute pair]
  decide +kernel

lemma a4 : row A = (12,[1,3,8,0,0,0]) := by
  rw [compute alt]
  decide +kernel

lemma d6 : row D = (12,[1,7,2,0,2,0]) := by
  rw [compute dihedral]
  decide +kernel

lemma dic3 : row Q = (12,[1,1,2,6,2,0]) := by
  rw [compute dicyclic]
  decide +kernel

lemma different {r s : ℕ × List ℕ} (h : row G = r) (k : row H = s)
    (ne : r ≠ s) : ¬ Nonempty (G ≃* H) := by
  rintro ⟨e⟩
  have eq : count G = count H := by
    funext n
    exact Nat.card_congr (e.toEquiv.subtypeEquiv fun g => by
      change _ ↔ orderOf (e g) = n
      rw [MulEquiv.orderOf_eq])
  apply ne
  rw [← h,← k,row,row,Nat.card_congr e.toEquiv,eq]


lemma other [Finite G] (hG : Nat.card G = 12) : ∀ k ∉ divisors, count G k = 0 := by
  intro k hk
  have h : IsEmpty {g : G // orderOf g = k} := by
    constructor
    rintro ⟨g,rfl⟩
    have h := orderOf_dvd_natCard g
    rw [hG] at h
    have ht : ∀ i ∈ Nat.divisors 12, i ∈ divisors := by decide
    exact hk (ht _ (Nat.mem_divisors.mpr ⟨h,by decide⟩))
  simp [count]

/-- Each row gives the group order and the counts in order 1, 2, 3, 4, 6, 12. -/
theorem certificate :
    (Nat.card (C 12) = 12 ∧ Nat.card P = 12 ∧ Nat.card A = 12 ∧
      Nat.card D = 12 ∧ Nat.card Q = 12) ∧
    (row (C 12) = (12,[1,1,2,2,2,4]) ∧ row P = (12,[1,3,2,0,6,0]) ∧
      row A = (12,[1,3,8,0,0,0]) ∧ row D = (12,[1,7,2,0,2,0]) ∧
      row Q = (12,[1,1,2,6,2,0])) ∧
    (∀ k ∉ divisors, count (C 12) k = 0 ∧ count P k = 0 ∧ count A k = 0 ∧
      count D k = 0 ∧ count Q k = 0) ∧
    (¬ Nonempty (C 12 ≃* P)) ∧ (¬ Nonempty (C 12 ≃* A)) ∧
    (¬ Nonempty (C 12 ≃* D)) ∧ (¬ Nonempty (C 12 ≃* Q)) ∧
    (¬ Nonempty (P ≃* A)) ∧ (¬ Nonempty (P ≃* D)) ∧ (¬ Nonempty (P ≃* Q)) ∧
    (¬ Nonempty (A ≃* D)) ∧ (¬ Nonempty (A ≃* Q)) ∧ (¬ Nonempty (D ≃* Q)) := by
  have h1 : Nat.card (C 12) = 12 := congrArg Prod.fst c12
  have h2 : Nat.card P = 12 := congrArg Prod.fst c6c2
  have h3 : Nat.card A = 12 := congrArg Prod.fst a4
  have h4 : Nat.card D = 12 := congrArg Prod.fst d6
  have h5 : Nat.card Q = 12 := congrArg Prod.fst dic3
  exact ⟨⟨h1,h2,h3,h4,h5⟩,⟨c12,c6c2,a4,d6,dic3⟩,
    fun k hk => ⟨other h1 k hk,other h2 k hk,other h3 k hk,other h4 k hk,other h5 k hk⟩,
    different c12 c6c2 (by decide),different c12 a4 (by decide),
    different c12 d6 (by decide),different c12 dic3 (by decide),
    different c6c2 a4 (by decide),different c6c2 d6 (by decide),
    different c6c2 dic3 (by decide),different a4 d6 (by decide),
    different a4 dic3 (by decide),different d6 dic3 (by decide)⟩

end Arche.Lessons.Astra.ClassificationFiveGroupsOfOrder1.Statistics

