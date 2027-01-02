import Arche.Lessons.Astra.ClassificationOrder1.Shared
import Arche.Lessons.Astra.ZooQuaternionGroup1.Generators


namespace Arche.Lessons.Astra.ClassificationOrder1.Models

open Arche.Drills.Items TwentyAndTwentyEight TwentyEightGroups TwoRunsPSquaredQ Subgroup
variable {G : Type*} [Group G]

abbrev E := C 2 × C 2 × C 2
abbrev D := DihedralGroup 4
abbrev Q := QuaternionGroup 2

def matchesGroup (G : Type*) [Group G] : Fin 5 → Prop :=
  ![Nonempty (G ≃* C 8), Nonempty (G ≃* C 4 × C 2), Nonempty (G ≃* E),
    Nonempty (G ≃* D), Nonempty (G ≃* Q)]

def Classification (G : Type*) [Group G] : Prop :=
  Nat.card (C 8) = 8 ∧ Nat.card (C 4 × C 2) = 8 ∧ Nat.card E = 8 ∧
  Nat.card D = 8 ∧ Nat.card Q = 8 ∧
  Comm (C 8) ∧ Comm (C 4 × C 2) ∧ Comm E ∧ ¬ Comm D ∧ ¬ Comm Q ∧
  ∃! i, matchesGroup G i

def row : Fin 5 → ℕ × ℕ := ![(1,2),(3,4),(7,0),(5,2),(1,6)]

def triple : E ≃* Triples where
  toFun x := .ofAdd (x.1.toAdd,x.2.1.toAdd,x.2.2.toAdd)
  invFun x := (.ofAdd x.toAdd.1,.ofAdd x.toAdd.2.1,.ofAdd x.toAdd.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

lemma rows (i : Fin 5) (m : matchesGroup G i) : (count G 2,count G 4) = row i := by
  obtain ⟨⟨a,b,_⟩,⟨c,d,_⟩,⟨f,g,_⟩,⟨j,k,_⟩,⟨s,t,_⟩⟩ := table8
  fin_cases i
  · obtain ⟨e⟩ : Nonempty (G ≃* C 8) := m
    rw [count_congr e,count_congr e,a,b]; rfl
  · obtain ⟨e⟩ : Nonempty (G ≃* C 4 × C 2) := m
    rw [count_congr e,count_congr e,c,d]; rfl
  · obtain ⟨e⟩ : Nonempty (G ≃* E) := m
    rw [count_congr (e.trans triple),count_congr (e.trans triple),f,g]; rfl
  · obtain ⟨e⟩ : Nonempty (G ≃* D) := m
    rw [count_congr e,count_congr e,j,k]; rfl
  · obtain ⟨e⟩ : Nonempty (G ≃* Q) := m
    rw [count_congr e,count_congr e,s,t]; rfl

lemma complete (ex : ∃ i, matchesGroup G i) : Classification G := by
  have inj : Function.Injective row := by unfold Function.Injective; decide
  obtain ⟨i,hi⟩ := ex
  have q := Arche.Lessons.Astra.ZooQuaternionGroup1.Generators.multiplication.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨H,_,size,e,_⟩ := q
  exact ⟨Nat.card_zmod _,by simp,by simp [E],DihedralGroup.nat_card,
    (Nat.card_congr e.toEquiv).trans size,fun x y => mul_comm x y,fun x y => mul_comm x y,
    fun x y => mul_comm x y,dihedral_not_comm (by decide),dicyclic_not_comm (by decide),
    i,hi,fun j hj => inj ((rows j hj).symm.trans (rows i hi))⟩

lemma last (h : Shared.Nonabelian G) : ∃ i, matchesGroup G i := by
  obtain ⟨⟨a,ha⟩,k⟩ := h
  rcases (k a ha).2.2.2.2.2 with ⟨d,_⟩|⟨q,_⟩
  · exact ⟨3,d⟩
  exact ⟨4,q⟩

end Arche.Lessons.Astra.ClassificationOrder1.Models
