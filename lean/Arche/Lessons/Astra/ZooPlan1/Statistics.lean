import Arche.Drills.Items.TwentyEightGroups

namespace Arche.Lessons.Astra.ZooPlan1.Statistics
open Arche.Drills.Items TwentyAndTwentyEight TwentyEightGroups TwoRunsPSquaredQ
variable {G H : Type*} [Group G] [Group H]

set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

noncomputable def row (K : Type*) [Group K] := (largest K, count K 2)

lemma transfer (e : G ≃* H) : row G = row H :=
  Prod.ext (largest_congr e) (count_congr e 2)

lemma test (K : Type*) [Group K] [Finite K] (n : ℕ) :
        n ∈ Set.range (orderOf : K → ℕ) ↔ 0 < count K n := by
      rw [count, Nat.card_pos_iff]
      exact ⟨fun ⟨x,hx⟩ => ⟨⟨⟨x,hx⟩⟩,inferInstance⟩,fun ⟨⟨x⟩,_⟩ => ⟨x,x.property⟩⟩

lemma compareRows [Finite G] [Finite H] (h : ∀ n, count G n = count H n) : row G = row H := by
  have ran : Set.range (orderOf : G → ℕ) = Set.range (orderOf : H → ℕ) := by
    ext n
    rw [test G n,test H n,h]
  exact Prod.ext (congrArg sSup ran) (h 2)

lemma tabulate [Fintype G] {o : G → ℕ} (e : ∀ g, orderOf g = o g)
    {m n : ℕ} (a : ∃ g, o g = m) (b : ∀ g, o g ≤ m)
    (c : (Finset.univ.filter fun g => o g = 2).card = n) :
    row G = (m,n) := by
  unfold row
  rw [largest_eq e a b,count_eq e,c]

lemma alt : row A4 = (3,3) := by
  have test : ∀ g : A4, g^2 = 1 ∨ g^3 = 1 := by decide +kernel
  have upper (g : A4) : orderOf g ≤ 3 := by
    rcases test g with h | h <;>
      have := Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one h) <;> omega
  have ex : ∃ g : A4, g^3 = 1 ∧ g ≠ 1 := by decide +kernel
  obtain ⟨g,hg,hne⟩ := ex
  have eq : largest A4 = 3 :=
    largest_eq (o := orderOf) (fun _ => rfl) ⟨g,orderOf_eq_prime hg hne⟩ upper
  rw [row,eq,count_two]
  decide +kernel

lemma r8_0 : row (C 8) = (8,1) := by
  apply tabulate (order_cyclic 8) <;> decide +kernel

lemma r8_1 : row (C 4 × C 2) = (4,3) := by
  apply tabulate (order_pair 4 2) <;> decide +kernel

lemma r8_2 : row (Triples) = (2,7) := by
  apply tabulate (order_triples) <;> decide +kernel

lemma r8_3 : row (DihedralGroup 4) = (4,5) := by
  apply tabulate (order_dihedral 4) <;> decide +kernel

lemma r8_4 : row (QuaternionGroup 2) = (4,1) := by
  apply tabulate (order_dicyclic 2) <;> decide +kernel

lemma classify8 (hg : Nat.card G = 8) (hh : Nat.card H = 8) (eq : row G = row H) :
    Nonempty (G ≃* H) := by
  rcases list8 hg with ⟨⟨e⟩⟩|⟨⟨e⟩⟩|⟨⟨e⟩⟩|⟨⟨e⟩⟩|⟨⟨e⟩⟩ <;>
    rcases list8 hh with ⟨⟨f⟩⟩|⟨⟨f⟩⟩|⟨⟨f⟩⟩|⟨⟨f⟩⟩|⟨⟨f⟩⟩
  all_goals first
    | exact ⟨e.trans f.symm⟩
    | rw [transfer e, transfer f] at eq
      simp only [r8_0, r8_1, r8_2, r8_3, r8_4,Prod.mk.injEq] at eq
      omega

lemma r12_0 : row (C 12) = (12,1) := by
  apply tabulate (order_cyclic 12) <;> decide +kernel

lemma r12_1 : row (C 6 × C 2) = (6,3) := by
  apply tabulate (order_pair 6 2) <;> decide +kernel

lemma r12_2 : row (DihedralGroup 6) = (6,7) := by
  apply tabulate (order_dihedral 6) <;> decide +kernel

lemma r12_3 : row (QuaternionGroup 3) = (6,1) := by
  apply tabulate (order_dicyclic 3) <;> decide +kernel

lemma r12_4 : row (A4) = (3,3) := alt

lemma classify12 (hg : Nat.card G = 12) (hh : Nat.card H = 12) (eq : row G = row H) :
    Nonempty (G ≃* H) := by
  rcases list12 hg with ⟨⟨e⟩⟩|⟨⟨e⟩⟩|⟨⟨e⟩⟩|⟨⟨e⟩⟩|⟨⟨e⟩⟩ <;>
    rcases list12 hh with ⟨⟨f⟩⟩|⟨⟨f⟩⟩|⟨⟨f⟩⟩|⟨⟨f⟩⟩|⟨⟨f⟩⟩
  all_goals first
    | exact ⟨e.trans f.symm⟩
    | rw [transfer e, transfer f] at eq
      simp only [r12_0, r12_1, r12_2, r12_3, r12_4,Prod.mk.injEq] at eq
      omega

end Arche.Lessons.Astra.ZooPlan1.Statistics
