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


lemma full [Finite G] : IsCyclic G ↔ 0 < count G (Nat.card G) := by
  rw [← test]
  constructor
  · intro h
    obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := G)
    exact ⟨g,orderOf_eq_card_of_forall_mem_zpowers hg⟩
  · rintro ⟨g,hg⟩
    exact isCyclic_of_orderOf_eq_card g hg

lemma other [Finite G] [Finite H] (n : ℕ) (hn : 0 < n) (lt : n < 16) (e8 : n ≠ 8) (e12 : n ≠ 12) :
    ∃ (M : Type) (_ : Group M), (Nat.card G = n → ¬ IsCyclic G → Nonempty (G ≃* M)) ∧
      (Nat.card H = n → ¬ IsCyclic H → Nonempty (H ≃* M)) := by
  by_cases hp : n.Prime
  · refine ⟨C 1,inferInstance,?_⟩
    constructor <;> exact fun h ne => (ne (prime_cyclic (by rwa [h]))).elim
  by_cases one : n = 1
  · refine ⟨C 1,inferInstance,?_⟩
    constructor <;> exact fun h ne =>
      (ne (isCyclic_of_orderOf_eq_card 1 (orderOf_one.trans (h.trans one).symm))).elim
  by_cases fifteen : n = 15
  · refine ⟨C 1,inferInstance,?_⟩
    constructor <;> exact fun h ne => (ne (fifteen_cyclic (h.trans fifteen))).elim
  have cases : n = 4 ∨ n = 6 ∨ n = 9 ∨ n = 10 ∨ n = 14 := by
    interval_cases n <;> first | decide | exact (hp (by decide)).elim | omega
  rcases cases with rfl|rfl|rfl|rfl|rfl
  · refine ⟨C 2 × C 2,inferInstance,?_⟩
    constructor <;> exact fun h ne =>
      (order_sq Nat.prime_two h).resolve_left fun ⟨e⟩ =>
        ne (isCyclic_of_surjective e.symm e.symm.surjective)
  · refine ⟨DihedralGroup 3,inferInstance,?_⟩
    constructor <;> exact fun h ne =>
      (order_two_p Nat.prime_three (by decide) h).resolve_left ne
  · refine ⟨C 3 × C 3,inferInstance,?_⟩
    constructor <;> exact fun h ne =>
      (order_sq Nat.prime_three h).resolve_left fun ⟨e⟩ =>
        ne (isCyclic_of_surjective e.symm e.symm.surjective)
  · refine ⟨DihedralGroup 5,inferInstance,?_⟩
    constructor <;> exact fun h ne =>
      (order_two_p Nat.prime_five (by decide) h).resolve_left ne
  · refine ⟨DihedralGroup 7,inferInstance,?_⟩
    constructor <;> exact fun h ne =>
      (order_two_p (p := 7) (by decide) (by decide) h).resolve_left ne

lemma lower [Finite G] [Finite H] (eq : Nat.card G = Nat.card H)
    (lt : Nat.card G < 16) (same : ∀ n, count G n = count H n) : Nonempty (G ≃* H) := by
  by_cases h : Nat.card G = 8
  · exact classify8 h (eq.symm.trans h) (compareRows same)
  by_cases k : Nat.card G = 12
  · exact classify12 k (eq.symm.trans k) (compareRows same)
  have iff : IsCyclic G ↔ IsCyclic H := by rw [full,full,eq,same]
  by_cases c : IsCyclic G
  · have := iff.mp c
    exact ⟨mulEquivOfCyclicCardEq eq⟩
  obtain ⟨M,_,u,v⟩ := other (G := G) (H := H) _ Nat.card_pos lt h k
  obtain ⟨e⟩ := u rfl c
  obtain ⟨f⟩ := v eq.symm (mt iff.mpr c)
  exact ⟨e.trans f.symm⟩

abbrev X := C 4 × C 4
abbrev Y := C 2 × QuaternionGroup 2

def values (n : ℕ) := if n = 1 then 1 else if n = 2 then 3 else if n = 4 then 12 else 0

lemma freq [Fintype G] {o : G → ℕ} (e : ∀ g, orderOf g = o g)
    (b : ∀ g, o g ≤ 4)
    (h : ∀ n : Fin 5, (Finset.univ.filter fun g => o g = n.val).card = values n.val)
    (n : ℕ) : count G n = values n := by
  rw [count_eq e]
  by_cases hn : n < 5
  · exact h ⟨n,hn⟩
  have empty : (Finset.univ.filter fun g => o g = n) = ∅ := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false]
    have := b x
    omega
  rw [empty,Finset.card_empty]
  unfold values
  split_ifs <;> omega

theorem certificate :
    (∀ (A B : Type*) [Group A] [Group B] [Finite A] [Finite B],
      Nat.card A = Nat.card B → (∀ n, count A n = count B n) →
      ¬ Nonempty (A ≃* B) → 16 ≤ Nat.card A) ∧
    Nat.card X = 16 ∧ Nat.card Y = 16 ∧ ¬ Nonempty (X ≃* Y) ∧
    ∀ n, count X n = values n ∧ count Y n = values n := by
  have yo (x : Y) : orderOf x =
      Nat.lcm (2 / Nat.gcd 2 x.1.toAdd.val) (orderDicyclic 2 x.2) := by
    rw [Prod.orderOf,order_cyclic,order_dicyclic]
  refine ⟨fun _ _ _ _ _ _ eq h ne => le_of_not_gt fun lt => ne (lower eq lt h),?_,?_,?_,?_⟩
  · rw [Nat.card_eq_fintype_card]; decide
  · rw [Nat.card_eq_fintype_card]; decide
  · rintro ⟨e⟩
    have hc : Comm Y := (comm_congr e).mp fun x y => mul_comm x y
    exact dicyclic_not_comm (n := 2) (by decide) fun x y =>
      congrArg Prod.snd (hc (1,x) (1,y))
  · intro n
    exact ⟨freq (order_pair 4 4) (by decide +kernel) (by decide +kernel) n,
      freq yo (by decide +kernel) (by decide +kernel) n⟩

end Arche.Lessons.Astra.ZooPlan1.Statistics
