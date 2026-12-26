import Arche.Lessons.Astra.ClassificationOrders4pAndPSquaredQ1.Distinct

namespace Arche.Lessons.Astra.ClassificationOrders4pAndPSquaredQ1.BasicRows
open Distinct Arche.Drills.Items.TwentyAndTwentyEight Subgroup

lemma cardC (n : ℕ) [NeZero n] : Nat.card (C n) = n := by
  rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]

lemma countC (n d : ℕ) [NeZero n] (h : d ∣ n) : count (C n) d = d.totient := by
  classical
  rw [count,Nat.card_eq_fintype_card,Fintype.card_subtype]
  exact IsCyclic.card_orderOf_eq_totient (by rw [Fintype.card_multiplicative,ZMod.card]; exact h)

lemma centreComm (G : Type) [CommGroup G] : Nat.card (center G) = Nat.card G := by
  rw [show center G = ⊤ from top_unique fun _ _ => mem_center_iff.mpr (fun x => mul_comm x _),
    Subgroup.card_top]

variable {p : ℕ} [Fact p.Prime]

lemma cyclic (odd : Odd p) : Row p (C (4*p)) true (4*p) 1 (p-1) := by
  refine row Fact.out odd (cardC _) ((centreComm _).trans (cardC _)) ?_ ?_ ?_
  · rw [countC _ _ (by omega),Nat.totient_two]
  · rw [countC _ _ (by exact ⟨2,by ring⟩),Nat.totient_two_mul_of_odd odd,Nat.totient_prime Fact.out]
  · have h := countC (4*p) 4 (dvd_mul_right _ _)
    have pos : 0 < Nat.card {g : C (4*p) // orderOf g = 4} := by
      change 0 < count _ _
      rw [h]; exact Nat.totient_pos.mpr (by decide)
    obtain ⟨x,hx⟩ := (Nat.card_pos_iff.mp pos).1.some
    exact iff_of_true ⟨x,hx⟩ rfl

lemma primeOrder (x : C p) (h : x ≠ 1) : orderOf x = p := by
  have hd := orderOf_dvd_natCard x
  rw [cardC] at hd
  exact ((Nat.dvd_prime Fact.out).mp hd).resolve_left (mt orderOf_eq_one_iff.mp h)

abbrev W := C 2 × C 2

lemma prodOrders (odd : Odd p) (g : C p × W) :
    (orderOf g = 2 ↔ g.1 = 1 ∧ g.2 ≠ 1) ∧
    (orderOf g = 2*p ↔ g.1 ≠ 1 ∧ g.2 ≠ 1) ∧ orderOf g ≠ 4 := by
  have hp := (Fact.out : p.Prime).two_le
  have h2 (x : W) (h : x ≠ 1) : orderOf x = 2 :=
    orderOf_eq_prime ((by decide : ∀ x : W, x^2 = 1) x) h
  rw [Prod.orderOf]
  by_cases a : g.1 = 1 <;> by_cases b : g.2 = 1
  · simp [a,b]; omega
  · simp [a,b,h2 _ b]; omega
  · simp [a,b,primeOrder _ a]; obtain ⟨t,ht⟩ := odd; omega
  · rw [primeOrder _ a,h2 _ b,(Nat.coprime_two_right.mpr odd).lcm_eq_mul]
    simp [a,b]; obtain ⟨t,ht⟩ := odd; omega

lemma prodCount {G H : Type} [Group G] [Group H] (r : ℕ)
    (u : G → Prop) (v : H → Prop) (h : ∀ x : G × H, orderOf x = r ↔ u x.1 ∧ v x.2) :
    count (G × H) r = Nat.card {x // u x} * Nat.card {y // v y} := by
  exact (Nat.card_congr ((Equiv.subtypeEquivRight h).trans
    Equiv.subtypeProdEquivProd)).trans Nat.card_prod

lemma pair (odd : Odd p) : Row p (C (2*p) × C 2) false (4*p) 3 (3*(p-1)) := by
  let e : C (2*p) ≃* C p × C 2 :=
    ((ZMod.chineseRemainder (Nat.coprime_two_left.mpr odd)).toAddEquiv.toMultiplicative.trans
      (MulEquiv.prodMultiplicative _ _)).trans (MulEquiv.prodComm _ _)
  let f := (e.prodCongr (MulEquiv.refl (C 2))).trans (MulEquiv.prodAssoc _ _ _)
  have size : Nat.card (C (2*p) × C 2) = 4*p := by rw [Nat.card_prod,cardC,cardC]; ring
  have w : Nat.card {x : W // x ≠ 1} = 3 := by rw [Nat.card_eq_fintype_card]; decide
  refine row Fact.out odd size ((centreComm _).trans size) ?_ ?_ ?_
  · rw [count_congr f,prodCount _ (· = 1) (· ≠ 1) (fun x => (prodOrders odd x).1),w]
    simp
  · rw [count_congr f,prodCount _ (· ≠ 1) (· ≠ 1) (fun x => (prodOrders odd x).2.1),w]
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl (fun x => x = 1),
      Fintype.card_subtype_eq,Fintype.card_multiplicative,ZMod.card,mul_comm]
  · exact iff_of_false (fun ⟨x,hx⟩ => (prodOrders odd (f x)).2.2 ((f.orderOf_eq _).trans hx))
      (by decide)

end Arche.Lessons.Astra.ClassificationOrders4pAndPSquaredQ1.BasicRows
