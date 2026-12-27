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
    Equiv.subtypeProdEquivProd)).trans (Nat.card_prod _ _)

lemma pair (odd : Odd p) : Row p (C (2*p) × C 2) false (4*p) 3 (3*(p-1)) := by
  let e : C (2*p) ≃* C p × C 2 :=
    ((ZMod.chineseRemainder (Nat.coprime_two_left.mpr odd)).toAddEquiv.toMultiplicative.trans
      (MulEquiv.prodMultiplicative _ _)).trans MulEquiv.prodComm
  let f := (e.prodCongr (MulEquiv.refl (C 2))).trans MulEquiv.prodAssoc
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


lemma twoCosets {G : Type} [Group G] {n t : ℕ} [NeZero n] (e : ZMod n ⊕ ZMod n ≃ G)
    (first : ∀ x, orderOf (e (.inl x)) = orderOf (Multiplicative.ofAdd x))
    (second : ∀ x, orderOf (e (.inr x)) = t) (r : ℕ) (hr : r ∣ n) :
    count G r = r.totient + if t = r then n else 0 := by
  let S := {g : ZMod n ⊕ ZMod n // orderOf (e g) = r}
  have eq : count G r = Nat.card S :=
    (Nat.card_congr (e.subtypeEquiv (p := fun g => orderOf (e g) = r)
      (q := fun x => orderOf x = r) (fun _ => Iff.rfl))).symm
  have a : Nat.card {x : ZMod n // orderOf (e (.inl x)) = r} = r.totient := by
    rw [← countC n r hr]
    exact Nat.card_congr (Multiplicative.ofAdd.subtypeEquiv (fun x => by rw [first]))
  have b : Nat.card {x : ZMod n // orderOf (e (.inr x)) = r} = if t = r then n else 0 := by
    simp_rw [second]
    by_cases h : t = r <;> simp [h,Nat.card_eq_fintype_card,ZMod.card]
  rw [eq, Nat.card_congr (Equiv.subtypeSum (p := fun g => orderOf (e g) = r)), Nat.card_sum]
  exact congrArg₂ (· + ·) a b

open DihedralGroup in
lemma dihedral (odd : Odd p) : Row p (DihedralGroup (2*p)) false 2 (2*p+1) (p-1) := by
  have hp := (Fact.out : p.Prime).two_le
  have cnt := twoCosets (n := 2*p) (t := 2) (G := DihedralGroup (2*p)) equivSum.symm
    (fun x => (orderOf_r x).trans (order_cyclic _ _).symm) (fun x => orderOf_sr x)
  refine row Fact.out odd (by rw [nat_card]; ring) ?_ ?_ ?_ ?_
  · rw [center_eq_closure_of_even_ne_two (even_two_mul _) (by omega),Nat.card_zpowers,
      ← r_one_pow,orderOf_pow,orderOf_r_one, Nat.mul_div_cancel_left _ (by decide : 0 < 2),
      Nat.gcd_eq_right (dvd_mul_left _ _),Nat.mul_div_cancel _ (by omega)]
  · rw [cnt 2 (dvd_mul_right _ _), Nat.totient_two]; simp [add_comm]
  · rw [cnt (2*p) dvd_rfl,Nat.totient_two_mul_of_odd odd,Nat.totient_prime Fact.out,
      ite_eq_right (by omega : 2 ≠ 2*p),add_zero]
  · refine iff_of_false ?_ (by decide)
    rintro ⟨x,hx⟩
    cases x with
    | sr i => rw [orderOf_sr] at hx; contradiction
    | r i =>
      have hd := orderOf_dvd_natCard (Multiplicative.ofAdd i)
      rw [order_cyclic,cardC] at hd
      rw [orderOf_r] at hx
      have : 4 ∣ 2*p := hx ▸ (show (2*p) / (2*p).gcd i.val ∣ 2*p from hd)
      obtain ⟨a,ha⟩ := odd
      omega

open QuaternionGroup in
lemma dicyclic (odd : Odd p) : Row p (QuaternionGroup p) true 2 1 (p-1) := by
  have hp := (Fact.out : p.Prime).two_le
  have hp3 : 3 ≤ p := by obtain ⟨r,hr⟩ := odd; omega
  let e : ZMod (2*p) ⊕ ZMod (2*p) ≃ QuaternionGroup p :=
    { toFun := Sum.elim a xa
      invFun := fun g => match g with
        | .a i => .inl i
        | .xa i => .inr i
      left_inv := by rintro (i|i) <;> rfl
      right_inv := by rintro (i|i) <;> rfl }
  have cnt := twoCosets (t := 4) e (fun x => (orderOf_a x).trans (order_cyclic _ _).symm)
    (fun x => orderOf_xa x)
  have size : Nat.card (QuaternionGroup p) = 4*p := by rw [Nat.card_eq_fintype_card,card]
  refine row Fact.out odd size ?_ ?_ ?_ ?_
  · have q := (Arche.Lessons.PGroups.QuaternionQuotient.centreAndQuotient (m := p) hp).2.1
    change Nat.card (QuaternionGroup p ⧸ center (QuaternionGroup p)) = 2*p at q
    have h := (center (QuaternionGroup p)).card_eq_card_quotient_mul_card_subgroup
    rw [size,q] at h
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2*p) (h.symm.trans (by ring))
  · rw [cnt 2 (dvd_mul_right _ _),Nat.totient_two]; simp
  · rw [cnt (2*p) dvd_rfl,Nat.totient_two_mul_of_odd odd,Nat.totient_prime Fact.out,
      ite_eq_right (by omega : 4 ≠ 2*p),add_zero]
  · exact iff_of_true ⟨xa 0, orderOf_xa _⟩ rfl

end Arche.Lessons.Astra.ClassificationOrders4pAndPSquaredQ1.BasicRows
