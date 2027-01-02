import Arche.Lessons.Astra.ClassificationOrdersUpTo1.SixShared
import Arche.Lessons.Astra.ClassificationOrdersUpTo1.Dichotomy

namespace Arche.Lessons.Astra.ClassificationOrdersUpTo1.SixLargest

open SixShared Subgroup Arche.Lessons.Catalogue.Sylow.OrderTwicePrime

variable {G : Type*} [Group G]

/-- At maximum order three the outside coset consists of involutions.
Commuting with the generator would give an element of order six. -/
lemma outside (h : Nat.card G = 6) (hm : ∀ x : G, orderOf x ≤ 3)
    {a b : G} (ha : orderOf a = 3) (hb : b ∉ zpowers a) :
    orderOf b = 2 ∧ b*a*b⁻¹ = a⁻¹ := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨normal,_,index⟩ := Dichotomy.indexTwo a (by omega)
  have ob : orderOf b = 2 := by
    rcases cases_order h b with ord|ord|ord|ord
    · exact (hb (orderOf_eq_one_iff.mp ord ▸ (zpowers a).one_mem)).elim
    · exact ord
    · have h3 : b^3 = 1 := by rw [← ord,pow_orderOf_eq_one]
      have h4 : b^2 * b^2 = b := by rw [← pow_add,show 2+2 = 3+1 by rfl,pow_succ,h3,one_mul]
      have bs := (index b hb).1
      exact (hb (h4 ▸ (zpowers a).mul_mem bs bs)).elim
    · have := hm b
      omega
  refine ⟨ob,(commutes_or_inverts (q:=3) (by decide) ha ob normal).resolve_left ?_⟩
  intro e
  have comm : Commute b a := mul_inv_eq_iff_eq_mul.mp e
  have co : Nat.Coprime (orderOf b) (orderOf a) := by rw [ha,ob]; decide
  have ord := hm (b*a)
  rw [comm.orderOf_mul_eq_mul_orderOf_of_coprime co,ob,ha] at ord
  omega

theorem classify (h : Nat.card G = 6) : Classifies G := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  let := Fintype.ofFinite G
  obtain ⟨a,_,maximal⟩ := Finset.univ.exists_max_image (orderOf : G → ℕ) Finset.univ_nonempty
  have mx (x : G) : orderOf x ≤ orderOf a := maximal x (Finset.mem_univ _)
  apply split_class h
  by_cases small : orderOf a ≤ 2
  · obtain ⟨k,hk⟩ := Dichotomy.powerTwo (fun x => (mx x).trans small)
    have ne : ¬ 3 ∣ 2^k := fun hd => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd)
    exact (ne (by rw [← hk,h]; decide)).elim
  rcases cases_order h a with ha|ha|ha|ha
  · omega
  · omega
  · have hm (x : G) := (mx x).trans_eq ha
    have hne : zpowers a ≠ ⊤ := by
      intro eq
      have card := Nat.card_zpowers a
      rw [eq,card_top,h,ha] at card
      contradiction
    obtain ⟨b,hb⟩ := not_forall.mp (mt (eq_top_iff' _).mpr hne)
    obtain ⟨ob,tw⟩ := outside h hm ha hb
    obtain ⟨e⟩ := normal_model h a b ha ob tw
    right
    refine ⟨⟨e.trans s3Dihedral.symm⟩,?_⟩
    intro x y hx hy
    obtain ⟨oy,inv⟩ := outside h hm hx hy
    exact ⟨by rw [← hx,pow_orderOf_eq_one],by rw [← oy,pow_orderOf_eq_one],inv⟩
  · exact Or.inl ⟨a,ha⟩

theorem six (h : Nat.card G = 6) :
    Nonempty (G ≃* Multiplicative (ZMod 6)) ∨ Nonempty (G ≃* Equiv.Perm (Fin 3)) :=
  (classify h).1

theorem certificate :
    (Nat.card C = 6 ∧ Nat.card S = 6 ∧ IsEmpty (C ≃* S)) ∧
    ∀ (H : Type*) [Group H], Nat.card H = 6 → Classifies H :=
  ⟨models,fun _ _ => classify⟩

end Arche.Lessons.Astra.ClassificationOrdersUpTo1.SixLargest
