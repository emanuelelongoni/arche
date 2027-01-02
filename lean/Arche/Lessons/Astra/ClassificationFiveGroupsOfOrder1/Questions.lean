import Mathlib

namespace Arche.Lessons.Astra.ClassificationFiveGroupsOfOrder1.Questions

open Equiv Equiv.Perm Subgroup

abbrev C (n : ℕ) := Multiplicative (ZMod n)
abbrev A := alternatingGroup (Fin 4)
abbrev D := DihedralGroup 6
abbrev Q := QuaternionGroup 3
abbrev P := C 6 × C 2

def abelian (G : Type) [Group G] := ∀ x y : G, x*y = y*x
def four (G : Type) [Group G] := ∃ x : G, orderOf x = 4
def six (G : Type) [Group G] := ∃ H : Subgroup G, Nat.card H = 6

variable {G H : Type} [Group G] [Group H]

lemma commutes (p : abelian G) (q : ¬ abelian H) : ¬ Nonempty (G ≃* H) := by
  rintro ⟨e⟩
  apply q
  unfold abelian at *
  simpa only [e.surjective.forall, ← map_mul, e.injective.eq_iff] using! p

lemma element (p : four G) (q : ¬ four H) : ¬ Nonempty (G ≃* H) := by
  rintro ⟨e⟩
  obtain ⟨x,h⟩ := p
  exact q ⟨e x,(e.orderOf_eq x).trans h⟩

lemma subgroup (p : six G) (q : ¬ six H) : ¬ Nonempty (G ≃* H) := by
  rintro ⟨e⟩
  obtain ⟨K,h⟩ := p
  exact q ⟨K.map e, (Nat.card_congr (K.equivMapOfInjective e.toMonoidHom e.injective).toEquiv).symm.trans h⟩

lemma noSix : ¬ six A := by
  rintro ⟨K,h⟩
  have idx : K.index = 2 := by
    rw [index_eq_card_div,h,alternatingGroup.card_of_card_eq_four (Nat.card_fin 4)]
  have := K.normal_of_index_eq_two idx
  have eq : Nat.card (A ⧸ K) = 2 := idx
  have top : ⊤ ≤ K := by
    rw [← alternatingGroup.closure_isThreeCycles_eq_top,closure_le]
    intro x hx
    have ho : orderOf x = 3 := (Subgroup.orderOf_mk _ _).trans (Equiv.Perm.IsThreeCycle.orderOf hx)
    have sq : QuotientGroup.mk' K x ^ Nat.card (A ⧸ K) = 1 := pow_card_eq_one'
    rw [eq] at sq
    have cube : QuotientGroup.mk' K x ^ 3 = 1 := by
      rw [← map_pow,← ho,pow_orderOf_eq_one,map_one]
    rw [pow_succ,sq,one_mul] at cube
    exact (QuotientGroup.eq_one_iff _).mp cube
  rw [top_unique top,card_top,alternatingGroup.card_of_card_eq_four (Nat.card_fin 4)] at h
  contradiction

lemma cFour : four (C 12) := by
  refine ⟨(Multiplicative.ofAdd (1 : ZMod 12))^3,?_⟩
  rw [orderOf_pow,orderOf_ofAdd_eq_addOrderOf,ZMod.addOrderOf_one]
  rfl

lemma pNoFour : ¬ four P := by
  rintro ⟨x,h⟩
  have power : x ^ 6 = 1 := by
    have l : ∀ a : C 6, a ^ 6 = 1 := by decide +kernel
    have r : ∀ b : C 2, b ^ 6 = 1 := by decide +kernel
    exact Prod.ext (l x.1) (r x.2)
  have dv := orderOf_dvd_of_pow_eq_one power
  rw [h] at dv
  exact (by decide : ¬4 ∣ 6) dv

abbrev t : Perm (Fin 4) := swap 0 1 * swap 1 2
abbrev u : Perm (Fin 4) := swap 0 1 * swap 2 3

lemma products :
    t * u = swap 0 2 * swap 2 3 ∧ u * t = swap 1 3 * swap 3 2 ∧
    t * u ≠ u * t := by
  decide +kernel

lemma aNon : ¬ abelian A := by
  intro h
  have t' : t ∈ A := by
    rw [mem_alternatingGroup,t,map_mul,sign_swap (by decide),sign_swap (by decide)]
    decide
  have u' : u ∈ A := by
    rw [mem_alternatingGroup,u,map_mul,sign_swap (by decide),sign_swap (by decide)]
    decide
  exact products.2.2 (congrArg Subtype.val (h ⟨t,t'⟩ ⟨u,u'⟩))

set_option maxHeartbeats 1500000 in
lemma aNoFour : ¬ four A := by
  rintro ⟨⟨x,hx⟩,h⟩
  rw [Subgroup.orderOf_mk] at h
  have ht := alternatingGroup.mem_kleinFour_of_order_two_pow (Nat.card_fin 4) hx
    (n := 2) (by rw [h]; decide)
  rw [← lcm_cycleType] at h
  rcases ht with c|c <;> rw [c] at h <;> revert h <;> decide +kernel

open DihedralGroup in
lemma dNon : ¬ abelian D := by
  intro h
  exact (by decide +kernel : (sr 0 : D) * r 1 ≠ r 1 * sr 0) (h _ _)

open DihedralGroup in
lemma dNoFour : ¬ four D := by
  rintro ⟨x,h⟩
  cases x with
  | sr i => rw [orderOf_sr] at h; contradiction
  | r i =>
    have dv : orderOf (r i) ∣ 6 := by
      have eq : r i = (r 1 : D) ^ i.val := by rw [r_one_pow,ZMod.natCast_zmod_val]
      rw [eq]
      exact (orderOf_pow_dvd (x := (r 1 : D)) _).trans orderOf_r_one.dvd
    rw [h] at dv
    exact (by decide : ¬4 ∣ 6) dv

open DihedralGroup in
lemma dSix : six D :=
  ⟨zpowers (r 1), (Nat.card_zpowers _).trans orderOf_r_one⟩

open QuaternionGroup in
lemma qNon : ¬ abelian Q := by
  intro h
  exact (by decide +kernel : (xa 0 : Q) * a 1 ≠ a 1 * xa 0) (h _ _)

lemma qFour : four Q := ⟨QuaternionGroup.xa 0, QuaternionGroup.orderOf_xa 0⟩

lemma reverse (h : ¬ Nonempty (G ≃* H)) : ¬ Nonempty (H ≃* G) :=
  fun ⟨f⟩ => h ⟨f.symm⟩

theorem distinct :
    ¬ Nonempty (C 12 ≃* P) ∧ ¬ Nonempty (C 12 ≃* A) ∧ ¬ Nonempty (C 12 ≃* D) ∧
    ¬ Nonempty (C 12 ≃* Q) ∧ ¬ Nonempty (P ≃* A) ∧ ¬ Nonempty (P ≃* D) ∧
    ¬ Nonempty (P ≃* Q) ∧ ¬ Nonempty (A ≃* D) ∧ ¬ Nonempty (A ≃* Q) ∧
    ¬ Nonempty (D ≃* Q) := by
  have c : abelian (C 12) := fun _ _ => mul_comm _ _
  have p : abelian P := fun _ _ => mul_comm _ _
  exact ⟨element cFour pNoFour,commutes c aNon,commutes c dNon,commutes c qNon,
    commutes p aNon,commutes p dNon,commutes p qNon,reverse (subgroup dSix noSix),
    reverse (element qFour aNoFour),reverse (element qFour dNoFour)⟩

end Arche.Lessons.Astra.ClassificationFiveGroupsOfOrder1.Questions
