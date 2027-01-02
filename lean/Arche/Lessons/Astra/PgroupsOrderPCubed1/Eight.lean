import Arche.Lessons.Astra.PgroupsOrderPCubed1.Shared

namespace Arche.Lessons.Astra.PgroupsOrderPCubed1.Eight
open Shared Arche.Lessons.PGroups AbelianOrderPCubed CyclicIndexNormalForm CyclicIndexModels Subgroup

/-- Each named group has the stated order, the list covers, and every pair is separated. -/
structure Five (p : ℕ) (D Q : Type) [Group D] [Group Q] (G : Type*) [Group G] : Prop where
  sizes : Nat.card (C (p^3)) = p^3 ∧ Nat.card (C (p^2) × C p) = p^3 ∧
    Nat.card (Fin 3 → C p) = p^3 ∧ Nat.card D = p^3 ∧ Nat.card Q = p^3
  complete : Nonempty (G ≃* C (p^3)) ∨ Nonempty (G ≃* C (p^2) × C p) ∨
    Nonempty (G ≃* (Fin 3 → C p)) ∨ Nonempty (G ≃* D) ∨ Nonempty (G ≃* Q)
  exponents : Monoid.exponent (C (p^3)) = p^3 ∧ Monoid.exponent (C (p^2) × C p) = p^2 ∧
    Monoid.exponent (Fin 3 → C p) = p
  noncomm : NC D ∧ NC Q
  separate₁ : ¬ Nonempty (C (p^3) ≃* C (p^2) × C p)
  separate₂ : ¬ Nonempty (C (p^3) ≃* (Fin 3 → C p))
  separate₃ : ¬ Nonempty ((C (p^2) × C p) ≃* (Fin 3 → C p))
  separate₄ : ¬ Nonempty (D ≃* Q)
  cross : ∀ (A : Type) [CommGroup A], ¬ Nonempty (A ≃* D) ∧ ¬ Nonempty (A ≃* Q)

theorem noncomm_sep {D : Type} [Group D] (h : NC D) (A : Type) [CommGroup A] :
    ¬ Nonempty (A ≃* D) := by
  rintro ⟨e⟩
  apply h
  intro x y
  obtain ⟨a,rfl⟩ := e.surjective x
  obtain ⟨b,rfl⟩ := e.surjective y
  rw [← map_mul, mul_comm, map_mul]

theorem five {p : ℕ} [hp : Fact p.Prime] {D Q : Type} [Group D] [Group Q] {G : Type*} [Group G]
    (card : Nat.card G = p^3) (hd : Nat.card D = p^3) (hq : Nat.card Q = p^3)
    (d : NC D) (q : NC Q) (diff : ¬ Nonempty (D ≃* Q))
    (cases : NC G → Nonempty (G ≃* D) ∨ Nonempty (G ≃* Q)) : Five p D Q G := by
  have hc (n : ℕ) : Nat.card (C n) = n := Nat.card_zmod n
  have inj := Nat.pow_right_injective hp.out.two_le
  refine ⟨⟨hc _,by rw [Nat.card_prod,hc,hc,pow_succ p 2],
    by rw [Nat.card_fun,hc,Nat.card_fin],hd,hq⟩,?_,⟨exponent_C _,exponent_two _,exponent_three _⟩,
    ⟨d,q⟩,?_,?_,?_,diff,fun A _ => ⟨noncomm_sep d A,noncomm_sep q A⟩⟩
  · by_cases comm : ∀ a b : G, a * b = b * a
    · let : CommGroup G := { ‹Group G› with mul_comm := comm }
      rcases (partitions_of_three hp.out card).one_of_three with h|h|h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (cases comm)))
  · rintro ⟨e⟩
    have := Monoid.exponent_eq_of_mulEquiv e
    rw [exponent_C,exponent_two] at this
    exact absurd (inj this) (by decide)
  · rintro ⟨e⟩
    have := Monoid.exponent_eq_of_mulEquiv e
    rw [exponent_C,exponent_three] at this
    exact absurd (inj (this.trans (pow_one p).symm)) (by decide)
  · rintro ⟨e⟩
    have := Monoid.exponent_eq_of_mulEquiv e
    rw [exponent_two,exponent_three] at this
    exact absurd (inj (this.trans (pow_one p).symm)) (by decide)

theorem pair_case {G : Type*} [Group G] (card : Nat.card G = 8) (nab : NC G) :
    Nonempty (G ≃* DihedralGroup 4) ∨ Nonempty (G ≃* QuaternionGroup 2) := by
  have h : ¬ ∀ x : G, x ^ 2 = 1 := by
    intro sqr
    have inv (x : G) : x⁻¹ = x := inv_eq_of_mul_eq_one_left (by rw [← sq, sqr])
    apply nab
    intro a b
    rw [← inv (a*b),mul_inv_rev,inv,inv]
  push Not at h
  obtain ⟨x,hx⟩ := h
  have c : Nat.card G = 2^3 := card
  have ord : orderOf x = 4 := orderOf_eq_prime_pow (p := 2) (n := 1) hx (Omega.pow_square c nab x)
  obtain ⟨y,hy⟩ : ∃ y, y ∉ zpowers x := by
    by_contra! h
    have e := Nat.card_zpowers x
    rw [(zpowers x).eq_top_iff'.mpr h, card_top,card,ord] at e
    contradiction
  obtain ⟨r,s,hp⟩ := exists_data (by decide) c ord hy
  exact CyclicMaximalSubgroup.order_eight c nab hp

theorem certificate {G : Type*} [Group G] (card : Nat.card G = 8) :
    Five 2 (DihedralGroup 4) (QuaternionGroup 2) G ∧
    Monoid.exponent (DihedralGroup 4) = 4 ∧ Monoid.exponent (QuaternionGroup 2) = 4 ∧
    Nat.card {x : DihedralGroup 4 // orderOf x = 2} = 5 ∧
    Nat.card {x : QuaternionGroup 2 // orderOf x = 2} = 1 := by
  have d : Nat.card {x : DihedralGroup 4 // orderOf x = 2} = 5 :=
    involutions_dihedral (n := 3) (by decide)
  have q : Nat.card {x : QuaternionGroup 2 // orderOf x = 2} = 1 :=
    involutions_quaternion (n := 3) (by decide)
  refine ⟨five card (card_dihedral (n := 3) (by decide)) (card_quaternion (n := 3) (by decide))
    dNC qNC ?_ (pair_case card),dExp,qExp,d,q⟩
  rintro ⟨e⟩
  exact absurd (d.symm.trans ((involutions_congr e).trans q)) (by decide)

end Arche.Lessons.Astra.PgroupsOrderPCubed1.Eight
